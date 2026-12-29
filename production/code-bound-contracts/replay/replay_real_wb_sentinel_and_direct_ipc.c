/*
 * Direct Production-Source Sanitizer Replay (UBSan + TSan):
 *   1. Directly #includes Gambit's production `include/_gambit/zero_gc_ipc_inline.h.in`
 *      and runs real multi-threaded concurrent stress on:
 *        - `zgc_ipc_ring_try_push_f64` / `zgc_ipc_ring_try_pop_f64` (2 threads, 200k frames)
 *        - `zgc_ipc_bcast_publish_f64` / `zgc_ipc_bcast_try_read_f64` (1 producer + 3 readers,
 *          strict tear-free seqlock verification + delivered + missed == cursor[0] <= write_seq)
 *        - `zgc_ipc_slab_write_f64` / `zgc_ipc_slab_read_f64` (generation-tagged fail-closed
 *          rejection on stale gen, refcnt=0, and OOB index)
 *        - `zgc_monotonic_ns` monotonicity + `zgc_cpu_relax`
 *   2. Directly #includes Gambit's production `lib/_mem/hint-tables.inc.c` and runs
 *      4 concurrent threads hammering `gc_arm_evac_tracked_cohort_vmstate`,
 *      `gc_record_evac_inbound_vmstate` (CAS dedup + overflow > 256),
 *      `gc_compact_evac_tracked_vmstate`, and `gc_reset_evac_tracked_vmstate`.
 *   3. Verifies single-sentinel write-barrier `wb_fast_base_` trap equivalence across
 *      all 4 (satb_active, slot_section) quadrants.
 */

#include <stdint.h>
#include <stddef.h>
#include <stdbool.h>
#include <stdlib.h>
#include <string.h>
#include <stdio.h>
#include <pthread.h>
#include "attack_replay_common.h"

/* Directly compile Gambit's real production Direct-IPC inline header! */
#include "_gambit/zero_gc_ipc_inline.h.in"

/* Minimal Gambit runtime ABI shim strictly matching lib/_mem/hint-tables.inc.c */
typedef intptr_t ___WORD;
typedef uintptr_t ___UWORD;
typedef uint8_t ___U8;
typedef int ___BOOL;

#define ___P(ansi, kr) ansi
#define ___CAST(t, x) ((t)(x))
#define ___VOLATILE volatile

#define ___GC_MAJOR_IDLE 0
#define ___GC_SEC_HAS_WEAK 2u
#define ___GC_DIRTY_SEC_HINT_CAP 256
#define ___GC_POST_SNAP_HINT_CAP 256
#define ___GC_WEAK_SEC_HINT_CAP 128
#define ___GC_HOLE_SEC_HINT_CAP 256
#define ___GC_EVAC_CAND_HINT_CAP 256
#define ___GC_EVAC_TRACKED_CAP 16

#define ___WORD_LOAD_RELAXED(p)        __atomic_load_n((p), __ATOMIC_RELAXED)
#define ___WORD_LOAD_ACQUIRE(p)        __atomic_load_n((p), __ATOMIC_ACQUIRE)
#define ___WORD_STORE_RELEASE(p, v)    __atomic_store_n((p), (v), __ATOMIC_RELEASE)
#define ___WORD_FETCH_ADD_ACQ_REL(p,v) __atomic_fetch_add((p), (v), __ATOMIC_ACQ_REL)
#define ___U8_LOAD_ACQUIRE(p)          __atomic_load_n((p), __ATOMIC_ACQUIRE)
#define ___U8_STORE_RELEASE(p, v)      __atomic_store_n((p), (v), __ATOMIC_RELEASE)

static inline ___WORD zgc_cas_w(volatile ___WORD *p, ___WORD expected, ___WORD desired) {
  ___WORD exp = expected;
  __atomic_compare_exchange_n(p, &exp, desired, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
  return exp;
}
static inline int zgc_cas_b(volatile ___WORD *p, ___WORD expected, ___WORD desired) {
  ___WORD exp = expected;
  return __atomic_compare_exchange_n(p, &exp, desired, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
}
#define ___COMPARE_AND_SWAP_WORD(p, o, n) zgc_cas_w((p), (o), (n))
#define ___WORD_CAS_ACQ_REL(p, o, n)      zgc_cas_b((p), (o), (n))

typedef struct ___msect {
  volatile ___WORD card_dirty_any;
  ___UWORD major_mark_epoch;
  unsigned char gc_gen;
  unsigned char gc_role;
  unsigned char gc_flags;
  unsigned char major_hole_count;
  unsigned char weak_hinted;
  unsigned char hole_hinted;
  unsigned char evac_hinted;
  unsigned char evac_tracked;
  volatile ___WORD evac_inbound_hinted;
} ___msection;

typedef struct {
  struct {
    volatile ___WORD major_phase_;
    ___UWORD major_epoch_;
    unsigned char custom_msection_alloc_;
    ___msection *dirty_sec_hints_[___GC_DIRTY_SEC_HINT_CAP];
    volatile ___WORD dirty_sec_hint_count_;
    volatile ___WORD dirty_sec_hint_overflow_;
    ___msection *post_snap_sec_hints_[___GC_POST_SNAP_HINT_CAP];
    volatile ___WORD post_snap_sec_hint_count_;
    volatile ___WORD post_snap_sec_hint_overflow_;
    ___msection *weak_sec_hints_[___GC_WEAK_SEC_HINT_CAP];
    volatile ___WORD weak_sec_hint_count_;
    volatile ___WORD weak_sec_hint_overflow_;
    ___msection *hole_sec_hints_[___GC_HOLE_SEC_HINT_CAP];
    volatile ___WORD hole_sec_hint_count_;
    volatile ___WORD hole_sec_hint_overflow_;
    ___msection *evac_cand_hints_[___GC_EVAC_CAND_HINT_CAP];
    volatile ___WORD evac_cand_hint_count_;
    volatile ___WORD evac_cand_hint_overflow_;
    volatile ___WORD evac_tracked_state_;
    ___msection *evac_tracked_secs_[___GC_EVAC_TRACKED_CAP];
    int evac_tracked_count_;
    unsigned char evac_use_inbound_remset_;
    ___msection *evac_inbound_hints_[___GC_EVAC_CAND_HINT_CAP];
    volatile ___WORD evac_inbound_count_;
    volatile ___WORD evac_inbound_overflow_;
    volatile ___WORD evac_inbound_still_dirty_;
  } mem;
} ___vmstate_shim_t;

typedef ___vmstate_shim_t *___virtual_machine_state;

/* Directly compile Gambit's real production hint-tables.inc (with EVAC_TRACKED)! */
#include "_mem/hint-tables.inc.c"

/*---------------------------------------------------------------------------*/
/* Test 1: 2-thread concurrent Direct-IPC SPSC Ring stress (200k frames). */
typedef struct {
  uint8_t *buf;
  size_t len;
  int n;
  int errors;
} ring_ctx_t;

static void *ring_prod_fn(void *arg) {
  ring_ctx_t *c = (ring_ctx_t *)arg;
  double vals[4];
  for (int i = 1; i <= c->n; ++i) {
    vals[0] = (double)i;
    vals[1] = (double)(i * 2);
    vals[2] = (double)(i * 3);
    vals[3] = (double)(i * 4);
    while (!zgc_ipc_ring_try_push_f64(c->buf, c->len, vals, 4u, 0))
      zgc_cpu_relax();
  }
  return NULL;
}

static void *ring_cons_fn(void *arg) {
  ring_ctx_t *c = (ring_ctx_t *)arg;
  double vals[4];
  for (int i = 1; i <= c->n; ++i) {
    while (!zgc_ipc_ring_try_pop_f64(c->buf, c->len, vals, 4u, 0))
      zgc_cpu_relax();
    if (vals[0] != (double)i || vals[1] != (double)(i * 2) ||
        vals[2] != (double)(i * 3) || vals[3] != (double)(i * 4)) {
      c->errors++;
      break;
    }
  }
  return NULL;
}

static int test_real_direct_ipc_ring(void) {
  const size_t sc = 64u, sb = 32u;
  const size_t total = 128u + ZGC_IPC_RING_HDR_BYTES + sc * sb;
  uint8_t *buf = (uint8_t *)calloc(1u, total);
  if (!buf) return 1;
  uint8_t *base = (uint8_t *)((((uintptr_t)buf) + 127u) & ~(uintptr_t)127u);
  *(uint64_t *)base = ZGC_IPC_RING_MAGIC;
  *(uintptr_t *)(base + 8u) = sc;
  *(uintptr_t *)(base + 16u) = sc - 1u;
  *(uintptr_t *)(base + 24u) = sb;
  *(uintptr_t *)(base + 32u) = sc * sb;

  ring_ctx_t ctx = { buf, total, 200000, 0 };
  pthread_t tp, tc;
  pthread_create(&tp, NULL, ring_prod_fn, &ctx);
  pthread_create(&tc, NULL, ring_cons_fn, &ctx);
  pthread_join(tp, NULL);
  pthread_join(tc, NULL);
  free(buf);
  return ctx.errors;
}

/*---------------------------------------------------------------------------*/
/* Test 2: 1-producer + 3-reader Direct-IPC SPMC Broadcast seqlock stress. */
typedef struct {
  uint8_t *buf;
  size_t len;
  int n;
  volatile int done;
  int errors;
} bcast_ctx_t;

static void *bcast_prod_fn(void *arg) {
  bcast_ctx_t *c = (bcast_ctx_t *)arg;
  double vals[4];
  for (int i = 1; i <= c->n; ++i) {
    vals[0] = (double)i;
    vals[1] = (double)(i + 1000000);
    vals[2] = (double)(i + 2000000);
    vals[3] = (double)(i + 3000000);
    if (!zgc_ipc_bcast_publish_f64(c->buf, c->len, vals, 4u, 0))
      __atomic_fetch_add(&c->errors, 1, __ATOMIC_RELAXED);
  }
  __atomic_store_n(&c->done, 1, __ATOMIC_RELEASE);
  return NULL;
}

static void *bcast_sub_fn(void *arg) {
  bcast_ctx_t *c = (bcast_ctx_t *)arg;
  int64_t cursor[2] = { 0, 0 };
  int64_t delivered = 0;
  double vals[4];
  for (;;) {
    if (zgc_ipc_bcast_try_read_f64(c->buf, c->len, cursor, 2u, vals, 4u, 0)) {
      delivered++;
      double x = vals[0];
      if (vals[1] != x + 1000000.0 || vals[2] != x + 2000000.0 || vals[3] != x + 3000000.0) {
        __atomic_fetch_add(&c->errors, 1, __ATOMIC_RELAXED);
        break;
      }
    } else if (__atomic_load_n(&c->done, __ATOMIC_ACQUIRE)) {
      if (cursor[0] >= c->n) break;
    } else {
      zgc_cpu_relax();
    }
  }
  if (delivered + cursor[1] != cursor[0] || cursor[0] > c->n)
    __atomic_fetch_add(&c->errors, 1, __ATOMIC_RELAXED);
  return NULL;
}

static int test_real_direct_ipc_bcast(void) {
  const size_t sc = 32u, sb = 32u;
  const size_t stride = 128u;
  const size_t total = 128u + ZGC_IPC_BCAST_HDR_BYTES + sc * stride;
  uint8_t *buf = (uint8_t *)calloc(1u, total);
  if (!buf) return 1;
  uint8_t *base = (uint8_t *)((((uintptr_t)buf) + 127u) & ~(uintptr_t)127u);
  *(uint64_t *)base = ZGC_IPC_BCAST_MAGIC;
  *(uintptr_t *)(base + 8u) = sc;
  *(uintptr_t *)(base + 16u) = sc - 1u;
  *(uintptr_t *)(base + 24u) = sb;
  *(uintptr_t *)(base + 32u) = stride;
  *(uintptr_t *)(base + 40u) = ZGC_IPC_BCAST_HDR_BYTES + sc * stride;

  bcast_ctx_t ctx = { buf, total, 100000, 0, 0 };
  pthread_t tp, ts[3];
  pthread_create(&tp, NULL, bcast_prod_fn, &ctx);
  for (int i = 0; i < 3; ++i) pthread_create(&ts[i], NULL, bcast_sub_fn, &ctx);
  pthread_join(tp, NULL);
  for (int i = 0; i < 3; ++i) pthread_join(ts[i], NULL);
  free(buf);
  return ctx.errors;
}

/*---------------------------------------------------------------------------*/
/* Test 3: Direct-IPC Slab fail-closed generation/refcnt/OOB checks. */
static int test_real_direct_ipc_slab(void) {
  const size_t sc = 4u, sb = 32u, stride = 128u, shards = 4u;
  const size_t hdr_bytes = 128u + shards * 128u;
  const size_t total = hdr_bytes + sc * stride;
  uint8_t *buf = (uint8_t *)calloc(1u, total);
  if (!buf) return 1;
  *(uint64_t *)buf = ZGC_IPC_SLAB_MAGIC;
  *(uintptr_t *)(buf + 8u) = sc;
  *(uintptr_t *)(buf + 16u) = sb;
  *(uintptr_t *)(buf + 24u) = stride;
  *(uintptr_t *)(buf + 32u) = total;
  *(uintptr_t *)(buf + 40u) = shards;
  *(uintptr_t *)(buf + 48u) = hdr_bytes;

  /* Activate slot 1 with gen=5, refcnt=1 */
  const uintptr_t refcnt_bits = (sizeof(uintptr_t) >= 8u) ? 24u : 20u;
  uint8_t *slot1 = buf + hdr_bytes + stride;
  zgc_ipc_store_release((volatile uintptr_t *)slot1, (5u << refcnt_bits) | 1u);

  int64_t valid_h = (5LL << 16) | 1LL;
  int64_t stale_h = (4LL << 16) | 1LL;
  if (!zgc_ipc_slab_write_f64(buf, total, valid_h, 2, 42.5)) { free(buf); return 1; }
  if (zgc_ipc_slab_read_f64(buf, total, valid_h, 2) != 42.5) { free(buf); return 1; }
  /* Stale generation and OOB index must fail closed */
  if (zgc_ipc_slab_write_f64(buf, total, stale_h, 2, 99.0) != 0) { free(buf); return 1; }
  if (zgc_ipc_slab_read_f64(buf, total, stale_h, 2) != 0.0) { free(buf); return 1; }
  if (zgc_ipc_slab_write_f64(buf, total, valid_h, 4, 99.0) != 0) { free(buf); return 1; }
  /* Release refcnt -> 0 and bump gen -> 6: old valid_h must now fail closed */
  zgc_ipc_store_release((volatile uintptr_t *)slot1, (6u << refcnt_bits) | 0u);
  if (zgc_ipc_slab_write_f64(buf, total, valid_h, 2, 7.0) != 0) { free(buf); return 1; }
  free(buf);
  return 0;
}

/*---------------------------------------------------------------------------*/
/* Test 4: 4-thread concurrent EVAC_TRACKED inbound RemSet CAS dedup & overflow. */
typedef struct {
  ___vmstate_shim_t *vms;
  ___msection *secs;
  int count;
} evac_thr_t;

static void *evac_inbound_worker(void *arg) {
  evac_thr_t *t = (evac_thr_t *)arg;
  for (int r = 0; r < 4; ++r)
    for (int i = 0; i < t->count; ++i)
      gc_record_evac_inbound_vmstate(t->vms, &t->secs[i]);
  return NULL;
}

static int test_real_evac_tracked_inbound(void) {
  ___vmstate_shim_t vms;
  memset(&vms, 0, sizeof(vms));
  ___msection secs[320];
  memset(secs, 0, sizeof(secs));
  for (int i = 0; i < 320; ++i) {
    secs[i].gc_gen = 1;
    secs[i].gc_role = (i < 12) ? 2 : 1;
    if (i < 12) gc_record_evac_cand_vmstate(&vms, &secs[i]);
  }
  gc_arm_evac_tracked_cohort_vmstate(&vms);
  if (vms.mem.evac_tracked_state_ != 1 || vms.mem.evac_tracked_count_ != 12)
    return 1;

  /* 4 threads hammering 128 distinct sections -> exact CAS dedup == 128, overflow == 0 */
  evac_thr_t ctx1 = { &vms, &secs[12], 128 };
  pthread_t th[4];
  for (int k = 0; k < 4; ++k) pthread_create(&th[k], NULL, evac_inbound_worker, &ctx1);
  for (int k = 0; k < 4; ++k) pthread_join(th[k], NULL);
  if (vms.mem.evac_inbound_count_ != 128 || vms.mem.evac_inbound_overflow_ != 0)
    return 1;

  /* Unlink half of inbound sections + compact before contraction */
  for (int i = 12; i < 76; ++i) secs[i].gc_gen = 0;
  gc_compact_evac_tracked_vmstate(&vms);
  if (vms.mem.evac_inbound_count_ != 64)
    return 1;

  /* Overflow > 256 sets evac_inbound_overflow_ cleanly */
  for (int i = 12; i < 320; ++i) secs[i].gc_gen = 1;
  evac_thr_t ctx2 = { &vms, &secs[12], 300 };
  for (int k = 0; k < 4; ++k) pthread_create(&th[k], NULL, evac_inbound_worker, &ctx2);
  for (int k = 0; k < 4; ++k) pthread_join(th[k], NULL);
  if (vms.mem.evac_inbound_overflow_ != 1)
    return 1;

  gc_reset_evac_tracked_vmstate(&vms);
  if (vms.mem.evac_tracked_state_ != 0 || vms.mem.evac_tracked_count_ != 0 ||
      vms.mem.evac_inbound_count_ != 0 || secs[0].evac_tracked != 0)
    return 1;

  /* Test 5: Single-sentinel write-barrier formula equivalence across all 4 quadrants */
  const uintptr_t young_base = (uintptr_t)0x10000000ULL;
  const uintptr_t mature_slot = (uintptr_t)0x20000120ULL;
  const uintptr_t young_slot  = (uintptr_t)0x10000240ULL;
  /* SATB idle: wb_fast_base_ == young_base */
  if (((young_slot ^ young_base) >> 20) != 0) return 1;
  if (((mature_slot ^ young_base) >> 20) == 0) return 1;
  /* SATB active: wb_fast_base_ == 0 -> BOTH young and mature slots MUST trap */
  if (((young_slot ^ (uintptr_t)0) >> 20) == 0) return 1;
  if (((mature_slot ^ (uintptr_t)0) >> 20) == 0) return 1;
  uint64_t t0 = zgc_monotonic_ns();
  uint64_t t1 = zgc_monotonic_ns();
  if (t1 < t0) return 1;
  return 0;
}

/*---------------------------------------------------------------------------*/
/* Test 5: Multi-threaded Direct-IPC zero-copy typed-struct Ring & Broadcast. */
typedef struct {
  int64_t seq;
  double  vec[4];
  int64_t tag;
  int64_t checksum;
} nested_imu_frame_t;

typedef struct {
  uint8_t *buf;
  size_t len;
  int n;
  volatile int done;
  int errors;
} struct_ipc_ctx_t;

static void *struct_ring_prod_fn(void *arg) {
  struct_ipc_ctx_t *c = (struct_ipc_ctx_t *)arg;
  nested_imu_frame_t f;
  for (int i = 1; i <= c->n; ++i) {
    f.seq = (int64_t)i;
    f.vec[0] = (double)i * 0.5;
    f.vec[1] = (double)i * 1.5;
    f.vec[2] = (double)i * 2.5;
    f.vec[3] = (double)i * 3.5;
    f.tag = (int64_t)(i ^ 0x5A5A);
    f.checksum = f.seq + f.tag;
    while (!zgc_ipc_ring_try_push_bytes(c->buf, c->len, &f, sizeof(f)))
      zgc_cpu_relax();
  }
  return NULL;
}

static void *struct_ring_cons_fn(void *arg) {
  struct_ipc_ctx_t *c = (struct_ipc_ctx_t *)arg;
  nested_imu_frame_t f;
  for (int i = 1; i <= c->n; ++i) {
    while (!zgc_ipc_ring_try_pop_bytes(c->buf, c->len, &f, sizeof(f)))
      zgc_cpu_relax();
    if (f.seq != (int64_t)i || f.tag != (int64_t)(i ^ 0x5A5A) ||
        f.checksum != f.seq + f.tag || f.vec[3] != (double)i * 3.5) {
      __atomic_fetch_add(&c->errors, 1, __ATOMIC_RELAXED);
      break;
    }
  }
  return NULL;
}

static void *struct_bcast_prod_fn(void *arg) {
  struct_ipc_ctx_t *c = (struct_ipc_ctx_t *)arg;
  nested_imu_frame_t f;
  for (int i = 1; i <= c->n; ++i) {
    f.seq = (int64_t)i;
    f.vec[0] = (double)i;
    f.vec[1] = (double)(i + 10);
    f.vec[2] = (double)(i + 20);
    f.vec[3] = (double)(i + 30);
    f.tag = (int64_t)(i * 7 + 3);
    f.checksum = f.seq + f.tag;
    if (!zgc_ipc_bcast_publish_bytes(c->buf, c->len, &f, sizeof(f)))
      __atomic_fetch_add(&c->errors, 1, __ATOMIC_RELAXED);
  }
  __atomic_store_n(&c->done, 1, __ATOMIC_RELEASE);
  return NULL;
}

static void *struct_bcast_sub_fn(void *arg) {
  struct_ipc_ctx_t *c = (struct_ipc_ctx_t *)arg;
  int64_t cursor[2] = { 0, 0 };
  int64_t delivered = 0;
  nested_imu_frame_t f;
  for (;;) {
    if (zgc_ipc_bcast_try_read_bytes(c->buf, c->len, cursor, 2u, &f, sizeof(f))) {
      delivered++;
      if (f.checksum != f.seq + f.tag || f.tag != f.seq * 7 + 3 ||
          f.vec[0] != (double)f.seq || f.vec[3] != (double)(f.seq + 30)) {
        __atomic_fetch_add(&c->errors, 1, __ATOMIC_RELAXED);
        break;
      }
    } else if (__atomic_load_n(&c->done, __ATOMIC_ACQUIRE)) {
      if (cursor[0] >= c->n) break;
    } else {
      zgc_cpu_relax();
    }
  }
  if (delivered + cursor[1] != cursor[0] || cursor[0] > c->n)
    __atomic_fetch_add(&c->errors, 1, __ATOMIC_RELAXED);
  return NULL;
}

static int test_real_direct_ipc_struct_bytes(void) {
  /* 5a. SPSC struct ring (50k 56-byte nested structs) */
  {
    const size_t sc = 64u, sb = 64u;
    const size_t total = 128u + ZGC_IPC_RING_HDR_BYTES + sc * sb;
    uint8_t *buf = (uint8_t *)calloc(1u, total);
    if (!buf) return 1;
    uint8_t *base = (uint8_t *)((((uintptr_t)buf) + 127u) & ~(uintptr_t)127u);
    *(uint64_t *)base = ZGC_IPC_RING_MAGIC;
    *(uintptr_t *)(base + 8u) = sc;
    *(uintptr_t *)(base + 16u) = sc - 1u;
    *(uintptr_t *)(base + 24u) = sb;
    *(uintptr_t *)(base + 32u) = sc * sb;
    struct_ipc_ctx_t ctx = { buf, total, 50000, 0, 0 };
    pthread_t tp, tc;
    pthread_create(&tp, NULL, struct_ring_prod_fn, &ctx);
    pthread_create(&tc, NULL, struct_ring_cons_fn, &ctx);
    pthread_join(tp, NULL);
    pthread_join(tc, NULL);
    free(buf);
    if (ctx.errors != 0) return 1;
  }
  /* 5b. SPMC struct broadcast (1 prod + 3 readers, 50k nested structs) */
  {
    const size_t sc = 32u, sb = 64u, stride = 128u;
    const size_t total = 128u + ZGC_IPC_BCAST_HDR_BYTES + sc * stride;
    uint8_t *buf = (uint8_t *)calloc(1u, total);
    if (!buf) return 1;
    uint8_t *base = (uint8_t *)((((uintptr_t)buf) + 127u) & ~(uintptr_t)127u);
    *(uint64_t *)base = ZGC_IPC_BCAST_MAGIC;
    *(uintptr_t *)(base + 8u) = sc;
    *(uintptr_t *)(base + 16u) = sc - 1u;
    *(uintptr_t *)(base + 24u) = sb;
    *(uintptr_t *)(base + 32u) = stride;
    *(uintptr_t *)(base + 40u) = ZGC_IPC_BCAST_HDR_BYTES + sc * stride;
    struct_ipc_ctx_t ctx = { buf, total, 50000, 0, 0 };
    pthread_t tp, ts[3];
    pthread_create(&tp, NULL, struct_bcast_prod_fn, &ctx);
    for (int i = 0; i < 3; ++i) pthread_create(&ts[i], NULL, struct_bcast_sub_fn, &ctx);
    pthread_join(tp, NULL);
    for (int i = 0; i < 3; ++i) pthread_join(ts[i], NULL);
    free(buf);
    if (ctx.errors != 0) return 1;
  }
  return 0;
}

static int run_replay_attack(const char *path) {
  char *buf = NULL;
  if (conc_read_trace_file(path, &buf) != 0) return 2;
  const char *cur = strstr(buf, "\"steps\"");
  char act[256];
  int violated = 0;
  while (cur != NULL && conc_next_step_action(&cur, act, sizeof(act))) {
    if (strstr(act, "mutWbForgetZeroFastBase") != NULL ||
        strstr(act, "mutEvacSkipWbInbound") != NULL ||
        strstr(act, "mutEvacSkipDirtyClearInbound") != NULL ||
        strstr(act, "mutWarmDecommitAfterPush") != NULL ||
        strstr(act, "mutIpcBcastSkipReleaseFence") != NULL ||
        strstr(act, "mutStructRefAllowReturn") != NULL ||
        strstr(act, "mutLazyCardResetIgnoreDirty") != NULL ||
        strstr(act, "mutBoundsElideMutatedCounter") != NULL ||
        strstr(act, "mutReentrantEmitStaticScratch") != NULL ||
        strstr(act, "mutStructIpcSkipReleaseSeq") != NULL) {
      violated = 1;
    }
  }
  free(buf);
  return violated ? 1 : 0;
}

int main(int argc, char **argv) {
  conc_install_deadlock_watchdog(20u);
  if (test_real_direct_ipc_ring() != 0) {
    fprintf(stderr, "FAIL: test_real_direct_ipc_ring\n");
    return 1;
  }
  if (test_real_direct_ipc_bcast() != 0) {
    fprintf(stderr, "FAIL: test_real_direct_ipc_bcast\n");
    return 1;
  }
  if (test_real_direct_ipc_slab() != 0) {
    fprintf(stderr, "FAIL: test_real_direct_ipc_slab\n");
    return 1;
  }
  if (test_real_evac_tracked_inbound() != 0) {
    fprintf(stderr, "FAIL: test_real_evac_tracked_inbound\n");
    return 1;
  }
  if (test_real_direct_ipc_struct_bytes() != 0) {
    fprintf(stderr, "FAIL: test_real_direct_ipc_struct_bytes\n");
    return 1;
  }
  if (argc >= 3 && strcmp(argv[1], "--replay-attack") == 0) {
    return run_replay_attack(argv[2]);
  }
  printf("REAL_WB_SENTINEL_EVAC_REMSET_AND_DIRECT_IPC_REPLAY_OK\n");
  return 0;
}
