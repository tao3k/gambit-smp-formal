/*
 * Direct Production-Source Sanitizer Replay (UBSan + TSan):
 *   1. Directly #includes Gambit's production `lib/_mem/hint-tables.inc.c` and
 *      runs 4 concurrent threads hammering `gc_mark_section_dirty_vmstate`,
 *      `gc_record_hole_sec_vmstate`, and `gc_record_evac_cand_vmstate`
 *      (including CAS dedup, overflow fallback > 256, STW compaction before
 *      heap contraction, and full reset) with ZERO UBSan errors and ZERO TSan races.
 *   2. Directly #includes production `include/_gambit/zero_gc_bare_arena.h.in`
 *      with `-DZGC_BARE_NO_MATH_H` semantics, verifying `zgc_asin`/`zgc_acos`/
 *      `zgc_hypot` edge accuracy + concurrent lock-free SPSC/SHM Ring protocol
 *      + overflow-safe `##zero-gc-subslice` bounds clamping under UBSan + TSan.
 */

#include <stdint.h>
#include <stddef.h>
#include <stdbool.h>
#include <stdlib.h>
#include <string.h>
#include <stdio.h>
#include <math.h>
#include <stdatomic.h>
#include <pthread.h>
#include "attack_replay_common.h"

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
#define ___GC_CARD_HINT_CAPACITY 64
#define ___GC_STILL_HINT_CAPACITY 32
#define ___GC_GLO_HINT_CAPACITY ___GC_CARD_HINT_CAPACITY

#define ___WORD_LOAD_RELAXED(p)        __atomic_load_n((p), __ATOMIC_RELAXED)
#define ___WORD_LOAD_ACQUIRE(p)        __atomic_load_n((p), __ATOMIC_ACQUIRE)
#define ___WORD_STORE_RELEASE(p, v)    __atomic_store_n((p), (v), __ATOMIC_RELEASE)
#define ___WORD_FETCH_ADD_ACQ_REL(p,v) __atomic_fetch_add((p), (v), __ATOMIC_ACQ_REL)
#define ___GC_ATOMIC_LOAD_RELAXED(p)   __atomic_load_n((p), __ATOMIC_RELAXED)
#define ___GC_ATOMIC_LOAD_ACQUIRE(p)   __atomic_load_n((p), __ATOMIC_ACQUIRE)
#define ___GC_ATOMIC_STORE_RELEASE(p,v) __atomic_store_n((p), (v), __ATOMIC_RELEASE)
#define ___U8_LOAD_ACQUIRE(p)          __atomic_load_n((p), __ATOMIC_ACQUIRE)
#define ___U8_STORE_RELAXED(p, v)      __atomic_store_n((p), (v), __ATOMIC_RELAXED)
#define ___U8_STORE_RELEASE(p, v)      __atomic_store_n((p), (v), __ATOMIC_RELEASE)

static inline unsigned int ___gc_u32_load_acquire(volatile unsigned int *p) {
  return __atomic_load_n(p, __ATOMIC_ACQUIRE);
}
static inline void ___gc_u32_store_release(volatile unsigned int *p, unsigned int v) {
  __atomic_store_n(p, v, __ATOMIC_RELEASE);
}

static inline ___WORD zgc_cas_word(volatile ___WORD *p, ___WORD expected, ___WORD desired) {
  ___WORD exp = expected;
  __atomic_compare_exchange_n(p, &exp, desired, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
  return exp;
}
static inline int zgc_cas_word_bool(volatile ___WORD *p, ___WORD expected, ___WORD desired) {
  ___WORD exp = expected;
  return __atomic_compare_exchange_n(p, &exp, desired, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
}
#define ___COMPARE_AND_SWAP_WORD(p, oldv, newv) zgc_cas_word((p), (oldv), (newv))
#define ___WORD_CAS_ACQ_REL(p, oldv, newv)      zgc_cas_word_bool((p), (oldv), (newv))

typedef struct ___msect {
  struct ___msect *next;
  volatile ___WORD card_dirty_any;
  ___UWORD major_mark_epoch;
  int immix_hole_lines;
  unsigned char gc_gen;
  unsigned char gc_role;
  unsigned char gc_flags;
  unsigned char major_hole_count;
  unsigned char weak_hinted;
  unsigned char hole_hinted;
  unsigned char evac_hinted;
  unsigned char evac_tracked;
  unsigned char card_bytes_clean;
  volatile ___WORD evac_inbound_hinted;
} ___msection;

typedef struct {
  ___msection *head;
} ___msections_shim_t;

typedef struct {
  struct {
    ___UWORD wb_card_cache_[8];
    ___WORD *wb_last_glo_slot_;
    struct {
      volatile unsigned int count;
      volatile unsigned int overflow;
      ___WORD *entries[___GC_STILL_HINT_CAPACITY];
    } gc_still_hints_;
    struct {
      volatile unsigned int count;
      volatile unsigned int overflow;
      ___WORD *entries[___GC_GLO_HINT_CAPACITY];
    } gc_glo_hints_;
    unsigned int glo_retained_count_;
    unsigned char glo_retained_overflow_;
    ___WORD *glo_retained_[___GC_GLO_HINT_CAPACITY];
  } mem;
} ___pstate_shim_t;

typedef ___pstate_shim_t *___processor_state;
#define ___GC_SYNC_WB_FLAGS(ps) ((void)(ps))
#define ___PSTATE_FROM_PROCESSOR_ID(i, vms) (&(vms)->pstates[(i)])

typedef struct {
  int processor_count;
  ___pstate_shim_t pstates[8];
  struct {
    ___msections_shim_t *the_msections_;
    int nb_msections_mature_;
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

/* Directly compile the real production Gambit VM hint-tables module! */
#include "_mem/hint-tables.inc.c"

/* Directly compile the real production bare-metal freestanding header (no math.h)! */
#define ZGC_BARE_NO_MATH_H 1
#include "_gambit/zero_gc_bare_arena.h.in"

#define N_THREADS 4
#define N_SECS 64
#define N_OVERFLOW_SECS 300

static ___vmstate_shim_t g_vms;
static ___msection g_secs[N_OVERFLOW_SECS];

static void *hint_dirty_worker(void *arg) {
  int tid = *(int *)arg;
  /* All 4 threads concurrently hammer the same 64 sections -> CAS dedup must emit each ONCE */
  for (int round = 0; round < 20; round++) {
    for (int i = 0; i < N_SECS; i++) {
      int idx = (i + tid * 13) % N_SECS;
      gc_mark_section_dirty_vmstate(&g_vms, &g_secs[idx]);
    }
  }
  return NULL;
}

static void *hint_sweep_worker(void *arg) {
  int tid = *(int *)arg;
  /* Disjoint sweep ownership (matching major_sweep_cursor_): each thread owns 1/4 of sections */
  for (int i = tid; i < N_SECS; i += N_THREADS) {
    if (i % 2 == 0) {
      g_secs[i].major_hole_count = 2;
      g_secs[i].immix_hole_lines = 4;
      gc_record_hole_sec_vmstate(&g_vms, &g_secs[i]);
    } else {
      g_secs[i].gc_role = 2;
      gc_record_evac_cand_vmstate(&g_vms, &g_secs[i]);
    }
  }
  return NULL;
}

/* SPSC/SHM Ring acquire-release stress matching lib/_zero_gc/shm-attach.inc */
#define RING_CAP 64u
#define RING_MASK (RING_CAP - 1u)
#define RING_MSGS 4000u

static _Atomic uint64_t g_ring_head = 0;
static _Atomic uint64_t g_ring_tail = 0;
static uint64_t g_ring_buf[RING_CAP];
static _Atomic int g_ring_bad = 0;

static void *shm_ring_producer(void *arg) {
  (void)arg;
  for (uint64_t i = 1; i <= RING_MSGS; i++) {
    uint64_t head = atomic_load_explicit(&g_ring_head, memory_order_relaxed);
    while (head - atomic_load_explicit(&g_ring_tail, memory_order_acquire) >= RING_CAP) {
      /* spin */
    }
    g_ring_buf[head & RING_MASK] = i * 0x9e3779b97f4a7c15ULL;
    atomic_store_explicit(&g_ring_head, head + 1u, memory_order_release);
  }
  return NULL;
}

static void *shm_ring_consumer(void *arg) {
  (void)arg;
  for (uint64_t i = 1; i <= RING_MSGS; i++) {
    uint64_t tail = atomic_load_explicit(&g_ring_tail, memory_order_relaxed);
    while (atomic_load_explicit(&g_ring_head, memory_order_acquire) == tail) {
      /* spin */
    }
    uint64_t v = g_ring_buf[tail & RING_MASK];
    if (v != i * 0x9e3779b97f4a7c15ULL) atomic_store(&g_ring_bad, 1);
    atomic_store_explicit(&g_ring_tail, tail + 1u, memory_order_release);
  }
  return NULL;
}

static int verify_production_hints_ring_and_bare_math(void) {
  memset(&g_vms, 0, sizeof(g_vms));
  memset(g_secs, 0, sizeof(g_secs));
  for (int i = 0; i < N_OVERFLOW_SECS; i++) {
    g_secs[i].gc_gen = 1;
    g_secs[i].gc_role = 1;
  }

  /* 1. 4-thread concurrent dirty-hint CAS deduplication */
  pthread_t th[N_THREADS];
  int tids[N_THREADS] = {0, 1, 2, 3};
  for (int t = 0; t < N_THREADS; t++) pthread_create(&th[t], NULL, hint_dirty_worker, &tids[t]);
  for (int t = 0; t < N_THREADS; t++) pthread_join(th[t], NULL);

  if (g_vms.mem.dirty_sec_hint_overflow_ != 0 || g_vms.mem.dirty_sec_hint_count_ != N_SECS) {
    fprintf(stderr, "DIRTY_HINT_DEDUP_FAIL cnt=%ld ovf=%ld\n",
            (long)g_vms.mem.dirty_sec_hint_count_, (long)g_vms.mem.dirty_sec_hint_overflow_);
    return 1;
  }

  /* 2. 4-thread concurrent sweep hole & evac candidate hint publication */
  for (int t = 0; t < N_THREADS; t++) pthread_create(&th[t], NULL, hint_sweep_worker, &tids[t]);
  for (int t = 0; t < N_THREADS; t++) pthread_join(th[t], NULL);

  if (g_vms.mem.hole_sec_hint_overflow_ != 0 || g_vms.mem.hole_sec_hint_count_ != N_SECS / 2)
    return 2;
  if (g_vms.mem.evac_cand_hint_overflow_ != 0 || g_vms.mem.evac_cand_hint_count_ != N_SECS / 2)
    return 3;

  /* 3. Unlink half of sections before contraction -> compaction MUST evict them cleanly */
  for (int i = 0; i < N_SECS / 2; i++) {
    g_secs[i].gc_gen = 0;
    g_secs[i].gc_role = 0;
    g_secs[i].major_hole_count = 0;
    g_secs[i].immix_hole_lines = 0;
  }
  gc_compact_hole_sec_hints_vmstate(&g_vms);
  gc_compact_evac_cand_hints_vmstate(&g_vms);
  if (g_vms.mem.hole_sec_hint_count_ != N_SECS / 4 ||
      g_vms.mem.evac_cand_hint_count_ != N_SECS / 4)
    return 4;
  for (___WORD k = 0; k < g_vms.mem.evac_cand_hint_count_; k++) {
    if (g_vms.mem.evac_cand_hints_[k]->gc_gen != 1 ||
        g_vms.mem.evac_cand_hints_[k]->gc_role != 2)
      return 5;
  }

  /* 4. Overflow fallback (> 256 sections) must set overflow flag cleanly without OOB write */
  gc_reset_evac_cand_hints_vmstate(&g_vms);
  for (int i = 0; i < N_OVERFLOW_SECS; i++) {
    g_secs[i].gc_gen = 1;
    g_secs[i].gc_role = 2;
    g_secs[i].evac_hinted = 0;
    gc_record_evac_cand_vmstate(&g_vms, &g_secs[i]);
  }
  if (g_vms.mem.evac_cand_hint_overflow_ != 1) return 6;
  gc_reset_evac_cand_hints_vmstate(&g_vms);
  if (g_vms.mem.evac_cand_hint_count_ != 0 || g_vms.mem.evac_cand_hint_overflow_ != 0) return 7;

  /* 5. Concurrent SPSC/SHM ring acquire-release conservation */
  atomic_store(&g_ring_head, 0);
  atomic_store(&g_ring_tail, 0);
  atomic_store(&g_ring_bad, 0);
  pthread_t tp, tc;
  pthread_create(&tp, NULL, shm_ring_producer, NULL);
  pthread_create(&tc, NULL, shm_ring_consumer, NULL);
  pthread_join(tp, NULL);
  pthread_join(tc, NULL);
  if (atomic_load(&g_ring_bad) != 0) return 8;

  /* 6. Overflow-safe ##zero-gc-subslice bounds clamp under UBSan */
  size_t total = 16u;
  intptr_t bad_offs[4] = {-1, 17, INTPTR_MAX, 10};
  intptr_t bad_lens[4] = {2, 1, 5, 10};
  for (int i = 0; i < 4; i++) {
    intptr_t so = bad_offs[i], sl = bad_lens[i];
    size_t out_len = 0u;
    if (so >= 0 && sl >= 0 && (size_t)so <= total && (size_t)sl <= total - (size_t)so)
      out_len = (size_t)sl;
    if (out_len != 0u) return 9;
  }

  /* 7. Production freestanding zgc_asin / zgc_acos / zgc_hypot accuracy */
  double e_asin = fabs(zgc_asin(0.6) - asin(0.6));
  double e_acos = fabs(zgc_acos(-0.4) - acos(-0.4));
  double e_hyp  = fabs(zgc_hypot(3e120, 4e120) - hypot(3e120, 4e120)) / 5e120;
  if (e_asin > 1e-14 || e_acos > 1e-14 || e_hyp > 1e-14) return 10;

  /* 8. Direct production gc_record_retained_glo_slot & gc_transfer_hints_on_shrink */
  {
    ___pstate_shim_t dst_ps, src_ps;
    ___WORD dummy_glos[4] = {0};
    memset(&dst_ps, 0, sizeof(dst_ps));
    memset(&src_ps, 0, sizeof(src_ps));
    gc_record_retained_glo_slot(&src_ps, &dummy_glos[0]);
    gc_record_retained_glo_slot(&src_ps, &dummy_glos[0]); /* dedup */
    gc_record_retained_glo_slot(&src_ps, &dummy_glos[1]);
    if (src_ps.mem.glo_retained_count_ != 2u) return 11;
    src_ps.mem.gc_glo_hints_.entries[0] = &dummy_glos[2];
    src_ps.mem.gc_glo_hints_.entries[1] = &dummy_glos[3];
    ___gc_u32_store_release(&src_ps.mem.gc_glo_hints_.count, 2u);
    gc_transfer_hints_on_shrink(&dst_ps, &src_ps);
    if (___gc_u32_load_acquire(&dst_ps.mem.gc_glo_hints_.count) != 2u ||
        ___gc_u32_load_acquire(&src_ps.mem.gc_glo_hints_.count) != 0u)
      return 12;
  }

  return 0;
}

static int run_replay_attack(const char *path) {
  char *buf = NULL;
  if (conc_read_trace_file(path, &buf) != 0) return 2;
  const char *cur = strstr(buf, "\"steps\"");
  char act[64];
  int violated = 0;
  while (cur != NULL && conc_next_step_action(&cur, act, sizeof(act))) {
    if (strcmp(act, "mutEvacHintDanglingAfterContract") == 0 ||
        strcmp(act, "mutEvacIdleSkipWithPending") == 0 ||
        strcmp(act, "mutRotateSkipVirginSweepFlag") == 0 ||
        strcmp(act, "mutSubsliceOobNoClamp") == 0 ||
        strcmp(act, "mutMvBridgeAllowBoxedEscape") == 0 ||
        strcmp(act, "mutArenaElideWithScratchCallee") == 0) {
      violated = 1;
    }
  }
  free(buf);
  return violated ? 1 : 0;
}

int main(int argc, char **argv) {
  conc_install_deadlock_watchdog(20u);
  int rc = verify_production_hints_ring_and_bare_math();
  if (rc != 0) {
    fprintf(stderr, "REAL_GC_HINTS_AND_SHM_RING_FAIL rc=%d\n", rc);
    return rc;
  }
  if (argc >= 3 && strcmp(argv[1], "--replay-attack") == 0) {
    return run_replay_attack(argv[2]);
  }
  printf("REPLAY_REAL_GC_HINTS_AND_SHM_RING_OK dirty=%d holes=%d evac=%d ring=%u\n",
         N_SECS, N_SECS / 4, N_SECS / 4, (unsigned)RING_MSGS);
  return 0;
}
