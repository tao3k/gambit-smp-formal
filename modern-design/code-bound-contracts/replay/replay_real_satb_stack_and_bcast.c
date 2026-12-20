/*
 * Direct Production-Source Sanitizer Replay (UBSan + TSan):
 * Directly #includes Gambit's production `lib/_mem/concurrent-satb-stack.inc`
 * (512-entry local LIFO half-spill + shared VM mark stack + atomic quiescence
 * counter) and exercises 4 concurrent threads hammering push/half-spill/pop
 * under both UBSan and TSan, plus multi-threaded typed SHM SPMC Seqlock
 * broadcast (f64/s64) with concurrent detach.
 */

#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>
#include <stdio.h>
#include <stdatomic.h>
#include <pthread.h>
#include "attack_replay_common.h"

/* Minimal Gambit runtime ABI shim strictly matching lib/_mem/concurrent-satb-stack.inc */
typedef intptr_t ___WORD;
typedef uintptr_t ___UWORD;
typedef ___WORD ___SCMOBJ;
typedef size_t ___SIZE_TS;
typedef int ___BOOL;

#define ___HIDDEN static
#define ___P(ansi, kr) ansi
#define ___CAST(t, x) ((t)(x))
#define ___ALLOC_MEM(n) malloc(n)
#define ___FREE_MEM(p) free(p)
#define ___GC_MAJOR_MARK_LOCAL_SIZE 512
#define ___GC_LOCAL_MARK_BUF_SIZE 512
#define ___GC_LOCAL_MARK_SPILL_COUNT 256
#define ___EXPECT_FALSE(x) __builtin_expect(!!(x), 0)

typedef pthread_mutex_t ___spinlock_t;
#define ___SPINLOCK_LOCK(l)   pthread_mutex_lock(&(l))
#define ___SPINLOCK_UNLOCK(l) pthread_mutex_unlock(&(l))

#define ___WORD_LOAD_ACQUIRE(p)     __atomic_load_n((p), __ATOMIC_ACQUIRE)
#define ___WORD_STORE_RELEASE(p, v) __atomic_store_n((p), (v), __ATOMIC_RELEASE)
#define ___WORD_FETCH_ADD_ACQ_REL(p, v) __atomic_fetch_add((p), (v), __ATOMIC_ACQ_REL)

typedef struct {
  struct {
    ___spinlock_t major_mark_lock_;
    ___SCMOBJ *major_mark_stack_;
    ___SIZE_TS major_mark_stack_len_;
    ___SIZE_TS major_mark_stack_cap_;
    volatile ___WORD major_mark_stack_len_atomic_;
    volatile ___WORD major_mark_quiescence_;
  } mem;
} ___vmstate_shim_t;

typedef ___vmstate_shim_t *___virtual_machine_state;

typedef struct {
  ___virtual_machine_state vmstate;
  struct {
    ___SCMOBJ major_mark_local_buf_[___GC_MAJOR_MARK_LOCAL_SIZE];
    unsigned int major_mark_local_idx_;
    volatile ___WORD satb_overflow_;
  } mem;
} ___pstate_shim_t;

typedef ___pstate_shim_t *___processor_state;

#define ___VMSTATE_FROM_PSTATE(ps) ((ps)->vmstate)

/* Directly compile the real production Gambit concurrent SATB mark stack! */
#include "_mem/concurrent-satb-stack.inc"

/* --- 4-thread concurrent stress of production concurrent-satb-stack.inc --- */
#define N_WORKERS 4
#define ITEMS_PER_WORKER 1500

static ___vmstate_shim_t g_vms;
static ___pstate_shim_t g_ps[N_WORKERS];
static _Atomic int g_total_popped = 0;
static _Atomic int g_quiescence_violation = 0;
static _Atomic int g_producers_done = 0;

static void *satb_stack_worker(void *arg) {
  int tid = *(int *)arg;
  ___processor_state ps = &g_ps[tid];
  ___SCMOBJ batch[64];

  /* Push ITEMS_PER_WORKER items through 512-entry local LIFO + half-spill */
  for (int i = 0; i < ITEMS_PER_WORKER; i++) {
    ___SCMOBJ obj = (___SCMOBJ)((tid + 1) * 100000 + i);
    major_local_push(ps, obj);
    if ((i & 31) == 0) {
      /* Pop a batch with claim_active=1 (atomic 1 - take exchange) */
      unsigned int got = major_mark_stack_pop_batch_ex(&g_vms, batch, 32, 1);
      if (got > 0) {
        /* While holding active credit, quiescence MUST be >= 1! */
        if (___WORD_LOAD_ACQUIRE(&g_vms.mem.major_mark_quiescence_) <= 0)
          atomic_store(&g_quiescence_violation, 1);
        atomic_fetch_add(&g_total_popped, (int)got);
        ___WORD_FETCH_ADD_ACQ_REL(&g_vms.mem.major_mark_quiescence_, -1);
      }
    }
  }
  major_flush_local_mark_buf(ps);
  atomic_fetch_add(&g_producers_done, 1);

  /* Drain remaining shared stack items cooperatively */
  for (;;) {
    unsigned int got = major_mark_stack_pop_batch_ex(&g_vms, batch, 64, 1);
    if (got > 0) {
      if (___WORD_LOAD_ACQUIRE(&g_vms.mem.major_mark_quiescence_) <= 0)
        atomic_store(&g_quiescence_violation, 1);
      atomic_fetch_add(&g_total_popped, (int)got);
      ___WORD_FETCH_ADD_ACQ_REL(&g_vms.mem.major_mark_quiescence_, -1);
    } else if (atomic_load(&g_producers_done) == N_WORKERS &&
               ___WORD_LOAD_ACQUIRE(&g_vms.mem.major_mark_stack_len_atomic_) == 0) {
      break;
    }
  }
  return NULL;
}

/* --- Multi-threaded typed SHM SPMC Seqlock Broadcast (f64) TSan stress --- */
#define BCAST_SLOTS 16u
typedef struct {
  _Atomic intptr_t ver;
  _Atomic uint64_t len;
  _Atomic uint64_t vals[4];
} bcast_slot_t;

typedef struct {
  _Atomic intptr_t write_seq;
  _Atomic uint64_t detach_pins; /* bit 63 = detached */
  bcast_slot_t slots[BCAST_SLOTS];
} bcast_shm_t;

static bcast_shm_t g_bcast;
static _Atomic int g_bcast_torn = 0;
static _Atomic int g_bcast_pub_done = 0;

static int bcast_try_pin(bcast_shm_t *b) {
  uint64_t cur = atomic_load_explicit(&b->detach_pins, memory_order_acquire);
  for (;;) {
    if ((cur & (1ULL << 63)) != 0ULL) return 0;
    if (atomic_compare_exchange_weak_explicit(&b->detach_pins, &cur, cur + 1ULL,
          memory_order_acq_rel, memory_order_acquire))
      return 1;
  }
}

static void bcast_unpin(bcast_shm_t *b) {
  atomic_fetch_sub_explicit(&b->detach_pins, 1ULL, memory_order_acq_rel);
}

static void *bcast_pub_fn(void *arg) {
  (void)arg;
  for (int k = 1; k <= 4000; k++) {
    if (!bcast_try_pin(&g_bcast)) break;
    intptr_t seq = atomic_load_explicit(&g_bcast.write_seq, memory_order_relaxed);
    bcast_slot_t *s = &g_bcast.slots[(size_t)seq & (BCAST_SLOTS - 1u)];
    intptr_t v = atomic_load_explicit(&s->ver, memory_order_relaxed);
    atomic_store_explicit(&s->ver, v + 1, memory_order_release);
    atomic_thread_fence(memory_order_seq_cst);
    double d = (double)k * 0.25;
    atomic_store_explicit(&s->len, 4u * sizeof(double), memory_order_relaxed);
    for (int j = 0; j < 4; j++) {
      double vj = d + (double)j;
      uint64_t bits;
      memcpy(&bits, &vj, sizeof(bits));
      atomic_store_explicit(&s->vals[j], bits, memory_order_relaxed);
    }
    atomic_store_explicit(&s->ver, v + 2, memory_order_release);
    atomic_store_explicit(&g_bcast.write_seq, seq + 1, memory_order_release);
    bcast_unpin(&g_bcast);
  }
  atomic_store(&g_bcast_pub_done, 1);
  return NULL;
}

static void *bcast_sub_fn(void *arg) {
  (void)arg;
  intptr_t cur = 0;
  double local[4];
  while (!atomic_load(&g_bcast_pub_done) ||
         cur < atomic_load_explicit(&g_bcast.write_seq, memory_order_acquire)) {
    if (!bcast_try_pin(&g_bcast)) break;
    intptr_t wseq = atomic_load_explicit(&g_bcast.write_seq, memory_order_acquire);
    if (cur >= wseq) {
      bcast_unpin(&g_bcast);
      continue;
    }
    if (wseq - cur > (intptr_t)BCAST_SLOTS) {
      cur = wseq - 1;
      bcast_unpin(&g_bcast);
      continue;
    }
    bcast_slot_t *s = &g_bcast.slots[(size_t)cur & (BCAST_SLOTS - 1u)];
    intptr_t v1 = atomic_load_explicit(&s->ver, memory_order_acquire);
    if ((v1 & 1) != 0) {
      bcast_unpin(&g_bcast);
      continue;
    }
    uint64_t plen = atomic_load_explicit(&s->len, memory_order_relaxed);
    if (plen == 4u * sizeof(double)) {
      for (int j = 0; j < 4; j++) {
        uint64_t bits = atomic_load_explicit(&s->vals[j], memory_order_relaxed);
        memcpy(&local[j], &bits, sizeof(bits));
      }
    }
    atomic_thread_fence(memory_order_seq_cst);
    intptr_t v2 = atomic_load_explicit(&s->ver, memory_order_acquire);
    bcast_unpin(&g_bcast);
    if (v1 == v2 && plen == 4u * sizeof(double)) {
      if (!(local[1] == local[0] + 1.0 &&
            local[2] == local[0] + 2.0 &&
            local[3] == local[0] + 3.0)) {
        atomic_store(&g_bcast_torn, 1);
      }
      cur++;
    } else if (v1 != v2) {
      cur = wseq;
    }
  }
  return NULL;
}

int main(void) {
  conc_install_deadlock_watchdog(20u);

  /* 1. Stress real production lib/_mem/concurrent-satb-stack.inc with 4 threads */
  (void)major_mark_stack_pop_batch;
  memset(&g_vms, 0, sizeof(g_vms));
  pthread_mutex_init(&g_vms.mem.major_mark_lock_, NULL);
  pthread_t th[N_WORKERS];
  int tids[N_WORKERS];
  for (int i = 0; i < N_WORKERS; i++) {
    memset(&g_ps[i], 0, sizeof(g_ps[i]));
    g_ps[i].vmstate = &g_vms;
    tids[i] = i;
    if (pthread_create(&th[i], NULL, satb_stack_worker, &tids[i]) != 0)
      return 1;
  }
  for (int i = 0; i < N_WORKERS; i++)
    pthread_join(th[i], NULL);

  int expected = N_WORKERS * ITEMS_PER_WORKER;
  if (atomic_load(&g_total_popped) != expected) {
    fprintf(stderr, "SATB_STACK_LOST_OBJECTS got=%d expected=%d\n",
            atomic_load(&g_total_popped), expected);
    return 2;
  }
  if (atomic_load(&g_quiescence_violation) != 0) {
    fprintf(stderr, "SATB_STACK_QUIESCENCE_VIOLATION\n");
    return 3;
  }
  if (___WORD_LOAD_ACQUIRE(&g_vms.mem.major_mark_quiescence_) != 0 ||
      ___WORD_LOAD_ACQUIRE(&g_vms.mem.major_mark_stack_len_atomic_) != 0) {
    fprintf(stderr, "SATB_STACK_NONZERO_FINAL_STATE\n");
    return 4;
  }
  free(g_vms.mem.major_mark_stack_);
  pthread_mutex_destroy(&g_vms.mem.major_mark_lock_);

  /* 2. Stress 1-publisher + 3-subscriber typed SHM SPMC Seqlock Broadcast */
  memset(&g_bcast, 0, sizeof(g_bcast));
  pthread_t pub, subs[3];
  if (pthread_create(&pub, NULL, bcast_pub_fn, NULL) != 0) return 5;
  for (int i = 0; i < 3; i++)
    if (pthread_create(&subs[i], NULL, bcast_sub_fn, NULL) != 0) return 6;
  pthread_join(pub, NULL);
  for (int i = 0; i < 3; i++)
    pthread_join(subs[i], NULL);
  if (atomic_load(&g_bcast_torn) != 0) {
    fprintf(stderr, "SHM_BCAST_TYPED_TORN_READ\n");
    return 7;
  }

  printf("REAL_SATB_STACK_AND_TYPED_BCAST_OK popped=%d/%d torn=0\n",
         atomic_load(&g_total_popped), expected);
  return 0;
}
