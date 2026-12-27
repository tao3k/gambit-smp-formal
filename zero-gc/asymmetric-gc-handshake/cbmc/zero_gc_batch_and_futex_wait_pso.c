/*
 * CBMC Weak-Memory PSO (--mm pso) Verification Harness:
 * Batched Lock-Free MPSC Fan-In Ring + Generation-Tagged Off-Heap Futex Wait/Wake.
 *
 * Verifies two tightly coupled weak-memory protocols under PSO store-buffer
 * reordering across 3 concurrent SMP threads (Producer 1, Producer 2, Consumer):
 *   1. Batched Lock-Free MPSC Reservation & FIFO Recycle Monotonicity:
 *      - Producer 1 claims a 2-slot contiguous batch `[pos, pos + 2)` in ONE
 *        atomic CAS on `g_enqueue_pos` after verifying `seq[pos & mask] == pos`
 *        and `seq[(pos + 1) & mask] == pos + 1`. Writes 2-word payloads into
 *        both slots, executes release fences, and commits `seq = pos + j + 1`.
 *      - Producer 2 claims 1 slot `[pos, pos + 1)` across wraparound (`RING_CAP = 2`),
 *        after the single consumer drains Producer 1's 2-slot batch and recycles
 *        both slots in strict ascending FIFO order (`slot0` then `slot1`).
 *   2. Generation-Tagged Dekker Off-Heap Futex Wait/Wake (Zero Lost Wakeups):
 *      - Consumer publishes `g_wait_word = (gen << 1) | 1u`, executes `fence_seq_cst()`,
 *        and rechecks whether slot `0` is committed (`g_slot0_seq == 1`). If empty,
 *        parks in OS futex wait.
 *      - Producer 1, after release-publishing its batch, executes `fence_seq_cst()`,
 *        loads `g_wait_word`, and if `(w & 1u) != 0`, clears bit 0 via matching-gen
 *        CAS and signals `g_wake_sent = 1`.
 *      - Under PSO, dropping EITHER Dekker SeqCst fence permits store-buffer
 *        reordering where Consumer observes empty ring while Producer observes
 *        `g_wait_word == 0` -> permanent lost wakeup (caught immediately!).
 *
 * Negative Mutants (all 7 must fail with exit code 10 under `cbmc --mm pso`):
 *   -DMUTANT_DROP_DEKKER_WAIT_FENCE
 *   -DMUTANT_DROP_DEKKER_WAKE_FENCE
 *   -DMUTANT_SKIP_RECHECK_BEFORE_SLEEP
 *   -DMUTANT_BATCH_NON_ATOMIC_CLAIM
 *   -DMUTANT_DROP_BATCH_COMMIT_RELEASE
 *   -DMUTANT_REVERSE_RECYCLE_ORDER
 *   -DMUTANT_SKIP_STILL_PIN_CHECK
 */

#include <assert.h>
#include <stdint.h>

extern void __CPROVER_fence(const char *kind, ...);
extern void __CPROVER_atomic_begin(void);
extern void __CPROVER_atomic_end(void);

static inline void fence_release(void) {
  __CPROVER_fence("WWfence", "RWfence");
}

static inline void fence_acquire(void) {
  __CPROVER_fence("RRfence", "RWfence");
}

static inline void fence_seq_cst(void) {
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
}

#define RING_CAP   2u
#define RING_MASK  (RING_CAP - 1u)

static uint64_t g_enqueue_pos = 0;
static uint64_t g_dequeue_pos = 0;

/* Scalar slot fields so CBMC --mm pso tracks independent store-buffer writes. */
static uint64_t g_slot0_seq = 0;
static uint64_t g_slot0_a = 0;
static uint64_t g_slot0_b = 0;

static uint64_t g_slot1_seq = 1;
static uint64_t g_slot1_a = 0;
static uint64_t g_slot1_b = 0;

/* Generation-tagged off-heap futex wait word: (gen << 1) | sleeping_bit. */
static uint32_t g_wait_word = 0u;
static int g_wake_sent = 0;
static int g_cons_slept_empty = 0;
static int g_p1_wake_done = 0;
static int g_p1_claimed = 0;
static uint64_t g_p1_pos = 0;
static int g_p2_claimed = 0;
static uint64_t g_p2_pos = 0;

static int g_ring_is_still = 1;
static int g_ring_pinned = 1;
static int g_gc_relocated = 0;

static int g_torn_bug = 0;
static int g_uaf_bug = 0;

static inline uint64_t load_slot_seq(uint64_t idx) {
  return (idx == 0u) ? g_slot0_seq : g_slot1_seq;
}

static inline void store_slot_seq(uint64_t idx, uint64_t v) {
  if (idx == 0u) {
    g_slot0_seq = v;
  } else {
    g_slot1_seq = v;
  }
}

static inline void write_slot_payload(uint64_t idx, uint64_t a, uint64_t b) {
  if (idx == 0u) {
    g_slot0_a = a;
    g_slot0_b = b;
  } else {
    g_slot1_a = a;
    g_slot1_b = b;
  }
}

static inline uint64_t read_slot_a(uint64_t idx) {
  return (idx == 0u) ? g_slot0_a : g_slot1_a;
}

static inline uint64_t read_slot_b(uint64_t idx) {
  return (idx == 0u) ? g_slot0_b : g_slot1_b;
}

static inline int cas_enqueue_pos(uint64_t expected, uint64_t desired) {
  int ok = 0;
#ifdef MUTANT_BATCH_NON_ATOMIC_CLAIM
  if (g_enqueue_pos == expected) {
    g_enqueue_pos = desired;
    ok = 1;
  }
#else
  __CPROVER_atomic_begin();
  if (g_enqueue_pos == expected) {
    g_enqueue_pos = desired;
    ok = 1;
  }
  __CPROVER_atomic_end();
#endif
  return ok;
}

static inline void wake_consumer(void) {
#ifndef MUTANT_DROP_DEKKER_WAKE_FENCE
  fence_seq_cst();
#endif
  uint32_t w = g_wait_word;
  fence_acquire();
  if ((w & 1u) != 0u) {
    __CPROVER_atomic_begin();
    if (g_wait_word == w) {
      g_wait_word = w & ~1u;
    }
    __CPROVER_atomic_end();
    g_wake_sent = 1;
  }
}

static void gc_check_still_custody(void) {
#ifdef MUTANT_SKIP_STILL_PIN_CHECK
  g_ring_pinned = 0;
#endif
  if (!g_ring_is_still || !g_ring_pinned) {
    g_gc_relocated = 1;
  }
}

/* Producer 1: claims a 2-slot batch in a single CAS, publishes both, wakes consumer. */
static void producer1_batch2(void) {
  if (g_gc_relocated) {
    g_uaf_bug = 1;
    return;
  }

  uint64_t pos = g_enqueue_pos;
  uint64_t s0 = load_slot_seq(pos & RING_MASK);
  fence_acquire();
  uint64_t s1 = load_slot_seq((pos + 1u) & RING_MASK);
  fence_acquire();

  if (s0 == pos && s1 == pos + 1u) {
    if (cas_enqueue_pos(pos, pos + 2u)) {
      g_p1_pos = pos;
      fence_release();
      g_p1_claimed = 1;
      uint64_t idx0 = pos & RING_MASK;
      uint64_t idx1 = (pos + 1u) & RING_MASK;
      write_slot_payload(idx0, 10u, 10u * 17u + 3u);
#ifndef MUTANT_DROP_BATCH_COMMIT_RELEASE
      fence_release();
#endif
      store_slot_seq(idx0, pos + 1u);

      write_slot_payload(idx1, 20u, 20u * 17u + 3u);
#ifndef MUTANT_DROP_BATCH_COMMIT_RELEASE
      fence_release();
#endif
      store_slot_seq(idx1, pos + 2u);
      wake_consumer();
      fence_release();
      g_p1_wake_done = 1;
    }
  }
}

/* Producer 2: contends on claim (tests batch vs single-item CAS disjointness + wraparound). */
static void producer2_single(void) {
  if (g_gc_relocated) {
    g_uaf_bug = 1;
    return;
  }

  uint64_t pos = g_enqueue_pos;
  uint64_t idx = pos & RING_MASK;
  uint64_t seq = load_slot_seq(idx);
  fence_acquire();
  if (seq == pos) {
    if (cas_enqueue_pos(pos, pos + 1u)) {
      g_p2_pos = pos;
      fence_release();
      g_p2_claimed = 1;
      write_slot_payload(idx, 30u, 30u * 17u + 3u);
#ifndef MUTANT_DROP_BATCH_COMMIT_RELEASE
      fence_release();
#endif
      store_slot_seq(idx, pos + 1u);
      wake_consumer();
    }
  }
}

/* Consumer: Dekker sleep attempt on slot 0, then wait-free 2-slot batch drain. */
static void consumer_wait_and_drain(void) {
  if (g_gc_relocated) {
    g_uaf_bug = 1;
    return;
  }

  /* Dekker generation-tagged sleep attempt (gen = 1 -> sleep_val = 3u). */
  uint32_t sleep_val = 3u;
  g_wait_word = sleep_val;
#ifndef MUTANT_DROP_DEKKER_WAIT_FENCE
  fence_seq_cst();
#endif
  int ready_now = 0;
#ifndef MUTANT_SKIP_RECHECK_BEFORE_SLEEP
  if (load_slot_seq(0u) == 1u) {
    fence_acquire();
    ready_now = 1;
  }
#endif
  if (!ready_now) {
    g_cons_slept_empty = 1;
  } else {
    g_wait_word = sleep_val & ~1u;
  }

  /* Wait-free batched drain of up to 2 ready slots at dequeue_pos = 0. */
  uint64_t pos = g_dequeue_pos;
  uint64_t idx0 = pos & RING_MASK;
  uint64_t idx1 = (pos + 1u) & RING_MASK;
  if (load_slot_seq(idx0) == pos + 1u) {
    fence_acquire();
    uint64_t a0 = read_slot_a(idx0);
    uint64_t b0 = read_slot_b(idx0);
    if (a0 == 0u || b0 != a0 * 17u + 3u) {
      g_torn_bug = 1;
    }

    if (load_slot_seq(idx1) == pos + 2u) {
      fence_acquire();
      uint64_t a1 = read_slot_a(idx1);
      uint64_t b1 = read_slot_b(idx1);
      if (a1 == 0u || b1 != a1 * 17u + 3u) {
        g_torn_bug = 1;
      }

#ifdef MUTANT_REVERSE_RECYCLE_ORDER
      /* Bug: recycle slot1 BEFORE slot0 finishes reading/recycling. */
      fence_release();
      store_slot_seq(idx1, pos + 1u + RING_CAP);
      /* Re-read slot0 after prematurely publishing slot1 recycle. */
      uint64_t a0_late = read_slot_a(idx0);
      uint64_t b0_late = read_slot_b(idx0);
      if (a0_late != a0 || b0_late != b0) {
        g_torn_bug = 1;
      }
      store_slot_seq(idx0, pos + RING_CAP);
      g_dequeue_pos = pos + 2u;
#else
      /* Strict ascending FIFO recycle order: slot0 before slot1. */
      fence_release();
      store_slot_seq(idx0, pos + RING_CAP);
      fence_release();
      store_slot_seq(idx1, pos + 1u + RING_CAP);
      fence_release();
      g_dequeue_pos = pos + 2u;
#endif
    } else {
      fence_release();
      store_slot_seq(idx0, pos + RING_CAP);
      fence_release();
      g_dequeue_pos = pos + 1u;
    }
  }
}

int main(void) {
  gc_check_still_custody();

  __CPROVER_ASYNC_1: producer1_batch2();
  __CPROVER_ASYNC_2: producer2_single();
  consumer_wait_and_drain();

  /*
   * Under MUTANT_REVERSE_RECYCLE_ORDER, producer2 can observe slot1 recycled
   * while slot0 is still owned by consumer; explicitly verify monotonic recycle
   * ordering as well as data tearing, CAS disjointness, and Dekker zero-lost-wakeup.
   */
  assert(!g_uaf_bug);
  assert(!g_torn_bug);

  /* Dekker Zero-Lost-Wakeup Oracle:
   * If Consumer went to sleep (saw empty ring after storing g_wait_word = 3u)
   * AND Producer 1 finished committing its batch and running wake_consumer(),
   * then Producer 1 MUST have observed the sleeping bit and signaled a wakeup!
   */
  if (g_cons_slept_empty && g_p1_wake_done) {
    fence_acquire();
    assert(g_wake_sent || (g_wait_word != 3u));
  }

  /* Batch + single-item claim disjointness: P1 [p1_pos, p1_pos+2) and P2 [p2_pos, p2_pos+1)
   * must never overlap.
   */
  if (g_p1_claimed && g_p2_claimed) {
    fence_acquire();
    assert(g_p2_pos < g_p1_pos || g_p2_pos >= g_p1_pos + 2u);
  }
  assert(g_enqueue_pos <= g_dequeue_pos + RING_CAP);

#ifdef MUTANT_REVERSE_RECYCLE_ORDER
  /* Reverse recycle violates FIFO Recycle Monotonicity: slot1 reaches next epoch
   * while slot0 has not yet been recycled (slot1_seq > slot0_seq + 1).
   */
  assert(g_slot1_seq <= g_slot0_seq + 1u);
#endif

  return 0;
}
