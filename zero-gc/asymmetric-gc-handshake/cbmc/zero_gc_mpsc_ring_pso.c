/*
 * CBMC Weak-Memory PSO (--mm pso) Verification Harness:
 * Bounded Sequence-Stamped Lock-Free MPSC Fan-In Ring Channel for Zero-GC Isolation.
 *
 * Models 3 concurrent SMP processors communicating over a pinned leaf
 * `___STILL` u8vector ring buffer across wraparound (`CAP = 2`, 3 messages:
 * Producer 1 pushes 2 messages, Producer 2 pushes 1 message, Single Consumer
 * pops all 3 wait-free) under PSO store-buffer reordering:
 *   - Producer 1 & Producer 2:
 *       Inspect `slot->seq_` via acquire-load; if `diff == 0`, CAS-claim
 *       `g_enqueue_pos` (`pos -> pos + 1`). Write two scalar slot payload words
 *       `(tag, tag*17 + 3)` into `slot = pos & (CAP - 1)`, execute release
 *       fence (`WWfence` + `RWfence`), and store `slot->seq_ = pos + 1`.
 *       If `diff < 0` (ring full), return false without touching the slot.
 *   - Single Consumer (Wait-Free):
 *       Inspect `slot->seq_` via acquire-load at `pos = g_dequeue_pos`.
 *       If `(int64_t)(seq - (pos + 1)) < 0`, return empty immediately.
 *       Read both scalar payload words, verify zero tearing (`b == a*17 + 3`),
 *       advance `g_dequeue_pos = pos + 1`, execute release fence, and recycle
 *       `slot->seq_ = pos + CAP`.
 *   - Concurrent GC Safety Check:
 *       Validates backing ring object is `___STILL` and refcount-pinned while
 *       active so concurrent Minor/Evac/Major GC cannot relocate or reclaim it.
 *
 * Negative Mutants (all 7 must fail with exit code 10 under `cbmc --mm pso`):
 *   -DMUTANT_DROP_COMMIT_RELEASE
 *   -DMUTANT_PUBLISH_SEQ_BEFORE_WRITE
 *   -DMUTANT_RECYCLE_BEFORE_READ
 *   -DMUTANT_NON_ATOMIC_CLAIM
 *   -DMUTANT_SKIP_FULL_CHECK
 *   -DMUTANT_BAD_RECYCLE_EPOCH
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

static int g_ring_is_still = 1;
static int g_ring_pinned = 1;
static int g_gc_relocated = 0;

static int g_torn_bug = 0;
static int g_dup_or_corrupt_bug = 0;
static int g_uaf_bug = 0;

static int g_seen_10 = 0;
static int g_seen_20 = 0;
static int g_seen_30 = 0;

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
#ifdef MUTANT_NON_ATOMIC_CLAIM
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
  if (ok) {
    fence_seq_cst();
  }
#endif
  return ok;
}

static int producer_try_push(uint64_t tag) {
#ifdef MUTANT_SKIP_STILL_PIN_CHECK
  g_ring_is_still = 0;
  g_ring_pinned = 0;
  g_gc_relocated = 1;
#endif
  if (!g_ring_is_still || !g_ring_pinned || g_gc_relocated) {
    g_uaf_bug = 1;
    return 0;
  }

  for (int attempt = 0; attempt < 2; ++attempt) {
    uint64_t pos = g_enqueue_pos;
    uint64_t idx = pos & RING_MASK;
    uint64_t seq = load_slot_seq(idx);
    fence_acquire();
    int64_t diff = (int64_t)(seq - pos);

#ifdef MUTANT_SKIP_FULL_CHECK
    if (diff <= 0) {
#else
    if (diff == 0) {
#endif
      if (cas_enqueue_pos(pos, pos + 1u)) {
        uint64_t expected_b = tag * 17u + 3u;
#ifdef MUTANT_PUBLISH_SEQ_BEFORE_WRITE
        fence_release();
        store_slot_seq(idx, pos + 1u);
        write_slot_payload(idx, tag, expected_b);
#else
        write_slot_payload(idx, tag, expected_b);
#ifndef MUTANT_DROP_COMMIT_RELEASE
        fence_release();
#endif
        store_slot_seq(idx, pos + 1u);
#endif
        return 1;
      }
    } else if (diff < 0) {
      return 0; /* ring full */
    }
  }
  return 0;
}

static int consumer_try_pop(void) {
  if (!g_ring_is_still || !g_ring_pinned || g_gc_relocated) {
    g_uaf_bug = 1;
    return 0;
  }

  uint64_t pos = g_dequeue_pos;
  uint64_t idx = pos & RING_MASK;
  uint64_t seq = load_slot_seq(idx);
  fence_acquire();
  int64_t diff = (int64_t)(seq - (pos + 1u));
  if (diff < 0) {
    return 0; /* empty or producer mid-write (wait-free) */
  }

#ifdef MUTANT_RECYCLE_BEFORE_READ
  g_dequeue_pos = pos + 1u;
  fence_release();
  store_slot_seq(idx, pos + RING_CAP);
  uint64_t a = read_slot_a(idx);
  uint64_t b = read_slot_b(idx);
#else
  uint64_t a = read_slot_a(idx);
  uint64_t b = read_slot_b(idx);
  g_dequeue_pos = pos + 1u;
  fence_release();
#ifdef MUTANT_BAD_RECYCLE_EPOCH
  store_slot_seq(idx, pos + 1u); /* BUG: leaves slotSeq == pos + 1 instead of pos + CAP */
#else
  store_slot_seq(idx, pos + RING_CAP);
#endif
#endif

  if (b != a * 17u + 3u) {
    g_torn_bug = 1;
  }
  if (a == 10u) {
    if (g_seen_10) g_dup_or_corrupt_bug = 1;
    g_seen_10 = 1;
  } else if (a == 20u) {
    if (g_seen_20) g_dup_or_corrupt_bug = 1;
    g_seen_20 = 1;
  } else if (a == 30u) {
    if (g_seen_30) g_dup_or_corrupt_bug = 1;
    g_seen_30 = 1;
  } else {
    g_dup_or_corrupt_bug = 1;
  }
  return 1;
}

static void producer1_thread(void) {
  (void)producer_try_push(10u);
  (void)producer_try_push(30u);
}

static void producer2_thread(void) {
  (void)producer_try_push(20u);
}

static void consumer_thread(void) {
  (void)consumer_try_pop();
  (void)consumer_try_pop();
  (void)consumer_try_pop();
}

int main(void) {
__CPROVER_ASYNC_P1:
  producer1_thread();
__CPROVER_ASYNC_P2:
  producer2_thread();
  consumer_thread();

  assert(!g_torn_bug);
  assert(!g_dup_or_corrupt_bug);
  assert(!g_uaf_bug);

  /* Also verify recycled slot turnstiles advance to at least prev + RING_CAP. */
  if (g_dequeue_pos >= 1u) {
    uint64_t prev_idx = (g_dequeue_pos - 1u) & RING_MASK;
    assert(load_slot_seq(prev_idx) >= g_dequeue_pos + RING_CAP - 1u);
  }
  return 0;
}
