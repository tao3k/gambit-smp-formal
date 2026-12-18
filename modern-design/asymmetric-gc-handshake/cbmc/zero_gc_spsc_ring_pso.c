/*
 * CBMC Weak-Memory PSO (--mm pso) Verification Harness:
 * Off-Heap Wait-Free Cache-Line-Padded SPSC Ring Channel for Zero-GC Isolation.
 *
 * Models two concurrent SMP processors communicating over a pinned leaf
 * `___STILL` u8vector ring buffer across full wraparound (`CAP = 2`, `N = 3`
 * multi-word messages: slots 0 -> 1 -> 0) under PSO store-buffer reordering:
 *   - Producer Thread:
 *       Checks `(tail - cached_head) < CAP`; on full, refreshes `cached_head`
 *       via acquire-load of `head`. Writes two scalar slot payload words
 *       `(seq, seq*17+3)` into `slot = tail & (CAP - 1)`, executes release
 *       fence (`WWfence` + `RWfence`), and publishes `tail = t + 1`.
 *   - Consumer Thread:
 *       Checks `head < cached_tail`; on empty, refreshes `cached_tail` via
 *       acquire-load of `tail`. Reads both scalar slot payload words from
 *       `slot = head & (CAP - 1)`, verifies exact FIFO pair with zero torn
 *       reads, executes release fence, and publishes `head = h + 1`.
 *   - Concurrent GC Safety Check:
 *       Validates backing ring object is `___STILL` and refcount-pinned while
 *       active so concurrent Minor/Evac/Major GC cannot relocate or reclaim it.
 *
 * Negative Mutants (all 7 must fail with exit code 10 under `cbmc --mm pso`):
 *   -DMUTANT_DROP_TAIL_RELEASE
 *   -DMUTANT_PUBLISH_TAIL_BEFORE_WRITE
 *   -DMUTANT_RELEASE_HEAD_BEFORE_READ
 *   -DMUTANT_OVERESTIMATE_CACHED_HEAD
 *   -DMUTANT_OVERESTIMATE_CACHED_TAIL
 *   -DMUTANT_BAD_WRAP_MASK
 *   -DMUTANT_SKIP_STILL_PIN_CHECK
 */

#include <assert.h>
#include <stdint.h>

extern void __CPROVER_fence(const char *kind, ...);

static inline void fence_release(void) {
  __CPROVER_fence("WWfence", "RWfence");
}

static inline void fence_acquire(void) {
  __CPROVER_fence("RRfence", "RWfence");
}

#define RING_CAP   2u
#define RING_MASK  (RING_CAP - 1u)
#define MSG_COUNT  3u

static uint64_t g_tail = 0;
static uint64_t g_cached_head = 0;
static uint64_t g_head = 0;
static uint64_t g_cached_tail = 0;

/* Scalar slot words so CBMC --mm pso tracks independent store-buffer writes. */
static uint64_t g_slot0_a = 0;
static uint64_t g_slot0_b = 0;
static uint64_t g_slot1_a = 0;
static uint64_t g_slot1_b = 0;

static int g_ring_is_still = 1;
static int g_ring_pinned = 1;
static int g_gc_relocated = 0;

static int g_fifo_bug = 0;
static int g_uaf_bug = 0;

static inline void write_slot(uint64_t idx, uint64_t a, uint64_t b) {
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

static void producer_step(uint64_t seq) {
#ifdef MUTANT_SKIP_STILL_PIN_CHECK
  g_ring_is_still = 0;
  g_ring_pinned = 0;
  g_gc_relocated = 1;
#endif
  if (!g_ring_is_still || !g_ring_pinned || g_gc_relocated) {
    g_uaf_bug = 1;
    return;
  }

  uint64_t t = g_tail;
  if ((t - g_cached_head) >= RING_CAP) {
    uint64_t h = g_head;
    fence_acquire();
#ifdef MUTANT_OVERESTIMATE_CACHED_HEAD
    g_cached_head = h + 1;
#else
    g_cached_head = h;
#endif
    if ((t - g_cached_head) >= RING_CAP) {
      return;
    }
  }

#ifdef MUTANT_BAD_WRAP_MASK
  uint64_t idx = 0u; /* BUG: aliases all slots to index 0 */
#else
  uint64_t idx = t & RING_MASK;
#endif

#ifdef MUTANT_PUBLISH_TAIL_BEFORE_WRITE
  fence_release();
  g_tail = t + 1;
  write_slot(idx, seq, seq * 17u + 3u);
#else
  write_slot(idx, seq, seq * 17u + 3u);
#ifndef MUTANT_DROP_TAIL_RELEASE
  fence_release();
#endif
  g_tail = t + 1;
#endif
}

static int consumer_try_pop(uint64_t expected_seq) {
  if (!g_ring_is_still || !g_ring_pinned || g_gc_relocated) {
    g_uaf_bug = 1;
    return 1;
  }

  uint64_t h = g_head;
  if (h >= g_cached_tail) {
    uint64_t t = g_tail;
    fence_acquire();
#ifdef MUTANT_OVERESTIMATE_CACHED_TAIL
    g_cached_tail = t + 1;
#else
    g_cached_tail = t;
#endif
    if (h >= g_cached_tail) {
      return 0;
    }
  }

  uint64_t idx = h & RING_MASK;
  uint64_t a = 0;
  uint64_t b = 0;
#ifdef MUTANT_RELEASE_HEAD_BEFORE_READ
  fence_release();
  g_head = h + 1;
  a = read_slot_a(idx);
  b = read_slot_b(idx);
#else
  a = read_slot_a(idx);
  b = read_slot_b(idx);
  fence_release();
  g_head = h + 1;
#endif

  if (a != expected_seq || b != expected_seq * 17u + 3u) {
    g_fifo_bug = 1;
  }
  return 1;
}

static void producer_thread(void) {
  for (uint64_t s = 1; s <= MSG_COUNT; s++) {
    uint64_t before = g_tail;
    producer_step(s);
    if (g_uaf_bug) return;
    if (g_tail == before) {
      producer_step(s);
      if (g_tail == before) return;
    }
  }
}

static void consumer_thread(void) {
  uint64_t expected = 1;
  for (unsigned tries = 0; tries < 5; tries++) {
    if (expected > MSG_COUNT) break;
    if (consumer_try_pop(expected)) {
      if (g_uaf_bug || g_fifo_bug) return;
      expected++;
    }
  }
}

int main(void) {
  __CPROVER_ASYNC_1: producer_thread();
  consumer_thread();

  assert(!g_uaf_bug);
  assert(!g_fifo_bug);
  return 0;
}
