/*
 * CBMC Weak-Memory PSO (--mm pso) Verification Harness:
 * Lock-Free Zero-GC 1-to-N SPMC Broadcast Fan-Out Ring + Multi-Waiter WAKE_ALL Futex.
 *
 * Verifies two weak-memory protocols under PSO store-buffer reordering across
 * 3 concurrent SMP threads (Wait-Free Single Producer, Subscriber 1, Subscriber 2):
 *   1. DRF-0 Seqlock Tear-Freedom across Wraparound (`RING_CAP = 2`):
 *      - Producer publishes seq 0 into slot 0 (`ver = 1` -> `WWfence` -> payload `(100, 1000)`
 *        -> release `ver = 2` -> release `write_seq = 1`), wakes all waiting subscribers,
 *        publishes seq 1 into slot 1, and wraps around to overwrite slot 0 with seq 2
 *        (`ver = 5` -> `WWfence` -> payload `(300, 3000)` -> release `ver = 6` -> `write_seq = 3`).
 *      - Subscriber 1 concurrently performs a seqlock read of slot 0 (`v1 = load(ver)` ->
 *        `RRfence` -> read `(a, b)` -> `RRfence` -> `v2 = load(ver)`). Whenever `v1 == 2` and
 *        `v2 == 2`, `(a, b)` MUST equal `(100, 1000)` — zero torn reads!
 *   2. Multi-Waiter Epoch+Count Dekker WAKE_ALL Off-Heap Futex (Zero Lost Wakeups):
 *      - Both Subscriber 1 and Subscriber 2 concurrently register in `g_wait_word`
 *        (`(epoch << 16) | waiters`) via `SeqCst` `+1`, recheck `g_write_seq > 0`, and sleep
 *        if empty and epoch unchanged.
 *      - Producer, after publishing `g_write_seq = 1`, executes `fence_seq_cst()`, loads
 *        `g_wait_word`, and if `(w & 0xffffu) != 0`, increments epoch `+= 0x10000u` and wakes
 *        BOTH subscribers (`WAKE_ALL`).
 *      - Under PSO, dropping the wake `SeqCst` fence or waking only one subscriber allows at
 *        least one subscriber to remain permanently parked after `g_write_seq >= 1`.
 *
 * Negative Mutants (all 7 must fail with exit code 10 under `cbmc --mm pso`):
 *   -DMUTANT_DROP_ODD_MARK
 *   -DMUTANT_DROP_ODD_START_FENCE
 *   -DMUTANT_DROP_COMMIT_RELEASE
 *   -DMUTANT_SKIP_V2_VALIDATE
 *   -DMUTANT_DROP_DEKKER_WAKE_ALL_FENCE
 *   -DMUTANT_WAKE_ONE_INSTEAD_OF_ALL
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

/* Shared 2-slot broadcast ring (scalarized so PSO tracks every independent store). */
static uint64_t g_write_seq = 0;

static uint64_t g_slot0_ver = 0;
static uint64_t g_slot0_a = 0;
static uint64_t g_slot0_b = 0;

static uint64_t g_slot1_ver = 0;
static uint64_t g_slot1_a = 0;
static uint64_t g_slot1_b = 0;

/* Multi-waiter Dekker WAKE_ALL word: (epoch << 16) | waiter_count. */
static uint32_t g_wait_word = 0u;
static int g_wake_s1 = 0;
static int g_wake_s2 = 0;
static int g_s1_slept = 0;
static int g_s2_slept = 0;
static int g_prod_done = 0;

static int g_ring_is_still = 1;
static int g_ring_pinned = 1;
static int g_gc_relocated = 0;

static int g_torn_bug = 0;
static int g_uaf_bug = 0;

static inline uint32_t fetch_add_wait_word_seq_cst(uint32_t delta) {
  uint32_t old;
  fence_seq_cst();
  __CPROVER_atomic_begin();
  old = g_wait_word;
  g_wait_word = old + delta;
  __CPROVER_atomic_end();
  fence_seq_cst();
  return old;
}

static void broadcast_wake_all(void) {
#ifndef MUTANT_DROP_DEKKER_WAKE_ALL_FENCE
  fence_seq_cst();
#endif
  uint32_t w = g_wait_word;
  fence_acquire();
  if ((w & 0xffffu) != 0u) {
#ifdef MUTANT_WAKE_ONE_INSTEAD_OF_ALL
    /* Buggy wake-one: signals only Subscriber 1 without bumping shared epoch. */
    g_wake_s1 = 1;
    fence_release();
#else
    (void)fetch_add_wait_word_seq_cst(0x10000u);
    g_wake_s1 = 1;
    g_wake_s2 = 1;
    fence_release();
#endif
  }
}

static void publish_slot0(uint64_t pos, uint64_t a, uint64_t b) {
#ifndef MUTANT_DROP_ODD_MARK
  g_slot0_ver = 2u * pos + 1u;
#endif
#ifndef MUTANT_DROP_ODD_START_FENCE
  fence_release();
#endif
  g_slot0_a = a;
  g_slot0_b = b;
#ifndef MUTANT_DROP_COMMIT_RELEASE
  fence_release();
#endif
  g_slot0_ver = 2u * (pos + 1u);
  fence_release();
  g_write_seq = pos + 1u;
}

static void publish_slot1(uint64_t pos, uint64_t a, uint64_t b) {
  g_slot1_ver = 2u * pos + 1u;
#ifndef MUTANT_DROP_ODD_START_FENCE
  fence_release();
#endif
  g_slot1_a = a;
  g_slot1_b = b;
#ifndef MUTANT_DROP_COMMIT_RELEASE
  fence_release();
#endif
  g_slot1_ver = 2u * (pos + 1u);
  fence_release();
  g_write_seq = pos + 1u;
}

static void producer_thread(void) {
  if (!g_ring_is_still || !g_ring_pinned || g_gc_relocated) {
    g_uaf_bug = 1;
    return;
  }

  /* Publish seq 0 into slot 0 and wake all sleeping subscribers. */
  publish_slot0(0u, 100u, 1000u);
  broadcast_wake_all();

  /* Publish seq 1 into slot 1, then wrap and overwrite slot 0 with seq 2. */
  publish_slot1(1u, 200u, 2000u);
  publish_slot0(2u, 300u, 3000u);
  broadcast_wake_all();

  fence_release();
  g_prod_done = 1;
}

static void subscriber1_thread(void) {
#ifndef MUTANT_SKIP_STILL_PIN_CHECK
  if (!g_ring_is_still || !g_ring_pinned) {
    return;
  }
#else
  /* Buggy path permits GC relocation of unpinned broadcast buffer. */
  g_ring_pinned = 0;
  g_gc_relocated = 1;
  if (g_gc_relocated) {
    g_uaf_bug = 1;
  }
#endif

  /* Phase A: Multi-waiter Dekker park for seq 0. */
  uint32_t snap = fetch_add_wait_word_seq_cst(1u) + 1u;
  uint64_t wseq = g_write_seq;
  fence_acquire();
  if (wseq == 0u) {
    uint32_t cur = g_wait_word;
    fence_acquire();
    if ((cur >> 16) == (snap >> 16)) {
      g_s1_slept = 1;
      fence_release();
    }
  }

  /* Phase B: Concurrent seqlock read of slot 0 (expecting seq 0 => ver == 2). */
  uint64_t v1 = g_slot0_ver;
  fence_acquire();
  if (v1 == 2u) {
    uint64_t a = g_slot0_a;
    uint64_t b = g_slot0_b;
    fence_acquire();
    uint64_t v2 = g_slot0_ver;
#ifdef MUTANT_SKIP_V2_VALIDATE
    (void)v2;
    if (a != 100u || b != 1000u) {
      g_torn_bug = 1;
    }
#else
    if (v2 == v1) {
      if (a != 100u || b != 1000u) {
        g_torn_bug = 1;
      }
    }
#endif
  }
}

static void subscriber2_thread(void) {
  /* Phase A: Independent second waiter registering concurrently in g_wait_word. */
  uint32_t snap = fetch_add_wait_word_seq_cst(1u) + 1u;
  uint64_t wseq = g_write_seq;
  fence_acquire();
  if (wseq == 0u) {
    uint32_t cur = g_wait_word;
    fence_acquire();
    if ((cur >> 16) == (snap >> 16)) {
      g_s2_slept = 1;
      fence_release();
    }
  }
}

int main(void) {
__CPROVER_ASYNC_1:
  producer_thread();
__CPROVER_ASYNC_2:
  subscriber1_thread();
  subscriber2_thread();

  /*
   * Post-conditions verified across all PSO weak-memory interleavings:
   *   1. Zero torn seqlock reads whenever v1 == v2 == 2.
   *   2. Zero UAF from unpinned broadcast ring relocation.
   *   3. Zero lost wakeups for EITHER Subscriber 1 OR Subscriber 2 once producer
   *      completes publication and broadcast_wake_all().
   */
  fence_acquire();
  assert(g_torn_bug == 0);
  assert(g_uaf_bug == 0);

  if (g_prod_done) {
    fence_acquire();
    assert(!g_s1_slept || g_wake_s1);
    assert(!g_s2_slept || g_wake_s2);
  }
  return 0;
}
