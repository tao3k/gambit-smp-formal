/*
 * protocol (runtime / runtime):
 * Dedicated Per-Shard Driver-Coverage Token Protocol & Full-Chunk Streaming
 * Read-Credit Preservation — CBMC Weak-Memory PSO Model + 8 Mutants.
 *
 * Uses strictly direct-global atomics (no pointer parameters) for sound
 * verification under `cbmc --mm pso --unwind 8`.
 *
 * Base (MUTANT=0): must exit 0 (VERIFICATION SUCCESSFUL).
 * Mutants 1..8: each must fail with exit 10 (VERIFICATION FAILED):
 * MUTANT 1: Skip Dekker km re-check in cover_claim_publish (leaks cw != 0)
 * MUTANT 2: Suppress cover claim when unrelated inbox km != 0 (starves shard)
 * MUTANT 3: Skip cover_waking CAS 0->1 (allows double cover wake)
 * MUTANT 4: Skip sibling-shard handover before wait_owned (starves shard 1)
 * MUTANT 5: Omit cover_waking clear on driver_locked acquire (stale token)
 * MUTANT 6: Clear r_ready on full bulk read (req_len >= 4096, n >= req_len)
 * MUTANT 7: Omit seen_gen check in consume_read (corrupts newer generation)
 * MUTANT 8: Clear r_ready even when avail == UNKNOWN
 */

#include <stdint.h>
#include <assert.h>

#ifndef MUTANT
#define MUTANT 0
#endif

extern void __CPROVER_atomic_begin(void);
extern void __CPROVER_atomic_end(void);
extern void __CPROVER_fence(const char *, const char *, const char *, const char *, const char *);
extern int nondet_int(void);

static inline void fence_sc(void) {
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence", "WRcumul");
}

/* --- Direct globals for Scenario A (Dekker cover_waking vs worker timeout/leave) --- */
volatile uint32_t g_pm = 1u;          /* wid 0 parked (bit 0) */
volatile uint32_t g_km = 2u;          /* wid 1 already waking for inbox (bit 1) */
volatile uint32_t g_dl0 = 0u;
volatile uint32_t g_cw0 = 0u;
volatile int g_w0_got_cover = 0;
volatile int g_w0_signaled = 0;
volatile int g_t1_done = 0;
volatile int g_t2_done = 0;

static void thr_ensure_cover(void) {
  /* Suppressing when g_km != 0 is the exact pre- bug (MUTANT 2) */
#if MUTANT == 2
  if (g_km != 0u) {
    fence_sc();
    g_t1_done = 1;
    return;
  }
#endif
  int won = 0;
  __CPROVER_atomic_begin();
  if (g_dl0 == 0u && g_cw0 == 0u) {
    g_cw0 = 1u;
    won = 1;
  }
  __CPROVER_atomic_end();
  if (!won) {
    fence_sc();
    g_t1_done = 1;
    return;
  }
  int claimed = 0;
  __CPROVER_atomic_begin();
  if ((g_pm & 1u) != 0u) {
    g_pm &= ~1u;
    g_km |= 1u;
    claimed = 1;
  }
  __CPROVER_atomic_end();
  if (claimed) {
    g_cw0 = 2u; /* wid 0 + 2 */
    fence_sc();
#if MUTANT == 1
    /* Bug: skip Dekker km re-check after storing g_cw0 = 2 */
    g_w0_signaled = 1;
#else
    if ((g_km & 1u) != 0u) {
      g_w0_signaled = 1;
    } else {
      __CPROVER_atomic_begin();
      if (g_cw0 == 2u) g_cw0 = 0u;
      __CPROVER_atomic_end();
    }
#endif
  } else {
    g_cw0 = 0u;
  }
  fence_sc();
  g_t1_done = 1;
}

static void thr_worker0_leave(void) {
  /* Worker 0 exits parker concurrently (e.g., timeout or abort_wait) */
  __CPROVER_atomic_begin();
  g_pm &= ~1u;
  g_km &= ~1u;
  __CPROVER_atomic_end();
  fence_sc();
  __CPROVER_atomic_begin();
  if (g_cw0 == 2u) {
    g_cw0 = 0u;
    g_w0_got_cover = 1;
  }
  __CPROVER_atomic_end();
  fence_sc();
  g_t2_done = 1;
}

/* --- Direct globals for Scenario B (double-claim thundering-herd cap) --- */
volatile uint32_t g_b_cw = 0u;
volatile int g_b_wakes = 0;
volatile int g_b_d1 = 0;
volatile int g_b_d2 = 0;

static void thr_double_claim_1(void) {
  int won = 0;
  __CPROVER_atomic_begin();
#if MUTANT == 3
  if (g_b_cw == 0u || g_b_cw == 1u) { g_b_cw = 1u; won = 1; }
#else
  if (g_b_cw == 0u) { g_b_cw = 1u; won = 1; }
#endif
  __CPROVER_atomic_end();
  if (won) {
    __CPROVER_atomic_begin();
    g_b_wakes++;
    __CPROVER_atomic_end();
  }
  fence_sc();
  g_b_d1 = 1;
}

static void thr_double_claim_2(void) {
  int won = 0;
  __CPROVER_atomic_begin();
#if MUTANT == 3
  if (g_b_cw == 0u || g_b_cw == 1u) { g_b_cw = 1u; won = 1; }
#else
  if (g_b_cw == 0u) { g_b_cw = 1u; won = 1; }
#endif
  __CPROVER_atomic_end();
  if (won) {
    __CPROVER_atomic_begin();
    g_b_wakes++;
    __CPROVER_atomic_end();
  }
  fence_sc();
  g_b_d2 = 1;
}

/* --- Direct globals for Scenario C (2-shard wait_owned handover + acquire clear) --- */
volatile uint32_t g_c_dl0 = 0u;
volatile uint32_t g_c_dl1 = 0u;
volatile uint32_t g_c_cw0 = 2u;
volatile uint32_t g_c_cw1 = 0u;
volatile int g_c_sib_woken = 0;

static void check_sibling_handover_and_acquire(void) {
  /* Worker acquires shard 0 (must clear cw0) and checks uncovered shard 1 before blocking */
  g_c_dl0 = 1u;
#if MUTANT != 5
  g_c_cw0 = 0u;
#endif
  fence_sc();
#if MUTANT != 4
  if (g_c_dl1 == 0u && g_c_cw1 == 0u) {
    g_c_cw1 = 3u;
    g_c_sib_woken = 1;
  }
#endif
  assert(g_c_cw0 == 0u);
  assert(g_c_sib_woken == 1 && g_c_cw1 == 3u);
}

/* --- Direct globals for Scenario D (fiber_io_st_consume_read streaming credit) --- */
#define AVAIL_UNKNOWN 0xFFFFFFFFu
volatile uint64_t g_rstate = 0ULL;

static void consume_read_global(int seen_gen, uint32_t n, uint32_t req_len) {
  __CPROVER_atomic_begin();
  uint64_t cur = g_rstate;
  int cur_gen = (int)((cur >> 2) & 0x3fffffffULL);
#if MUTANT != 7
  if (cur_gen == seen_gen)
#endif
  {
    uint32_t av = (uint32_t)(cur >> 32);
#if MUTANT == 8
    /* Bug: clear r_ready unconditionally when av == AVAIL_UNKNOWN */
    if (av == AVAIL_UNKNOWN) {
      g_rstate = (cur & 0xFFFFFFFFULL) & ~2ULL;
    } else if (av != 0u)
#else
    if (av != AVAIL_UNKNOWN && av != 0u)
#endif
    {
      uint64_t next;
      if (n >= av) {
#if MUTANT == 6
        next = (cur & 0xFFFFFFFFULL) & ~2ULL;
#else
        if (req_len >= 4096u && n >= req_len) {
          next = (((uint64_t)AVAIL_UNKNOWN) << 32) | (cur & 0xFFFFFFFFULL);
        } else {
          next = (cur & 0xFFFFFFFFULL) & ~2ULL;
        }
#endif
      } else {
        uint32_t rem = av - n;
        next = (((uint64_t)rem) << 32) | (cur & 0xFFFFFFFFULL);
      }
      g_rstate = next;
    }
  }
  __CPROVER_atomic_end();
}

int main(void) {
  /* Scenario A: Concurrent ensure_cover (with unrelated inbox km=2) vs worker 0 leave */
  __CPROVER_ASYNC_1: thr_ensure_cover();
  __CPROVER_ASYNC_2: thr_worker0_leave();
  __CPROVER_assume(g_t1_done == 1 && g_t2_done == 1);
  fence_sc();
  /* Token MUST NOT leak stuck when worker 0 is no longer in km */
  assert(g_cw0 == 0u);
  /* If worker 0 was still parked when ensure_cover ran, either worker 0 got cover
   * role OR was signaled (never suppressed by unrelated inbox g_km = 2u!) */
  assert(g_w0_got_cover == 1 || g_w0_signaled == 1 || g_pm == 0u);

  /* Check explicit immunity to unrelated inbox km != 0 when worker stays parked */
  g_pm = 1u; g_km = 2u; g_dl0 = 0u; g_cw0 = 0u; g_w0_signaled = 0; g_t1_done = 0;
  thr_ensure_cover();
  assert(g_w0_signaled == 1 && g_cw0 == 2u);

  /* Scenario B: Single-wake thundering-herd bound */
  __CPROVER_ASYNC_3: thr_double_claim_1();
  __CPROVER_ASYNC_4: thr_double_claim_2();
  __CPROVER_assume(g_b_d1 == 1 && g_b_d2 == 1);
  fence_sc();
  assert(g_b_wakes == 1);

  /* Scenario C: 2-shard handover + acquire clears cover_waking */
  check_sibling_handover_and_acquire();

  /* Scenario D1: Full bulk read (16384B == req_len >= 4096) keeps r_ready=1 & widens to UNKNOWN */
  g_rstate = (((uint64_t)16384u) << 32) | (1ULL << 2) | 2ULL;
  consume_read_global(1, 16384u, 16384u);
  assert((g_rstate & 2ULL) == 2ULL);
  assert((uint32_t)(g_rstate >> 32) == AVAIL_UNKNOWN);

  /* Scenario D2: Small RPC read (64B < 4096) clears r_ready=0 */
  g_rstate = (((uint64_t)64u) << 32) | (1ULL << 2) | 2ULL;
  consume_read_global(1, 64u, 64u);
  assert((g_rstate & 2ULL) == 0ULL);

  /* Scenario D3: Stale seen_gen never mutates newer generation */
  g_rstate = (((uint64_t)64u) << 32) | (2ULL << 2) | 2ULL;
  consume_read_global(1, 64u, 64u);
  assert((g_rstate & 2ULL) == 2ULL);
  assert((uint32_t)(g_rstate >> 32) == 64u);

  /* Scenario D4: UNKNOWN avail never drops r_ready */
  g_rstate = (((uint64_t)AVAIL_UNKNOWN) << 32) | (2ULL << 2) | 2ULL;
  consume_read_global(2, 64u, 64u);
  assert((g_rstate & 2ULL) == 2ULL);

  return 0;
}
