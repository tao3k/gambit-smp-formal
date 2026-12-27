/*
 * protocol (runtime / runtime) — CBMC 6.11 PSO Verification Harness
 *
 * Verifies under `--mm pso --unwind 10`:
 * 1. Multi-event driver harvest (`surplus = 1, uncov = 1`) with 2 parked workers:
 * unified `WAKE_SLEEPERS_N(surplus + uncov)` guarantees `k >= 2` (1 thief + 1 driver)
 * with 0 sibling kicks — killing the old suppressed two-step handoff bug.
 * 2. Simultaneous 2-shard cold-start `armed_count: 0 -> 1`:
 * exact `UNCOV_COUNT` + `WAKE_SLEEPERS_N(uncov)` guarantees `k >= 2`
 * — killing single-sleeper suppression when Shard 0 sets `k = 1`.
 * 3. Multi-shard SEQ_CST Dekker liveness between `driver_locked = 0` + `WAKE_SLEEPERS_N`
 * and worker `park_state(w: 0->1)` + `UNCOV_COUNT > 0` abort.
 * 4. `WAKE_SLEEPERS_N` with `w == 0` never kicks a covered sibling shard driver.
 * 5. `park_state = (w << 32) | k` atomic CAS preserves `0 <= k <= w` under concurrent
 * `WAKE_SLEEPERS_N` and `FINISH_WAIT_POST`.
 *
 * Negative Mutants (MUST ALL FAIL when compiled with -DMUTANT=1..8):
 * MUTANT=1: Old two-step `wake_n(surplus)` + `wake_sleeper_only` (suppressed by k > 0)
 * MUTANT=2: Cold-start arm calls `wake_sleeper_only` instead of `wake_sleepers_n(uncov)`
 * MUTANT=3: Relaxed store on `driver_locked = 0` (breaks PSO Dekker liveness)
 * MUTANT=4: Missing post-`begin_wait` `UNCOV_COUNT > 0` Dekker abort check
 * MUTANT=5: `WAKE_SLEEPERS_N` kicks sibling shard when `w == 0`
 * MUTANT=6: Non-atomic `park_state` update in `WAKE_SLEEPERS_N` (loses concurrent wake/dec)
 * MUTANT=7: Missing `target = min(n, w)` cap in `WAKE_SLEEPERS_N` (violates `k <= w`)
 * MUTANT=8: Old `any_driver` masking in `UNCOV_COUNT` (returns 0 while Shard 1 uncovered)
 */

#include <stdint.h>
#include <assert.h>

#ifndef MUTANT
#define MUTANT 0
#endif

static uint64_t g_pstate;          /* (waiters << 32) | waking */
static int32_t  g_armed0;
static int32_t  g_armed1;
static uint32_t g_locked0;
static uint32_t g_locked1;
static uint32_t g_sibling_kicks;
static int      g_aborted;
static int      g_woke_cnt;
static int      g_rel_done;
static int      g_t5_done;

static inline int uncov_count(void) {
  int32_t a0, a1;
  uint32_t l0, l1;
  __CPROVER_atomic_begin();
  a0 = g_armed0; a1 = g_armed1; l0 = g_locked0; l1 = g_locked1;
  __CPROVER_atomic_end();
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
#if MUTANT == 8
  int any_arm = (a0 > 0) || (a1 > 0);
  int any_drv = (l0 != 0u) || (l1 != 0u);
  return (any_arm && !any_drv) ? 1 : 0;
#else
  int u = 0;
  if (a0 > 0 && l0 == 0u) u++;
  if (a1 > 0 && l1 == 0u) u++;
  return u;
#endif
}

#define WAKE_SLEEPERS_N(N_ARG) do {                                            \
  int _n = (N_ARG);                                                            \
  if (_n > 0) {                                                                \
    for (int _it = 0; _it < 4; _it++) {                                        \
      __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");             \
      uint64_t _cur = g_pstate;                                                \
      uint32_t _w = (uint32_t)(_cur >> 32);                                    \
      uint32_t _k = (uint32_t)(_cur & 0xffffffffu);                            \
      if (_w == 0u) {                                                          \
        if (MUTANT == 5) {                                                     \
          __CPROVER_atomic_begin(); g_sibling_kicks++; __CPROVER_atomic_end(); \
        }                                                                      \
        break;                                                                 \
      }                                                                        \
      uint32_t _tgt = (MUTANT == 7) ? (uint32_t)_n                             \
                                    : (((uint32_t)_n < _w) ? (uint32_t)_n : _w); \
      if (_tgt <= _k) break;                                                   \
      uint64_t _des = (((uint64_t)_w) << 32) | (uint64_t)_tgt;                 \
      if (MUTANT == 6) {                                                       \
        g_pstate = _des;                                                       \
        __CPROVER_atomic_begin(); g_woke_cnt += (int)(_tgt - _k); __CPROVER_atomic_end(); \
        break;                                                                 \
      }                                                                        \
      int _ok = 0;                                                             \
      __CPROVER_atomic_begin();                                                \
      if (g_pstate == _cur) {                                                  \
        g_pstate = _des;                                                       \
        g_woke_cnt += (int)(_tgt - _k);                                        \
        _ok = 1;                                                               \
      }                                                                        \
      __CPROVER_atomic_end();                                                  \
      __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");             \
      if (_ok) break;                                                          \
    }                                                                          \
  }                                                                            \
} while (0)

#define WAKE_SLEEPER_ONLY_OLD() do {                                           \
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");                 \
  __CPROVER_atomic_begin();                                                    \
  uint64_t _cur = g_pstate;                                                    \
  uint32_t _w = (uint32_t)(_cur >> 32);                                        \
  uint32_t _k = (uint32_t)(_cur & 0xffffffffu);                                \
  if (_w > 0u && _k == 0u) {                                                   \
    g_pstate = (((uint64_t)_w) << 32) | 1u;                                    \
    g_woke_cnt += 1;                                                           \
  }                                                                            \
  __CPROVER_atomic_end();                                                      \
} while (0)

#define FINISH_WAIT_POST() do {                                                \
  __CPROVER_atomic_begin();                                                    \
  uint64_t _cur = g_pstate;                                                    \
  uint32_t _w = (uint32_t)(_cur >> 32);                                        \
  uint32_t _k = (uint32_t)(_cur & 0xffffffffu);                                \
  if (_w > 0u) {                                                               \
    uint32_t _nw = _w - 1u;                                                    \
    uint32_t _nk = (_k > 0u) ? (_k - 1u) : 0u;                                 \
    if (_nk > _nw) _nk = _nw;                                                  \
    g_pstate = (((uint64_t)_nw) << 32) | (uint64_t)_nk;                        \
  }                                                                            \
  __CPROVER_atomic_end();                                                      \
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");                 \
} while (0)

/* Test 1: Multi-event harvest (woken=2 -> surplus=1, uncov=1) with 2 sleepers */
static void test1_multi_event_handoff(void) {
  g_pstate = (2ULL << 32) | 0ULL;
  g_armed0 = 1; g_armed1 = 1;
  g_locked0 = 1u; g_locked1 = 1u;
  g_sibling_kicks = 0u; g_woke_cnt = 0;

  g_locked0 = 0u;
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  int surplus = 1;
  int u = uncov_count();
#if MUTANT == 1
  WAKE_SLEEPERS_N(surplus);
  if (u > 0) WAKE_SLEEPER_ONLY_OLD();
#else
  WAKE_SLEEPERS_N(surplus + u);
#endif
  uint32_t w = (uint32_t)(g_pstate >> 32);
  uint32_t k = (uint32_t)(g_pstate & 0xffffffffu);
  assert(w == 2u);
  assert(k == 2u);
  assert(k <= w);
  assert(g_sibling_kicks == 0u);
}

/* Test 2: Simultaneous cold-start 0 -> 1 arm across Shard 0 and Shard 1 */
static void test2_simultaneous_cold_arm(void) {
  g_pstate = (2ULL << 32) | 0ULL;
  g_armed0 = 0; g_armed1 = 0;
  g_locked0 = 0u; g_locked1 = 0u;
  g_sibling_kicks = 0u; g_woke_cnt = 0;

  g_armed0 = 1;
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  if (g_locked0 == 0u) {
#if MUTANT == 2
    WAKE_SLEEPER_ONLY_OLD();
#else
    WAKE_SLEEPERS_N(uncov_count());
#endif
  }
  g_armed1 = 1;
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  if (g_locked1 == 0u) {
#if MUTANT == 2
    WAKE_SLEEPER_ONLY_OLD();
#else
    WAKE_SLEEPERS_N(uncov_count());
#endif
  }
  uint32_t k = (uint32_t)(g_pstate & 0xffffffffu);
  assert(k == 2u);
}

/* Test 3: PSO Dekker liveness — driver release vs worker park */
static void test3_pso_dekker_exact(void) {
  g_pstate = 0ULL;
  g_armed0 = 1; g_armed1 = 0;
  g_locked0 = 1u; g_locked1 = 0u;
  g_aborted = 0; g_woke_cnt = 0; g_rel_done = 0;
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");

__CPROVER_ASYNC_2:
  {
    /* Release driver_locked[0] = 0 */
    g_locked0 = 0u;
#if MUTANT == 3
    /* Bug: relaxed release without SEQ_CST fence before reading g_pstate under PSO! */
    uint64_t _c = g_pstate;
    if ((uint32_t)(_c >> 32) > 0u) {
      __CPROVER_atomic_begin(); g_woke_cnt += 1; __CPROVER_atomic_end();
    }
#else
    __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
    WAKE_SLEEPERS_N(uncov_count());
#endif
    __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
    g_rel_done = 1;
  }

  /* Worker publishes w = 1 (SEQ_CST) then checks uncov_count */
  __CPROVER_atomic_begin();
  g_pstate += (1ULL << 32);
  __CPROVER_atomic_end();
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
#if MUTANT != 4
  if (g_armed0 > 0 && g_locked0 == 0u) {
    g_aborted = 1;
  }
#endif
  __CPROVER_assume(g_rel_done == 1);
  assert(g_aborted == 1 || g_woke_cnt >= 1);
}

/* Test 4: No sibling shard kick when w == 0, and Shard 1 uncovered while Shard 0 covered */
static void test4_no_sibling_kick_and_bounds(void) {
  g_pstate = 0ULL;
  g_armed0 = 1; g_armed1 = 1;
  g_locked0 = 1u; g_locked1 = 0u;
  g_sibling_kicks = 0u; g_woke_cnt = 0;

  int u = uncov_count();
  assert(u == 1); /* Kills MUTANT=8 */
  WAKE_SLEEPERS_N(u);
  assert(g_sibling_kicks == 0u); /* Kills MUTANT=5 */

  g_pstate = (1ULL << 32) | 0ULL;
  WAKE_SLEEPERS_N(4);
  uint32_t w = (uint32_t)(g_pstate >> 32);
  uint32_t k = (uint32_t)(g_pstate & 0xffffffffu);
  assert(k <= w); /* Kills MUTANT=7 */
}

/* Test 5: Concurrent WAKE_SLEEPERS_N vs FINISH_WAIT_POST preserves 0 <= k <= w */
static void test5_concurrent_park_state_bounds(void) {
  g_pstate = (2ULL << 32) | 1ULL;
  g_woke_cnt = 0; g_t5_done = 0;
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");

__CPROVER_ASYNC_3:
  {
    WAKE_SLEEPERS_N(2);
    __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
    g_t5_done = 1;
  }

  FINISH_WAIT_POST();
  __CPROVER_assume(g_t5_done == 1);
  uint32_t w = (uint32_t)(g_pstate >> 32);
  uint32_t k = (uint32_t)(g_pstate & 0xffffffffu);
  assert(w == 1u);
  assert(k <= w); /* Kills MUTANT=6 */
}

int main(void) {
  test1_multi_event_handoff();
  test2_simultaneous_cold_arm();
  test3_pso_dekker_exact();
  test4_no_sibling_kick_and_bounds();
  test5_concurrent_park_state_bounds();
  return 0;
}
