/* protocol (runtime / runtime):
 * CBMC PSO Bounded Model Check for:
 * 1) Per-shard uncovered io_status (0=unarmed, 1=all-covered, 2=any-uncovered)
 * 2) Arm 0->1 vs parker_begin_wait SEQ_CST Dekker liveness (zero orphaned shard)
 * 3) Driver harvest release + handoff wake_sleeper_only vs parker_begin_wait Dekker
 * 4) Sleeper-only wake never disturbing covered sibling shard's driver_sleeping
 * 5) Atomic park_state CAS wake-token accounting
 *
 * Run clean:
 * cbmc --mm pso --unwind 10 fiber_shard_driver_liveness_handoff_pso.c
 * Run mutants (1..8, each must fail):
 * cbmc --mm pso --unwind 10 -DMUTANT=k fiber_shard_driver_liveness_handoff_pso.c
 */

#include <assert.h>
#include <stdint.h>

#ifndef MUTANT
#define MUTANT 0
#endif

static inline void fence_seq_cst(void) {
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
}

static inline int io_status_2shard(int a0, int l0, int a1, int l1) {
#if MUTANT == 1
  /* Old buggy any_driver logic: shard 0 covered masks shard 1 uncovered! */
  int any_armed = (a0 > 0) || (a1 > 0);
  int any_driver = (a0 > 0 && l0) || (a1 > 0 && l1);
  return any_armed ? (any_driver ? 1 : 2) : 0;
#else
  int any_armed = (a0 > 0) || (a1 > 0);
  int any_uncovered = (a0 > 0 && !l0) || (a1 > 0 && !l1);
  return any_armed ? (any_uncovered ? 2 : 1) : 0;
#endif
}

/* ---------- Test 1: Multi-shard uncovered status + E-core liveness ---------- */
static void test_io_status_uncovered(void) {
  /* Shard 0 covered, Shard 1 uncovered -> MUST return 2 so E-core claims S1 */
  int st = io_status_2shard(8, 1, 8, 0);
  assert(st == 2);
  int ecore_can_claim = (st == 2);
  assert(ecore_can_claim == 1);
  /* Both covered -> returns 1 */
  assert(io_status_2shard(8, 1, 8, 1) == 1);
  /* None armed -> returns 0 */
  assert(io_status_2shard(0, 0, 0, 0) == 0);
}

/* ---------- Test 2: Arm 0->1 vs Parker begin_wait PSO Dekker ---------- */
static volatile int g_a0 = 1;
static volatile int g_l0 = 1;
static volatile int g_s0_sleeping = 1;
static volatile int g_a1 = 0;
static volatile int g_l1 = 0;
static volatile uint64_t g_pstate = 0ULL; /* (waiters << 32) | woken */
static volatile int g_sleeper_parked = 0;
static volatile int g_woke_sleeper = 0;
static volatile int g_arm_done = 0;
static volatile int g_slp_done = 0;

#define WAKE_SLEEPER_ONLY(PS, SIB, WOKE)                                       \
  do {                                                                         \
    uint64_t _cur = (PS);                                                      \
    uint32_t _w = (uint32_t)(_cur >> 32);                                      \
    uint32_t _k = (uint32_t)(_cur & 0xffffffffu);                              \
    if (_w == 0u) {                                                            \
      if (MUTANT == 7) {                                                       \
        (SIB) = 0;                                                             \
      }                                                                        \
    } else if (_k == 0u) {                                                     \
      if (MUTANT != 8) {                                                       \
        __CPROVER_atomic_begin();                                              \
        if ((PS) == _cur) {                                                    \
          (PS) = (((uint64_t)_w) << 32) | 1ULL;                                \
          (WOKE) = 1;                                                          \
        }                                                                      \
        __CPROVER_atomic_end();                                                \
      }                                                                        \
    }                                                                          \
  } while (0)

static void arm_thread(void) {
  /* Shard 1 transitions armed_count: 0 -> 1 */
  int prev = g_a1;
  g_a1 = prev + 1;
#if MUTANT != 3
  fence_seq_cst();
#endif
#if MUTANT != 2
  if (prev == 0 && g_l1 == 0) {
    WAKE_SLEEPER_ONLY(g_pstate, g_s0_sleeping, g_woke_sleeper);
  }
#endif
  fence_seq_cst();
  g_arm_done = 1;
}

static void sleeper_thread_arm(void) {
  /* Parker begin_wait: waiters += 1 (SEQ_CST) */
  __CPROVER_atomic_begin();
  g_pstate += (1ULL << 32);
  __CPROVER_atomic_end();
  fence_seq_cst();
#if MUTANT == 4
  int st = 1; /* Bug: skip post-begin_wait io_status == 2 check */
#else
  int st = io_status_2shard(g_a0, g_l0, g_a1, g_l1);
#endif
  if (st == 2) {
    /* Abort park immediately to claim uncovered shard */
    __CPROVER_atomic_begin();
    g_pstate -= (1ULL << 32);
    __CPROVER_atomic_end();
    g_sleeper_parked = 0;
  } else {
    g_sleeper_parked = 1;
  }
  fence_seq_cst();
  g_slp_done = 1;
}

static void test_arm_dekker_pso(void) {
__CPROVER_ASYNC_1:
  arm_thread();
__CPROVER_ASYNC_2:
  sleeper_thread_arm();
  __CPROVER_assume(g_arm_done && g_slp_done);
  /* Liveness: if sleeper actually parked while shard 1 is now armed & unlocked,
   * armer MUST have woken the sleeper! */
  if (g_sleeper_parked) {
    assert(g_woke_sleeper == 1);
  }
  /* Sibling shard 0's active driver was NEVER disturbed */
  assert(g_s0_sleeping == 1);
}

/* ---------- Test 3: Driver Harvest Release + Handoff vs Parker PSO Dekker ---------- */
static volatile int h_a0 = 4;
static volatile int h_l0 = 1;
static volatile int h_a1 = 4;
static volatile int h_l1 = 1;
static volatile int h_s1_sleeping = 1;
static volatile uint64_t h_pstate = 0ULL;
static volatile int h_sleeper_parked = 0;
static volatile int h_woke_sleeper = 0;
static volatile int h_drv_done = 0;
static volatile int h_slp_done = 0;

static void driver_handoff_thread(void) {
  /* Driver on shard 0 harvests woken=1 event and releases lock0 */
  h_l0 = 0;
#if MUTANT != 6
  fence_seq_cst();
#endif
#if MUTANT != 5
  if (io_status_2shard(h_a0, h_l0, h_a1, h_l1) == 2) {
    WAKE_SLEEPER_ONLY(h_pstate, h_s1_sleeping, h_woke_sleeper);
  }
#endif
  fence_seq_cst();
  h_drv_done = 1;
}

static void sleeper_thread_handoff(void) {
  __CPROVER_atomic_begin();
  h_pstate += (1ULL << 32);
  __CPROVER_atomic_end();
  fence_seq_cst();
  int st = io_status_2shard(h_a0, h_l0, h_a1, h_l1);
  if (st == 2) {
    __CPROVER_atomic_begin();
    h_pstate -= (1ULL << 32);
    __CPROVER_atomic_end();
    h_sleeper_parked = 0;
  } else {
    h_sleeper_parked = 1;
  }
  fence_seq_cst();
  h_slp_done = 1;
}

static void test_driver_handoff_pso(void) {
__CPROVER_ASYNC_3:
  driver_handoff_thread();
__CPROVER_ASYNC_4:
  sleeper_thread_handoff();
  __CPROVER_assume(h_drv_done && h_slp_done);
  if (h_sleeper_parked) {
    assert(h_woke_sleeper == 1);
  }
  /* Sibling shard 1's active driver was NEVER disturbed */
  assert(h_s1_sleeping == 1);
}

/* ---------- Test 4: wake_sleeper_only when w == 0 never kicks sibling ---------- */
static volatile uint64_t t4_ps = 0ULL;
static volatile int t4_sib = 1;
static volatile int t4_woke = 0;

static void test_wake_sleeper_only_no_waiters(void) {
  WAKE_SLEEPER_ONLY(t4_ps, t4_sib, t4_woke);
  assert(t4_sib == 1);
  assert(t4_woke == 0);
}

int main(void) {
  test_io_status_uncovered();
  test_arm_dekker_pso();
  test_driver_handoff_pso();
  test_wake_sleeper_only_no_waiters();
  return 0;
}
