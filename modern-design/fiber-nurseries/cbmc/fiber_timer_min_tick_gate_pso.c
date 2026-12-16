/*
 * protocol (runtime / runtime): CBMC PSO Concurrency Verification for
 * Epoch-Guarded Global Timer Min-Deadline, Pure-C Tick-Gate Predicate &
 * Zero-Graft Direct-Switch `fiber-sleep!`
 *
 * Verify baseline + 8/8 mutants under Partial Store Order (--mm pso):
 * cbmc --mm pso --unwind 8 fiber_timer_min_tick_gate_pso.c
 * for m in 1 2 3 4 5 6 7 8; do cbmc --mm pso --unwind 8 -DMUTANT=$m...; done
 */

#include <stdint.h>
#include <assert.h>

#ifndef MUTANT
#define MUTANT 0
#endif

static inline void fence_seq_cst(void) {
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence", "WWcumul", "RRcumul", "RWcumul", "WRcumul");
}

static inline void fence_release(void) {
  __CPROVER_fence("WWfence", "RWfence", "WWcumul", "RWcumul");
}

static inline void fence_acquire(void) {
  __CPROVER_fence("RRfence", "RWfence", "RRcumul", "RWcumul");
}

/* ============================================================================
 * Test 1: Concurrent Producer (Shard 1 -> dl=500) vs Drainer (Shard 0 drained -> 0)
 * Models single-word packed 64-bit `timer_state = (epoch[63:48] << 48) | min_dl[47:0]`.
 * Verifies stale drainer NEVER overwrites timer_state min_dl with 0 or > 500.
 * Mutants 1, 2, 4, 8 target this protocol.
 * ============================================================================ */
#define DL_MASK 0x0000FFFFFFFFFFFFULL
static uint64_t t1_tw0 = 100ULL;
static uint64_t t1_tw1 = 0ULL;
static uint64_t t1_state = 100ULL; /* epoch=0, min_dl=100 */
static int t1_p_done = 0;
static int t1_d_done = 0;

static void t1_producer(void) {
#if MUTANT == 4
  /* MUTANT 4: CAS-bump packed timer_state BEFORE updating tw[1]! */
  __CPROVER_atomic_begin();
  uint64_t cur4 = t1_state;
  uint64_t ep4 = ((cur4 >> 48) + 1ULL) & 0xFFFFULL;
  uint64_t dl4 = cur4 & DL_MASK;
  uint64_t ndl4 = (dl4 == 0ULL || 500ULL < dl4) ? 500ULL : dl4;
  t1_state = (ep4 << 48) | ndl4;
  __CPROVER_atomic_end();
  fence_seq_cst();
  t1_tw1 = 500ULL;
  fence_seq_cst();
#else
  /* Correct: update tw[1] (SEQ_CST), then atomic single-word CAS on timer_state */
  t1_tw1 = 500ULL;
  fence_seq_cst();
  __CPROVER_atomic_begin();
  uint64_t cur = t1_state;
  uint64_t cur_ep = cur >> 48;
  uint64_t cur_dl = cur & DL_MASK;
#if MUTANT == 1
  /* MUTANT 1: omit epoch increment when cur_dl <= 500 */
  uint64_t next_ep = (cur_dl == 0ULL || 500ULL < cur_dl) ? ((cur_ep + 1ULL) & 0xFFFFULL) : cur_ep;
#else
  uint64_t next_ep = (cur_ep + 1ULL) & 0xFFFFULL;
#endif
  uint64_t next_dl = (cur_dl == 0ULL || 500ULL < cur_dl) ? 500ULL : cur_dl;
  t1_state = (next_ep << 48) | next_dl;
  __CPROVER_atomic_end();
  fence_seq_cst();
#endif
  t1_p_done = 1;
}

static void t1_drainer(void) {
  /* Shard 0 expired timer 100 drained -> tw0 becomes 0 */
  t1_tw0 = 0ULL;
  fence_seq_cst();
  uint64_t old_st = t1_state;
  fence_seq_cst();
  uint64_t s0 = t1_tw0;
  fence_seq_cst();
#if MUTANT == 8
  /* MUTANT 8: omit scanning shard 1 during republish */
  uint64_t s1 = 0ULL;
#else
  uint64_t s1 = t1_tw1;
#endif
  fence_seq_cst();
  uint64_t new_min = s0;
  if (s1 != 0ULL && (new_min == 0ULL || s1 < new_min)) new_min = s1;
  uint64_t desired = (old_st & ~DL_MASK) | (new_min & DL_MASK);
  __CPROVER_atomic_begin();
#if MUTANT == 2
  /* MUTANT 2: compare only low 48-bit dl, ignoring top 16-bit epoch! */
  if ((t1_state & DL_MASK) == (old_st & DL_MASK)) {
    t1_state = desired;
  }
#else
  if (t1_state == old_st) {
    t1_state = desired;
  }
#endif
  __CPROVER_atomic_end();
  fence_seq_cst();
  t1_d_done = 1;
}

static void test1_producer_vs_drainer_no_lost_timer(void) {
__CPROVER_ASYNC_1:
  t1_producer();
__CPROVER_ASYNC_2:
  t1_drainer();
  __CPROVER_assume(t1_p_done == 1 && t1_d_done == 1);
  fence_seq_cst();
  uint64_t final_dl = t1_state & DL_MASK;
  /* Published live timer 500 on shard 1 must ALWAYS have 0 < min_dl <= 500! */
  assert(final_dl > 0ULL && final_dl <= 500ULL);
}

/* ============================================================================
 * Test 2: Concurrent Earlier (200) vs Later (800) Producers
 * Verifies CAS-min convergence to 200 and exact global_tightened wake coverage.
 * Mutants 3, 6 target this protocol.
 * ============================================================================ */
static uint64_t t2_min_dl = 0ULL;
static int t2_wakes = 0;
static int t2_a_done = 0;
static int t2_b_done = 0;

static void t2_tighten(uint64_t dl) {
  int gt = 0;
  __CPROVER_atomic_begin();
  uint64_t cur = t2_min_dl;
#if MUTANT == 3
  /* MUTANT 3: blind store instead of CAS-min */
  t2_min_dl = dl;
  gt = 1;
#elif MUTANT == 6
  /* MUTANT 6: fail to wake when transitioning 0 -> dl */
  if (cur == 0ULL) {
    t2_min_dl = dl;
    gt = 0;
  } else if (dl < cur) {
    t2_min_dl = dl;
    gt = 1;
  }
#else
  if (cur == 0ULL || dl < cur) {
    t2_min_dl = dl;
    gt = 1;
  }
#endif
  if (gt && dl < 2000ULL) {
    t2_wakes = t2_wakes + 1;
  }
  __CPROVER_atomic_end();
}

static void t2_prod_a(void) {
  t2_tighten(200ULL);
  fence_seq_cst();
  t2_a_done = 1;
}

static void t2_prod_b(void) {
  t2_tighten(800ULL);
  fence_seq_cst();
  t2_b_done = 1;
}

static void test2_concurrent_tighten_min_and_wake(void) {
__CPROVER_ASYNC_3:
  t2_prod_a();
__CPROVER_ASYNC_4:
  t2_prod_b();
  __CPROVER_assume(t2_a_done == 1 && t2_b_done == 1);
  fence_seq_cst();
  assert(t2_min_dl == 200ULL);
  assert(t2_wakes >= 1);
}

/* ============================================================================
 * Test 3: Pure-C Tick-Gate Predicate Soundness (`fiber_tick_needs_sched`)
 * Mutant 5 targets this protocol.
 * ============================================================================ */
static void test3_tick_gate_soundness(void) {
  uint64_t now_us = 1000ULL;
  uint64_t mdl = 900ULL; /* due timer */
  int ticks = 15;
#if MUTANT == 5
  /* MUTANT 5: omit mdl <= now_us check in tick-gate */
  int need_sched = 0;
#else
  int need_sched = ((ticks & 15) == 15 && mdl != 0ULL && mdl <= now_us) ? 1 : 0;
#endif
  assert(need_sched == 1);

  /* Future timer + non-63 tick: zero-graft stays inline */
  uint64_t future_mdl = 1500ULL;
  int need_future = ((ticks & 15) == 15 && future_mdl != 0ULL && future_mdl <= now_us) ? 1 : 0;
  assert(need_future == 0);

  /* Tick 63 + armed uncovered home I/O shard: forces sched poll */
  int ticks63 = 63;
  int armed = 1, sleeping = 0, nowait = 0;
  int need_io = ((ticks63 & 63) == 63 && armed > 0 && sleeping == 0 && nowait == 0) ? 1 : 0;
  assert(need_io == 1);
}

/* ============================================================================
 * Test 4: Zero-Graft `fiber-sleep!` Pre-Check & Lock-Ordered Publication
 * Verifies raw-k is NEVER published when stack/pool/next pre-checks fail, and
 * when published under in_lock, consumer sees initialized fk fields.
 * Mutant 7 targets this protocol.
 * ============================================================================ */
static int t4_in_lock = 0;
static int t4_inbox_published = 0;
static int t4_fk_raw_k = 0;
static int t4_fk_owner = -1;
static int t4_p_done = 0;
static int t4_c_done = 0;
static int t4_observed_bad_fk = 0;

static void t4_sleep_producer(void) {
  int stack_ok = 0; /* insufficient stack headroom -> must decline BEFORE publishing! */
  int pool_ok = 1;
  int next_ok = 1;
#if MUTANT == 7
  /* MUTANT 7: publish raw-k to inbox before checking stack_ok! */
  t4_fk_raw_k = 42;
  t4_fk_owner = 3;
  t4_inbox_published = 1;
  if (!stack_ok) { t4_p_done = 1; return; }
#else
  if (!stack_ok || !pool_ok || !next_ok) {
    fence_seq_cst();
    t4_p_done = 1;
    return;
  }
#endif
  t4_p_done = 1;
}

static void t4_sleep_valid_publish(void) {
  __CPROVER_atomic_begin();
  __CPROVER_assume(t4_in_lock == 0);
  t4_in_lock = 1;
  __CPROVER_atomic_end();
  fence_acquire();
  t4_fk_raw_k = 77;
  t4_fk_owner = 2;
  t4_inbox_published = 1;
  fence_release();
  t4_in_lock = 0;
  fence_seq_cst();
  t4_p_done = 2;
}

static void t4_drainer_consumer(void) {
  __CPROVER_atomic_begin();
  __CPROVER_assume(t4_in_lock == 0);
  t4_in_lock = 1;
  __CPROVER_atomic_end();
  fence_acquire();
  if (t4_inbox_published) {
    if (t4_fk_raw_k != 77 || t4_fk_owner != 2) {
      t4_observed_bad_fk = 1;
    }
  }
  fence_release();
  t4_in_lock = 0;
  fence_seq_cst();
  t4_c_done = 1;
}

static void test4_zero_graft_sleep_precheck_and_lock(void) {
  t4_sleep_producer();
  assert(t4_inbox_published == 0);

__CPROVER_ASYNC_5:
  t4_sleep_valid_publish();
__CPROVER_ASYNC_6:
  t4_drainer_consumer();
  __CPROVER_assume(t4_p_done == 2 && t4_c_done == 1);
  fence_seq_cst();
  assert(t4_observed_bad_fk == 0);
}

int main(void) {
  test1_producer_vs_drainer_no_lost_timer();
  test2_concurrent_tighten_min_and_wake();
  test3_tick_gate_soundness();
  test4_zero_graft_sleep_precheck_and_lock();
  return 0;
}
