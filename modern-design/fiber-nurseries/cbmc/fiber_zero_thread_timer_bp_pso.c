/*
 * protocol (runtime / runtime) CBMC 6.11 PSO Memory-Model Verification:
 * - Pillar 1: Zero-thread driver-integrated timer tightening wakeup, Dekker
 * timer-vs-bp-car-cv handshake (Carrier 0 guard), deep-idle timer guard,
 * and driver direct-jump ctx.lifo preservation when a due timer fires.
 * - Pillar 2: Tail-latency-free blocking pool Dekker queue-vs-idle worker
 * wakeup (coalesced lock-free submit + mutex-free wake dequeue),
 * per-completion carrier wake when pending > 0, and SEQ_CST latch reset.
 *
 * Verify clean:
 * cbmc --mm pso --unwind 8 dev/refactoring/modern-c/models/cbmc/fiber_zero_thread_timer_bp_pso.c
 * Verify 8/8 targeted mutants killed:
 * for m in 1 2 3 4 5 6 7 8; do
 * cbmc --mm pso --unwind 8 -DP66_MUTANT=$m dev/refactoring/modern-c/models/cbmc/fiber_zero_thread_timer_bp_pso.c
 * done
 */

#include <assert.h>
#include <stdint.h>

#ifndef MUTANT
#define MUTANT 0
#endif

extern int nondet_int(void);
extern void __CPROVER_assume(_Bool);
extern void __CPROVER_fence(const char *, ...);
extern void __CPROVER_atomic_begin(void);
extern void __CPROVER_atomic_end(void);

static inline void pso_seq_cst(void) {
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
}

/* =========================================================================
 * Test 1: Sub-2ms Timer Tightening -> Timed Parker Wakeup (PSO)
 * ========================================================================= */
static volatile int t1_next_dl = 0;
static volatile int t1_parker_sleeping = 0;
static volatile int t1_parker_woken = 0;
static volatile int t1_c0_saw_dl = 0;
static volatile int t1_done = 0;

static void t1_carrier0(void) {
  t1_parker_sleeping = 1;
  pso_seq_cst();
  t1_c0_saw_dl = t1_next_dl;
  pso_seq_cst();
  t1_done = 1;
}

static void verify_t1_sub2ms_timer_wake(void) {
  __CPROVER_ASYNC_1: t1_carrier0();

  int tightened = 0;
  __CPROVER_atomic_begin();
  if (t1_next_dl == 0 || 500 < t1_next_dl) {
    t1_next_dl = 500;
    tightened = 1;
  }
  __CPROVER_atomic_end();
  pso_seq_cst();

#if MUTANT != 1
  if (tightened && 500 < 2000 && t1_parker_sleeping) {
    t1_parker_woken = 1;
  }
#endif

  __CPROVER_assume(t1_done == 1);
  pso_seq_cst();
  assert(t1_c0_saw_dl == 500 || t1_parker_woken == 1);
}

/* =========================================================================
 * Test 2: Zero-Thread Timer vs Carrier-0 bp-car-cv Dekker Handshake (PSO)
 * ========================================================================= */
static volatile int t2_next_dl = 0;
static volatile int t2_car_waiters = 0;
static volatile int t2_c0_aborted_bp_park = 0;
static volatile int t2_c0_parked_on_bp_cv = 0;
static volatile int t2_bp_woke_all = 0;
static volatile int t2_done = 0;

static void t2_carrier0_bp_park(void) {
  t2_car_waiters = 1;
  pso_seq_cst();

#if MUTANT != 3
  if (t2_next_dl > 0) {
    t2_car_waiters = 0;
    t2_c0_aborted_bp_park = 1;
  } else {
    t2_c0_parked_on_bp_cv = 1;
  }
#else
  t2_c0_parked_on_bp_cv = 1;
#endif
  pso_seq_cst();
  t2_done = 1;
}

static void verify_t2_timer_bp_dekker(void) {
  __CPROVER_ASYNC_1: t2_carrier0_bp_park();

  int tightened = 0;
  __CPROVER_atomic_begin();
  if (t2_next_dl == 0 || 1000 < t2_next_dl) {
    t2_next_dl = 1000;
    tightened = 1;
  }
  __CPROVER_atomic_end();
  pso_seq_cst();

#if MUTANT != 2
  if (tightened && t2_car_waiters > 0) {
    t2_bp_woke_all = 1;
  }
#endif

  __CPROVER_assume(t2_done == 1);
  pso_seq_cst();
  assert(t2_c0_aborted_bp_park == 1 || t2_bp_woke_all == 1);
}

/* Pre-existing timer before Carrier 0 enters bp-park (deterministically kills M3) */
static void verify_t2b_preexisting_timer_blocks_c0_bp_park(void) {
  int next_dl = 1000;
  int aborted = 0;
  int parked = 0;
#if MUTANT != 3
  if (next_dl > 0) {
    aborted = 1;
  } else {
    parked = 1;
  }
#else
  parked = 1;
#endif
  assert(aborted == 1 && parked == 0);
}

/* =========================================================================
 * Test 3: Deep-Idle Timer Guard (scheduler.scm)
 * ========================================================================= */
static void verify_t3_deep_idle_timer_guard(void) {
  int timer_pending = nondet_int();
  __CPROVER_assume(timer_pending == 0 || timer_pending == 1);
  int entered_deep_idle = 0;

#if MUTANT == 4
  /* Mutant 4: omits (not (%timer-any-pending? sched)) before %ep-wait! */
  entered_deep_idle = 1;
#else
  if (!timer_pending) {
    entered_deep_idle = 1;
  }
#endif
  if (timer_pending) {
    assert(entered_deep_idle == 0);
  }
}

/* =========================================================================
 * Test 4: Driver Direct-Jump Preserves Timer-Populated ctx.lifo
 * ========================================================================= */
static void verify_t4_driver_direct_jump_lifo_guard(void) {
  int timer_fired = nondet_int();
  __CPROVER_assume(timer_fired == 0 || timer_fired == 1);
  int ctx_lifo = timer_fired ? 42 : 0;
  int io_fk = 99;
  int lost_timer_fk = 0;

#if MUTANT == 5
  int take_fast = 1;
#else
  int take_fast = (ctx_lifo == 0);
#endif
  if (take_fast) {
    if (ctx_lifo == 42) {
      lost_timer_fk = 1;
    }
    ctx_lifo = io_fk;
  } else {
    assert(ctx_lifo == 42);
  }
  assert(lost_timer_fk == 0);
}

/* =========================================================================
 * Test 5: Blocking Pool Dekker Queue-vs-Idle Wakeup (PSO)
 * ========================================================================= */
static volatile int t5_q_has_job = 0;
static volatile int t5_idle = 0;
static volatile int t5_worker_saw_job = 0;
static volatile int t5_signaled = 0;
static volatile int t5_done = 0;

static void t5_worker_park(void) {
  t5_idle = 1;
  pso_seq_cst();
  t5_worker_saw_job = t5_q_has_job;
  pso_seq_cst();
  t5_done = 1;
}

static void verify_t5_bp_dekker_worker_wake(void) {
  __CPROVER_ASYNC_1: t5_worker_park();

  t5_q_has_job = 1;
#if MUTANT != 6
  pso_seq_cst();
#endif
  if (t5_idle > 0) {
    t5_signaled = 1;
  }

  __CPROVER_assume(t5_done == 1);
  pso_seq_cst();
  assert(t5_worker_saw_job == 1 || t5_signaled == 1);
}

/* =========================================================================
 * Test 6: Blocking Pool Per-Completion Carrier Wake & Latch Reset
 * ========================================================================= */
static void verify_t6_bp_completion_carrier_wake(void) {
  int car_waiters = 2;
  int car_woken = 0;
  int woken1 = 0;
  int woken2 = 0;

  int new_pend1 = 1;
#if MUTANT == 7
  if (new_pend1 <= 0 && car_waiters > 0) {
    woken1 = 1;
  }
#else
  if (new_pend1 <= 0) {
    if (car_waiters > 0) woken1 = 1;
  } else if (car_waiters > 0) {
    if (car_woken == 0) {
      car_woken = 1;
      woken1 = 1;
    }
  }
#endif
  assert(woken1 == 1);

  car_waiters--;
#if MUTANT != 8
  car_woken = 0;
#endif

  int new_pend2 = 1;
  if (new_pend2 > 0 && car_waiters > 0 && car_woken == 0) {
    car_woken = 1;
    woken2 = 1;
  }
  assert(woken2 == 1);
}

int main(void) {
  verify_t1_sub2ms_timer_wake();
  verify_t2_timer_bp_dekker();
  verify_t2b_preexisting_timer_blocks_c0_bp_park();
  verify_t3_deep_idle_timer_guard();
  verify_t4_driver_direct_jump_lifo_guard();
  verify_t5_bp_dekker_worker_wake();
  verify_t6_bp_completion_carrier_wake();
  return 0;
}
