/*
 * Stage M49 (Phase C102): CBMC PSO Harness for the Unified Waiter,
 * 5-State Timed-Handoff & Mixed Queue Wake Kernel (`waiter.scm`).
 *
 * Clean verification:
 *   cbmc --mm pso --unwind 6 --unwinding-assertions harness.c
 *
 * Negative mutants (each MUST fail with rc=10 / VERIFICATION FAILED):
 *   -DMUTANT_NO_ACQUIRE_ON_EARLY_PARK
 *   -DMUTANT_DOUBLE_WAKE_ON_EARLY_CLAIM
 *   -DMUTANT_TIMEOUT_OVERWRITES_WOKEN
 *   -DMUTANT_MIXED_DRAIN_STOPS_ON_DEAD
 */

#include <assert.h>

/* 5-state timed entry: 0=ARMING, 1=PARKED, 2=WOKEN, 3=EARLY_WOKEN, 4=TIMED_OUT */
static int g_est = 0;
static int g_payload = 0;
static int g_wakes = 0;
static int g_claimed = 0;
static int g_timed_out = 0;
static int g_seen_payload = 0;
static int g_prod_done = 0;
static int g_timer_done = 0;
static int g_waiter_done = 0;

static void producer_claim_thread(void) {
  int won_parked = 0;
  int won_early = 0;

  /* Publish payload before 0->3 or 1->2 claim (release-ordered under PSO) */
  g_payload = 42;
#ifndef MUTANT_NO_ACQUIRE_ON_EARLY_PARK
  __CPROVER_fence("WWfence", "WRfence", "RWfence", "RRfence");
#endif

  __CPROVER_atomic_begin();
  if (g_est == 1) {
    g_est = 2;
    won_parked = 1;
    g_claimed = 1;
  } else if (g_est == 0) {
    g_est = 3;
    won_early = 1;
    g_claimed = 1;
  }
  __CPROVER_atomic_end();

  if (won_parked) {
    __CPROVER_atomic_begin();
    g_wakes++;
    __CPROVER_atomic_end();
  }
#ifdef MUTANT_DOUBLE_WAKE_ON_EARLY_CLAIM
  if (won_early) {
    __CPROVER_atomic_begin();
    g_wakes++;
    __CPROVER_atomic_end();
  }
#else
  (void)won_early;
#endif

  __CPROVER_atomic_begin();
  g_prod_done = 1;
  __CPROVER_atomic_end();
}

static void timer_timeout_thread(void) {
  int won_parked = 0;
  __CPROVER_atomic_begin();
#ifdef MUTANT_TIMEOUT_OVERWRITES_WOKEN
  if (g_est == 1 || g_est == 2) {
    g_est = 4;
    won_parked = 1;
    g_timed_out = 1;
  } else if (g_est == 0) {
    g_est = 4;
    g_timed_out = 1;
  }
#else
  if (g_est == 1) {
    g_est = 4;
    won_parked = 1;
    g_timed_out = 1;
  } else if (g_est == 0) {
    g_est = 4;
    g_timed_out = 1;
  }
#endif
  __CPROVER_atomic_end();

  if (won_parked) {
    __CPROVER_atomic_begin();
    g_wakes++;
    __CPROVER_atomic_end();
  }

  __CPROVER_atomic_begin();
  g_timer_done = 1;
  __CPROVER_atomic_end();
}

static void verify_timed_entry_race(void) {
  g_est = 0;
  g_payload = 0;
  g_wakes = 0;
  g_claimed = 0;
  g_timed_out = 0;
  g_seen_payload = 0;
  g_prod_done = 0;
  g_timer_done = 0;
  g_waiter_done = 0;

  __CPROVER_ASYNC_1: producer_claim_thread();
  __CPROVER_ASYNC_2: timer_timeout_thread();

  /* Waiter executes %timed-entry-park! */
  int prev = 0;
  __CPROVER_atomic_begin();
  prev = g_est;
  if (prev == 0) {
    g_est = 1;
  }
  __CPROVER_atomic_end();

  if (prev == 3) {
#ifndef MUTANT_NO_ACQUIRE_ON_EARLY_PARK
    __CPROVER_fence("WWfence", "WRfence", "RWfence", "RRfence");
#endif
    /* Acquire visibility of payload published before 0->3 CAS */
    g_seen_payload = g_payload;
    assert(g_seen_payload == 42);
    __CPROVER_atomic_begin();
    g_wakes++;
    __CPROVER_atomic_end();
  } else if (prev == 4) {
    __CPROVER_atomic_begin();
    g_wakes++;
    __CPROVER_atomic_end();
  }
  g_waiter_done = 1;

  /* Wait for producer & timer to complete before checking terminal invariants */
  __CPROVER_assume(g_prod_done == 1 && g_timer_done == 1);

  assert(!(g_claimed && g_timed_out));
  assert(g_claimed || g_timed_out);
  assert(g_wakes == 1);
}

/* Mixed FIFO wait-queue drain model:
 * kind: 0 = raw %fiber-k, 1 = %timed-entry (live=1, dead=4), 2 = select entry */
static int q_kind[4] = {0, 1, 1, 2};
static int q_est[4]  = {0, 4, 1, 0}; /* index 1 is dead (TIMED_OUT), index 2 is live (PARKED) */

static void verify_mixed_queue_drain(void) {
  int woken_fk = 0;
  int woken_sel = 0;
  int skipped_dead = 0;

  for (int i = 0; i < 4; i++) {
    if (q_kind[i] == 0) {
      woken_fk++;
    } else if (q_kind[i] == 1) {
      if (q_est[i] == 1) {
        q_est[i] = 2;
        woken_fk++;
      } else {
        skipped_dead++;
#ifdef MUTANT_MIXED_DRAIN_STOPS_ON_DEAD
        break;
#endif
      }
    } else {
      woken_sel++;
    }
  }

  assert(woken_fk == 2);
  assert(skipped_dead == 1);
  assert(woken_sel == 1);
  assert(woken_fk + skipped_dead + woken_sel == 4);
}

int main(void) {
  verify_timed_entry_race();
  verify_mixed_queue_drain();
  return 0;
}
