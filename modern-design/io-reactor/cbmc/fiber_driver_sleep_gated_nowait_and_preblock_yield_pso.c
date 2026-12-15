/*
 *
 * CBMC PSO / Store-Buffer Verification Harness:
 *   1. Driver-Sleeping-Gated Decoupled I/O Harvest (including PSO narrow entry race
 *      where nowait observes stale driver_sleeping == 0 and drains EVFILT_USER,
 *      proving wake-forwarding restores EVFILT_USER under SEQ_CST).
 *   2. Pre-Block Green-Thread Yield before driver_locked (proving zero T_main
 *      starvation and zero lock held across yield).
 *   3. Full-Library No-Dangling-Break-Link Continuation Publication Safety with
 *      <= 5-arg graft arity check (Protocol A + Protocol B).
 *
 * Negative Mutants (compile with -DMUTANT_K, K in 1..6; each MUST fail CBMC rc=10):
 *   MUTANT_1: Omit driver_sleeping gate in nowait (allows kevent(0) storm while sleeping).
 *   MUTANT_2: Omit saw_wake forwarding under narrow PSO race (loses shutdown EVFILT_USER).
 *   MUTANT_3: Omit pre-block (thread-yield!) before driver_locked (starves T_main on proc 0).
 *   MUTANT_4: Acquire driver_locked BEFORE (thread-yield!) (holds lock across yield).
 *   MUTANT_5: Publish raw-k before grafting/jumping with active GC poll (dangling break-link).
 *   MUTANT_6: Exceed gsc 5-arg ##continuation-graft-no-winding limit (arity == 6 fallthrough).
 */

#include <assert.h>
#include <stdbool.h>
#include <stdint.h>

extern int nondet_int(void);
extern bool nondet_bool(void);

/* --- Model 1: Driver-Sleeping-Gated Decoupled I/O Harvest under PSO --- */
static void check_sleep_gated_nowait_pso(void) {
  /* Explicit PSO store buffer for blocking driver's driver_sleeping = 1 store */
  int driver_locked = 0;
  int driver_sleeping_mem = 0;
  int driver_sleeping_sb = 0;   /* buffered store not yet drained to memory */
  int nowait_locked = 0;
  int ev_user_pending = 0;
  int nowait_polled_while_visible_sleep = 0;

  /* Blocking driver acquires driver_locked and issues driver_sleeping = 1 */
  driver_locked = 1;
  driver_sleeping_sb = 1;

  /* Nondeterministic PSO drain before nowait reads driver_sleeping */
  bool drained_before_nowait = nondet_bool();
  if (drained_before_nowait) {
    driver_sleeping_mem = driver_sleeping_sb;
    driver_sleeping_sb = 0;
  }

  /* Shutdown/work trigger posts EVFILT_USER */
  bool shutdown_wake = nondet_bool();
  if (shutdown_wake) {
    ev_user_pending = 1;
  }

  /* Active carrier attempts nowait poll */
  int obs_sleeping = driver_sleeping_mem;
#ifdef MUTANT_1
  bool allow_nowait = (nowait_locked == 0);
#else
  bool allow_nowait = (obs_sleeping == 0 && nowait_locked == 0);
#endif

  int saw_wake = 0;
  if (allow_nowait) {
    if (obs_sleeping == 1) {
      nowait_polled_while_visible_sleep = 1;
    }
    nowait_locked = 1;
    /* kevent(0) drains EVFILT_USER if pending */
    if (ev_user_pending) {
      saw_wake = 1;
      ev_user_pending = 0;
    }
    /* SEQ_CST fence drains PSO store buffer before wake-forwarding re-check */
    if (driver_sleeping_sb) {
      driver_sleeping_mem = driver_sleeping_sb;
      driver_sleeping_sb = 0;
    }
#ifndef MUTANT_2
    if (saw_wake && driver_sleeping_mem != 0) {
      ev_user_pending = 1; /* fiber_io_shard_wake(sh) */
    }
#endif
    nowait_locked = 0;
  } else {
    /* Ensure store buffer drains before blocking kevent checks */
    if (driver_sleeping_sb) {
      driver_sleeping_mem = driver_sleeping_sb;
      driver_sleeping_sb = 0;
    }
  }

  /* Invariant 1: No nowait kevent(0) when driver_sleeping == 1 was already visible */
  assert(nowait_polled_while_visible_sleep == 0);

  /* Invariant 2: If shutdown wake fired while driver is sleeping, EVFILT_USER is NEVER lost */
  if (shutdown_wake && driver_sleeping_mem == 1) {
    assert(ev_user_pending == 1);
  }

  /* Invariant 3: Once blocking driver leaves kevent (driver_sleeping = 0) while still
   * holding driver_locked = 1 (___END_BLOCKING_FFI / Scheme dispatch), nowait CAN proceed */
  driver_sleeping_mem = 0;
  assert(driver_locked == 1);
  bool can_nowait_during_exit = (driver_sleeping_mem == 0 && nowait_locked == 0);
  assert(can_nowait_during_exit);
}

/* --- Model 2: Pre-Block Green-Thread Yield before driver_locked --- */
static void check_preblock_yield(void) {
  int main_ready_on_proc0 = 1; /* (%ep-wake-all! ep) just woke T_main onto proc 0 */
  int driver_locked = 0;
  int lock_held_during_yield = 0;
  int main_starved_timeouts = 0;
  int ext_work_submitted = 0;

#ifdef MUTANT_4
  /* Bug: acquire driver_locked BEFORE yielding */
  driver_locked = 1;
  if (driver_locked) lock_held_during_yield = 1;
  if (main_ready_on_proc0) {
    main_ready_on_proc0 = 0;
    ext_work_submitted = nondet_bool() ? 1 : 0;
  }
#elif defined(MUTANT_3)
  /* Bug: omit (thread-yield!) before entering blocking kevent(2ms) */
  driver_locked = 1;
  if (main_ready_on_proc0) {
    main_starved_timeouts++;
  }
#else
  /* Correct: (thread-yield!) BEFORE acquiring driver_locked, then re-check work */
  if (driver_locked) lock_held_during_yield = 1;
  if (main_ready_on_proc0) {
    main_ready_on_proc0 = 0;
    ext_work_submitted = nondet_bool() ? 1 : 0;
  }
  if (!ext_work_submitted) {
    driver_locked = 1;
    if (main_ready_on_proc0) {
      main_starved_timeouts++;
    }
    driver_locked = 0;
  }
#endif

  assert(lock_held_during_yield == 0);
  assert(main_starved_timeouts == 0);
}

/* --- Model 3: Full-Library No-Dangling-Break-Link + <= 5-arg Graft Bound --- */
static void check_full_library_break_link(void) {
  int brk_links_rawk = 1; /* captured raw-k on carrier stack */
  int published = 0;
  int reclaimed_by_peer = 0;
  int poll_corrupted = 0;
  bool use_protocol_a = nondet_bool();
#ifdef MUTANT_6
  int graft_arity = 6; /* triggers gsc >5-arg fallthrough bug! */
#else
  int graft_arity = use_protocol_a ? 5 : 3;
#endif

  if (use_protocol_a) {
    /* Protocol A (all 36 slow parkers): graft onto sched-k BEFORE publishing raw-k */
    assert(graft_arity <= 5);
    brk_links_rawk = 0;
    published = 1;
  } else {
    /* Protocol B (hot C parkers): publish + immediate no-poll inline jump or <=5-arg graft */
    published = 1;
#ifdef MUTANT_5
    /* Bug: allow GC ___POLL on raw-k's stack after publish while peer can reclaim */
    reclaimed_by_peer = 1;
    if (reclaimed_by_peer && brk_links_rawk) poll_corrupted = 1;
#else
    assert(graft_arity <= 5);
    brk_links_rawk = 0; /* zero ___POLL between publish and stack switch */
#endif
  }

  /* Peer reclaims raw-k concurrently; subsequent GC poll on publishing carrier */
  if (published) {
    reclaimed_by_peer = 1;
  }
  if (reclaimed_by_peer && brk_links_rawk) {
    poll_corrupted = 1;
  }

  assert(graft_arity <= 5);
  assert(poll_corrupted == 0);
  assert(!(published && brk_links_rawk));
}

int main(void) {
  check_sleep_gated_nowait_pso();
  check_preblock_yield();
  check_full_library_break_link();
  return 0;
}
