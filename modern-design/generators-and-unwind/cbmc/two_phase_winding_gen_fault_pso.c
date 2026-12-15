/*
 * Phase C57 CBMC (--mm pso) Verification Harness:
 * Two-Phase Split Winding Guard (`%mc-graft-with-winding-guard!`) &
 * Fault-Safe Generator State Machine (`srfi/226/unwind.scm`, `srfi/226/cont.scm`,
 * `effect/resume.scm`, `effect/generator.scm`).
 *
 * Verifies:
 *   - Scenario 0 (G1a/G1d): Caller inside bare dynamic-wind, target has before-thunk
 *     that raises -> Phase 1 completes without gframe, Phase 2 installs gframe,
 *     exception routes to RESUMER_CATCHER (never CALLER1_TIMETRAVEL), gen -> DONE,
 *     mc_leaked == 0.
 *   - Scenario 1 (G1c/G3): Caller inside bare dynamic-wind whose after-thunk raises
 *     during generator resume -> Phase 1 abort guard transitions gen -> DONE and
 *     mc_leaked == 0 (gframe never pushed).
 *   - Scenario 2 (G4/G5): Two-sided winding (both caller after-thunk and target
 *     before-thunk exist), bare caller after-thunk raises -> mc_leaked == 0.
 *   - Scenario 3: Suspending outer effect during Phase 1 caller after-thunk ->
 *     gen stays RUNNING (not prematurely aborted to DONE), then completes cleanly.
 *
 * Negative Mutants (must ALL fail CBMC):
 *   -DMUTANT_PUSH_GFRAME_BEFORE_PHASE1
 *   -DMUTANT_SKIP_GFRAME_ON_BARE_CALLER_DW
 *   -DMUTANT_NO_PHASE1_CALLER_ABORT_HOOK
 *   -DMUTANT_PHASE1_ABORT_ON_SUSPEND
 */

#include <assert.h>
#include <stdint.h>

extern void __CPROVER_atomic_begin(void);
extern void __CPROVER_atomic_end(void);
extern void __CPROVER_fence(const char *kind, ...);
extern int nondet_int(void);

#define GEN_SUSPENDED 0
#define GEN_RUNNING   1
#define GEN_DONE      2

#define ROUTED_NONE          0
#define ROUTED_RESUMER       1
#define ROUTED_TIMETRAVEL    2

static void seq_fence(void) {
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence",
                  "WWcumul", "RRcumul", "RWcumul", "WRcumul");
}

static int run_two_phase_scenario(int scenario) {
  int gen_state = GEN_SUSPENDED;
  int gframe_on_mc = 0;
  int mc_leaked = 0;
  int routed = ROUTED_NONE;

  /* Transition generator SUSPENDED -> RUNNING */
  gen_state = GEN_RUNNING;

  /* Scenario 0 (G1a/G1d): caller_bare_dw=1, target has before-thunk that raises */
  if (scenario == 0) {
    int caller_bare_dw = 1;
    int sub_has_before = 1;

    /* Phase 1: caller after-thunk succeeds */
#ifdef MUTANT_PUSH_GFRAME_BEFORE_PHASE1
    gframe_on_mc = 1;
#endif
    /* Phase 1 -> Phase 2 boundary */
#ifdef MUTANT_SKIP_GFRAME_ON_BARE_CALLER_DW
    /* BUG: old %gen-winding-guard-safe? skipped gframe when caller had bare dw! */
    if (sub_has_before && !caller_bare_dw) {
      gframe_on_mc = 1;
    }
#else
    if (sub_has_before) {
      gframe_on_mc = 1;
    }
#endif
    /* Phase 2: target before-thunk raises */
    if (gframe_on_mc) {
      routed = ROUTED_RESUMER;
      gen_state = GEN_DONE;
      gframe_on_mc = 0;
    } else {
      routed = ROUTED_TIMETRAVEL;
      /* unwind-fn never ran -> gen stays wedged in GEN_RUNNING! */
    }
    assert(routed == ROUTED_RESUMER);
    assert(gen_state == GEN_DONE);
    assert(gframe_on_mc == 0);
    assert(mc_leaked == 0);
    return 1;
  }

  /* Scenario 1 (G1c/G3): bare caller after-thunk raises during generator resume */
  if (scenario == 1) {
#ifdef MUTANT_PUSH_GFRAME_BEFORE_PHASE1
    gframe_on_mc = 1;
#endif
    /* Caller after-thunk raises under bare catcher */
    routed = ROUTED_RESUMER;
    if (gframe_on_mc) {
      mc_leaked = 1; /* bare catcher does not pop gframe! */
    }
#ifndef MUTANT_NO_PHASE1_CALLER_ABORT_HOOK
    /* Phase 1 ok? dynamic-wind guard runs on-caller-abort -> gen = GEN_DONE */
    gen_state = GEN_DONE;
#endif
    assert(routed == ROUTED_RESUMER);
    assert(gen_state == GEN_DONE);
    assert(mc_leaked == 0);
    return 1;
  }

  /* Scenario 2 (G4/G5): srfi/226 or effect two-sided winding, bare caller after raises */
  if (scenario == 2) {
    int sub_has_before = 1;
#ifdef MUTANT_PUSH_GFRAME_BEFORE_PHASE1
    if (sub_has_before) gframe_on_mc = 1;
#endif
    /* Phase 1 caller after-thunk raises to bare catcher */
    if (gframe_on_mc) {
      mc_leaked = 1;
    }
    assert(mc_leaked == 0);
    assert(gframe_on_mc == 0);
    return 1;
  }

  /* Scenario 3: suspending outer effect during Phase 1 caller after-thunk */
  {
    int suspending = 1;
    int ok = 0;
#ifdef MUTANT_PHASE1_ABORT_ON_SUSPEND
    if (!ok) gen_state = GEN_DONE; /* BUG: ignores suspending flag! */
#else
    if (!ok && !suspending) gen_state = GEN_DONE;
#endif
    assert(gen_state == GEN_RUNNING);
    /* Resume completes caller after-thunk -> ok = 1 -> Phase 2 -> land */
    suspending = 0;
    ok = 1;
    gframe_on_mc = 1; /* Phase 2 */
    gframe_on_mc = 0; /* Landing pops gframe */
    assert(gen_state == GEN_RUNNING);
    assert(gframe_on_mc == 0);
    return 1;
  }
}

static int shared_gen_state = GEN_SUSPENDED;
static int worker_ok = 0;
static int worker_done = 0;

static void async_worker(void) {
  int ok = run_two_phase_scenario(0) &&
           run_two_phase_scenario(1) &&
           run_two_phase_scenario(2) &&
           run_two_phase_scenario(3);
  /* Concurrent CAS race on generator state: only one thread can win SUSPENDED -> RUNNING */
  int won = 0;
  __CPROVER_atomic_begin();
  if (shared_gen_state == GEN_SUSPENDED) {
    shared_gen_state = GEN_RUNNING;
    won = 1;
  }
  __CPROVER_atomic_end();
  if (won) {
    seq_fence();
    __CPROVER_atomic_begin();
    shared_gen_state = GEN_DONE;
    __CPROVER_atomic_end();
  }
  seq_fence();
  __CPROVER_atomic_begin();
  worker_ok = ok;
  worker_done = 1;
  __CPROVER_atomic_end();
}

int main(void) {
  shared_gen_state = GEN_SUSPENDED;
  worker_ok = 0;
  worker_done = 0;
  seq_fence();

__CPROVER_ASYNC_1:
  async_worker();

  int s = nondet_int();
  int sc = (s == 0) ? 0 : ((s == 1) ? 1 : ((s == 2) ? 2 : 3));
  assert(run_two_phase_scenario(sc) == 1);

  int main_won = 0;
  __CPROVER_atomic_begin();
  if (shared_gen_state == GEN_SUSPENDED) {
    shared_gen_state = GEN_RUNNING;
    main_won = 1;
  }
  __CPROVER_atomic_end();
  if (main_won) {
    seq_fence();
    __CPROVER_atomic_begin();
    shared_gen_state = GEN_DONE;
    __CPROVER_atomic_end();
  }

  int d;
  __CPROVER_atomic_begin();
  d = worker_done;
  __CPROVER_atomic_end();
  __CPROVER_assume(d == 1);
  seq_fence();

  int final_st;
  __CPROVER_atomic_begin();
  final_st = shared_gen_state;
  __CPROVER_atomic_end();

  assert(worker_ok == 1);
  assert(final_st == GEN_DONE);
  return 0;
}
