/*
 * Phase C55 CBMC (--mm pso) Verification Harness:
 * 1. Future Single-Execution Re-Entry Guard & Non-Local-Escape Isolation (`parallel/future.scm`):
 *    - Raw call/cc, call/1cc, or abort escape -> dynamic-wind after sets FUT_ABORTED (never wedged)
 *    - Outer suspending perform (`rewind_escape == SUSPENDING`) -> stays resumable, completes once
 *    - Second replay (composable / resume-multishot / raw call/cc) -> blocked by before-thunk done_box
 * 2. Work-Stealing Pool seq_cst Dekker Park/Wake Protocol (`parallel/pool.scm`):
 *    - Producer (deque_push + seq_fence + load_seq(sleepers)) vs
 *      Worker (add_seq(sleepers, 1) + seq_fence + load_seq(deque_work)) under --mm pso
 *    - Proves zero lost wakeups!
 *
 * Negative Mutants (must ALL fail verification):
 *   -DMUTANT_FUTURE_NO_AFTER_ABORT
 *   -DMUTANT_FUTURE_ABORT_ON_SUSPEND
 *   -DMUTANT_FUTURE_NO_REENTRY_GUARD
 *   -DMUTANT_POOL_DEKKER_NO_FENCE
 */

#include <assert.h>
#include <stdint.h>

extern void __CPROVER_atomic_begin(void);
extern void __CPROVER_atomic_end(void);
extern void __CPROVER_fence(const char *kind, ...);

#define FUT_PENDING   0
#define FUT_RUNNING   1
#define FUT_SUSPENDED 2
#define FUT_OK        3
#define FUT_ABORTED   4

static void seq_fence(void) {
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence",
                  "WWcumul", "RRcumul", "RWcumul", "WRcumul");
}

static int run_future_scenario(int mode) {
  /* mode:
   *   0 = normal completion + attempted raw call/cc re-entry
   *   1 = outer suspending perform + single resume + attempted 2nd multishot replay
   *   2 = raw call/cc non-local escape (no SRFI-226 prompt) + attempted re-entry
   */
  int f_state = FUT_RUNNING;
  int done_box = 0;
  int completions = 0;

  if (mode == 0) {
    /* Normal finish */
    done_box = 1;
    f_state = FUT_OK;
    completions++;

    /* Attempted raw call/cc re-entry after completion */
#ifdef MUTANT_FUTURE_NO_REENTRY_GUARD
    completions++;
#else
    if (!done_box) completions++;
#endif
    assert(f_state == FUT_OK);
  } else if (mode == 1) {
    /* Outer suspending perform sets rewind_escape = 1 (suspending) */
    int rewind_suspending = 1;
#ifdef MUTANT_FUTURE_ABORT_ON_SUSPEND
    /* BUG: after-thunk ignores rewind_suspending and prematurely aborts future! */
    done_box = 1;
    f_state = FUT_ABORTED;
#else
    if (!done_box && !rewind_suspending) {
      done_box = 1;
      f_state = FUT_ABORTED;
    } else {
      f_state = FUT_SUSPENDED;
    }
#endif
    /* First resume re-enters via before-thunk */
    assert(!done_box);
    f_state = FUT_RUNNING;
    done_box = 1;
    f_state = FUT_OK;
    completions++;

    /* Second multishot replay hits before-thunk */
#ifdef MUTANT_FUTURE_NO_REENTRY_GUARD
    completions++;
#else
    if (!done_box) completions++;
#endif
    assert(f_state == FUT_OK);
  } else {
    /* mode == 2: raw call/cc non-local escape (rewind_suspending == 0) */
    int rewind_suspending = 0;
#ifdef MUTANT_FUTURE_NO_AFTER_ABORT
    /* BUG: missing dynamic-wind after-thunk -> future stays WEDGED in FUT_RUNNING! */
    (void)rewind_suspending;
#else
    if (!done_box && !rewind_suspending) {
      done_box = 1;
      f_state = FUT_ABORTED;
    }
#endif
    assert(f_state == FUT_ABORTED);
  }

  assert(completions <= 1);
  assert(done_box == 1);
  assert(f_state == FUT_OK || f_state == FUT_ABORTED);
  return 1;
}

static int pool_deque_work = 0;
static int pool_sleepers = 0;
static int prod_saw_sleeper = 0;
static int worker_saw_work = 0;
static int worker_done = 0;

static void pool_worker_dekker_thread(void) {
  __CPROVER_atomic_begin();
  pool_sleepers = 1;
  __CPROVER_atomic_end();
#ifndef MUTANT_POOL_DEKKER_NO_FENCE
  seq_fence();
#endif
  worker_saw_work = pool_deque_work;
  seq_fence();
  __CPROVER_atomic_begin();
  worker_done = 1;
  __CPROVER_atomic_end();
}

int main(void) {
  assert(run_future_scenario(0) == 1);
  assert(run_future_scenario(1) == 1);
  assert(run_future_scenario(2) == 1);

  pool_deque_work = 0;
  pool_sleepers = 0;
  prod_saw_sleeper = 0;
  worker_saw_work = 0;
  worker_done = 0;
  seq_fence();

__CPROVER_ASYNC_1:
  pool_worker_dekker_thread();

  pool_deque_work = 1;
#ifndef MUTANT_POOL_DEKKER_NO_FENCE
  seq_fence();
#endif
  prod_saw_sleeper = pool_sleepers;

  int wd;
  __CPROVER_atomic_begin();
  wd = worker_done;
  __CPROVER_atomic_end();
  __CPROVER_assume(wd == 1);
  seq_fence();

  assert(prod_saw_sleeper == 1 || worker_saw_work == 1);
  return 0;
}
