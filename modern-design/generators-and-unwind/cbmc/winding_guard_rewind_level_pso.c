/*
 * Phase C56 CBMC (--mm pso) Verification Harness:
 * 1. Non-Composable & Composable Winding Guard Routing & Zero-Leak Gating
 *    (`srfi/226/cont.scm`, `srfi/226/unwind.scm`, `effect/resume.scm`):
 *    - Target before-thunk raise routes to RESUMER_CATCHER (never ORIG_CATCHER)
 *    - Caller after-thunk raise when target sub_lvl == 0 leaks 0 frames on st.mc
 * 2. Level-Bounded Fault-Safe `%tc-rewind-escape` Tracking
 *    (`effect/handler.scm`, `effect/generator.scm`, `srfi/226/prompt.scm`,
 *     `srfi/226/unwind.scm`, `fiber/spawn.scm`, `fiber/nursery.scm`, `parallel/future.scm`):
 *    - Inner after-thunk (cur_after_lvl >= esc_lvl) sees suspending == 1
 *    - Outer guard (cur_after_lvl < esc_lvl) sees suspending == 0 even if inner after raised
 *    - Prompt return / unwind / future entry resets rewind_esc to -1 (inactive)
 *
 * Negative Mutants (must ALL fail verification):
 *   -DMUTANT_NONCOMP_NO_WINDING_GUARD
 *   -DMUTANT_GFRAME_WITHOUT_BEFORE_CHECK
 *   -DMUTANT_REWIND_BOOL_NO_LEVEL_NO_RESET
 *   -DMUTANT_REWIND_STRICT_GT_LEVEL
 */

#include <assert.h>
#include <stdint.h>

extern void __CPROVER_atomic_begin(void);
extern void __CPROVER_atomic_end(void);
extern void __CPROVER_fence(const char *kind, ...);
extern int nondet_int(void);

#define ORIG_CATCHER    1
#define RESUMER_CATCHER 2

static void seq_fence(void) {
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence",
                  "WWcumul", "RRcumul", "RWcumul", "WRcumul");
}

static int dw_has_before(int cur_lvl, int sub_lvl, int sub_is_ancestor) {
  if (sub_lvl == 0) return 0;
  if (cur_lvl < sub_lvl) return 1;
  return !sub_is_ancestor;
}

static int is_rewind_suspending(int re_lvl, int cur_after_lvl) {
  if (re_lvl < 0) return 0;
#ifdef MUTANT_REWIND_BOOL_NO_LEVEL_NO_RESET
  /* BUG: unreset boolean ignores dynwind level! */
  (void)cur_after_lvl;
  return 1;
#elif defined(MUTANT_REWIND_STRICT_GT_LEVEL)
  /* BUG: strict > instead of >= fails for guard at esc_lvl + 1 (after runs at esc_lvl)! */
  return cur_after_lvl > re_lvl;
#else
  return cur_after_lvl >= re_lvl;
#endif
}

static int verify_winding_and_rewind(int scenario) {
  /* Scenario 0: P1/P10 — non-composable / call/1cc invoke (cur_lvl=0, sub_lvl=1),
   * target before-thunk raises -> MUST route to RESUMER_CATCHER with 0 leaked frames. */
  if (scenario == 0) {
    int need_g = dw_has_before(0, 1, 0);
    int pushed_g;
#ifdef MUTANT_NONCOMP_NO_WINDING_GUARD
    pushed_g = 0; /* BUG: %commit-noncomp-and-return! omits winding guard! */
#else
    pushed_g = need_g;
#endif
    int catcher = pushed_g ? RESUMER_CATCHER : ORIG_CATCHER;
    int mc_after = 0; /* popped by trampoline */
    assert(catcher == RESUMER_CATCHER);
    assert(mc_after == 0);
    return 1;
  }

  /* Scenario 1: P6b — composable replay (cur_lvl=1, sub_lvl=0),
   * caller after-thunk raises to bare catcher -> MUST NOT leak gframe on st.mc! */
  if (scenario == 1) {
    int need_g = dw_has_before(1, 0, 1);
    int pushed_g;
#ifdef MUTANT_GFRAME_WITHOUT_BEFORE_CHECK
    pushed_g = 1; /* BUG: pushes gframe unconditionally even when sub_lvl == 0! */
#else
    pushed_g = need_g;
#endif
    /* Bare catcher does NOT pop gframe if pushed_g == 1 -> leaks onto st.mc! */
    int mc_after = pushed_g ? 1 : 0;
    assert(mc_after == 0);
    return 1;
  }

  /* Scenario 2: P9 / P9b — perform winding toward esc_lvl = 1, inner guard at lvl 2,
   * outer future at lvl 1. Inner after raises, then outer future escapes + prompt returns. */
  int re_lvl = 1; /* perform set rewind_escape = esc_lvl (1) */

  /* 2a. Inner guard at lvl 2 runs after-thunk at cur_after_lvl = 1 -> MUST see suspending */
  int inner_susp = is_rewind_suspending(re_lvl, 1);
  assert(inner_susp == 1);

  /* 2b. Outer future at lvl 1 escapes via raw call/cc -> after-thunk runs at cur_after_lvl = 0.
   * Even BEFORE prompt return clears re_lvl, level check MUST yield suspending == 0! */
  int outer_susp = is_rewind_suspending(re_lvl, 0);
  int outer_future_aborted = !outer_susp;
  assert(outer_future_aborted == 1);

  /* 2c. Prompt return resets re_lvl = -1 (unless mutant omits reset) */
#ifndef MUTANT_REWIND_BOOL_NO_LEVEL_NO_RESET
  re_lvl = -1;
#endif
  /* Subsequent future at lvl 2 escaping at cur_after_lvl = 1 MUST NOT see suspending! */
  int post_return_susp = is_rewind_suspending(re_lvl, 1);
  assert(post_return_susp == 0);
  return 1;
}

static int t1_ok = 0;
static int t1_done = 0;

static void async_worker(void) {
  int ok = verify_winding_and_rewind(0) &&
           verify_winding_and_rewind(1) &&
           verify_winding_and_rewind(2);
  seq_fence();
  __CPROVER_atomic_begin();
  t1_ok = ok;
  t1_done = 1;
  __CPROVER_atomic_end();
}

int main(void) {
  t1_ok = 0;
  t1_done = 0;
  seq_fence();

__CPROVER_ASYNC_1:
  async_worker();

  int s = nondet_int();
  int ok0 = verify_winding_and_rewind((s == 0) ? 0 : ((s == 1) ? 1 : 2));
  assert(ok0 == 1);

  int d1;
  __CPROVER_atomic_begin();
  d1 = t1_done;
  __CPROVER_atomic_end();
  __CPROVER_assume(d1 == 1);
  seq_fence();

  assert(t1_ok == 1);
  return 0;
}
