/*
 *
 * CBMC C-level harness + 6 negative mutants for native (gambit effect) direct
 * scoped handler/capability entry, same-msection-anchored / non-destructive
 * tail-resume (zero raw_live_spans 1->0->1 memset thrash & zero
 * %st-rewind-frame mature write barrier), and direct macro-denv-set top-level
 * tail-resumptive handler entry.
 *
 * Negative mutants (all 6 must fail with rc=10):
 *   -DMUTANT_DESTRUCTIVE_RECLAIM_ON_EFFECT_HANDLER (reproduces 32 KiB memset thrash)
 *   -DMUTANT_TAIL_RESUME_SKIP_DENV_LOCAL_CHECK     (ignores parameterize inside clause)
 *   -DMUTANT_TAIL_RESUME_SKIP_BREAK_CHECK          (tail-resumes in non-tail position)
 *   -DMUTANT_TAIL_HANDLER_SKIP_DENV_RESTORE        (leaks cleanup-eh denv on exit)
 *   -DMUTANT_TAIL_HANDLER_SKIP_CONTINUABLE_RESTORE (loses tail handler on continuable exc)
 *   -DMUTANT_SCOPED_HANDLER_OVERWRITE_CACHE        (breaks parameter cache coherency)
 */

#include <assert.h>
#include <stdbool.h>
#include <stdint.h>

extern int nondet_int(void);
extern bool nondet_bool(void);

enum { DENV_OUTER = 0, DENV_TRAMP = 1, DENV_TAIL_CLEANUP = 2, DENV_PARAM = 3 };

static int thread_denv = DENV_OUTER;
static int local_param_ver = 1;
static int cache_param_ver = 1;
static int raw_live_spans = 0;

static bool deep_active = false;
static int deep_saved_denv = DENV_OUTER;
static bool in_handler_clause = false;
static bool in_exact_tail_pos = false;
static bool ec_live = false;
static int ec_sub_k_denv = DENV_OUTER;
static int ec_sub_k_local_ver = 1;

static bool tail_active = false;
static int tail_saved_denv = DENV_OUTER;
static bool tail_handler_pushed = false;

static int denv_mismatch = 0;
static int memset_thrashes = 0;
static int unsafe_tail_resumes = 0;
static int lost_continuable_handler = 0;

static void enter_scoped_deep_handler(void) {
  if (deep_active || tail_active || in_handler_clause) return;
  deep_active = true;
  deep_saved_denv = thread_denv;
  thread_denv = DENV_TRAMP;
#ifdef MUTANT_SCOPED_HANDLER_OVERWRITE_CACHE
  cache_param_ver = 999;
#endif
  raw_live_spans++;
  ec_live = false;
}

static void perform_suspend(bool exact_tail, bool clause_param) {
  if (!deep_active || in_handler_clause || ec_live) return;
  in_handler_clause = true;
  in_exact_tail_pos = exact_tail;
  ec_live = true;
  ec_sub_k_denv = thread_denv;
  ec_sub_k_local_ver = local_param_ver;
  raw_live_spans++;
  if (clause_param) {
    thread_denv = DENV_PARAM;
    local_param_ver++;
    cache_param_ver++;
  } else {
    thread_denv = deep_saved_denv;
  }
}

static void resume_effect(void) {
  if (!deep_active || !in_handler_clause || !ec_live) return;
#ifdef MUTANT_TAIL_RESUME_SKIP_DENV_LOCAL_CHECK
  bool denv_compat = true;
#else
  bool denv_compat = (local_param_ver == ec_sub_k_local_ver);
#endif
#ifdef MUTANT_TAIL_RESUME_SKIP_BREAK_CHECK
  bool break_ok = true;
#else
  bool break_ok = in_exact_tail_pos;
#endif
  bool direct_tail = break_ok && denv_compat;
  if (direct_tail) {
    if (!in_exact_tail_pos || local_param_ver != ec_sub_k_local_ver) {
      unsafe_tail_resumes++;
    }
    thread_denv = ec_sub_k_denv;
#ifdef MUTANT_DESTRUCTIVE_RECLAIM_ON_EFFECT_HANDLER
    if (raw_live_spans == 1) memset_thrashes++;
    if (raw_live_spans > 0) raw_live_spans--;
#endif
  } else {
    /* Non-tail rebase onto caller local_param_ver while preserving tramp */
    thread_denv = DENV_TRAMP;
    raw_live_spans++;
  }
  ec_live = false;
  in_handler_clause = false;
  in_exact_tail_pos = false;
}

static void exit_deep_handler(void) {
  if (!deep_active || in_handler_clause) return;
#ifdef MUTANT_DESTRUCTIVE_RECLAIM_ON_EFFECT_HANDLER
  if (raw_live_spans == 1) memset_thrashes++;
  if (raw_live_spans > 0) raw_live_spans--;
#endif
  thread_denv = deep_saved_denv;
  if (thread_denv != DENV_OUTER) denv_mismatch++;
  deep_active = false;
  ec_live = false;
}

static void enter_tail_handler_direct(void) {
  if (deep_active || tail_active || in_handler_clause) return;
  tail_active = true;
  tail_saved_denv = thread_denv;
  tail_handler_pushed = true;
  thread_denv = DENV_TAIL_CLEANUP;
}

static void continuable_exc_in_tail(void) {
  if (!tail_active || !tail_handler_pushed) return;
  /* cleanup-eh pops during cur-eh, then restores on return */
  tail_handler_pushed = false;
#ifndef MUTANT_TAIL_HANDLER_SKIP_CONTINUABLE_RESTORE
  tail_handler_pushed = true;
#endif
  if (!tail_handler_pushed) lost_continuable_handler++;
}

static void exit_tail_handler_direct(void) {
  if (!tail_active) return;
#ifndef MUTANT_TAIL_HANDLER_SKIP_DENV_RESTORE
  thread_denv = tail_saved_denv;
#endif
  if (thread_denv != DENV_OUTER) denv_mismatch++;
  tail_active = false;
  tail_handler_pushed = false;
}

int main(void) {
  for (int step = 0; step < 6; step++) {
    int op = nondet_int();
    if (op == 0) {
      raw_live_spans = 0; /* Minor GC evacuates active stack msection */
    } else if (op == 1) {
      enter_scoped_deep_handler();
    } else if (op == 2) {
      perform_suspend(nondet_bool(), nondet_bool());
    } else if (op == 3) {
      resume_effect();
    } else if (op == 4) {
      exit_deep_handler();
    } else if (op == 5) {
      enter_tail_handler_direct();
    } else if (op == 6) {
      continuable_exc_in_tail();
    } else if (op == 7) {
      exit_tail_handler_direct();
    }

    assert(denv_mismatch == 0);
    assert(memset_thrashes == 0);
    assert(unsafe_tail_resumes == 0);
    assert(lost_continuable_handler == 0);
    assert(cache_param_ver == local_param_ver);
    if (!deep_active && !tail_active) {
      assert(thread_denv == DENV_OUTER);
    }
    if (!tail_active) {
      assert(!tail_handler_pushed);
    }
  }
  return 0;
}
