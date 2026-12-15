/*
 * Program P33 (Stage M81 / Phase C134):
 * CBMC C-level harness + 6 negative mutants for native (srfi 226) direct
 * scoped prompt entry, Fast-Path-A-only in-place rewind (prompts & one-shot
 * underflows), pre-reclaim pf[4] clearing/rollback, and single-pass call/1cc
 * non-destructive I4 pre-CAS validation.
 *
 * Negative mutants (all must fail with rc=10):
 *   -DMUTANT_ALLOW_FASTPATH_B_ON_PROMPT   (reproduces P31 composable-replay aliased reclaim)
 *   -DMUTANT_SKIP_DENV_RESTORE_ON_REWIND  (forgets old-denv restore on in-place rewind)
 *   -DMUTANT_SKIP_PF_CLEAR_BEFORE_RECLAIM (leaves dangling mature pf[4] into reclaimed span)
 *   -DMUTANT_SKIP_PF_RESTORE_ON_DECLINE   (loses escape-k when reclaim declines)
 *   -DMUTANT_ALLOW_REWIND_ON_FROZEN_PROMPT(reclaims frozen prompt frame)
 *   -DMUTANT_NONCOMP_SKIP_PRECAS_PROMPT_CHECK (burns live one-shot cell when prompt inactive)
 *
 * Note: The final P33 runtime landing restricts destructive reclaim strictly to
 * (not h) frames and takes the non-destructive ##continuation-return fallback on
 * SRFI-226 prompts/underflows to avoid raw_live_spans 1->0->1 32 KiB memset.
 */

#include <assert.h>
#include <stdbool.h>
#include <stdint.h>

extern int nondet_int(void);
extern bool nondet_bool(void);

enum { H_DEFAULT = 1, H_UNDERFLOW = 2, H_FROZEN = 3 };
enum { CELL_NONE = 0, CELL_LIVE = 1, CELL_CONSUMED = 2, CELL_PROMOTED = 3 };

static int stack_break = 1000;
static bool satb_active = false;
static int thread_denv = 0; /* 0 = old-denv, 1 = tdenv */
static int local_param_ver = 1;
static int cache_param_ver = 1;

static bool prompt_active = false;
static int prompt_handler = H_FROZEN;
static int prompt_top = 0;
static int prompt_brk_at_cap = 0;
static int prompt_saved_denv = 0;
static int pf_escape_k = 0; /* 0 = #f, >0 = live escape-k id */
static bool inner_captured_below = false;

static int cell_state = CELL_NONE;
static bool cell_target_active = false;

static int aliased_reclaims = 0;
static int dangling_dirty_card_pf = 0;
static int lost_escape_k = 0;
static int denv_mismatch = 0;
static int burned_cell_on_error = 0;

static void enter_direct_scoped_prompt(int handler_kind) {
  if (prompt_active || stack_break < 100) return;
  prompt_active = true;
  prompt_handler = handler_kind;
  prompt_top = stack_break;
  prompt_brk_at_cap = stack_break - 10;
  stack_break -= 10;
  prompt_saved_denv = thread_denv;
  pf_escape_k = prompt_top;
  inner_captured_below = false;
  if (handler_kind == H_DEFAULT) {
    /* Install tdenv: identical local_param_ver, zero cache1/2/3 writes */
    thread_denv = 1;
  }
  cell_target_active = true;
}

static void inner_capture(bool targets_prompt, bool is_oneshot) {
  if (!prompt_active || stack_break < 50) return;
  if (targets_prompt) {
    prompt_handler = H_FROZEN;
    cell_state = is_oneshot ? CELL_LIVE : CELL_PROMOTED;
  }
  /* Because %mc-return-vals sits below prompt_brk_at_cap, ANY inner SRFI-226
     or raw call/cc capture strictly lowers stack_break below prompt_brk_at_cap! */
  stack_break -= 10;
  inner_captured_below = true;
}

static void prompt_return(bool reclaim_accepts) {
  if (!prompt_active) return;
  int ek = pf_escape_k;
#ifdef MUTANT_ALLOW_REWIND_ON_FROZEN_PROMPT
  bool handler_ok = true;
#else
  bool handler_ok = (prompt_handler == H_DEFAULT || prompt_handler == H_UNDERFLOW);
#endif
#ifdef MUTANT_ALLOW_FASTPATH_B_ON_PROMPT
  bool break_ok = true;
#else
  bool break_ok = (stack_break == prompt_brk_at_cap);
#endif
  bool try_inplace = handler_ok && !satb_active && break_ok;

  if (try_inplace) {
#ifndef MUTANT_SKIP_PF_CLEAR_BEFORE_RECLAIM
    pf_escape_k = 0;
#endif
    if (reclaim_accepts) {
      if (pf_escape_k != 0) dangling_dirty_card_pf++;
      if (inner_captured_below || prompt_handler == H_FROZEN) aliased_reclaims++;
      stack_break = prompt_top;
#ifndef MUTANT_SKIP_DENV_RESTORE_ON_REWIND
      thread_denv = prompt_saved_denv;
#endif
    } else {
#ifndef MUTANT_SKIP_PF_RESTORE_ON_DECLINE
      pf_escape_k = ek;
#endif
      if (pf_escape_k != ek) lost_escape_k++;
      /* Fallback ##continuation-return restores prompt_saved_denv */
      thread_denv = prompt_saved_denv;
    }
  } else {
    thread_denv = prompt_saved_denv;
  }

  if (thread_denv != prompt_saved_denv) denv_mismatch++;
  prompt_active = false;
  inner_captured_below = false;
  cell_target_active = false;
}

static void single_pass_call1cc_invoke(void) {
  if (cell_state != CELL_LIVE) return;
#ifdef MUTANT_NONCOMP_SKIP_PRECAS_PROMPT_CHECK
  cell_state = CELL_CONSUMED;
  if (!cell_target_active) {
    burned_cell_on_error++;
  }
#else
  if (!cell_target_active) {
    /* Non-destructive I4 pre-CAS validation: cell remains LIVE */
    return;
  }
  cell_state = CELL_CONSUMED;
#endif
}

int main(void) {
  for (int step = 0; step < 5; step++) {
    int op = nondet_int();
    if (op == 0) {
      satb_active = !satb_active;
    } else if (op == 1) {
      int hk = nondet_int();
      if (hk == H_DEFAULT || hk == H_UNDERFLOW || hk == H_FROZEN) {
        enter_direct_scoped_prompt(hk);
      }
    } else if (op == 2) {
      inner_capture(nondet_bool(), nondet_bool());
    } else if (op == 3) {
      prompt_return(nondet_bool());
    } else if (op == 4) {
      single_pass_call1cc_invoke();
    }

    assert(aliased_reclaims == 0);
    assert(dangling_dirty_card_pf == 0);
    assert(lost_escape_k == 0);
    assert(denv_mismatch == 0);
    assert(cache_param_ver == local_param_ver);
    assert(burned_cell_on_error == 0);
    assert(prompt_active || thread_denv == 0);
  }
  return 0;
}
