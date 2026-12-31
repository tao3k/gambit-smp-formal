/*
 * Red-Team CBMC PSO Harness for SRFI-226 One-Shot Composable Continuation
 * Underflow Reclamation and Poisoned-Break Chain Unwinding (`lib/mem.c`):
 *   - `___try_return_oneshot_underflow_cont`: reclaims private `'underflow`
 *     `caller-k` even when `SB_caller.NEXT` was overwritten by
 *     `##continuation-return`, and atomically poisons completed one-shot
 *     `sub-k` (`frame := END_OF_CONT_MARKER`, `denv := outer_sb`).
 *   - `___try_return_oneshot_fiber_cont`: walks verified poisoned dead break
 *     chain `[cur_sb -> next_sb -> ... -> expected_sb]` strictly when
 *     `satb_active == 0` and every intermediate break is poisoned & strictly
 *     monotonic, restoring O(1) stack_break conservation across
 *     `call-with-continuation-prompt` + `call-with-one-shot-composable-continuation`.
 *
 * Positive check:
 *   cbmc --mm pso --bounds-check --pointer-check --unwind 20 \
 *        composable_oneshot_chain_reclaim_pso.c
 *
 * Negative mutants (all 6 must FAIL / rc=10):
 *   -DMUTANT_SKIP_UNPOISONED_SUB
 *   -DMUTANT_UNDERFLOW_IGNORE_INNER_BREAK
 *   -DMUTANT_POISON_PROMOTED_SUB
 *   -DMUTANT_CHAIN_RECLAIM_DURING_SATB
 *   -DMUTANT_SKIP_MONOTONIC_LINK_CHECK
 *   -DMUTANT_SKIP_UNDERFLOW_POISON
 */

#include <assert.h>
#include <stdint.h>
#include <string.h>

#define STACK_CAP 16
#define CONT_ALLOC 1
#define BREAK_SPACE 1
#define CAPTURE_DELTA (CONT_ALLOC + BREAK_SPACE)
#define END_OF_CONT_MARKER (-1)

#define CELL_LIVE     0
#define CELL_CONSUMED 1
#define CELL_PROMOTED 2

typedef struct {
  int frame_top;      /* END_OF_CONT_MARKER if poisoned */
  int cont_start;     /* stack index of continuation header */
  int outer_sb;       /* true enclosing outer break frame */
  int denv_link;      /* stores outer_sb once poisoned */
  int cell_state;     /* CELL_LIVE / CELL_CONSUMED / CELL_PROMOTED */
} ContObj;

static ContObj *g_break_owner[STACK_CAP + 1];
static int g_break_next[STACK_CAP + 1];
static int g_stack_break;
static int g_satb_active;

static void reset_stack(void) {
  memset(g_break_owner, 0, sizeof(g_break_owner));
  memset(g_break_next, -1, sizeof(g_break_next));
  g_stack_break = STACK_CAP - 1;
  g_satb_active = 0;
}

static void capture_cont(ContObj *c, int cell_state) {
  int prev_sb = g_stack_break;
  int top = prev_sb - 1;
  int sb = top - CAPTURE_DELTA;
  assert(sb >= 0 && top <= STACK_CAP);
  c->frame_top = top;
  c->cont_start = top - CONT_ALLOC;
  c->outer_sb = prev_sb;
  c->denv_link = 0;
  c->cell_state = cell_state;
  g_break_owner[sb] = c;
  g_break_next[sb] = top;
  g_stack_break = sb;
}

/* Reclaim private underflow caller-k (allowing dirty SB_caller.NEXT) and
 * atomically poison completed exclusive one-shot sub-k with verified outer_sb. */
static int try_return_oneshot_underflow_cont(ContObj *caller_k, ContObj *sub_k, int *out_top) {
#ifndef MUTANT_CHAIN_RECLAIM_DURING_SATB
  if (g_satb_active != 0)
    return 0;
#endif
  if (caller_k->frame_top == END_OF_CONT_MARKER)
    return 0;
  int top = caller_k->frame_top;
  if (top < CAPTURE_DELTA || top > STACK_CAP)
    return 0;
  if (caller_k->cont_start + CONT_ALLOC != top)
    return 0;
  int expected_sb = top - CAPTURE_DELTA;
#ifndef MUTANT_UNDERFLOW_IGNORE_INNER_BREAK
  if (g_stack_break != expected_sb)
    return 0;
#endif
  if (caller_k->outer_sb <= top || caller_k->outer_sb > STACK_CAP)
    return 0;

  /* Poison caller-k and unwind stack_break to caller_k->outer_sb (SB_sub). */
#ifndef MUTANT_SKIP_UNDERFLOW_POISON
  caller_k->frame_top = END_OF_CONT_MARKER;
#endif
  g_stack_break = caller_k->outer_sb;

  /* Atomically poison exclusively-consumed one-shot sub-k if on current stack. */
  if (sub_k != 0 && sub_k->frame_top != END_OF_CONT_MARKER) {
#ifndef MUTANT_POISON_PROMOTED_SUB
    if (sub_k->cell_state == CELL_CONSUMED)
#endif
    {
      int sub_top = sub_k->frame_top;
      if (sub_top >= CAPTURE_DELTA && sub_top <= STACK_CAP &&
          sub_k->cont_start + CONT_ALLOC == sub_top &&
          sub_k->outer_sb > sub_top && sub_k->outer_sb <= STACK_CAP) {
        sub_k->denv_link = sub_k->outer_sb;
        sub_k->frame_top = END_OF_CONT_MARKER;
      }
    }
  }

  *out_top = top;
  return 1;
}

/* Reclaim fiber/prompt continuation, safely skipping strictly verified
 * poisoned dead one-shot breaks linked via denv_link up to expected_sb. */
static int try_return_oneshot_fiber_cont(ContObj *c, int *out_top) {
#ifndef MUTANT_CHAIN_RECLAIM_DURING_SATB
  if (g_satb_active != 0)
    return 0;
#endif
  if (c->frame_top == END_OF_CONT_MARKER)
    return 0;
  int top = c->frame_top;
  if (top < CAPTURE_DELTA || top > STACK_CAP)
    return 0;
  if (c->cont_start + CONT_ALLOC != top)
    return 0;
  int expected_sb = top - CAPTURE_DELTA;

  int cur_sb = g_stack_break;
  int hops = 0;
  while (cur_sb != expected_sb) {
    if (cur_sb > expected_sb || cur_sb < 0 || hops++ >= 8)
      return 0;
    ContObj *mid = g_break_owner[cur_sb];
    if (mid == 0)
      return 0;
#ifndef MUTANT_SKIP_UNPOISONED_SUB
    if (mid->frame_top != END_OF_CONT_MARKER)
      return 0;
    int next_sb = mid->denv_link;
#else
    int next_sb = (mid->frame_top == END_OF_CONT_MARKER) ? mid->denv_link : mid->outer_sb;
#endif
#ifdef MUTANT_SKIP_MONOTONIC_LINK_CHECK
    if (next_sb == 0)
      return 0;
    assert(next_sb > cur_sb && next_sb <= expected_sb);
#else
    if (next_sb <= cur_sb || next_sb > expected_sb)
      return 0;
#endif
    cur_sb = next_sb;
  }

  if (c->outer_sb <= top || c->outer_sb > STACK_CAP)
    return 0;

  c->frame_top = END_OF_CONT_MARKER;
  g_stack_break = c->outer_sb;
  *out_top = top;
  return 1;
}

int main(void) {
  /* Scenario 1: 4-iteration O(1) zero-leak composable 1cc loop */
  reset_stack();
  int base_sb = g_stack_break;
  for (int i = 0; i < 4; i++) {
    ContObj ek, subk, callerk;
    capture_cont(&ek, CELL_LIVE);
    capture_cont(&subk, CELL_LIVE);

    /* Exclusive one-shot consumption */
    subk.cell_state = CELL_CONSUMED;
    capture_cont(&callerk, CELL_LIVE);
    /* ##continuation-return overwrites SB_caller.NEXT with sub-k's top */
    g_break_next[g_stack_break] = subk.frame_top;

    int out_top = -1;
    assert(try_return_oneshot_underflow_cont(&callerk, &subk, &out_top) == 1);
    assert(out_top == callerk.cont_start + CONT_ALLOC);
    assert(subk.frame_top == END_OF_CONT_MARKER);
    assert(g_stack_break == subk.cont_start - BREAK_SPACE);

    /* Double-reclaim of caller_k MUST fail */
    int saved_sb = g_stack_break;
    g_stack_break = callerk.cont_start - BREAK_SPACE;
    assert(try_return_oneshot_underflow_cont(&callerk, 0, &out_top) == 0);
    g_stack_break = saved_sb;

    /* Prompt return skips poisoned SB_sub and restores exact base_sb! */
    assert(try_return_oneshot_fiber_cont(&ek, &out_top) == 1);
    assert(g_stack_break == base_sb);
  }

  /* Scenario 2: Unconsumed escaped sub-k MUST block prompt chain reclaim */
  reset_stack();
  {
    ContObj ek, subk;
    capture_cont(&ek, CELL_LIVE);
    capture_cont(&subk, CELL_LIVE);
    /* subk is NOT consumed -> NOT poisoned; skipping it would clobber escaped subk */
    int out_top = -1;
    assert(try_return_oneshot_fiber_cont(&ek, &out_top) == 0);
    assert(subk.frame_top != END_OF_CONT_MARKER);
  }

  /* Scenario 3: Live inner capture inside sub-k MUST block underflow reclaim */
  reset_stack();
  {
    ContObj ek, subk, callerk, innerk;
    capture_cont(&ek, CELL_LIVE);
    capture_cont(&subk, CELL_CONSUMED);
    capture_cont(&callerk, CELL_LIVE);
    capture_cont(&innerk, CELL_LIVE);
    int out_top = -1;
    assert(try_return_oneshot_underflow_cont(&callerk, &subk, &out_top) == 0);
    assert(innerk.frame_top != END_OF_CONT_MARKER);
    assert(subk.frame_top != END_OF_CONT_MARKER);
  }

  /* Scenario 4: Promoted multi-shot sub-k MUST NEVER be poisoned */
  reset_stack();
  {
    ContObj ek, subk, callerk;
    capture_cont(&ek, CELL_LIVE);
    capture_cont(&subk, CELL_PROMOTED);
    capture_cont(&callerk, CELL_LIVE);
    int out_top = -1;
    assert(try_return_oneshot_underflow_cont(&callerk, &subk, &out_top) == 1);
    assert(subk.frame_top != END_OF_CONT_MARKER);
    /* Prompt reclaim must also decline because promoted subk is still live */
    assert(try_return_oneshot_fiber_cont(&ek, &out_top) == 0);
  }

  /* Scenario 5: Active SATB MUST decline both underflow and chain reclaim */
  reset_stack();
  {
    ContObj ek, subk, callerk;
    capture_cont(&ek, CELL_LIVE);
    capture_cont(&subk, CELL_CONSUMED);
    capture_cont(&callerk, CELL_LIVE);
    g_satb_active = 1;
    int out_top = -1;
    assert(try_return_oneshot_underflow_cont(&callerk, &subk, &out_top) == 0);
    assert(subk.frame_top != END_OF_CONT_MARKER);
  }

  /* Scenario 6: Corrupted non-monotonic denv_link MUST be rejected */
  reset_stack();
  {
    ContObj ek, subk;
    capture_cont(&ek, CELL_LIVE);
    capture_cont(&subk, CELL_CONSUMED);
    subk.frame_top = END_OF_CONT_MARKER;
    subk.denv_link = g_stack_break; /* non-monotonic self-loop! */
    int out_top = -1;
    assert(try_return_oneshot_fiber_cont(&ek, &out_top) == 0);
  }

  return 0;
}
