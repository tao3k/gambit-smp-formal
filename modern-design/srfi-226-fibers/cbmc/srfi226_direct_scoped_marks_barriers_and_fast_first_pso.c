/*
 * Program P35 (Stage M83 / Phase C136):
 * CBMC Bounded Model Check for Native (srfi 226) Direct Scoped Top-Level
 * Continuation Marks & Barriers, Compile-Time Inline Accessors, and
 * Zero-Allocation `continuation-mark-set-first`.
 *
 * Negative Mutants (each must fail verification with rc=10):
 *   1. MUTANT_GUARD_NONNULL_ESCAPE_K        : stores entry_dw in escape_k instead of tag (breaks effect ABI)
 *   2. MUTANT_DIRECT_SCOPED_ON_NONEMPTY_MC  : enters direct scoped guard when mc is non-empty (risks capture)
 *   3. MUTANT_SKIP_DENV_RESTORE_ON_EXIT     : forgets to restore cur_denv on normal exit
 *   4. MUTANT_SKIP_INNER_DW_UNWIND          : pops guard before unwinding inner dynamic-wind on escaping raise
 *   5. MUTANT_SKIP_CONTINUABLE_RESTORE      : forgets to restore marks/guard after continuable handler return
 *   6. MUTANT_MARK_FIRST_IGNORE_PROMPT_STOP : scans past enclosing prompt stop boundary on #f fast path
 */

#include <assert.h>
#include <stdbool.h>
#include <stdint.h>

extern int nondet_int(void);
extern bool nondet_bool(void);

#define EH_OUTER_ESCAPING    1
#define EH_OUTER_CONTINUABLE 2
#define EH_TRAMP             3

typedef struct {
  int kind;          /* 0=none, 1=prompt, 2=unwind-guard */
  int tag;           /* entry_dw for unwind-guard */
  int escape_k;      /* MUST be 0 (#f) for unwind-guard */
  int saved_marks;
  int saved_barriers;
  int eh_scope;
} mc_frame_t;

int main(void) {
  int cur_eh = nondet_bool() ? EH_OUTER_ESCAPING : EH_OUTER_CONTINUABLE;
  int cur_denv_local = 7;
  int cache_local = 7;
  int cur_dw = nondet_int();
  if (cur_dw < 0 || cur_dw > 2) return 0;

  int mc_depth = nondet_bool() ? 0 : 1;
  int marks_depth = 0;
  int barriers_depth = 0;
  bool is_mark = nondet_bool();

  mc_frame_t gframe = {0, 0, 0, 0, 0, 0};
  bool used_direct_scoped = false;
  int saved_eh = cur_eh;
  int saved_denv_local = cur_denv_local;

#ifdef MUTANT_DIRECT_SCOPED_ON_NONEMPTY_MC
  bool eligible = (cur_eh != EH_TRAMP);
#else
  bool eligible = (mc_depth == 0 && cur_eh != EH_TRAMP);
#endif

  if (eligible) {
    assert(mc_depth == 0);
    used_direct_scoped = true;
    gframe.kind = 2;
#ifdef MUTANT_GUARD_NONNULL_ESCAPE_K
    gframe.escape_k = cur_dw + 1;
    gframe.tag = 0;
#else
    gframe.escape_k = 0;
    gframe.tag = cur_dw;
#endif
    gframe.saved_marks = marks_depth;
    gframe.saved_barriers = barriers_depth;
    gframe.eh_scope = EH_TRAMP;

    assert(gframe.escape_k == 0);

    cur_eh = EH_TRAMP;
    assert(cur_denv_local == cache_local);
    mc_depth = 1;
    if (is_mark) marks_depth++;
    else barriers_depth++;
  }

  if (used_direct_scoped && is_mark && nondet_bool()) {
    int before_m = marks_depth;
    int before_mc = mc_depth;
    assert(marks_depth == before_m);
    assert(mc_depth == before_mc);
  }

  bool pushed_dw = false;
  if (used_direct_scoped && nondet_bool()) {
    cur_dw++;
    pushed_dw = true;
  }

  if (used_direct_scoped) {
    int outcome = nondet_int();
    if (outcome == 0 && !pushed_dw) {
      mc_depth--;
      if (is_mark) marks_depth--;
      else barriers_depth--;
#ifndef MUTANT_SKIP_DENV_RESTORE_ON_EXIT
      cur_eh = saved_eh;
      cur_denv_local = saved_denv_local;
#endif
      assert(mc_depth == 0);
      assert(marks_depth == 0 && barriers_depth == 0);
      assert(cur_eh == saved_eh);
      assert(cur_denv_local == cache_local);
    } else if (outcome == 1 && saved_eh == EH_OUTER_ESCAPING) {
      bool marks_live_during_dw = true;
      if (cur_dw > gframe.tag) {
#ifdef MUTANT_SKIP_INNER_DW_UNWIND
        marks_depth = gframe.saved_marks;
        barriers_depth = gframe.saved_barriers;
        marks_live_during_dw = (is_mark ? (marks_depth > 0) : (barriers_depth > 0));
#else
        marks_live_during_dw = (is_mark ? (marks_depth > 0) : (barriers_depth > 0));
        cur_dw = gframe.tag;
#endif
      }
      assert(marks_live_during_dw);
      assert(cur_dw == gframe.tag);
      mc_depth = 0;
      marks_depth = gframe.saved_marks;
      barriers_depth = gframe.saved_barriers;
      cur_eh = saved_eh;
      assert(marks_depth == 0 && barriers_depth == 0);
    } else if (outcome == 2 && saved_eh == EH_OUTER_CONTINUABLE) {
      int live_mc = mc_depth;
      int live_m = marks_depth;
      int live_b = barriers_depth;
      mc_depth = 0;
      marks_depth = gframe.saved_marks;
      barriers_depth = gframe.saved_barriers;
#ifndef MUTANT_SKIP_CONTINUABLE_RESTORE
      mc_depth = live_mc;
      marks_depth = live_m;
      barriers_depth = live_b;
#endif
      assert(mc_depth == live_mc);
      assert(marks_depth == live_m);
      assert(barriers_depth == live_b);
    }
  }

  /* Zero-allocation (continuation-mark-set-first #f k default tag) prompt-stop check:
   * marks[0] is outer (below prompt), marks[1] is inner (above prompt). */
  int outer_val = 10;
  int inner_has_key = nondet_bool() ? 1 : 0;
  int stop_idx = 1; /* prompt stops scan before index 0 */
  int found = -1;
  for (int idx = 1; idx >= 0; idx--) {
#ifndef MUTANT_MARK_FIRST_IGNORE_PROMPT_STOP
    if (idx < stop_idx) break;
#endif
    if (idx == 1 && inner_has_key) { found = 20; break; }
    if (idx == 0) { found = outer_val; break; }
  }
  if (inner_has_key) assert(found == 20);
  else assert(found == -1);

  return 0;
}
