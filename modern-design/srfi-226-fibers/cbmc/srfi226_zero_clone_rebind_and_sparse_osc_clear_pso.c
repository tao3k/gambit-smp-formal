/*
 * CBMC Bounded Model Checking Harness for Program P38 (Stage M86 / Phase C139):
 * - Zero-clone same-trampoline %rebind-noncomp-pframe elision (top-level & nested)
 * - Sparse DRF-0 & SATB-safe %osc-clear-consumed! skipping already-empty slots
 *
 * Positive check: cbmc --unwind 8 --unwinding-assertions <file>  (0 failed)
 * Negative mutants: -DMUTANT=1..6 (each MUST fail with rc=10)
 */

#include <assert.h>
#include <stdbool.h>
#include <stdint.h>

#ifndef MUTANT
#define MUTANT 0
#endif

extern int nondet_int(void);
extern bool nondet_bool(void);

/* EH ids: 1,2 = outer non-tramp; 3 = user inner; 10=tramp(1), 11=tramp(2), 12=tramp(3)
 * Scope: 0 = #f (nested), -1 = 'replay, >0 = EH id */
static bool is_tramp(int eh) { return eh >= 10; }
static int tramp_prev(int eh) {
  if (eh == 10) return 1;
  if (eh == 11) return 2;
  if (eh == 12) return 3;
  return 0;
}

static int rebind_full(int orig_scope) {
  if (is_tramp(orig_scope)) return tramp_prev(orig_scope);
  if (orig_scope == 0) return -1;
  return orig_scope;
}

static int rebind_fast(int orig_scope, int sub_eh, int cur_eh) {
  if (orig_scope != 0 && orig_scope != -1) {
#if MUTANT == 1
    /* Buggy mutant: elides clone even when sub_eh != orig_scope */
    return orig_scope;
#else
    if (sub_eh == orig_scope) return orig_scope;
    return rebind_full(orig_scope);
#endif
  }
  if (orig_scope == 0) {
#if MUTANT == 2
    /* Buggy mutant: elides 'replay even when sub_eh != cur_eh */
    if (is_tramp(cur_eh)) return 0;
    return -1;
#elif MUTANT == 3
    /* Buggy mutant: elides 'replay when cur_eh is NOT a trampoline (user EH) */
    if (sub_eh == cur_eh) return 0;
    return -1;
#else
    if (sub_eh == cur_eh && is_tramp(cur_eh)) return 0;
    return -1;
#endif
  }
  return orig_scope;
}

static int unwind_target(int bound_scope, int outer_scope, int sub_eh) {
  if (!is_tramp(sub_eh)) return sub_eh;
  if (bound_scope != 0 && bound_scope != -1) {
    bool sc_tramp = is_tramp(bound_scope);
    if (bound_scope == sub_eh || !sc_tramp) {
      return sc_tramp ? tramp_prev(bound_scope) : bound_scope;
    }
    return tramp_prev(sub_eh);
  }
  bool crossed_replay = (bound_scope == -1);
  bool out_tramp = is_tramp(outer_scope);
  if (outer_scope != 0 && outer_scope != -1 &&
      (outer_scope == sub_eh || !out_tramp || crossed_replay)) {
    return out_tramp ? tramp_prev(outer_scope) : outer_scope;
  }
  return tramp_prev(sub_eh);
}

static void check_rebind_equivalence(void) {
  /* Top-level scoped prompt */
  int top_scopes[4] = {10, 11, 1, 2};
  int sub_ehs[4] = {10, 11, 12, 3};
  for (int i = 0; i < 4; i++) {
    for (int j = 0; j < 4; j++) {
      int os = top_scopes[i];
      int se = sub_ehs[j];
      int ce = is_tramp(os) ? os : 10;
      int fast_sc = rebind_fast(os, se, ce);
      int full_sc = rebind_full(os);
      assert(unwind_target(fast_sc, 0, se) == unwind_target(full_sc, 0, se));
    }
  }

  /* Nested prompt (orig_scope == 0) enclosed by outer prompt (outer_scope = 10 or 11) */
  int out_scopes[2] = {10, 11};
  for (int i = 0; i < 2; i++) {
    int out_sc = out_scopes[i];
    int cur_ehs[2] = {out_sc, 3}; /* enclosing tramp or inner user EH */
    for (int k = 0; k < 2; k++) {
      int ce = cur_ehs[k];
      for (int j = 0; j < 4; j++) {
        int se = sub_ehs[j];
        int fast_sc = rebind_fast(0, se, ce);
        int full_sc = rebind_full(0);
        /* Also require: if cur_eh is a non-tramp user EH, nested prompt MUST be marked 'replay */
        if (!is_tramp(ce)) {
          assert(fast_sc == -1);
        }
        assert(unwind_target(fast_sc, out_sc, se) == unwind_target(full_sc, out_sc, se));
      }
    }
  }
}

static void check_sparse_osc_clear(void) {
  int f_sub_k = 77;
  int f_prefix = nondet_bool() ? 0 : 11;
  int f_marks = nondet_bool() ? 0 : 22;
  int f_handlers = nondet_bool() ? 0 : 33;
  int f_delta = nondet_bool() ? 0 : 44;
  bool satb_active = nondet_bool();

  bool wb_sub_k = false, wb_prefix = false, wb_marks = false, wb_handlers = false, wb_delta = false;
  int orig_prefix = f_prefix, orig_marks = f_marks, orig_handlers = f_handlers, orig_delta = f_delta;

  if (satb_active) {
    wb_sub_k = true;
    if (f_prefix != 0) wb_prefix = true;
#if MUTANT == 5
    /* Buggy mutant: skips SATB write barrier on non-empty marks slot */
#else
    if (f_marks != 0) wb_marks = true;
#endif
    if (f_handlers != 0) wb_handlers = true;
    if (f_delta != 0) wb_delta = true;
  }

#if MUTANT == 6
  /* Buggy mutant: skips clearing sub_k */
#else
  f_sub_k = 0;
#endif
#if MUTANT == 4
  /* Buggy mutant: skips clearing non-empty prefix */
#else
  if (f_prefix != 0) f_prefix = 0;
#endif
  if (f_marks != 0) f_marks = 0;
  if (f_handlers != 0) f_handlers = 0;
  if (f_delta != 0) f_delta = 0;

  assert(f_sub_k == 0);
  assert(f_prefix == 0);
  assert(f_marks == 0);
  assert(f_handlers == 0);
  assert(f_delta == 0);
  if (satb_active) {
    assert(wb_sub_k);
    if (orig_prefix != 0) assert(wb_prefix);
    if (orig_marks != 0) assert(wb_marks);
    if (orig_handlers != 0) assert(wb_handlers);
    if (orig_delta != 0) assert(wb_delta);
  }
}

int main(void) {
  check_rebind_equivalence();
  check_sparse_osc_clear();
  return 0;
}
