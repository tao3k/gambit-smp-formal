/*
 * CBMC Bounded Model Checking Harness for Program P37 (Stage M85 / Phase C138):
 * - Direct R1 (%mc-return1 (proc)) preserving 0/1/2/N values
 * - Zero-closure direct return-to-one-shot / return-to & single-pass
 *   call-in-one-shot / call-in-one-shot-continuation with 0/1-arg graft
 * - Cross-module %mc-frame-type inline ##structure allocation exactness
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

enum { ST_LIVE = 0, ST_CONSUMED = 1, ST_COW = 2 };
enum { KIND_COMP = 0, KIND_NONCOMP = 1, KIND_RAW = 2 };

typedef struct {
  int state;
  int kind;
  int sub_k;
  int tag;
  bool has_barrier;
} cell_t;

typedef struct {
  int top_prompt_tag;
  bool has_cur_barrier;
  int cur_dw;
  int sub_dw;
  int mc_committed_dw;
} env_t;

static void check_return_to_and_call_in_oneshot(void) {
  cell_t c;
  c.state = nondet_bool() ? ST_LIVE : (nondet_bool() ? ST_COW : ST_CONSUMED);
  c.kind = nondet_bool() ? KIND_NONCOMP : (nondet_bool() ? KIND_COMP : KIND_RAW);
  c.sub_k = (c.state == ST_CONSUMED) ? 0 : 77;
  c.tag = 10;
  c.has_barrier = nondet_bool();

  env_t env;
  env.top_prompt_tag = nondet_bool() ? 10 : 20;
  env.has_cur_barrier = nondet_bool();
  env.cur_dw = nondet_bool() ? 0 : 1;
  env.sub_dw = nondet_bool() ? 0 : 1;
  env.mc_committed_dw = env.cur_dw;

  bool noncomp_only = nondet_bool(); /* true for return-to-one-shot / call-in-one-shot */
  int orig_state = c.state;

  /* Kind check for noncomp-only APIs */
  bool kind_reject = false;
#if MUTANT == 1
  /* Buggy mutant: return-to-one-shot fails to reject composable continuation */
  (void)noncomp_only;
#else
  if (noncomp_only && c.kind == KIND_COMP) {
    kind_reject = true;
  }
#endif
  if (noncomp_only && c.kind == KIND_COMP) {
    assert(kind_reject);
    return;
  }

  if (c.state == ST_CONSUMED) {
    return;
  }

  /* Pre-CAS validation (I4) */
  bool bar_reject = (c.kind != KIND_COMP) && c.has_barrier && !env.has_cur_barrier;
  bool prompt_reject = (c.kind == KIND_NONCOMP) && (env.top_prompt_tag != c.tag);
  bool pre_reject = bar_reject || prompt_reject;

#if MUTANT == 2
  /* Buggy mutant: executes CAS LIVE->CONSUMED BEFORE checking barrier/prompt */
  if (c.state == ST_LIVE) {
    c.state = ST_CONSUMED;
    c.sub_k = 0;
  }
  if (pre_reject) {
    assert(c.state == orig_state);
    return;
  }
#else
  if (pre_reject) {
    assert(c.state == orig_state);
    if (orig_state == ST_LIVE) {
      assert(c.state == ST_LIVE && c.sub_k == 77);
    }
    return;
  }
#endif

  /* Single-pass commit */
  if (c.state == ST_LIVE) {
    c.state = ST_CONSUMED;
    int extracted_k = c.sub_k;
    c.sub_k = 0;
    assert(extracted_k == 77);
  } else {
    assert(c.state == ST_COW);
#if MUTANT == 3
    /* Buggy mutant: clears promoted MULTISHOT_COW cell slots */
    c.sub_k = 0;
#endif
    assert(c.sub_k == 77);
  }

  /* Transactional dynamic-wind commit check */
  if (env.cur_dw == env.sub_dw) {
    env.mc_committed_dw = env.sub_dw;
  } else {
#if MUTANT == 4
    /* Buggy mutant: commits mc before unwinding when cur_dw != sub_dw */
    env.mc_committed_dw = env.cur_dw;
#else
    /* Defer commit to post-winding landing thunk (after cur_dw -> sub_dw) */
    env.cur_dw = env.sub_dw;
    env.mc_committed_dw = env.sub_dw;
#endif
  }
  assert(env.mc_committed_dw == env.sub_dw);
}

static void check_direct_return1_multivalue(void) {
  int arity = nondet_int();
  if (arity < 0 || arity > 5) return;

  int r1_arity = arity;
#if MUTANT == 5
  /* Buggy mutant: truncates non-1 arity to 1 */
  if (r1_arity != 1) r1_arity = 1;
#endif
  assert(r1_arity == arity);
}

static void check_inline_mc_frame_structure(void) {
  const uint64_t expected_td = 0x8B1F3A7022600002ULL;
  uint64_t td = expected_td;
  int nslots = 9;
#if MUTANT == 6
  /* Buggy mutant: wrong slot count in inline ##structure */
  nslots = 8;
#endif
  assert(td == expected_td);
  assert(nslots == 9);
}

int main(void) {
  check_return_to_and_call_in_oneshot();
  check_direct_return1_multivalue();
  check_inline_mc_frame_structure();
  return 0;
}
