/*
 * CBMC Bounded C / PSO Verification:
 *  1. SRFI One-Shot Continuations Invariant I6: lock-free torn-free concurrent
 *     inspection (`continuation-marks`, `one-shot-continuation-marks`,
 *     `continuation-prompt-available?`, `one-shot-continuation-prompt-available?`)
 *     racing against atomic `LIVE -> CONSUMED` slot clearing under weak memory.
 *  2. SATB-safe pre-reclaim clearing of `pf[4]` (`escape-k`) in
 *     `%mc-try-reclaim-return!`, with exact rollback when oneshot reclaim declines.
 *  3. Non-destructive pre-CAS validation (I4) in `call-in-one-shot` rejecting
 *     composable continuations without consuming them.
 *
 * Negative mutation tests (-DMUTANT=1..6):
 *   1: Observer skips post-read `state` re-check (reproduces exact `marks.scm:255` torn-read bug!)
 *   2: Consumer clears `prefix` BEFORE committing `CAS(state: LIVE -> CONSUMED)` (torn read!)
 *   3: `%mc-try-reclaim-return!` clears `pf[4]` without SATB barrier when `satb_active`
 *      (reproduces exact `state.scm:431` SATB bug!)
 *   4: `%mc-try-reclaim-return!` skips clearing `pf[4]` on mature `pf` before stack reclaim
 *   5: `%mc-try-reclaim-return!` fails to restore `pf[4]` when oneshot return declines
 *   6: `call-in-one-shot` consumes composable continuation before rejecting (violates I4!)
 */

#include <assert.h>
#include <stdbool.h>
#include <stdint.h>

#ifndef MUTANT
#define MUTANT 0
#endif

extern int nondet_int(void);
extern bool nondet_bool(void);

enum { STATE_LIVE = 0, STATE_CONSUMED = 1, STATE_PROMOTED = 2 };

/* Modeled interleaving of Consumer (clearing prefix then marks after CAS) vs
 * Observer (reading st1 -> marks -> prefix -> seq_cst -> st2). */
static void verify_i6_torn_free_concurrent_inspection(void) {
  int state = STATE_LIVE;
  bool marks_live = true;
  bool prefix_live = true;
  bool satb_active = nondet_bool();
  bool satb_cleared_recorded = false;

  /* Nondeterministic schedule point when consumer runs each step:
   *   0 = before obs reads st1
   *   1 = between st1 and marks
   *   2 = between marks and prefix
   *   3 = between prefix and st2
   *   4 = after st2
   */
  int t_cas    = nondet_int();
  int t_clr_p  = nondet_int();
  int t_clr_m  = nondet_int();
  __CPROVER_assume(t_cas >= 0 && t_cas <= 4);
  __CPROVER_assume(t_clr_p >= 0 && t_clr_p <= 4);
  __CPROVER_assume(t_clr_m >= 0 && t_clr_m <= 4);

#if MUTANT == 2
  /* Buggy: consumer clears prefix BEFORE state CAS commits! */
  __CPROVER_assume(t_clr_p <= t_cas && t_cas <= t_clr_m);
#else
  /* Correct: CAS(state: LIVE->CONSUMED) strictly precedes all slot clears */
  __CPROVER_assume(t_cas <= t_clr_p && t_clr_p <= t_clr_m);
#endif

  /* Helper macro simulating consumer steps scheduled at tick `k` */
  #define RUN_CONSUMER_AT(k) do { \
    if (t_cas == (k)) { state = STATE_CONSUMED; } \
    if (t_clr_p == (k)) { if (satb_active) satb_cleared_recorded = true; prefix_live = false; } \
    if (t_clr_m == (k)) { if (satb_active) satb_cleared_recorded = true; marks_live = false; } \
  } while (0)

  RUN_CONSUMER_AT(0);
  int st1 = state;
  bool out_valid = false;
  bool out_m = false;
  bool out_p = false;

  if (st1 != STATE_CONSUMED) {
    RUN_CONSUMER_AT(1);
    bool m = marks_live;
    RUN_CONSUMER_AT(2);
    bool p = prefix_live;
    RUN_CONSUMER_AT(3);
    int st2 = state;

#if MUTANT == 1
    /* Buggy (legacy marks.scm:255): return (m, p) without checking st2! */
    out_valid = true;
    out_m = m;
    out_p = p;
#else
    if (st1 == STATE_LIVE && st2 == STATE_CONSUMED) {
      /* Discard potentially torn read: linearize cleanly after consumption */
      out_valid = false;
    } else {
      out_valid = true;
      out_m = m;
      out_p = p;
    }
#endif
  }
  RUN_CONSUMER_AT(4);

  if (out_valid) {
    /* Invariant I6: observer must NEVER expose torn (marks_live != prefix_live) */
    assert(out_m == out_p);
  }
  if (satb_active && (!prefix_live || !marks_live)) {
    assert(satb_cleared_recorded);
  }
  #undef RUN_CONSUMER_AT
}

/* Verify `%mc-try-reclaim-return!` SATB barrier + pre-reclaim `pf[4]` clear + decline restore */
static void verify_mc_try_reclaim_satb_and_dirty_card(void) {
  bool satb_active = nondet_bool();
  bool pf_mature = nondet_bool();
  bool oneshot_succeeds = nondet_bool();

  uint32_t pf_escape_k = 0xCAFE0001u;
  uint32_t saved_ek = pf_escape_k;
  bool satb_recorded = false;

#if MUTANT == 3
  /* Buggy (legacy state.scm:431): raw write `pf[4] = ___FAL` with NO SATB check */
  if (oneshot_succeeds) {
    pf_escape_k = 0u;
  }
#elif MUTANT == 4
  /* Buggy: skip clearing pf[4] on mature pf before stack reclaim */
  if (satb_active) satb_recorded = true;
  if (!pf_mature) pf_escape_k = 0u;
#else
  if (satb_active) {
    satb_recorded = true;
  }
  pf_escape_k = 0u;
#endif

  if (oneshot_succeeds) {
    /* Stack span reclaimed in-place: mature pf on dirty card MUST NOT retain escape-k */
    if (pf_mature) {
      assert(pf_escape_k == 0u);
    }
    if (satb_active) {
      assert(satb_recorded);
    }
  } else {
#if MUTANT == 5
    /* Buggy: forget to restore pf[4] when oneshot reclaim declines */
#else
    pf_escape_k = saved_ek;
#endif
    assert(pf_escape_k == saved_ek);
  }
}

/* Verify I4: `call-in-one-shot` rejects composable continuations without consuming */
static void verify_i4_call_in_one_shot_precheck(void) {
  bool is_composable = nondet_bool();
  int state = STATE_LIVE;
  bool rejected = false;

#if MUTANT == 6
  /* Buggy: CAS consumes before checking composable vs noncomp */
  state = STATE_CONSUMED;
  if (is_composable) rejected = true;
#else
  if (is_composable) {
    rejected = true;
  } else {
    state = STATE_CONSUMED;
  }
#endif

  if (is_composable) {
    assert(rejected);
    assert(state == STATE_LIVE);
  } else {
    assert(!rejected);
    assert(state == STATE_CONSUMED);
  }
}

int main(void) {
  verify_i6_torn_free_concurrent_inspection();
  verify_mc_try_reclaim_satb_and_dirty_card();
  verify_i4_call_in_one_shot_precheck();
  return 0;
}
