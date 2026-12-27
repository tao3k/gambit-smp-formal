/*
 * CBMC Bounded C Verification Harness for Split PR Tracks SRFI-226 One-Shot
 * Continuations:
 *   1. Torn-free lock-free concurrent inspection (`continuation-marks`,
 *      `continuation-prompt-available?`) racing against atomic LIVE->CONSUMED
 *      slot clearing.
 *   2. SATB-safe pre-reclaim clearing of prompt-frame `escape-k` with exact
 *      rollback when in-place reclaim declines.
 *   3. Non-destructive pre-CAS validation in `call-in-one-shot` rejecting
 *      composable continuations without consuming them.
 *
 * Negative mutation tests (-DMUTANT=1..6):
 *   1: Observer skips post-read `state` re-check (torn inspection)
 *   2: Consumer clears `prefix` before committing CAS(LIVE -> CONSUMED)
 *   3: Pre-reclaim clears `escape-k` without SATB barrier while SATB is active
 *   4: Pre-reclaim skips clearing `escape-k` on mature prompt frame
 *   5: Pre-reclaim fails to restore `escape-k` when oneshot reclaim declines
 *   6: `call-in-one-shot` consumes composable continuation before rejecting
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

static void verify_torn_free_concurrent_inspection(void) {
  int state = STATE_LIVE;
  bool marks_live = true;
  bool prefix_live = true;
  bool satb_active = nondet_bool();
  bool satb_cleared_recorded = false;

  int t_cas    = nondet_int();
  int t_clr_p  = nondet_int();
  int t_clr_m  = nondet_int();
  __CPROVER_assume(t_cas >= 0 && t_cas <= 4);
  __CPROVER_assume(t_clr_p >= 0 && t_clr_p <= 4);
  __CPROVER_assume(t_clr_m >= 0 && t_clr_m <= 4);

#if MUTANT == 2
  __CPROVER_assume(t_clr_p <= t_cas && t_cas <= t_clr_m);
#else
  __CPROVER_assume(t_cas <= t_clr_p && t_clr_p <= t_clr_m);
#endif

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
    out_valid = true;
    out_m = m;
    out_p = p;
#else
    if (st1 == STATE_LIVE && st2 == STATE_CONSUMED) {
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
    assert(out_m == out_p);
  }
  if (satb_active && (!prefix_live || !marks_live)) {
    assert(satb_cleared_recorded);
  }
  #undef RUN_CONSUMER_AT
}

static void verify_prompt_reclaim_satb_and_dirty_card(void) {
  bool satb_active = nondet_bool();
  bool pf_mature = nondet_bool();
  bool oneshot_succeeds = nondet_bool();

  uint32_t pf_escape_k = 0xCAFE0001u;
  uint32_t saved_ek = pf_escape_k;
  bool satb_recorded = false;

#if MUTANT == 3
  if (oneshot_succeeds) {
    pf_escape_k = 0u;
  }
#elif MUTANT == 4
  if (satb_active) satb_recorded = true;
  if (!pf_mature) pf_escape_k = 0u;
#else
  if (satb_active) {
    satb_recorded = true;
  }
  pf_escape_k = 0u;
#endif

  if (oneshot_succeeds) {
    if (pf_mature) {
      assert(pf_escape_k == 0u);
    }
    if (satb_active) {
      assert(satb_recorded);
    }
  } else {
#if MUTANT == 5
#else
    pf_escape_k = saved_ek;
#endif
    assert(pf_escape_k == saved_ek);
  }
}

static void verify_call_in_one_shot_precheck(void) {
  bool is_composable = nondet_bool();
  int state = STATE_LIVE;
  bool rejected = false;

#if MUTANT == 6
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
  verify_torn_free_concurrent_inspection();
  verify_prompt_reclaim_satb_and_dirty_card();
  verify_call_in_one_shot_precheck();
  return 0;
}
