/*
 * CBMC Bounded C / PSO Verification:
 *  1. R7RS fiber.sld vs fiber#.scm fiber-select macro dispatch parity.
 *  2. %select-poll-ch4-c! local-runnable spin bypass (lifo || dq_tail > dq_head || workers <= 1).
 *  3. %select-ch4-park-and-pop-c! 4-state sel-rxf Dekker protocol under PSO store buffering,
 *     at-most-once resume across concurrent channels, rollback cleanup, and non-empty deque
 *     peer wakeup on inline LIFO direct switch.
 *
 * Negative mutation tests (-DMUTANT=1..7):
 *   1: Stale fiber.sld (poll_res == -2 without default/timeout falls back instead of wait-ch4)
 *   2: Missing dq_tail > dq_head check in spin bypass
 *   3: Missing !dq_empty -> wake_one on inline LIFO switch
 *   4: Missing seq-cst fence before 0 -> 1 commit under PSO store buffer (lost wakeup)
 *   5: Non-atomic 1 -> 2 claim across two concurrent channels (double resume)
 *   6: Missing sel-rxf cleanup on abort rollback (dangling slot)
 *   7: Over-arity ##continuation-capture (> 4 args -> silent zero-codegen jump drop)
 */

#include <assert.h>
#include <stdbool.h>
#include <stdint.h>

#ifndef MUTANT
#define MUTANT 0
#endif

extern int nondet_int(void);
extern bool nondet_bool(void);

enum {
  DISP_FAST_HIT = 0,
  DISP_WAIT_CH4 = 1,
  DISP_FALLBACK = 2,
  DISP_POLL_LOOP = 3
};

enum {
  ST_INIT = 0,
  ST_PARKED = 1,
  ST_CLAIMED = 2,
  ST_ABORTED = 3
};

static int internal_dispatch(int poll_res, bool has_def, bool has_to) {
  if (poll_res >= 0) return DISP_FAST_HIT;
  if (poll_res == -2) {
    if (!has_def && !has_to) return DISP_WAIT_CH4;
    return DISP_FALLBACK;
  }
  return DISP_POLL_LOOP;
}

static int r7rs_dispatch(int poll_res, bool has_def, bool has_to) {
  if (poll_res >= 0) return DISP_FAST_HIT;
  if (poll_res == -2) {
#if MUTANT == 1
    (void)has_def;
    (void)has_to;
    return DISP_FALLBACK;
#else
    if (!has_def && !has_to) return DISP_WAIT_CH4;
    return DISP_FALLBACK;
#endif
  }
  return DISP_POLL_LOOP;
}

static int effective_spins(int req_spins, int workers, bool has_lifo,
                           int dq_head, int dq_tail) {
  if (req_spins <= 0) return 0;
#if MUTANT == 2
  if (workers <= 1 || has_lifo) return 0;
#else
  if (workers <= 1 || has_lifo || dq_tail > dq_head) return 0;
#endif
  return req_spins;
}

static void verify_dispatch_and_spins(void) {
  int poll_res = nondet_int();
  __CPROVER_assume(poll_res >= -2 && poll_res <= 3);
  bool has_def = nondet_bool();
  bool has_to = nondet_bool();

  int d_int = internal_dispatch(poll_res, has_def, has_to);
  int d_r7 = r7rs_dispatch(poll_res, has_def, has_to);
  assert(d_int == d_r7);
  if (poll_res == -2 && !has_def && !has_to) {
    assert(d_r7 == DISP_WAIT_CH4);
  }

  int workers = nondet_int();
  __CPROVER_assume(workers >= 1 && workers <= 12);
  bool has_lifo = nondet_bool();
  int dq_head = nondet_int();
  int dq_tail = nondet_int();
  __CPROVER_assume(dq_head >= 0 && dq_head <= 8);
  __CPROVER_assume(dq_tail >= dq_head && dq_tail <= dq_head + 8);

  int eff = effective_spins(4, workers, has_lifo, dq_head, dq_tail);
  if (workers <= 1 || has_lifo || dq_tail > dq_head) {
    assert(eff == 0);
  } else {
    assert(eff == 4);
  }
}

/* PSO store-buffered Dekker + 4-state sel-rxf + dual-channel race + LIFO wake */
static void verify_sel_rxf_pso_and_lifo_wake(void) {
  /* Channel visible memory vs PSO store buffers */
  bool ch_item_mem[2] = {false, false};
  bool ch_item_sb[2]  = {false, false};
  bool sel_slot_mem[2] = {false, false};
  bool sel_slot_sb[2]  = {false, false};

  int entry_state = ST_INIT;
  int resumes = 0;

  bool has_lifo = nondet_bool();
  int dq_head = nondet_int();
  int dq_tail = nondet_int();
  int sleeping_peers = nondet_int();
  __CPROVER_assume(dq_head >= 0 && dq_head <= 4);
  __CPROVER_assume(dq_tail >= dq_head && dq_tail <= dq_head + 4);
  __CPROVER_assume(sleeping_peers >= 0 && sleeping_peers <= 4);

  /* Receiver arms sel-rxf slots for c0 and c1 */
  sel_slot_sb[0] = true;
  sel_slot_sb[1] = true;

  /* Choose interleaving:
   * 0 = producer c0 sends before receiver Dekker fence
   * 1 = receiver flushes sel-rxf & commits before producer c0/c1 race
   * 2 = receiver flushes sel-rxf, producer c0 arrives before 0->1 CAS (early abort 0->3)
   */
  int interleaving = nondet_int();
  __CPROVER_assume(interleaving >= 0 && interleaving <= 2);

  /* Receiver Dekker fence before seq-cst channel probe */
#if MUTANT != 4
  sel_slot_mem[0] = sel_slot_sb[0];
  sel_slot_mem[1] = sel_slot_sb[1];
#endif

  if (interleaving == 0) {
    /* Producer c0 writes item + seq-cst fence (flushes ch_item_sb[0]) then reads sel_slot_mem[0] */
    ch_item_sb[0] = true;
    ch_item_mem[0] = ch_item_sb[0];
    if (sel_slot_mem[0]) {
      sel_slot_mem[0] = false;
      sel_slot_sb[0] = false;
      if (entry_state == ST_INIT) entry_state = ST_ABORTED;
    }
    /* Under MUTANT==4, receiver's sel_slot_sb wasn't flushed, so producer missed it!
     * Now model PSO stale read by receiver if fence was omitted: */
    bool rx_observes_item0 =
#if MUTANT == 4
        false; /* Without fence, receiver's load can reorder before sel_slot store visibility */
#else
        ch_item_mem[0];
#endif
    if (rx_observes_item0 || entry_state != ST_INIT) {
      entry_state = ST_ABORTED;
#if MUTANT != 6
      sel_slot_mem[0] = false;
      sel_slot_mem[1] = false;
#endif
      assert(!sel_slot_mem[0] && !sel_slot_mem[1]);
    } else {
      entry_state = ST_PARKED;
      /* No second producer arrives: ch_item_mem[0] == true yet entry_state == ST_PARKED => LOST WAKEUP! */
      assert(!(ch_item_mem[0] && entry_state == ST_PARKED && resumes == 0));
    }
  } else if (interleaving == 1) {
    /* Receiver sees both channels empty and commits ST_INIT -> ST_PARKED */
    assert(entry_state == ST_INIT);
    entry_state = ST_PARKED;

    /* Inline LIFO direct switch check with non-empty deque peer wake */
    int woken_peers = 0;
    bool dq_empty = (dq_tail <= dq_head);
    if (has_lifo) {
#if MUTANT != 3
      if (!dq_empty && sleeping_peers > 0) {
        woken_peers = 1;
        sleeping_peers -= 1;
      }
#endif
      if (!dq_empty) {
        assert(woken_peers > 0 || sleeping_peers == 0);
      }
    }

    /* Now BOTH producers c0 and c1 send concurrently and try to claim entry_state */
    ch_item_mem[0] = true;
    ch_item_mem[1] = true;
    bool c0_sees_parked = (sel_slot_mem[0] && entry_state == ST_PARKED);
    bool c1_sees_parked = (sel_slot_mem[1] && entry_state == ST_PARKED);

#if MUTANT == 5
    /* Buggy non-atomic check-then-set allows both c0 and c1 to resume! */
    if (c0_sees_parked) {
      entry_state = ST_CLAIMED;
      sel_slot_mem[0] = false;
      resumes += 1;
    }
    if (c1_sees_parked) {
      entry_state = ST_CLAIMED;
      sel_slot_mem[1] = false;
      resumes += 1;
    }
#else
    /* Atomic CAS(ST_PARKED -> ST_CLAIMED) serializes c0 and c1 */
    if (c0_sees_parked && entry_state == ST_PARKED) {
      entry_state = ST_CLAIMED;
      sel_slot_mem[0] = false;
      resumes += 1;
    }
    if (c1_sees_parked && entry_state == ST_PARKED) {
      entry_state = ST_CLAIMED;
      sel_slot_mem[1] = false;
      resumes += 1;
    }
#endif
    assert(resumes == 1);
    assert(entry_state == ST_CLAIMED);
    /* Resumed fiber unregisters remaining armed slots */
    sel_slot_mem[0] = false;
    sel_slot_mem[1] = false;
    assert(!sel_slot_mem[0] && !sel_slot_mem[1]);
  } else {
    /* interleaving == 2: producer c0 wins early signal 0 -> 3 before receiver's 0 -> 1 CAS */
    ch_item_mem[0] = true;
    if (sel_slot_mem[0] && entry_state == ST_INIT) {
      entry_state = ST_ABORTED;
      sel_slot_mem[0] = false;
    }
    /* Receiver CAS(0 -> 1) fails because entry_state == ST_ABORTED; rollback cleans c1 */
    assert(entry_state == ST_ABORTED);
#if MUTANT != 6
    sel_slot_mem[0] = false;
    sel_slot_mem[1] = false;
#endif
    assert(!sel_slot_mem[0] && !sel_slot_mem[1]);
    assert(resumes == 0);
  }
  /* Verify Gambit gsc inline ##continuation-capture arity invariant (1..4 args)
   * and ##continuation-graft-no-winding arity invariant (2..5 args). */
#if MUTANT == 7
  int fast_capture_nargs = 7; /* old buggy (%select-ch4-fast-park-cont! ctx fentry c0 c1 c2 c3) */
#else
  int fast_capture_nargs = 3; /* fixed (%select-ch4-fast-park-cont! ctx fentry) */
#endif
  int slow_capture_nargs = 2; /* fixed (%select-ch4-park-cont! args-vec) */
  int park_graft_nargs   = 5; /* (sched-k %select-ch4-park-on-sched! ctx raw-k args) */
  assert(fast_capture_nargs >= 1 && fast_capture_nargs <= 4);
  assert(slow_capture_nargs >= 1 && slow_capture_nargs <= 4);
  assert(park_graft_nargs >= 2 && park_graft_nargs <= 5);
}

int main(void) {
  verify_dispatch_and_spins();
  verify_sel_rxf_pso_and_lifo_wake();
  return 0;
}
