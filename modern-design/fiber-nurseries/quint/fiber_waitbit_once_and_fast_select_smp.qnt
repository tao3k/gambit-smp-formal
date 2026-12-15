// Stage M32 (Phase C85) Formal Model:
//   1. 4-State Waiter-Bit-in-State Poison-Free `fiber-once`:
//      0=UNINIT, 1=RUNNING (no waiters), 3=RUNNING_WAITERS (>=1 waiters), 2=DONE.
//      - Uncontended commit CAS(1 -> 2) skips lock completely.
//      - Contended commit sees 3 -> stores 2 and wakes all parked waiters.
//      - Poison-free rollback CAS(1 -> 0) skips lock; rollback on 3 resets to 0
//        and wakes all parked waiters so next caller retries cleanly.
//   2. Zero-Allocation Inline Fast-Poll `fiber-select` + Fallback:
//      - Carrier-local rotating cursor polls all N clauses once with zero ops-list
//        allocation; falls back to Dekker registration iff all N clauses miss.

module fiber_waitbit_once_and_fast_select_smp {
  // === Subsystem 1: 4-state waiter-bit fiber-once ===
  // state: 0=UNINIT, 1=RUNNING, 2=DONE, 3=RUNNING_WAITERS
  var once_state: int
  var once_val: int
  var once_waiters: int
  var once_woken: int
  var once_init_runs: int

  // === Subsystem 2: Inline fast-poll fiber-select (2 channels) ===
  var ch0_ready: bool
  var ch1_ready: bool
  var rr_cursor: int
  var sel_winner: int     // -1=none, 0=ch0, 1=ch1, 2=parked
  var sel_fast_hits: int
  var sel_slow_parks: int

  action init = all {
    once_state' = 0,
    once_val' = 0,
    once_waiters' = 0,
    once_woken' = 0,
    once_init_runs' = 0,
    ch0_ready' = false,
    ch1_ready' = false,
    rr_cursor' = 0,
    sel_winner' = -1,
    sel_fast_hits' = 0,
    sel_slow_parks' = 0,
  }

  // --- Subsystem 1 actions (4-state waiter-bit fiber-once) ---
  action once_start = all {
    once_state == 0,
    once_state' = 1,
    once_val' = 0,
    once_waiters' = 0,
    once_woken' = once_woken,
    once_init_runs' = once_init_runs + 1,
    ch0_ready' = ch0_ready, ch1_ready' = ch1_ready, rr_cursor' = rr_cursor,
    sel_winner' = sel_winner, sel_fast_hits' = sel_fast_hits, sel_slow_parks' = sel_slow_parks,
  }

  action once_waiter_park = all {
    once_state == 1 or once_state == 3,
    once_waiters < 3,
    // Under once.lock: CAS(1 -> 3) or stay 3, push waiter
    once_state' = 3,
    once_val' = once_val,
    once_waiters' = once_waiters + 1,
    once_woken' = once_woken,
    once_init_runs' = once_init_runs,
    ch0_ready' = ch0_ready, ch1_ready' = ch1_ready, rr_cursor' = rr_cursor,
    sel_winner' = sel_winner, sel_fast_hits' = sel_fast_hits, sel_slow_parks' = sel_slow_parks,
  }

  action once_commit_fast = all {
    once_state == 1,
    // Release CAS(1 -> 2): zero spinlock when no waiters!
    once_val' = 99,
    once_state' = 2,
    once_waiters' = 0,
    once_woken' = once_woken,
    once_init_runs' = once_init_runs,
    ch0_ready' = ch0_ready, ch1_ready' = ch1_ready, rr_cursor' = rr_cursor,
    sel_winner' = sel_winner, sel_fast_hits' = sel_fast_hits, sel_slow_parks' = sel_slow_parks,
  }

  action once_commit_contended = all {
    once_state == 3,
    // Under lock: store 2 and wake all parked waiters
    once_val' = 99,
    once_state' = 2,
    once_waiters' = 0,
    once_woken' = once_woken + once_waiters,
    once_init_runs' = once_init_runs,
    ch0_ready' = ch0_ready, ch1_ready' = ch1_ready, rr_cursor' = rr_cursor,
    sel_winner' = sel_winner, sel_fast_hits' = sel_fast_hits, sel_slow_parks' = sel_slow_parks,
  }

  action once_rollback_fast = all {
    once_state == 1,
    // Release CAS(1 -> 0): poison-free rollback with zero lock
    once_val' = 0,
    once_state' = 0,
    once_waiters' = 0,
    once_woken' = once_woken,
    once_init_runs' = once_init_runs,
    ch0_ready' = ch0_ready, ch1_ready' = ch1_ready, rr_cursor' = rr_cursor,
    sel_winner' = sel_winner, sel_fast_hits' = sel_fast_hits, sel_slow_parks' = sel_slow_parks,
  }

  action once_rollback_contended = all {
    once_state == 3,
    // Under lock: store 0 and wake all parked waiters to retry
    once_val' = 0,
    once_state' = 0,
    once_waiters' = 0,
    once_woken' = once_woken + once_waiters,
    once_init_runs' = once_init_runs,
    ch0_ready' = ch0_ready, ch1_ready' = ch1_ready, rr_cursor' = rr_cursor,
    sel_winner' = sel_winner, sel_fast_hits' = sel_fast_hits, sel_slow_parks' = sel_slow_parks,
  }

  // --- Subsystem 2 actions (Inline fast-poll fiber-select) ---
  action ch0_produce = all {
    not(ch0_ready),
    ch0_ready' = true, ch1_ready' = ch1_ready, rr_cursor' = rr_cursor,
    // Producing onto ch0 wakes any parked select (clears sel_winner == 2)
    sel_winner' = if (sel_winner == 2) -1 else sel_winner,
    sel_fast_hits' = sel_fast_hits, sel_slow_parks' = sel_slow_parks,
    once_state' = once_state, once_val' = once_val, once_waiters' = once_waiters,
    once_woken' = once_woken, once_init_runs' = once_init_runs,
  }

  action ch1_produce = all {
    not(ch1_ready),
    ch0_ready' = ch0_ready, ch1_ready' = true, rr_cursor' = rr_cursor,
    sel_winner' = if (sel_winner == 2) -1 else sel_winner,
    sel_fast_hits' = sel_fast_hits, sel_slow_parks' = sel_slow_parks,
    once_state' = once_state, once_val' = once_val, once_waiters' = once_waiters,
    once_woken' = once_woken, once_init_runs' = once_init_runs,
  }

  action select_inline_poll = all {
    val start = rr_cursor % 2
    all {
      rr_cursor' = rr_cursor + 1,
      if (start == 0) (
        if (ch0_ready) all {
          ch0_ready' = false, ch1_ready' = ch1_ready,
          sel_winner' = 0, sel_fast_hits' = sel_fast_hits + 1, sel_slow_parks' = sel_slow_parks,
        } else if (ch1_ready) all {
          ch0_ready' = ch0_ready, ch1_ready' = false,
          sel_winner' = 1, sel_fast_hits' = sel_fast_hits + 1, sel_slow_parks' = sel_slow_parks,
        } else all {
          ch0_ready' = false, ch1_ready' = false,
          sel_winner' = 2, sel_fast_hits' = sel_fast_hits, sel_slow_parks' = sel_slow_parks + 1,
        }
      ) else (
        if (ch1_ready) all {
          ch0_ready' = ch0_ready, ch1_ready' = false,
          sel_winner' = 1, sel_fast_hits' = sel_fast_hits + 1, sel_slow_parks' = sel_slow_parks,
        } else if (ch0_ready) all {
          ch0_ready' = false, ch1_ready' = ch1_ready,
          sel_winner' = 0, sel_fast_hits' = sel_fast_hits + 1, sel_slow_parks' = sel_slow_parks,
        } else all {
          ch0_ready' = false, ch1_ready' = false,
          sel_winner' = 2, sel_fast_hits' = sel_fast_hits, sel_slow_parks' = sel_slow_parks + 1,
        }
      ),
    },
    once_state' = once_state, once_val' = once_val, once_waiters' = once_waiters,
    once_woken' = once_woken, once_init_runs' = once_init_runs,
  }

  action step = any {
    once_start,
    once_waiter_park,
    once_commit_fast,
    once_commit_contended,
    once_rollback_fast,
    once_rollback_contended,
    ch0_produce,
    ch1_produce,
    select_inline_poll,
  }

  // === Safety Invariants ===
  val inv_once_waitbit_exact =
    (once_state == 0 or once_state == 1 or once_state == 2 or once_state == 3)
    and ((once_waiters > 0) implies once_state == 3)
    and ((once_state == 0 or once_state == 1 or once_state == 2) implies once_waiters == 0)
    and ((once_state == 2) implies once_val == 99)
    and ((once_state != 2) implies once_val == 0)

  val inv_select_no_missed_ready =
    (sel_winner == 2 implies (not(ch0_ready) and not(ch1_ready)))

  val inv_all = inv_once_waitbit_exact and inv_select_no_missed_ready

  // === Deterministic Tests ===
  run test_once_uncontended_fast_commit =
    init.then(once_start).then(once_commit_fast)
        .expect(once_state == 2 and once_val == 99 and once_waiters == 0 and inv_all)

  run test_once_contended_commit_wakes_all =
    init.then(once_start).then(once_waiter_park).then(once_waiter_park)
        .expect(once_state == 3 and once_waiters == 2)
        .then(once_commit_contended)
        .expect(once_state == 2 and once_waiters == 0 and once_woken == 2 and inv_all)

  run test_once_contended_rollback_then_retry =
    init.then(once_start).then(once_waiter_park)
        .then(once_rollback_contended)
        .expect(once_state == 0 and once_waiters == 0 and once_woken == 1)
        .then(once_start).then(once_commit_fast)
        .expect(once_state == 2 and once_val == 99 and once_init_runs == 2 and inv_all)

  run test_select_fair_rotation_zero_alloc =
    init.then(ch0_produce).then(ch1_produce)
        .then(select_inline_poll)
        .expect(sel_winner == 0 and ch1_ready)
        .then(ch0_produce)
        .then(select_inline_poll)
        .expect(sel_winner == 1 and ch0_ready and sel_fast_hits == 2 and inv_all)

  run test_select_fallback_only_when_all_empty =
    init.then(select_inline_poll)
        .expect(sel_winner == 2 and sel_slow_parks == 1 and inv_all)
}
