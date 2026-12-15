// Stage M39 (Phase C92) — Quint Formal Model
// Models:
//   1. Timed writer-fair wait-bit fiber-rwlock: R1 holds read lock, timed W1
//      queued in whead, R2 queued in rhead (writer-fair). Verifies writer-timeout
//      unlink reader-cascade, skip-dead unlock handoff, and RW mutual exclusion.
//   2. Timed fiber-join-set: timed waiter A + live waiter B, skip-dead wakeup.
//   3. Unbounded channel fiber-select: 4-state Dekker registration on sel-rx.

module fiber_timed_rwlock_joinset_unbounded_select_smp {

  // ---- Part 1: Timed Writer-Fair RWLock ----
  var rw_readers: int      // active readers (>= 0)
  var rw_writer: bool      // exclusive writer active
  var rw_has_wait: bool    // bit 1 in packed state
  var rw_q_w1: bool        // timed writer W1 in whead
  var rw_q_r2: bool        // reader R2 in rhead
  var rw_w1_est: int       // 1=PARKED, 2=WOKEN(OWNED), 4=TIMED_OUT
  var rw_w1_wakes: int
  var rw_r2_woken: bool
  var rw_r1_done: bool

  // ---- Part 2: Timed Join-Set ----
  var js_q_a: bool         // timed waiter A queued
  var js_q_b: bool         // live waiter B queued
  var js_a_est: int        // 1=PARKED, 2=WOKEN, 4=TIMED_OUT
  var js_a_wakes: int
  var js_b_woken: bool
  var js_pushed: bool

  // ---- Part 3: Unbounded Channel Select (4-state Dekker) ----
  // sel_st: 0=REG, 1=PARKED, 2=CLAIMED, 3=EARLY_SIGNAL
  var uch_q_len: int
  var uch_rx_wait: bool
  var sel_st: int
  var sel_wakes: int
  var uch_prod_done: bool

  action init = all {
    rw_readers' = 1, rw_writer' = false, rw_has_wait' = true,
    rw_q_w1' = true, rw_q_r2' = true, rw_w1_est' = 1,
    rw_w1_wakes' = 0, rw_r2_woken' = false, rw_r1_done' = false,

    js_q_a' = true, js_q_b' = true, js_a_est' = 1,
    js_a_wakes' = 0, js_b_woken' = false, js_pushed' = false,

    uch_q_len' = 0, uch_rx_wait' = false, sel_st' = 0,
    sel_wakes' = 0, uch_prod_done' = false,
  }

  // ---- Part 1 Actions: Timed RWLock ----
  action rw_w1_timeout = all {
    rw_w1_est == 1,
    rw_w1_est' = 4,
    rw_w1_wakes' = rw_w1_wakes + 1,
    rw_readers' = rw_readers, rw_writer' = rw_writer, rw_has_wait' = rw_has_wait,
    rw_q_w1' = rw_q_w1, rw_q_r2' = rw_q_r2, rw_r2_woken' = rw_r2_woken, rw_r1_done' = rw_r1_done,
    js_q_a' = js_q_a, js_q_b' = js_q_b, js_a_est' = js_a_est,
    js_a_wakes' = js_a_wakes, js_b_woken' = js_b_woken, js_pushed' = js_pushed,
    uch_q_len' = uch_q_len, uch_rx_wait' = uch_rx_wait, sel_st' = sel_st,
    sel_wakes' = sel_wakes, uch_prod_done' = uch_prod_done,
  }

  // W1 unlinks after timeout: if whead becomes empty & no writer active & rhead non-empty,
  // cascades immediately to wake queued reader R2!
  action rw_w1_unlink_cascade = all {
    rw_w1_est == 4,
    rw_q_w1,
    rw_q_w1' = false,
    if (not(rw_writer) and rw_q_r2) all {
      rw_q_r2' = false,
      rw_readers' = rw_readers + 1,
      rw_r2_woken' = true,
      rw_has_wait' = false,
    } else all {
      rw_q_r2' = rw_q_r2,
      rw_readers' = rw_readers,
      rw_r2_woken' = rw_r2_woken,
      rw_has_wait' = rw_q_r2,
    },
    rw_writer' = rw_writer, rw_w1_est' = rw_w1_est,
    rw_w1_wakes' = rw_w1_wakes, rw_r1_done' = rw_r1_done,
    js_q_a' = js_q_a, js_q_b' = js_q_b, js_a_est' = js_a_est,
    js_a_wakes' = js_a_wakes, js_b_woken' = js_b_woken, js_pushed' = js_pushed,
    uch_q_len' = uch_q_len, uch_rx_wait' = uch_rx_wait, sel_st' = sel_st,
    sel_wakes' = sel_wakes, uch_prod_done' = uch_prod_done,
  }

  // R1 read-unlocks: if last reader with waiters, skips dead W1 -> hands to live W1 or wakes R2!
  action rw_r1_unlock = all {
    not(rw_r1_done),
    rw_readers >= 1,
    rw_r1_done' = true,
    if (rw_readers > 1) all {
      rw_readers' = rw_readers - 1,
      rw_writer' = rw_writer,
      rw_has_wait' = rw_has_wait,
      rw_q_w1' = rw_q_w1,
      rw_q_r2' = rw_q_r2,
      rw_w1_est' = rw_w1_est,
      rw_w1_wakes' = rw_w1_wakes,
      rw_r2_woken' = rw_r2_woken,
    } else if (rw_q_w1 and rw_w1_est == 1) all {
      rw_readers' = 0,
      rw_writer' = true,
      rw_q_w1' = false,
      rw_q_r2' = rw_q_r2,
      rw_w1_est' = 2,
      rw_w1_wakes' = rw_w1_wakes + 1,
      rw_has_wait' = rw_q_r2,
      rw_r2_woken' = rw_r2_woken,
    } else if (rw_q_r2) all {
      rw_readers' = 1,
      rw_writer' = false,
      rw_q_w1' = false,
      rw_q_r2' = false,
      rw_w1_est' = rw_w1_est,
      rw_w1_wakes' = rw_w1_wakes,
      rw_has_wait' = false,
      rw_r2_woken' = true,
    } else all {
      rw_readers' = 0,
      rw_writer' = false,
      rw_q_w1' = false,
      rw_q_r2' = false,
      rw_w1_est' = rw_w1_est,
      rw_w1_wakes' = rw_w1_wakes,
      rw_has_wait' = false,
      rw_r2_woken' = rw_r2_woken,
    },
    js_q_a' = js_q_a, js_q_b' = js_q_b, js_a_est' = js_a_est,
    js_a_wakes' = js_a_wakes, js_b_woken' = js_b_woken, js_pushed' = js_pushed,
    uch_q_len' = uch_q_len, uch_rx_wait' = uch_rx_wait, sel_st' = sel_st,
    sel_wakes' = sel_wakes, uch_prod_done' = uch_prod_done,
  }

  // ---- Part 2 Actions: Timed Join-Set ----
  action js_a_timeout = all {
    js_a_est == 1,
    js_a_est' = 4,
    js_a_wakes' = js_a_wakes + 1,
    js_q_a' = js_q_a, js_q_b' = js_q_b, js_b_woken' = js_b_woken, js_pushed' = js_pushed,
    rw_readers' = rw_readers, rw_writer' = rw_writer, rw_has_wait' = rw_has_wait,
    rw_q_w1' = rw_q_w1, rw_q_r2' = rw_q_r2, rw_w1_est' = rw_w1_est,
    rw_w1_wakes' = rw_w1_wakes, rw_r2_woken' = rw_r2_woken, rw_r1_done' = rw_r1_done,
    uch_q_len' = uch_q_len, uch_rx_wait' = uch_rx_wait, sel_st' = sel_st,
    sel_wakes' = sel_wakes, uch_prod_done' = uch_prod_done,
  }

  action js_push_result = all {
    not(js_pushed),
    js_pushed' = true,
    if (js_q_a and js_a_est == 1) all {
      js_q_a' = false,
      js_q_b' = js_q_b,
      js_a_est' = 2,
      js_a_wakes' = js_a_wakes + 1,
      js_b_woken' = js_b_woken,
    } else if (js_q_b) all {
      js_q_a' = false,
      js_q_b' = false,
      js_a_est' = js_a_est,
      js_a_wakes' = js_a_wakes,
      js_b_woken' = true,
    } else all {
      js_q_a' = false,
      js_q_b' = false,
      js_a_est' = js_a_est,
      js_a_wakes' = js_a_wakes,
      js_b_woken' = js_b_woken,
    },
    rw_readers' = rw_readers, rw_writer' = rw_writer, rw_has_wait' = rw_has_wait,
    rw_q_w1' = rw_q_w1, rw_q_r2' = rw_q_r2, rw_w1_est' = rw_w1_est,
    rw_w1_wakes' = rw_w1_wakes, rw_r2_woken' = rw_r2_woken, rw_r1_done' = rw_r1_done,
    uch_q_len' = uch_q_len, uch_rx_wait' = uch_rx_wait, sel_st' = sel_st,
    sel_wakes' = sel_wakes, uch_prod_done' = uch_prod_done,
  }

  // ---- Part 3 Actions: Unbounded Channel Select ----
  action sel_register = all {
    sel_st == 0,
    not(uch_rx_wait),
    uch_rx_wait' = true,
    uch_q_len' = uch_q_len, sel_st' = sel_st, sel_wakes' = sel_wakes,
    uch_prod_done' = uch_prod_done,
    rw_readers' = rw_readers, rw_writer' = rw_writer, rw_has_wait' = rw_has_wait,
    rw_q_w1' = rw_q_w1, rw_q_r2' = rw_q_r2, rw_w1_est' = rw_w1_est,
    rw_w1_wakes' = rw_w1_wakes, rw_r2_woken' = rw_r2_woken, rw_r1_done' = rw_r1_done,
    js_q_a' = js_q_a, js_q_b' = js_q_b, js_a_est' = js_a_est,
    js_a_wakes' = js_a_wakes, js_b_woken' = js_b_woken, js_pushed' = js_pushed,
  }

  action sel_commit_park = all {
    sel_st == 0,
    uch_rx_wait,
    if (uch_q_len > 0) all {
      sel_st' = 3,
      uch_rx_wait' = false,
    } else all {
      sel_st' = 1,
      uch_rx_wait' = uch_rx_wait,
    },
    uch_q_len' = uch_q_len, sel_wakes' = sel_wakes, uch_prod_done' = uch_prod_done,
    rw_readers' = rw_readers, rw_writer' = rw_writer, rw_has_wait' = rw_has_wait,
    rw_q_w1' = rw_q_w1, rw_q_r2' = rw_q_r2, rw_w1_est' = rw_w1_est,
    rw_w1_wakes' = rw_w1_wakes, rw_r2_woken' = rw_r2_woken, rw_r1_done' = rw_r1_done,
    js_q_a' = js_q_a, js_q_b' = js_q_b, js_a_est' = js_a_est,
    js_a_wakes' = js_a_wakes, js_b_woken' = js_b_woken, js_pushed' = js_pushed,
  }

  action uch_send_and_wake_sel = all {
    not(uch_prod_done),
    uch_prod_done' = true,
    uch_q_len' = uch_q_len + 1,
    if (uch_rx_wait) all {
      uch_rx_wait' = false,
      if (sel_st == 1) all {
        sel_st' = 2,
        sel_wakes' = sel_wakes + 1,
      } else if (sel_st == 0) all {
        sel_st' = 3,
        sel_wakes' = sel_wakes,
      } else all {
        sel_st' = sel_st,
        sel_wakes' = sel_wakes,
      }
    } else all {
      uch_rx_wait' = uch_rx_wait,
      sel_st' = sel_st,
      sel_wakes' = sel_wakes,
    },
    rw_readers' = rw_readers, rw_writer' = rw_writer, rw_has_wait' = rw_has_wait,
    rw_q_w1' = rw_q_w1, rw_q_r2' = rw_q_r2, rw_w1_est' = rw_w1_est,
    rw_w1_wakes' = rw_w1_wakes, rw_r2_woken' = rw_r2_woken, rw_r1_done' = rw_r1_done,
    js_q_a' = js_q_a, js_q_b' = js_q_b, js_a_est' = js_a_est,
    js_a_wakes' = js_a_wakes, js_b_woken' = js_b_woken, js_pushed' = js_pushed,
  }

  action step = any {
    rw_w1_timeout, rw_w1_unlink_cascade, rw_r1_unlock,
    js_a_timeout, js_push_result,
    sel_register, sel_commit_park, uch_send_and_wake_sel,
  }

  // ---- Safety Invariants ----
  val inv_rw_mutual_exclusion =
    not(rw_writer and rw_readers > 0) and
    not(rw_w1_est == 4 and rw_writer) and
    rw_w1_wakes <= 1

  val inv_rw_no_stranded_reader =
    (rw_r1_done and rw_w1_est == 4) implies rw_r2_woken

  val inv_js_sound =
    js_a_wakes <= 1 and
    ((js_pushed and js_a_est == 4) implies js_b_woken)

  val inv_uch_sel_dekker =
    sel_wakes <= 1 and
    not(uch_prod_done and uch_q_len > 0 and sel_st == 1)

  val inv_all =
    inv_rw_mutual_exclusion and
    inv_rw_no_stranded_reader and
    inv_js_sound and
    inv_uch_sel_dekker

  // ---- Deterministic Scenarios ----
  run rwWriterTimeoutUnlinkCascadesReaderR2Test =
    init.then(rw_w1_timeout).then(rw_w1_unlink_cascade)
      .expect(rw_readers == 2 and rw_r2_woken and not(rw_has_wait) and inv_all)

  run rwWriterTimeoutBeforeUnlockGrantsR2Test =
    init.then(rw_w1_timeout).then(rw_r1_unlock)
      .expect(rw_readers == 1 and not(rw_writer) and rw_r2_woken and inv_all)

  run rwLiveWriterTakesExclusiveOnR1UnlockTest =
    init.then(rw_r1_unlock)
      .expect(rw_writer and rw_readers == 0 and rw_w1_est == 2 and rw_has_wait and inv_all)

  run jsTimedWaiterTimeoutSkipsToLiveBTest =
    init.then(js_a_timeout).then(js_push_result)
      .expect(js_b_woken and js_a_wakes == 1 and inv_all)

  run uchSelectParkedWokenBySendTest =
    init.then(sel_register).then(sel_commit_park).then(uch_send_and_wake_sel)
      .expect(sel_st == 2 and sel_wakes == 1 and not(uch_rx_wait) and inv_all)
}
