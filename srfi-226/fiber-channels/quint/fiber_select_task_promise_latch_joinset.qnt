// Protocol (Protocol): Formal SMP model for zero-channel native `fiber-select`
// integration of the remaining 4 async/sync handles:
//   (A) `fiber-task` & `fiber-promise` (OK/ERR propagation, 0 channel alloc),
//   (B) `fiber-latch` (atomic countdown to 0, broadcast wake, 0 channel alloc),
//   (C) `fiber-join-set` (completion-order stream, pending==0 EOF, cancel-safe).

module fiber_select_task_promise_latch_joinset {
  // -------------------------------------------------------------------------
  // Part A: Zero-channel fiber-task / fiber-promise in fiber-select
  // -------------------------------------------------------------------------
  var tp_state: int       // 0=PENDING, 1=OK, 2=ERR
  var tp_ch_alloc: int    // must stay 0!
  var tp_sel_reg: bool
  var tp_other_ready: bool
  var tp_phase: int       // 0=IDLE, 1=REG_ARMING, 2=PARKED, 3=DONE_OK, 4=DONE_ERR, 5=DONE_OTHER
  var tp_est: int         // 0=REG, 1=PARKED, 2=CLAIMED, 3=EARLY
  var tp_wakes: int

  // -------------------------------------------------------------------------
  // Part B: Zero-channel fiber-latch in fiber-select
  // -------------------------------------------------------------------------
  var l_cnt: int          // starts at 2, counts down to 0
  var l_ch_alloc: int     // must stay 0!
  var l_sel_reg: bool
  var l_other_ready: bool
  var l_phase: int        // 0=IDLE, 1=REG_ARMING, 2=PARKED, 3=DONE_ZERO, 4=DONE_OTHER
  var l_est: int
  var l_wakes: int

  // -------------------------------------------------------------------------
  // Part C: Zero-channel fiber-join-set in fiber-select
  // -------------------------------------------------------------------------
  var js_spawned: int     // starts at 2
  var js_pending: int     // active + buffered done (starts at 2)
  var js_done: int        // completed results buffered in done-q (<= js_pending)
  var js_consumed: int    // results delivered to caller
  var js_sel_reg: bool
  var js_other_ready: bool
  var js_phase: int       // 0=IDLE, 1=REG_ARMING, 2=PARKED, 3=DONE_RES, 4=DONE_EOF, 5=DONE_OTHER
  var js_est: int
  var js_wakes: int

  action init = all {
    tp_state' = 0,
    tp_ch_alloc' = 0,
    tp_sel_reg' = false,
    tp_other_ready' = false,
    tp_phase' = 0,
    tp_est' = 0,
    tp_wakes' = 0,

    l_cnt' = 2,
    l_ch_alloc' = 0,
    l_sel_reg' = false,
    l_other_ready' = false,
    l_phase' = 0,
    l_est' = 0,
    l_wakes' = 0,

    js_spawned' = 2,
    js_pending' = 2,
    js_done' = 0,
    js_consumed' = 0,
    js_sel_reg' = false,
    js_other_ready' = false,
    js_phase' = 0,
    js_est' = 0,
    js_wakes' = 0,
  }

  action keepTp = all {
    tp_state' = tp_state,
    tp_ch_alloc' = tp_ch_alloc,
    tp_sel_reg' = tp_sel_reg,
    tp_other_ready' = tp_other_ready,
    tp_phase' = tp_phase,
    tp_est' = tp_est,
    tp_wakes' = tp_wakes,
  }

  action keepL = all {
    l_cnt' = l_cnt,
    l_ch_alloc' = l_ch_alloc,
    l_sel_reg' = l_sel_reg,
    l_other_ready' = l_other_ready,
    l_phase' = l_phase,
    l_est' = l_est,
    l_wakes' = l_wakes,
  }

  action keepJs = all {
    js_spawned' = js_spawned,
    js_pending' = js_pending,
    js_done' = js_done,
    js_consumed' = js_consumed,
    js_sel_reg' = js_sel_reg,
    js_other_ready' = js_other_ready,
    js_phase' = js_phase,
    js_est' = js_est,
    js_wakes' = js_wakes,
  }

  // =========================================================================
  // Part A: fiber-task / fiber-promise actions
  // =========================================================================

  action tpComplete(isErr: bool): bool = all {
    tp_state == 0,
    tp_state' = if (isErr) 2 else 1,
    tp_ch_alloc' = tp_ch_alloc,
    tp_other_ready' = tp_other_ready,
    if (tp_sel_reg) {
      all {
        tp_sel_reg' = false,
        if (tp_est == 0) {
          all { tp_est' = 3, tp_wakes' = tp_wakes, tp_phase' = tp_phase }
        } else if (tp_est == 1) {
          all { tp_est' = 2, tp_wakes' = tp_wakes + 1, tp_phase' = 0 }
        } else {
          all { tp_est' = tp_est, tp_wakes' = tp_wakes, tp_phase' = tp_phase }
        }
      }
    } else {
      all { tp_sel_reg' = false, tp_est' = tp_est, tp_wakes' = tp_wakes, tp_phase' = tp_phase }
    },
    keepL,
    keepJs,
  }

  action tpOtherReady = all {
    not(tp_other_ready),
    tp_other_ready' = true,
    tp_state' = tp_state,
    tp_ch_alloc' = tp_ch_alloc,
    if (tp_phase == 1 or tp_phase == 2) {
      if (tp_est == 0) {
        all { tp_est' = 3, tp_wakes' = tp_wakes, tp_phase' = tp_phase, tp_sel_reg' = tp_sel_reg }
      } else if (tp_est == 1) {
        all { tp_est' = 2, tp_wakes' = tp_wakes + 1, tp_phase' = 0, tp_sel_reg' = false }
      } else {
        all { tp_est' = tp_est, tp_wakes' = tp_wakes, tp_phase' = tp_phase, tp_sel_reg' = tp_sel_reg }
      }
    } else {
      all { tp_est' = tp_est, tp_wakes' = tp_wakes, tp_phase' = tp_phase, tp_sel_reg' = tp_sel_reg }
    },
    keepL,
    keepJs,
  }

  action tpSelectPollWin(preferOther: bool): bool = all {
    tp_phase == 0,
    tp_state > 0 or tp_other_ready,
    if (preferOther and tp_other_ready) {
      tp_phase' = 5
    } else if (tp_state == 1) {
      tp_phase' = 3
    } else if (tp_state == 2) {
      tp_phase' = 4
    } else {
      tp_phase' = 5
    },
    tp_state' = tp_state,
    tp_ch_alloc' = tp_ch_alloc,
    tp_sel_reg' = tp_sel_reg,
    tp_other_ready' = tp_other_ready,
    tp_est' = tp_est,
    tp_wakes' = tp_wakes,
    keepL,
    keepJs,
  }

  action tpSelectRegister = all {
    tp_phase == 0,
    tp_state == 0,
    not(tp_other_ready),
    tp_sel_reg' = true,
    tp_est' = 0,
    tp_wakes' = 0,
    tp_phase' = 1,
    tp_state' = tp_state,
    tp_ch_alloc' = tp_ch_alloc,
    tp_other_ready' = tp_other_ready,
    keepL,
    keepJs,
  }

  action tpSelectCommitPark = all {
    tp_phase == 1,
    if (tp_state > 0 or tp_other_ready or tp_est != 0) {
      all { tp_est' = 3, tp_sel_reg' = false, tp_phase' = 0 }
    } else {
      all { tp_est' = 1, tp_sel_reg' = tp_sel_reg, tp_phase' = 2 }
    },
    tp_state' = tp_state,
    tp_ch_alloc' = tp_ch_alloc,
    tp_other_ready' = tp_other_ready,
    tp_wakes' = tp_wakes,
    keepL,
    keepJs,
  }

  // =========================================================================
  // Part B: fiber-latch actions
  // =========================================================================

  action latchCountDown = all {
    l_cnt > 0,
    val nxt = l_cnt - 1
    all {
      l_cnt' = nxt,
      l_ch_alloc' = l_ch_alloc,
      l_other_ready' = l_other_ready,
      if (nxt == 0 and l_sel_reg) {
        all {
          l_sel_reg' = false,
          if (l_est == 0) {
            all { l_est' = 3, l_wakes' = l_wakes, l_phase' = l_phase }
          } else if (l_est == 1) {
            all { l_est' = 2, l_wakes' = l_wakes + 1, l_phase' = 0 }
          } else {
            all { l_est' = l_est, l_wakes' = l_wakes, l_phase' = l_phase }
          }
        }
      } else {
        all { l_sel_reg' = l_sel_reg, l_est' = l_est, l_wakes' = l_wakes, l_phase' = l_phase }
      },
    },
    keepTp,
    keepJs,
  }

  action latchSelectPollWin(preferOther: bool): bool = all {
    l_phase == 0,
    l_cnt == 0 or l_other_ready,
    if (preferOther and l_other_ready) {
      l_phase' = 4
    } else if (l_cnt == 0) {
      l_phase' = 3
    } else {
      l_phase' = 4
    },
    l_cnt' = l_cnt,
    l_ch_alloc' = l_ch_alloc,
    l_sel_reg' = l_sel_reg,
    l_other_ready' = l_other_ready,
    l_est' = l_est,
    l_wakes' = l_wakes,
    keepTp,
    keepJs,
  }

  action latchSelectRegister = all {
    l_phase == 0,
    l_cnt > 0,
    not(l_other_ready),
    l_sel_reg' = true,
    l_est' = 0,
    l_wakes' = 0,
    l_phase' = 1,
    l_cnt' = l_cnt,
    l_ch_alloc' = l_ch_alloc,
    l_other_ready' = l_other_ready,
    keepTp,
    keepJs,
  }

  action latchSelectCommitPark = all {
    l_phase == 1,
    if (l_cnt == 0 or l_other_ready or l_est != 0) {
      all { l_est' = 3, l_sel_reg' = false, l_phase' = 0 }
    } else {
      all { l_est' = 1, l_sel_reg' = l_sel_reg, l_phase' = 2 }
    },
    l_cnt' = l_cnt,
    l_ch_alloc' = l_ch_alloc,
    l_other_ready' = l_other_ready,
    l_wakes' = l_wakes,
    keepTp,
    keepJs,
  }

  // =========================================================================
  // Part C: fiber-join-set actions
  // =========================================================================

  // Running task completes & pushes result into done queue under js.lock
  action jsPushResult = all {
    js_done < js_pending,
    js_done' = js_done + 1,
    js_spawned' = js_spawned,
    js_pending' = js_pending,
    js_consumed' = js_consumed,
    js_other_ready' = js_other_ready,
    if (js_sel_reg) {
      all {
        js_sel_reg' = false,
        if (js_est == 0) {
          all { js_est' = 3, js_wakes' = js_wakes, js_phase' = js_phase }
        } else if (js_est == 1) {
          all { js_est' = 2, js_wakes' = js_wakes + 1, js_phase' = 0 }
        } else {
          all { js_est' = js_est, js_wakes' = js_wakes, js_phase' = js_phase }
        }
      }
    } else {
      all { js_sel_reg' = false, js_est' = js_est, js_wakes' = js_wakes, js_phase' = js_phase }
    },
    keepTp,
    keepL,
  }

  action jsOtherReady = all {
    not(js_other_ready),
    js_other_ready' = true,
    js_spawned' = js_spawned,
    js_pending' = js_pending,
    js_done' = js_done,
    js_consumed' = js_consumed,
    if (js_phase == 1 or js_phase == 2) {
      if (js_est == 0) {
        all { js_est' = 3, js_wakes' = js_wakes, js_phase' = js_phase, js_sel_reg' = js_sel_reg }
      } else if (js_est == 1) {
        all { js_est' = 2, js_wakes' = js_wakes + 1, js_phase' = 0, js_sel_reg' = false }
      } else {
        all { js_est' = js_est, js_wakes' = js_wakes, js_phase' = js_phase, js_sel_reg' = js_sel_reg }
      }
    } else {
      all { js_est' = js_est, js_wakes' = js_wakes, js_phase' = js_phase, js_sel_reg' = js_sel_reg }
    },
    keepTp,
    keepL,
  }

  // Select poll wins join-set result, EOF (pending == 0), or other arm (cancel-safe!)
  action jsSelectPollWin(preferOther: bool): bool = all {
    js_phase == 0,
    js_done > 0 or js_pending == 0 or js_other_ready,
    if (preferOther and js_other_ready) {
      all {
        js_phase' = 5, // DONE_OTHER (cancel-safe: done/pending/consumed unchanged!)
        js_done' = js_done,
        js_pending' = js_pending,
        js_consumed' = js_consumed,
      }
    } else if (js_done > 0) {
      all {
        js_phase' = 3, // DONE_RES
        js_done' = js_done - 1,
        js_pending' = js_pending - 1,
        js_consumed' = js_consumed + 1,
      }
    } else if (js_pending == 0) {
      all {
        js_phase' = 4, // DONE_EOF
        js_done' = js_done,
        js_pending' = js_pending,
        js_consumed' = js_consumed,
      }
    } else {
      all {
        js_phase' = 5,
        js_done' = js_done,
        js_pending' = js_pending,
        js_consumed' = js_consumed,
      }
    },
    js_spawned' = js_spawned,
    js_sel_reg' = js_sel_reg,
    js_other_ready' = js_other_ready,
    js_est' = js_est,
    js_wakes' = js_wakes,
    keepTp,
    keepL,
  }

  action jsSelectReset = all {
    js_phase == 3 or js_phase == 5,
    js_phase' = 0,
    js_est' = 0,
    js_wakes' = 0,
    js_spawned' = js_spawned,
    js_pending' = js_pending,
    js_done' = js_done,
    js_consumed' = js_consumed,
    js_sel_reg' = js_sel_reg,
    js_other_ready' = js_other_ready,
    keepTp,
    keepL,
  }

  action jsSelectRegister = all {
    js_phase == 0,
    js_done == 0,
    js_pending > 0,
    not(js_other_ready),
    js_sel_reg' = true,
    js_est' = 0,
    js_wakes' = 0,
    js_phase' = 1,
    js_spawned' = js_spawned,
    js_pending' = js_pending,
    js_done' = js_done,
    js_consumed' = js_consumed,
    js_other_ready' = js_other_ready,
    keepTp,
    keepL,
  }

  action jsSelectCommitPark = all {
    js_phase == 1,
    if (js_done > 0 or js_pending == 0 or js_other_ready or js_est != 0) {
      all { js_est' = 3, js_sel_reg' = false, js_phase' = 0 }
    } else {
      all { js_est' = 1, js_sel_reg' = js_sel_reg, js_phase' = 2 }
    },
    js_spawned' = js_spawned,
    js_pending' = js_pending,
    js_done' = js_done,
    js_consumed' = js_consumed,
    js_other_ready' = js_other_ready,
    js_wakes' = js_wakes,
    keepTp,
    keepL,
  }

  action step = any {
    tpComplete(false),
    tpComplete(true),
    tpOtherReady,
    tpSelectPollWin(false),
    tpSelectPollWin(true),
    tpSelectRegister,
    tpSelectCommitPark,

    latchCountDown,
    latchSelectPollWin(false),
    latchSelectRegister,
    latchSelectCommitPark,

    jsPushResult,
    jsOtherReady,
    jsSelectPollWin(false),
    jsSelectPollWin(true),
    jsSelectReset,
    jsSelectRegister,
    jsSelectCommitPark,
  }

  // =========================================================================
  // Safety Invariants
  // =========================================================================
  val tpInv =
    tp_ch_alloc == 0 and
    tp_wakes <= 1 and
    ((tp_phase == 3) implies (tp_state == 1)) and
    ((tp_phase == 4) implies (tp_state == 2)) and
    ((tp_phase == 5) implies not(tp_sel_reg))

  val latchInv =
    l_ch_alloc == 0 and
    l_cnt >= 0 and
    l_wakes <= 1 and
    ((l_phase == 3) implies (l_cnt == 0))

  val jsInv =
    js_pending >= 0 and
    js_done >= 0 and
    js_done <= js_pending and
    js_consumed + js_pending == js_spawned and
    js_wakes <= 1 and
    ((js_phase == 4) implies (js_pending == 0 and js_done == 0 and js_consumed == js_spawned))

  val Inv = tpInv and latchInv and jsInv

  // =========================================================================
  // Deterministic Unit Traces (run *Test)
  // =========================================================================

  run taskOkZeroChannelWakeTest =
    init
      .then(tpSelectRegister)
      .then(tpSelectCommitPark)
      .then(tpComplete(false))
      .then(tpSelectPollWin(false))
      .expect(Inv and tp_phase == 3 and tp_ch_alloc == 0 and tp_wakes == 1)

  run promiseErrZeroChannelWakeTest =
    init
      .then(tpSelectRegister)
      .then(tpSelectCommitPark)
      .then(tpComplete(true))
      .then(tpSelectPollWin(false))
      .expect(Inv and tp_phase == 4 and tp_ch_alloc == 0 and tp_wakes == 1)

  run taskCancelSafeOtherArmTest =
    init
      .then(tpSelectRegister)
      .then(tpSelectCommitPark)
      .then(tpOtherReady)
      .then(tpSelectPollWin(true))
      .expect(Inv and tp_phase == 5 and not(tp_sel_reg) and tp_state == 0)

  run latchCountdownZeroWakeTest =
    init
      .then(latchSelectRegister)
      .then(latchSelectCommitPark)
      .then(latchCountDown) // 2 -> 1 (still parked)
      .expect(Inv and l_cnt == 1 and l_phase == 2 and l_wakes == 0)
      .then(latchCountDown) // 1 -> 0 (wakes!)
      .then(latchSelectPollWin(false))
      .expect(Inv and l_phase == 3 and l_cnt == 0 and l_ch_alloc == 0 and l_wakes == 1)

  run joinSetStreamAllAndEofTest =
    init
      .then(jsSelectRegister)
      .then(jsSelectCommitPark)
      .then(jsPushResult)
      .then(jsSelectPollWin(false))
      .then(jsSelectReset)
      .then(jsPushResult)
      .then(jsSelectPollWin(false))
      .then(jsSelectReset)
      .then(jsSelectPollWin(false))
      .expect(Inv and js_phase == 4 and js_consumed == 2 and js_pending == 0)

  run joinSetCancelSafeOtherArmTest =
    init
      .then(jsPushResult)
      .then(jsOtherReady)
      .then(jsSelectPollWin(true))
      .expect(Inv and js_phase == 5 and js_done == 1 and js_consumed == 0 and js_pending == 2)
}
