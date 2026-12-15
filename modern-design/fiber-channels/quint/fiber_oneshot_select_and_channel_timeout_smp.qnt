// Stage M40 (Phase C93) — Quint Formal Model
// Models:
//   1. Lock-free 9-state cancel-safe fiber-oneshot in fiber-select:
//      os_st: 0=EMPTY, 2=SENT, 6=CLOSED, 9=SELECT_WAITING
//      sel_st: 0=REG, 1=PARKED, 2=CLAIMED, 3=EARLY_SIGNAL
//      Verifies cancel-safety (payload preserved in SENT(2) even if select unregisters),
//      clean rollback 9->0 on unregister when unsent, single-wake, and zero lost wakeup.
//   2. Direct single-channel fiber-send-timeout! racing channel close!:
//      Verifies immediate wakeup and closed-channel error reporting (zero spin).

module fiber_oneshot_select_and_channel_timeout_smp {

  // ---- Part 1: 9-State Cancel-Safe Oneshot Select ----
  var os_st: int       // 0=EMPTY, 2=SENT, 6=CLOSED, 9=SELECT_WAITING
  var os_val: int      // 0=none, 99=payload
  var os_sent: bool
  var os_closed: bool
  var sel_st: int      // 0=REG, 1=PARKED, 2=CLAIMED, 3=EARLY_SIGNAL
  var sel_reg: bool    // whether selector attempted registration
  var sel_unreg: bool  // whether selector unregistered after other arm/timeout won
  var sel_wakes: int

  // ---- Part 2: Direct fiber-send-timeout! vs close! ----
  var ch_closed: bool
  var ch_sw_reg: bool  // waiter registered in sel-send-waiters
  var sw_st: int       // 0=REG, 1=PARKED, 2=CLAIMED, 3=EARLY
  var sw_wakes: int
  var sw_err_closed: bool

  action init = all {
    os_st' = 0, os_val' = 0, os_sent' = false, os_closed' = false,
    sel_st' = 0, sel_reg' = false, sel_unreg' = false, sel_wakes' = 0,

    ch_closed' = false, ch_sw_reg' = false,
    sw_st' = 0, sw_wakes' = 0, sw_err_closed' = false,
  }

  // ---- Part 1 Actions: Oneshot Select ----
  action os_sel_register = all {
    not(sel_reg),
    sel_st == 0,
    sel_reg' = true,
    os_st' = if (os_st == 0) 9 else os_st,
    os_val' = os_val, os_sent' = os_sent, os_closed' = os_closed,
    sel_st' = sel_st, sel_unreg' = sel_unreg, sel_wakes' = sel_wakes,
    ch_closed' = ch_closed, ch_sw_reg' = ch_sw_reg,
    sw_st' = sw_st, sw_wakes' = sw_wakes, sw_err_closed' = sw_err_closed,
  }

  action os_sel_commit_park = all {
    sel_reg,
    sel_st == 0,
    if (os_st == 2 or os_st == 6) all {
      sel_st' = 3,
      os_st' = os_st,
    } else all {
      sel_st' = 1,
      os_st' = os_st,
    },
    os_val' = os_val, os_sent' = os_sent, os_closed' = os_closed,
    sel_reg' = sel_reg, sel_unreg' = sel_unreg, sel_wakes' = sel_wakes,
    ch_closed' = ch_closed, ch_sw_reg' = ch_sw_reg,
    sw_st' = sw_st, sw_wakes' = sw_wakes, sw_err_closed' = sw_err_closed,
  }

  // Another select arm or timer wins -> claims sel (1->2) and unregisters oneshot (9->0)
  action os_sel_other_arm_wins_and_unregister = all {
    sel_reg,
    not(sel_unreg),
    sel_st == 1,
    sel_st' = 2,
    sel_wakes' = sel_wakes + 1,
    sel_unreg' = true,
    os_st' = if (os_st == 9) 0 else os_st,
    os_val' = os_val, os_sent' = os_sent, os_closed' = os_closed,
    sel_reg' = sel_reg,
    ch_closed' = ch_closed, ch_sw_reg' = ch_sw_reg,
    sw_st' = sw_st, sw_wakes' = sw_wakes, sw_err_closed' = sw_err_closed,
  }

  // Producer sends 99: transitions 0->2 or 9->2 (preserving payload in os_val!) and wakes sel
  action os_send = all {
    not(os_sent),
    not(os_closed),
    os_st == 0 or os_st == 9,
    os_sent' = true,
    os_val' = 99,
    os_st' = 2,
    if (os_st == 9) (
      if (sel_st == 0) all {
        sel_st' = 3,
        sel_wakes' = sel_wakes,
      } else if (sel_st == 1) all {
        sel_st' = 2,
        sel_wakes' = sel_wakes + 1,
      } else all {
        sel_st' = sel_st,
        sel_wakes' = sel_wakes,
      }
    ) else all {
      sel_st' = sel_st,
      sel_wakes' = sel_wakes,
    },
    os_closed' = os_closed, sel_reg' = sel_reg, sel_unreg' = sel_unreg,
    ch_closed' = ch_closed, ch_sw_reg' = ch_sw_reg,
    sw_st' = sw_st, sw_wakes' = sw_wakes, sw_err_closed' = sw_err_closed,
  }

  action os_close = all {
    not(os_sent),
    not(os_closed),
    os_st == 0 or os_st == 9,
    os_closed' = true,
    os_st' = 6,
    if (os_st == 9) (
      if (sel_st == 0) all {
        sel_st' = 3,
        sel_wakes' = sel_wakes,
      } else if (sel_st == 1) all {
        sel_st' = 2,
        sel_wakes' = sel_wakes + 1,
      } else all {
        sel_st' = sel_st,
        sel_wakes' = sel_wakes,
      }
    ) else all {
      sel_st' = sel_st,
      sel_wakes' = sel_wakes,
    },
    os_val' = os_val, os_sent' = os_sent, sel_reg' = sel_reg, sel_unreg' = sel_unreg,
    ch_closed' = ch_closed, ch_sw_reg' = ch_sw_reg,
    sw_st' = sw_st, sw_wakes' = sw_wakes, sw_err_closed' = sw_err_closed,
  }

  // ---- Part 2 Actions: Direct fiber-send-timeout! vs close! ----
  action send_to_register = all {
    not(ch_sw_reg),
    sw_st == 0,
    ch_sw_reg' = true,
    ch_closed' = ch_closed, sw_st' = sw_st, sw_wakes' = sw_wakes,
    sw_err_closed' = sw_err_closed,
    os_st' = os_st, os_val' = os_val, os_sent' = os_sent, os_closed' = os_closed,
    sel_st' = sel_st, sel_reg' = sel_reg, sel_unreg' = sel_unreg, sel_wakes' = sel_wakes,
  }

  action send_to_commit_park = all {
    ch_sw_reg,
    sw_st == 0,
    if (ch_closed) all {
      sw_st' = 3,
      sw_err_closed' = true,
    } else all {
      sw_st' = 1,
      sw_err_closed' = sw_err_closed,
    },
    ch_closed' = ch_closed, ch_sw_reg' = ch_sw_reg, sw_wakes' = sw_wakes,
    os_st' = os_st, os_val' = os_val, os_sent' = os_sent, os_closed' = os_closed,
    sel_st' = sel_st, sel_reg' = sel_reg, sel_unreg' = sel_unreg, sel_wakes' = sel_wakes,
  }

  action ch_close_wakes_send_to = all {
    not(ch_closed),
    ch_closed' = true,
    if (ch_sw_reg) (
      if (sw_st == 0) all {
        sw_st' = 3,
        sw_wakes' = sw_wakes,
        sw_err_closed' = true,
      } else if (sw_st == 1) all {
        sw_st' = 2,
        sw_wakes' = sw_wakes + 1,
        sw_err_closed' = true,
      } else all {
        sw_st' = sw_st,
        sw_wakes' = sw_wakes,
        sw_err_closed' = sw_err_closed,
      }
    ) else all {
      sw_st' = sw_st,
      sw_wakes' = sw_wakes,
      sw_err_closed' = sw_err_closed,
    },
    ch_sw_reg' = ch_sw_reg,
    os_st' = os_st, os_val' = os_val, os_sent' = os_sent, os_closed' = os_closed,
    sel_st' = sel_st, sel_reg' = sel_reg, sel_unreg' = sel_unreg, sel_wakes' = sel_wakes,
  }

  action step = any {
    os_sel_register, os_sel_commit_park, os_sel_other_arm_wins_and_unregister,
    os_send, os_close,
    send_to_register, send_to_commit_park, ch_close_wakes_send_to,
  }

  // ---- Safety Invariants ----
  // Cancel-safety: once sent, payload 99 is preserved in os_st==2 regardless of select unregister
  val inv_os_cancel_safe =
    os_sent implies (os_st == 2 and os_val == 99)

  // Clean rollback: if selector unregistered before send/close, oneshot returns to EMPTY(0)
  val inv_os_unreg_restores_empty =
    (sel_unreg and not(os_sent) and not(os_closed)) implies (os_st == 0)

  // Dekker no-lost-wakeup & single-wake on oneshot select
  val inv_os_sel_dekker =
    sel_wakes <= 1 and
    not((os_st == 2 or os_st == 6) and sel_st == 1)

  // Direct send-timeout! never stays parked after channel closes
  val inv_send_to_close_sound =
    sw_wakes <= 1 and
    not(ch_closed and sw_st == 1) and
    ((ch_closed and ch_sw_reg and sw_st >= 2) implies sw_err_closed)

  val inv_all =
    inv_os_cancel_safe and
    inv_os_unreg_restores_empty and
    inv_os_sel_dekker and
    inv_send_to_close_sound

  // ---- Deterministic Scenarios ----
  run osSelectParkedWokenBySendPreservesPayloadTest =
    init.then(os_sel_register).then(os_sel_commit_park).then(os_send)
      .expect(os_st == 2 and os_val == 99 and sel_st == 2 and sel_wakes == 1 and inv_all)

  run osSelectOtherArmWinsRestoresEmptyForLaterSendTest =
    init.then(os_sel_register).then(os_sel_commit_park)
      .then(os_sel_other_arm_wins_and_unregister)
      .expect(os_st == 0 and inv_all)
      .then(os_send)
      .expect(os_st == 2 and os_val == 99 and inv_all)

  run osSelectCloseWakesParkedSelectorTest =
    init.then(os_sel_register).then(os_sel_commit_park).then(os_close)
      .expect(os_st == 6 and sel_st == 2 and sel_wakes == 1 and inv_all)

  run osSendBeforeCommitTriggersEarlyAbortTest =
    init.then(os_sel_register).then(os_send)
      .expect(os_st == 2 and sel_st == 3 and sel_wakes == 0 and inv_all)

  run sendTimeoutParkedWokenImmediatelyByCloseTest =
    init.then(send_to_register).then(send_to_commit_park).then(ch_close_wakes_send_to)
      .expect(ch_closed and sw_st == 2 and sw_wakes == 1 and sw_err_closed and inv_all)
}
