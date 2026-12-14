// Protocol (Protocol): Formal SMP model for native fiber-select integration of:
//   (A) Wait-free atomic-snapshot `fiber-watch-receiver` (Dekker + cancel-safe),
//   (B) Bounded ring `fiber-broadcast-receiver` (Dekker + lag-safe + cancel-safe),
//   (C) Zero-channel hierarchical `fiber-cancel-token` (parent -> child cascade).

module fiber_select_watch_broadcast_cancel_token {
  // -------------------------------------------------------------------------
  // Part A: fiber-watch-receiver in multi-arm fiber-select
  // -------------------------------------------------------------------------
  var w_ver: int
  var w_closed: bool
  var w_sel_reg: bool
  var w_sel_cnt: int
  var rx_seen: int
  var w_other_ready: bool
  // 0=IDLE, 1=REG_ARMING, 2=PARKED, 3=DONE_WATCH_VAL, 4=DONE_WATCH_EOF, 5=DONE_OTHER
  var w_phase: int
  // 4-state select entry: 0=REG, 1=PARKED, 2=CLAIMED, 3=EARLY
  var w_est: int
  var w_wakes: int

  // -------------------------------------------------------------------------
  // Part B: fiber-broadcast-receiver in multi-arm fiber-select
  // -------------------------------------------------------------------------
  val BC_CAP = 2
  var bc_tail: int
  var bc_closed: bool
  var bc_sel_reg: bool
  var bc_sel_cnt: int
  var sub_next: int
  var sub_lagged: int
  var bc_other_ready: bool
  // 0=IDLE, 1=REG_ARMING, 2=PARKED, 3=DONE_MSG, 4=DONE_EOF, 5=DONE_OTHER
  var bc_phase: int
  var bc_est: int
  var bc_wakes: int

  // -------------------------------------------------------------------------
  // Part C: Zero-channel hierarchical fiber-cancel-token in fiber-select
  // -------------------------------------------------------------------------
  var parent_canc: bool
  var child_canc: bool
  var child_attached: bool
  var tok_ch_alloc: int     // must stay 0!
  var tok_sel_reg: bool
  var tok_other_ready: bool
  // 0=IDLE, 1=REG_ARMING, 2=PARKED, 3=DONE_CANCELLED, 4=DONE_OTHER
  var tok_phase: int
  var tok_est: int
  var tok_wakes: int

  action init = all {
    w_ver' = 0,
    w_closed' = false,
    w_sel_reg' = false,
    w_sel_cnt' = 0,
    rx_seen' = 0,
    w_other_ready' = false,
    w_phase' = 0,
    w_est' = 0,
    w_wakes' = 0,

    bc_tail' = 0,
    bc_closed' = false,
    bc_sel_reg' = false,
    bc_sel_cnt' = 0,
    sub_next' = 0,
    sub_lagged' = 0,
    bc_other_ready' = false,
    bc_phase' = 0,
    bc_est' = 0,
    bc_wakes' = 0,

    parent_canc' = false,
    child_canc' = false,
    child_attached' = true,
    tok_ch_alloc' = 0,
    tok_sel_reg' = false,
    tok_other_ready' = false,
    tok_phase' = 0,
    tok_est' = 0,
    tok_wakes' = 0,
  }

  action keepW = all {
    w_ver' = w_ver,
    w_closed' = w_closed,
    w_sel_reg' = w_sel_reg,
    w_sel_cnt' = w_sel_cnt,
    rx_seen' = rx_seen,
    w_other_ready' = w_other_ready,
    w_phase' = w_phase,
    w_est' = w_est,
    w_wakes' = w_wakes,
  }

  action keepBc = all {
    bc_tail' = bc_tail,
    bc_closed' = bc_closed,
    bc_sel_reg' = bc_sel_reg,
    bc_sel_cnt' = bc_sel_cnt,
    sub_next' = sub_next,
    sub_lagged' = sub_lagged,
    bc_other_ready' = bc_other_ready,
    bc_phase' = bc_phase,
    bc_est' = bc_est,
    bc_wakes' = bc_wakes,
  }

  action keepTok = all {
    parent_canc' = parent_canc,
    child_canc' = child_canc,
    child_attached' = child_attached,
    tok_ch_alloc' = tok_ch_alloc,
    tok_sel_reg' = tok_sel_reg,
    tok_other_ready' = tok_other_ready,
    tok_phase' = tok_phase,
    tok_est' = tok_est,
    tok_wakes' = tok_wakes,
  }

  // =========================================================================
  // Part A: fiber-watch-receiver in fiber-select
  // =========================================================================

  action watchPublish = all {
    not(w_closed),
    w_ver < 3,
    w_ver' = w_ver + 1,
    w_closed' = w_closed,
    rx_seen' = rx_seen,
    w_other_ready' = w_other_ready,
    if (w_sel_cnt > 0 and w_sel_reg) {
      all {
        w_sel_reg' = false,
        w_sel_cnt' = 0,
        if (w_est == 0) {
          all { w_est' = 3, w_wakes' = w_wakes, w_phase' = w_phase }
        } else if (w_est == 1) {
          all { w_est' = 2, w_wakes' = w_wakes + 1, w_phase' = 0 }
        } else {
          all { w_est' = w_est, w_wakes' = w_wakes, w_phase' = w_phase }
        }
      }
    } else {
      all {
        w_sel_reg' = w_sel_reg,
        w_sel_cnt' = w_sel_cnt,
        w_est' = w_est,
        w_wakes' = w_wakes,
        w_phase' = w_phase,
      }
    },
    keepBc,
    keepTok,
  }

  action watchClose = all {
    not(w_closed),
    w_closed' = true,
    w_ver' = w_ver,
    rx_seen' = rx_seen,
    w_other_ready' = w_other_ready,
    if (w_sel_cnt > 0 and w_sel_reg) {
      all {
        w_sel_reg' = false,
        w_sel_cnt' = 0,
        if (w_est == 0) {
          all { w_est' = 3, w_wakes' = w_wakes, w_phase' = w_phase }
        } else if (w_est == 1) {
          all { w_est' = 2, w_wakes' = w_wakes + 1, w_phase' = 0 }
        } else {
          all { w_est' = w_est, w_wakes' = w_wakes, w_phase' = w_phase }
        }
      }
    } else {
      all {
        w_sel_reg' = w_sel_reg,
        w_sel_cnt' = w_sel_cnt,
        w_est' = w_est,
        w_wakes' = w_wakes,
        w_phase' = w_phase,
      }
    },
    keepBc,
    keepTok,
  }

  action watchOtherReady = all {
    not(w_other_ready),
    w_other_ready' = true,
    w_ver' = w_ver,
    w_closed' = w_closed,
    rx_seen' = rx_seen,
    if (w_phase == 1 or w_phase == 2) {
      if (w_est == 0) {
        all { w_est' = 3, w_wakes' = w_wakes, w_phase' = w_phase, w_sel_reg' = w_sel_reg, w_sel_cnt' = w_sel_cnt }
      } else if (w_est == 1) {
        all { w_est' = 2, w_wakes' = w_wakes + 1, w_phase' = 0, w_sel_reg' = false, w_sel_cnt' = 0 }
      } else {
        all { w_est' = w_est, w_wakes' = w_wakes, w_phase' = w_phase, w_sel_reg' = w_sel_reg, w_sel_cnt' = w_sel_cnt }
      }
    } else {
      all { w_est' = w_est, w_wakes' = w_wakes, w_phase' = w_phase, w_sel_reg' = w_sel_reg, w_sel_cnt' = w_sel_cnt }
    },
    keepBc,
    keepTok,
  }

  // Fast poll wins watch arm (new version or closed) or other arm (cancel-safe: rx_seen untouched!)
  action watchSelectPollWin(preferOther: bool): bool = all {
    w_phase == 0,
    w_ver > rx_seen or w_closed or w_other_ready,
    if (preferOther and w_other_ready) {
      all {
        w_phase' = 5, // DONE_OTHER (cancel-safe: rx_seen unchanged!)
        rx_seen' = rx_seen,
      }
    } else if (w_ver > rx_seen) {
      all {
        w_phase' = 3, // DONE_WATCH_VAL
        rx_seen' = w_ver,
      }
    } else if (w_closed) {
      all {
        w_phase' = 4, // DONE_WATCH_EOF
        rx_seen' = rx_seen,
      }
    } else {
      all {
        w_phase' = 5,
        rx_seen' = rx_seen,
      }
    },
    w_ver' = w_ver,
    w_closed' = w_closed,
    w_sel_reg' = w_sel_reg,
    w_sel_cnt' = w_sel_cnt,
    w_other_ready' = w_other_ready,
    w_est' = w_est,
    w_wakes' = w_wakes,
    keepBc,
    keepTok,
  }

  action watchSelectRegister = all {
    w_phase == 0,
    w_ver == rx_seen,
    not(w_closed),
    not(w_other_ready),
    w_sel_reg' = true,
    w_sel_cnt' = 1,
    w_est' = 0,
    w_wakes' = 0,
    w_phase' = 1,
    w_ver' = w_ver,
    w_closed' = w_closed,
    rx_seen' = rx_seen,
    w_other_ready' = w_other_ready,
    keepBc,
    keepTok,
  }

  action watchSelectCommitPark = all {
    w_phase == 1,
    if (w_ver > rx_seen or w_closed or w_other_ready or w_est != 0) {
      // Dekker recheck or EARLY_SIGNAL -> abort & unregister cleanly
      all {
        w_est' = 3,
        w_sel_reg' = false,
        w_sel_cnt' = 0,
        w_phase' = 0,
      }
    } else {
      all {
        w_est' = 1, // PARKED
        w_sel_reg' = w_sel_reg,
        w_sel_cnt' = w_sel_cnt,
        w_phase' = 2,
      }
    },
    w_ver' = w_ver,
    w_closed' = w_closed,
    rx_seen' = rx_seen,
    w_other_ready' = w_other_ready,
    w_wakes' = w_wakes,
    keepBc,
    keepTok,
  }

  // =========================================================================
  // Part B: fiber-broadcast-receiver in fiber-select
  // =========================================================================

  action bcSend = all {
    not(bc_closed),
    bc_tail < 4,
    bc_tail' = bc_tail + 1,
    bc_closed' = bc_closed,
    sub_next' = sub_next,
    sub_lagged' = sub_lagged,
    bc_other_ready' = bc_other_ready,
    if (bc_sel_cnt > 0 and bc_sel_reg) {
      all {
        bc_sel_reg' = false,
        bc_sel_cnt' = 0,
        if (bc_est == 0) {
          all { bc_est' = 3, bc_wakes' = bc_wakes, bc_phase' = bc_phase }
        } else if (bc_est == 1) {
          all { bc_est' = 2, bc_wakes' = bc_wakes + 1, bc_phase' = 0 }
        } else {
          all { bc_est' = bc_est, bc_wakes' = bc_wakes, bc_phase' = bc_phase }
        }
      }
    } else {
      all {
        bc_sel_reg' = bc_sel_reg,
        bc_sel_cnt' = bc_sel_cnt,
        bc_est' = bc_est,
        bc_wakes' = bc_wakes,
        bc_phase' = bc_phase,
      }
    },
    keepW,
    keepTok,
  }

  action bcClose = all {
    not(bc_closed),
    bc_closed' = true,
    bc_tail' = bc_tail,
    sub_next' = sub_next,
    sub_lagged' = sub_lagged,
    bc_other_ready' = bc_other_ready,
    if (bc_sel_cnt > 0 and bc_sel_reg) {
      all {
        bc_sel_reg' = false,
        bc_sel_cnt' = 0,
        if (bc_est == 0) {
          all { bc_est' = 3, bc_wakes' = bc_wakes, bc_phase' = bc_phase }
        } else if (bc_est == 1) {
          all { bc_est' = 2, bc_wakes' = bc_wakes + 1, bc_phase' = 0 }
        } else {
          all { bc_est' = bc_est, bc_wakes' = bc_wakes, bc_phase' = bc_phase }
        }
      }
    } else {
      all {
        bc_sel_reg' = bc_sel_reg,
        bc_sel_cnt' = bc_sel_cnt,
        bc_est' = bc_est,
        bc_wakes' = bc_wakes,
        bc_phase' = bc_phase,
      }
    },
    keepW,
    keepTok,
  }

  action bcOtherReady = all {
    not(bc_other_ready),
    bc_other_ready' = true,
    bc_tail' = bc_tail,
    bc_closed' = bc_closed,
    sub_next' = sub_next,
    sub_lagged' = sub_lagged,
    if (bc_phase == 1 or bc_phase == 2) {
      if (bc_est == 0) {
        all { bc_est' = 3, bc_wakes' = bc_wakes, bc_phase' = bc_phase, bc_sel_reg' = bc_sel_reg, bc_sel_cnt' = bc_sel_cnt }
      } else if (bc_est == 1) {
        all { bc_est' = 2, bc_wakes' = bc_wakes + 1, bc_phase' = 0, bc_sel_reg' = false, bc_sel_cnt' = 0 }
      } else {
        all { bc_est' = bc_est, bc_wakes' = bc_wakes, bc_phase' = bc_phase, bc_sel_reg' = bc_sel_reg, bc_sel_cnt' = bc_sel_cnt }
      }
    } else {
      all { bc_est' = bc_est, bc_wakes' = bc_wakes, bc_phase' = bc_phase, bc_sel_reg' = bc_sel_reg, bc_sel_cnt' = bc_sel_cnt }
    },
    keepW,
    keepTok,
  }

  action bcSelectPollWin(preferOther: bool): bool = all {
    bc_phase == 0,
    val oldest = if (bc_tail > BC_CAP) (bc_tail - BC_CAP) else 0
    val clamped = if (sub_next < oldest) oldest else sub_next
    val deltaLag = if (sub_next < oldest) (oldest - sub_next) else 0
    all {
      clamped < bc_tail or bc_closed or bc_other_ready,
      if (preferOther and bc_other_ready) {
        all {
          bc_phase' = 5, // DONE_OTHER (cancel-safe: sub_next & sub_lagged untouched!)
          sub_next' = sub_next,
          sub_lagged' = sub_lagged,
        }
      } else if (clamped < bc_tail) {
        all {
          bc_phase' = 3, // DONE_MSG
          sub_next' = clamped + 1,
          sub_lagged' = sub_lagged + deltaLag,
        }
      } else if (bc_closed) {
        all {
          bc_phase' = 4, // DONE_EOF
          sub_next' = clamped,
          sub_lagged' = sub_lagged + deltaLag,
        }
      } else {
        all {
          bc_phase' = 5,
          sub_next' = sub_next,
          sub_lagged' = sub_lagged,
        }
      },
    },
    bc_tail' = bc_tail,
    bc_closed' = bc_closed,
    bc_sel_reg' = bc_sel_reg,
    bc_sel_cnt' = bc_sel_cnt,
    bc_other_ready' = bc_other_ready,
    bc_est' = bc_est,
    bc_wakes' = bc_wakes,
    keepW,
    keepTok,
  }

  action bcSelectRegister = all {
    bc_phase == 0,
    sub_next == bc_tail,
    not(bc_closed),
    not(bc_other_ready),
    bc_sel_reg' = true,
    bc_sel_cnt' = 1,
    bc_est' = 0,
    bc_wakes' = 0,
    bc_phase' = 1,
    bc_tail' = bc_tail,
    bc_closed' = bc_closed,
    sub_next' = sub_next,
    sub_lagged' = sub_lagged,
    bc_other_ready' = bc_other_ready,
    keepW,
    keepTok,
  }

  action bcSelectCommitPark = all {
    bc_phase == 1,
    if (sub_next < bc_tail or bc_closed or bc_other_ready or bc_est != 0) {
      all {
        bc_est' = 3,
        bc_sel_reg' = false,
        bc_sel_cnt' = 0,
        bc_phase' = 0,
      }
    } else {
      all {
        bc_est' = 1,
        bc_sel_reg' = bc_sel_reg,
        bc_sel_cnt' = bc_sel_cnt,
        bc_phase' = 2,
      }
    },
    bc_tail' = bc_tail,
    bc_closed' = bc_closed,
    sub_next' = sub_next,
    sub_lagged' = sub_lagged,
    bc_other_ready' = bc_other_ready,
    bc_wakes' = bc_wakes,
    keepW,
    keepTok,
  }

  // =========================================================================
  // Part C: Zero-channel hierarchical fiber-cancel-token in fiber-select
  // =========================================================================

  action tokParentCancel = all {
    not(parent_canc),
    parent_canc' = true,
    tok_ch_alloc' = tok_ch_alloc,
    tok_other_ready' = tok_other_ready,
    if (child_attached) {
      all {
        child_attached' = false,
        child_canc' = true,
        if (tok_sel_reg) {
          all {
            tok_sel_reg' = false,
            if (tok_est == 0) {
              all { tok_est' = 3, tok_wakes' = tok_wakes, tok_phase' = tok_phase }
            } else if (tok_est == 1) {
              all { tok_est' = 2, tok_wakes' = tok_wakes + 1, tok_phase' = 0 }
            } else {
              all { tok_est' = tok_est, tok_wakes' = tok_wakes, tok_phase' = tok_phase }
            }
          }
        } else {
          all { tok_sel_reg' = false, tok_est' = tok_est, tok_wakes' = tok_wakes, tok_phase' = tok_phase }
        }
      }
    } else {
      all {
        child_attached' = false,
        child_canc' = child_canc,
        tok_sel_reg' = tok_sel_reg,
        tok_est' = tok_est,
        tok_wakes' = tok_wakes,
        tok_phase' = tok_phase,
      }
    },
    keepW,
    keepBc,
  }

  action tokOtherReady = all {
    not(tok_other_ready),
    tok_other_ready' = true,
    parent_canc' = parent_canc,
    child_canc' = child_canc,
    child_attached' = child_attached,
    tok_ch_alloc' = tok_ch_alloc,
    if (tok_phase == 1 or tok_phase == 2) {
      if (tok_est == 0) {
        all { tok_est' = 3, tok_wakes' = tok_wakes, tok_phase' = tok_phase, tok_sel_reg' = tok_sel_reg }
      } else if (tok_est == 1) {
        all { tok_est' = 2, tok_wakes' = tok_wakes + 1, tok_phase' = 0, tok_sel_reg' = false }
      } else {
        all { tok_est' = tok_est, tok_wakes' = tok_wakes, tok_phase' = tok_phase, tok_sel_reg' = tok_sel_reg }
      }
    } else {
      all { tok_est' = tok_est, tok_wakes' = tok_wakes, tok_phase' = tok_phase, tok_sel_reg' = tok_sel_reg }
    },
    keepW,
    keepBc,
  }

  action tokSelectPollWin(preferOther: bool): bool = all {
    tok_phase == 0,
    child_canc or tok_other_ready,
    if (preferOther and tok_other_ready) {
      tok_phase' = 4
    } else if (child_canc) {
      tok_phase' = 3
    } else {
      tok_phase' = 4
    },
    parent_canc' = parent_canc,
    child_canc' = child_canc,
    child_attached' = child_attached,
    tok_ch_alloc' = tok_ch_alloc,
    tok_sel_reg' = tok_sel_reg,
    tok_other_ready' = tok_other_ready,
    tok_est' = tok_est,
    tok_wakes' = tok_wakes,
    keepW,
    keepBc,
  }

  action tokSelectRegister = all {
    tok_phase == 0,
    not(child_canc),
    not(tok_other_ready),
    tok_sel_reg' = true,
    tok_est' = 0,
    tok_wakes' = 0,
    tok_phase' = 1,
    parent_canc' = parent_canc,
    child_canc' = child_canc,
    child_attached' = child_attached,
    tok_ch_alloc' = tok_ch_alloc,
    tok_other_ready' = tok_other_ready,
    keepW,
    keepBc,
  }

  action tokSelectCommitPark = all {
    tok_phase == 1,
    if (child_canc or tok_other_ready or tok_est != 0) {
      all {
        tok_est' = 3,
        tok_sel_reg' = false,
        tok_phase' = 0,
      }
    } else {
      all {
        tok_est' = 1,
        tok_sel_reg' = tok_sel_reg,
        tok_phase' = 2,
      }
    },
    parent_canc' = parent_canc,
    child_canc' = child_canc,
    child_attached' = child_attached,
    tok_ch_alloc' = tok_ch_alloc,
    tok_other_ready' = tok_other_ready,
    tok_wakes' = tok_wakes,
    keepW,
    keepBc,
  }

  action step = any {
    watchPublish,
    watchClose,
    watchOtherReady,
    watchSelectPollWin(false),
    watchSelectPollWin(true),
    watchSelectRegister,
    watchSelectCommitPark,

    bcSend,
    bcClose,
    bcOtherReady,
    bcSelectPollWin(false),
    bcSelectPollWin(true),
    bcSelectRegister,
    bcSelectCommitPark,

    tokParentCancel,
    tokOtherReady,
    tokSelectPollWin(false),
    tokSelectPollWin(true),
    tokSelectRegister,
    tokSelectCommitPark,
  }

  // =========================================================================
  // Safety Invariants
  // =========================================================================
  val watchSelectInv =
    rx_seen >= 0 and rx_seen <= w_ver and
    w_wakes <= 1 and
    ((w_phase == 5) implies (rx_seen == 0 and not(w_sel_reg))) and
    ((w_phase == 4) implies (w_closed and rx_seen == w_ver))

  val bcSelectInv =
    sub_next >= 0 and sub_next <= bc_tail and
    sub_lagged >= 0 and sub_lagged <= sub_next and
    bc_wakes <= 1 and
    ((bc_phase == 5) implies (sub_next == 0 and sub_lagged == 0 and not(bc_sel_reg))) and
    ((bc_phase == 4) implies (bc_closed and sub_next == bc_tail))

  val tokSelectInv =
    tok_ch_alloc == 0 and
    tok_wakes <= 1 and
    ((tok_phase == 3) implies child_canc) and
    ((tok_phase == 4) implies not(tok_sel_reg))

  val Inv = watchSelectInv and bcSelectInv and tokSelectInv

  // =========================================================================
  // Deterministic Unit Traces (run *Test)
  // =========================================================================

  run watchSelectParkAndWakeTest =
    init
      .then(watchSelectRegister)
      .then(watchSelectCommitPark)
      .then(watchPublish)
      .then(watchSelectPollWin(false))
      .expect(Inv and w_phase == 3 and rx_seen == 1 and w_wakes == 1)

  run watchSelectCancelSafeOtherArmTest =
    init
      .then(watchSelectRegister)
      .then(watchSelectCommitPark)
      .then(watchOtherReady)
      .then(watchSelectPollWin(true))
      .expect(Inv and w_phase == 5 and rx_seen == 0 and not(w_sel_reg))

  run watchSelectCloseReturnsUnseenThenEofTest =
    init
      .then(watchPublish)
      .then(watchClose)
      .then(watchSelectPollWin(false))
      .expect(Inv and w_phase == 3 and rx_seen == 1)

  run bcSelectLagClampingAndWakeTest =
    init
      .then(bcSend).then(bcSend).then(bcSend) // tail=3, cap=2 -> oldest=1 -> lag=1
      .then(bcSelectPollWin(false))
      .expect(Inv and bc_phase == 3 and sub_lagged == 1 and sub_next == 2)

  run bcSelectParkAndCloseEofTest =
    init
      .then(bcSelectRegister)
      .then(bcSelectCommitPark)
      .then(bcClose)
      .then(bcSelectPollWin(false))
      .expect(Inv and bc_phase == 4 and bc_wakes == 1)

  run tokSelectParentCascadeZeroChannelTest =
    init
      .then(tokSelectRegister)
      .then(tokSelectCommitPark)
      .then(tokParentCancel)
      .then(tokSelectPollWin(false))
      .expect(Inv and tok_phase == 3 and child_canc and tok_ch_alloc == 0 and tok_wakes == 1)
}
