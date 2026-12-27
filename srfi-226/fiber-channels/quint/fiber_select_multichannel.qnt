// Multi-Channel fiber-select / fiber-select-ops
// Atomic One-Shot Claim CAS, Multi-Channel Dekker Registration, Exact Waiter
// Accounting (Zero Leak / Zero Double-Decrement), and Close Wakeup Linearizability.

module fiber_select_multichannel_smp {

  pure val STATE_IDLE    = 0
  pure val STATE_LIVE    = 1
  pure val STATE_CLAIMED = 2

  var selState: int       // atomic one-shot claim box (IDLE -> LIVE -> CLAIMED)
  var reg0: bool          // sel-entry currently linked in ch0.sel-rx-waiters
  var reg1: bool          // sel-entry currently linked in ch1.sel-rx-waiters
  var rxw0: int           // ch0.rx-waiters count
  var rxw1: int           // ch1.rx-waiters count
  var buf0: int           // ch0 buffered items
  var buf1: int           // ch1 buffered items
  var closed0: bool       // ch0 closed
  var closed1: bool       // ch1 closed
  var wakeCount: int      // total %wake-fk! calls for current park epoch (must be <= 1)
  var parked: bool        // fiber switched away awaiting %wake-fk!
  var doubleWakeBug: bool
  var negWaiterBug: bool
  var leakedWaiterBug: bool

  action init = all {
    selState' = STATE_IDLE,
    reg0' = false,
    reg1' = false,
    rxw0' = 0,
    rxw1' = 0,
    buf0' = 0,
    buf1' = 0,
    closed0' = false,
    closed1' = false,
    wakeCount' = 0,
    parked' = false,
    doubleWakeBug' = false,
    negWaiterBug' = false,
    leakedWaiterBug' = false,
  }

  // Begin multi-channel park epoch: allocate live claim box & register on ch0
  action beginAndRegisterCh0 = all {
    selState == STATE_IDLE,
    not(reg0),
    not(reg1),
    selState' = STATE_LIVE,
    reg0' = true,
    reg1' = false,
    rxw0' = rxw0 + 1,
    rxw1' = rxw1,
    buf0' = buf0,
    buf1' = buf1,
    closed0' = closed0,
    closed1' = closed1,
    wakeCount' = 0,
    parked' = false,
    doubleWakeBug' = doubleWakeBug,
    negWaiterBug' = negWaiterBug,
    leakedWaiterBug' = leakedWaiterBug,
  }

  // Register on ch1 (one channel lock at a time — no multi-lock deadlock)
  action registerCh1 = all {
    selState == STATE_LIVE,
    reg0,
    not(reg1),
    not(parked),
    selState' = selState,
    reg0' = reg0,
    reg1' = true,
    rxw0' = rxw0,
    rxw1' = rxw1 + 1,
    buf0' = buf0,
    buf1' = buf1,
    closed0' = closed0,
    closed1' = closed1,
    wakeCount' = wakeCount,
    parked' = parked,
    doubleWakeBug' = doubleWakeBug,
    negWaiterBug' = negWaiterBug,
    leakedWaiterBug' = leakedWaiterBug,
  }

  // Dekker recheck passes (both channels empty & open): fiber parks cleanly
  action dekkerPassPark = all {
    selState == STATE_LIVE,
    reg0,
    reg1,
    not(parked),
    buf0 == 0,
    buf1 == 0,
    not(closed0),
    not(closed1),
    selState' = selState,
    reg0' = reg0,
    reg1' = reg1,
    rxw0' = rxw0,
    rxw1' = rxw1,
    buf0' = buf0,
    buf1' = buf1,
    closed0' = closed0,
    closed1' = closed1,
    wakeCount' = wakeCount,
    parked' = true,
    doubleWakeBug' = doubleWakeBug,
    negWaiterBug' = negWaiterBug,
    leakedWaiterBug' = leakedWaiterBug,
  }

  // Dekker recheck detects ready channel and WINS atomic claim CAS (LIVE -> CLAIMED)
  action dekkerAbortWin = all {
    selState == STATE_LIVE,
    not(parked),
    (buf0 > 0) or (buf1 > 0) or closed0 or closed1,
    selState' = STATE_CLAIMED,
    reg0' = reg0,
    reg1' = reg1,
    rxw0' = rxw0,
    rxw1' = rxw1,
    buf0' = buf0,
    buf1' = buf1,
    closed0' = closed0,
    closed1' = closed1,
    wakeCount' = wakeCount, // abort returns directly without %wake-fk!
    parked' = false,
    doubleWakeBug' = doubleWakeBug,
    negWaiterBug' = negWaiterBug,
    leakedWaiterBug' = leakedWaiterBug,
  }

  // Producer pushes to ch0; if sel-entry linked in ch0, pops it & attempts claim CAS
  action pushAndWakeCh0 = all {
    not(closed0),
    buf0 < 2,
    buf0' = buf0 + 1,
    buf1' = buf1,
    closed0' = closed0,
    closed1' = closed1,
    reg0' = false,
    reg1' = reg1,
    rxw0' = if (reg0) (rxw0 - 1) else rxw0,
    rxw1' = rxw1,
    selState' = if (reg0 and selState == STATE_LIVE) STATE_CLAIMED else selState,
    wakeCount' = if (reg0 and selState == STATE_LIVE) (wakeCount + 1) else wakeCount,
    parked' = if (reg0 and selState == STATE_LIVE) false else parked,
    doubleWakeBug' = (doubleWakeBug or (reg0 and selState == STATE_LIVE and wakeCount >= 1)),
    negWaiterBug' = (negWaiterBug or (reg0 and rxw0 <= 0)),
    leakedWaiterBug' = leakedWaiterBug,
  }

  // Producer pushes to ch1; if sel-entry linked in ch1, pops it & attempts claim CAS
  action pushAndWakeCh1 = all {
    not(closed1),
    buf1 < 2,
    buf0' = buf0,
    buf1' = buf1 + 1,
    closed0' = closed0,
    closed1' = closed1,
    reg0' = reg0,
    reg1' = false,
    rxw0' = rxw0,
    rxw1' = if (reg1) (rxw1 - 1) else rxw1,
    selState' = if (reg1 and selState == STATE_LIVE) STATE_CLAIMED else selState,
    wakeCount' = if (reg1 and selState == STATE_LIVE) (wakeCount + 1) else wakeCount,
    parked' = if (reg1 and selState == STATE_LIVE) false else parked,
    doubleWakeBug' = (doubleWakeBug or (reg1 and selState == STATE_LIVE and wakeCount >= 1)),
    negWaiterBug' = (negWaiterBug or (reg1 and rxw1 <= 0)),
    leakedWaiterBug' = leakedWaiterBug,
  }

  // Close ch0: seals close bit and drains ch0.sel-rx-waiters with claim CAS
  action closeCh0 = all {
    not(closed0),
    buf0' = buf0,
    buf1' = buf1,
    closed0' = true,
    closed1' = closed1,
    reg0' = false,
    reg1' = reg1,
    rxw0' = if (reg0) (rxw0 - 1) else rxw0,
    rxw1' = rxw1,
    selState' = if (reg0 and selState == STATE_LIVE) STATE_CLAIMED else selState,
    wakeCount' = if (reg0 and selState == STATE_LIVE) (wakeCount + 1) else wakeCount,
    parked' = if (reg0 and selState == STATE_LIVE) false else parked,
    doubleWakeBug' = (doubleWakeBug or (reg0 and selState == STATE_LIVE and wakeCount >= 1)),
    negWaiterBug' = (negWaiterBug or (reg0 and rxw0 <= 0)),
    leakedWaiterBug' = leakedWaiterBug,
  }

  // Post-wake / post-abort cleanup: unlink only still-linked entries & return to IDLE
  action unregisterAndResume = all {
    selState == STATE_CLAIMED,
    not(parked),
    val nextRxw0 = if (reg0) (rxw0 - 1) else rxw0
    val nextRxw1 = if (reg1) (rxw1 - 1) else rxw1
    all {
      selState' = STATE_IDLE,
      reg0' = false,
      reg1' = false,
      rxw0' = nextRxw0,
      rxw1' = nextRxw1,
      buf0' = buf0,
      buf1' = buf1,
      closed0' = closed0,
      closed1' = closed1,
      wakeCount' = 0,
      parked' = false,
      doubleWakeBug' = doubleWakeBug,
      negWaiterBug' = (negWaiterBug or (nextRxw0 < 0) or (nextRxw1 < 0)),
      leakedWaiterBug' = (leakedWaiterBug or (nextRxw0 != 0) or (nextRxw1 != 0)),
    }
  }

  action step = any {
    beginAndRegisterCh0,
    registerCh1,
    dekkerPassPark,
    dekkerAbortWin,
    pushAndWakeCh0,
    pushAndWakeCh1,
    closeCh0,
    unregisterAndResume,
  }

  val inv = and {
    wakeCount <= 1,
    not(doubleWakeBug),
    not(negWaiterBug),
    not(leakedWaiterBug),
    rxw0 == (if (reg0) 1 else 0),
    rxw1 == (if (reg1) 1 else 0),
    // No lost wakeup: if parked & still LIVE, neither channel has already delivered an item or closed
    not(parked and selState == STATE_LIVE and ((buf0 > 0) or (buf1 > 0) or closed0 or closed1)),
  }

  // 5 Unit Tests
  run singleWakeOnDualChannelRaceTest =
    init
      .then(beginAndRegisterCh0)
      .then(registerCh1)
      .then(dekkerPassPark)
      .then(pushAndWakeCh0)
      .then(pushAndWakeCh1) // second channel sees CLAIMED -> does NOT double-wake!
      .then(all {
        assert(wakeCount == 1),
        assert(inv),
        unregisterAndResume,
      })

  run dekkerAbortPreventsLostWakeupTest =
    init
      .then(beginAndRegisterCh0)
      .then(pushAndWakeCh1) // ch1 gets item BEFORE ch1 registered
      .then(registerCh1)
      .then(dekkerAbortWin) // Dekker recheck catches ch1 item and aborts park!
      .then(unregisterAndResume)
      .then(all {
        assert(rxw0 == 0 and rxw1 == 0),
        assert(inv),
        beginAndRegisterCh0,
      })

  run closeWakesParkedSelectTest =
    init
      .then(beginAndRegisterCh0)
      .then(registerCh1)
      .then(dekkerPassPark)
      .then(closeCh0)
      .then(all {
        assert(wakeCount == 1),
        assert(not(parked)),
        assert(inv),
        unregisterAndResume,
      })

  run exactUnregisterAccountingAfterPartialWakeTest =
    init
      .then(beginAndRegisterCh0)
      .then(registerCh1)
      .then(dekkerPassPark)
      .then(pushAndWakeCh0) // pops reg0, leaves reg1 linked
      .then(unregisterAndResume) // unlinks reg1 only, rxw0==0 and rxw1==0
      .then(all {
        assert(rxw0 == 0 and rxw1 == 0),
        assert(not(reg0) and not(reg1)),
        assert(inv),
        closeCh0,
      })

  run repeatedSelectEpochsZeroLeakTest =
    init
      .then(beginAndRegisterCh0)
      .then(registerCh1)
      .then(dekkerPassPark)
      .then(pushAndWakeCh1)
      .then(unregisterAndResume)
      .then(beginAndRegisterCh0)
      .then(dekkerAbortWin)
      .then(unregisterAndResume)
      .then(all {
        assert(rxw0 == 0 and rxw1 == 0),
        assert(wakeCount == 0),
        assert(inv),
        closeCh0,
      })
}
