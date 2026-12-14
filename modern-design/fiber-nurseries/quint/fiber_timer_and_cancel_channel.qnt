// Protocol (Protocol): Per-Scheduler Lazy Min-Heap Timers (fiber-sleep! &
// fiber-select timeout:) + Broadcast Nursery Cancellation Channel
// (nursery-cancel-channel).

module fiber_timer_and_cancel_channel {

  pure val STATE_REGISTERING  = 0
  pure val STATE_PARKED       = 1
  pure val STATE_CLAIMED      = 2
  pure val STATE_EARLY_SIGNAL = 3

  // --- Part A: Select + Timer 4-state race ---
  var selState: int
  var timerArmed: bool
  var timerCancelled: bool
  var wakeCount: int
  var doubleWakeBug: bool

  // --- Part B: Lazy nursery-cancel-channel vs nursery-cancel! race ---
  var nurseryCancelled: bool
  var cancelChCreated: bool
  var cancelChClosed: bool
  var missedCancelBroadcastBug: bool

  // --- Part C: Lazy scheduler timer thread lifecycle ---
  var timerThreadStarted: bool
  var timerThreadStopped: bool

  action init = all {
    selState' = STATE_REGISTERING,
    timerArmed' = false,
    timerCancelled' = false,
    wakeCount' = 0,
    doubleWakeBug' = false,
    nurseryCancelled' = false,
    cancelChCreated' = false,
    cancelChClosed' = false,
    missedCancelBroadcastBug' = false,
    timerThreadStarted' = false,
    timerThreadStopped' = false,
  }

  // Arm timer in min-heap (lazily starts scheduler timer thread)
  action armTimer = all {
    not(timerArmed),
    not(timerThreadStopped),
    selState == STATE_REGISTERING,
    selState' = selState,
    timerArmed' = true,
    timerCancelled' = false,
    wakeCount' = wakeCount,
    doubleWakeBug' = doubleWakeBug,
    nurseryCancelled' = nurseryCancelled,
    cancelChCreated' = cancelChCreated,
    cancelChClosed' = cancelChClosed,
    missedCancelBroadcastBug' = missedCancelBroadcastBug,
    timerThreadStarted' = true,
    timerThreadStopped' = timerThreadStopped,
  }

  // Commit REGISTERING (0) -> PARKED (1) after all channels + timer armed
  action commitPark = all {
    selState == STATE_REGISTERING,
    timerArmed,
    selState' = STATE_PARKED,
    timerArmed' = timerArmed,
    timerCancelled' = timerCancelled,
    wakeCount' = wakeCount,
    doubleWakeBug' = doubleWakeBug,
    nurseryCancelled' = nurseryCancelled,
    cancelChCreated' = cancelChCreated,
    cancelChClosed' = cancelChClosed,
    missedCancelBroadcastBug' = missedCancelBroadcastBug,
    timerThreadStarted' = timerThreadStarted,
    timerThreadStopped' = timerThreadStopped,
  }

  // Timer expires in timer thread: CAS 1 -> 2 (wake) or 0 -> 3 (early signal)
  action timerExpire = all {
    timerArmed,
    not(timerCancelled),
    timerArmed' = false,
    timerCancelled' = timerCancelled,
    selState' =
      if (selState == STATE_PARKED) STATE_CLAIMED
      else if (selState == STATE_REGISTERING) STATE_EARLY_SIGNAL
      else selState,
    wakeCount' = if (selState == STATE_PARKED) (wakeCount + 1) else wakeCount,
    doubleWakeBug' = (doubleWakeBug or (selState == STATE_PARKED and wakeCount >= 1)),
    nurseryCancelled' = nurseryCancelled,
    cancelChCreated' = cancelChCreated,
    cancelChClosed' = cancelChClosed,
    missedCancelBroadcastBug' = missedCancelBroadcastBug,
    timerThreadStarted' = timerThreadStarted,
    timerThreadStopped' = timerThreadStopped,
  }

  // Channel fires concurrently: CAS 1 -> 2 (wake) or 0 -> 3 (early signal)
  action channelFire = all {
    selState == STATE_REGISTERING or selState == STATE_PARKED,
    selState' =
      if (selState == STATE_PARKED) STATE_CLAIMED
      else STATE_EARLY_SIGNAL,
    timerArmed' = timerArmed,
    timerCancelled' = timerCancelled,
    wakeCount' = if (selState == STATE_PARKED) (wakeCount + 1) else wakeCount,
    doubleWakeBug' = (doubleWakeBug or (selState == STATE_PARKED and wakeCount >= 1)),
    nurseryCancelled' = nurseryCancelled,
    cancelChCreated' = cancelChCreated,
    cancelChClosed' = cancelChClosed,
    missedCancelBroadcastBug' = missedCancelBroadcastBug,
    timerThreadStarted' = timerThreadStarted,
    timerThreadStopped' = timerThreadStopped,
  }

  // O(1) timer cancellation after channel wake / abort
  action cancelTimer = all {
    timerArmed,
    selState == STATE_CLAIMED or selState == STATE_EARLY_SIGNAL,
    selState' = selState,
    timerArmed' = false,
    timerCancelled' = true,
    wakeCount' = wakeCount,
    doubleWakeBug' = doubleWakeBug,
    nurseryCancelled' = nurseryCancelled,
    cancelChCreated' = cancelChCreated,
    cancelChClosed' = cancelChClosed,
    missedCancelBroadcastBug' = missedCancelBroadcastBug,
    timerThreadStarted' = timerThreadStarted,
    timerThreadStopped' = timerThreadStopped,
  }

  // Lazy nursery-cancel-channel creation under nursery.lock:
  // if nurseryCancelled is already true, returns an immediately closed channel!
  action getOrCreateCancelCh = all {
    not(cancelChCreated),
    selState' = selState,
    timerArmed' = timerArmed,
    timerCancelled' = timerCancelled,
    wakeCount' = wakeCount,
    doubleWakeBug' = doubleWakeBug,
    nurseryCancelled' = nurseryCancelled,
    cancelChCreated' = true,
    cancelChClosed' = (cancelChClosed or nurseryCancelled),
    missedCancelBroadcastBug' = missedCancelBroadcastBug,
    timerThreadStarted' = timerThreadStarted,
    timerThreadStopped' = timerThreadStopped,
  }

  // nursery-cancel! or child error: sets nurseryCancelled & closes cancelCh if created
  action triggerNurseryCancel = all {
    not(nurseryCancelled),
    selState' = selState,
    timerArmed' = timerArmed,
    timerCancelled' = timerCancelled,
    wakeCount' = wakeCount,
    doubleWakeBug' = doubleWakeBug,
    nurseryCancelled' = true,
    cancelChCreated' = cancelChCreated,
    cancelChClosed' = (cancelChClosed or cancelChCreated),
    missedCancelBroadcastBug' = missedCancelBroadcastBug,
    timerThreadStarted' = timerThreadStarted,
    timerThreadStopped' = timerThreadStopped,
  }

  // Clean shutdown of scheduler timer thread when run-fibers exits
  action stopTimerThread = all {
    timerThreadStarted,
    not(timerThreadStopped),
    not(timerArmed),
    selState' = selState,
    timerArmed' = timerArmed,
    timerCancelled' = timerCancelled,
    wakeCount' = wakeCount,
    doubleWakeBug' = doubleWakeBug,
    nurseryCancelled' = nurseryCancelled,
    cancelChCreated' = cancelChCreated,
    cancelChClosed' = cancelChClosed,
    missedCancelBroadcastBug' = missedCancelBroadcastBug,
    timerThreadStarted' = timerThreadStarted,
    timerThreadStopped' = true,
  }

  action step = any {
    armTimer,
    commitPark,
    timerExpire,
    channelFire,
    cancelTimer,
    getOrCreateCancelCh,
    triggerNurseryCancel,
    stopTimerThread,
  }

  val inv = and {
    wakeCount <= 1,
    not(doubleWakeBug),
    not(missedCancelBroadcastBug),
    // Exact broadcast guarantee: whenever BOTH cancelled and channel created, channel MUST be closed!
    not(nurseryCancelled and cancelChCreated and not(cancelChClosed)),
    // Cancel channel never closes prematurely before nursery cancellation
    (cancelChClosed implies (nurseryCancelled and cancelChCreated)),
  }

  // 5 Unit Tests
  run timerAndChannelRaceWakesAtMostOnceTest =
    init
      .then(armTimer)
      .then(commitPark)
      .then(channelFire)
      .then(timerExpire)
      .then(all {
        assert(wakeCount == 1),
        assert(inv),
        stopTimerThread,
      })

  run earlyTimerBeforeCommitPreventsStrayWakeTest =
    init
      .then(armTimer)
      .then(timerExpire) // transitions 0 -> 3 (EARLY_SIGNAL), wakeCount stays 0
      .then(all {
        assert(selState == STATE_EARLY_SIGNAL),
        assert(wakeCount == 0),
        assert(inv),
        stopTimerThread,
      })

  run channelWinCancelsTimerCleanlyTest =
    init
      .then(armTimer)
      .then(commitPark)
      .then(channelFire)
      .then(cancelTimer)
      .then(stopTimerThread)
      .then(all {
        assert(timerCancelled),
        assert(timerThreadStopped),
        assert(wakeCount == 1),
        assert(inv),
        triggerNurseryCancel,
      })

  run cancelChCreatedBeforeCancelClosesOnCancelTest =
    init
      .then(getOrCreateCancelCh)
      .then(all {
        assert(not(cancelChClosed)),
        triggerNurseryCancel,
      })
      .then(all {
        assert(cancelChClosed),
        assert(inv),
        armTimer,
      })

  run cancelChCreatedAfterCancelIsImmediatelyClosedTest =
    init
      .then(triggerNurseryCancel)
      .then(getOrCreateCancelCh)
      .then(all {
        assert(cancelChClosed),
        assert(inv),
        armTimer,
      })
}
