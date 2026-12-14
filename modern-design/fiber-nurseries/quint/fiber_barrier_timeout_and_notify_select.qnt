// Protocol (Protocol): Generation-Safe Timed Reusable Barrier
// (`fiber-barrier-wait-timeout!`) & Cancel-Safe Native `fiber-notify` in
// `fiber-select` (12/12 Unified Endpoints) SMP Model.

module fiber_barrier_timeout_and_notify_select {

  // =========================================================================
  // 1. Timed Reusable Multi-Generation Barrier (PARTIES = 3)
  // =========================================================================
  // 3 fibers:
  //   F0: timed waiter (entry est: -1=NONE, 0=ARMING, 1=PARKED, 2=CLAIMED, 3=EARLY, 4=TIMED_OUT)
  //   F1: untimed waiter (waitQ count: 0..2)
  //   F2: second arriving fiber / leader
  //   F3: replacement participant after F0 times out
  pure val PARTIES = 3
  var barGen: int
  var barRem: int
  var barWaitQ: int        // untimed parked waiters in current generation
  var barTimedInQ: bool    // whether F0's timed entry is still linked in timed-q
  var f0Est: int           // -1=IDLE, 0=ARMING, 1=PARKED, 2=CLAIMED, 3=EARLY, 4=TIMED_OUT
  var f0WakeCount: int     // wakeups delivered to F0 (must be <= 1)
  var f0Result: str        // "NONE" | "FOLLOWER" | "TIMEOUT"
  var f0CleanupDone: bool
  var gen0Leaders: int     // must be <= 1
  var gen0LiveParticipants: int // must be 0 or PARTIES when barGen >= 1

  // =========================================================================
  // 2. Cancel-Safe Native `fiber-notify` in `fiber-select`
  // =========================================================================
  // notState: 0=EMPTY, 1=NOTIFIED (stored permit), 2=WAITING
  // selRegistered: whether select waiter is registered in sel-rx
  // selWoken: whether select entry was woken
  // permitsProduced / permitsConsumed: conservation (no lost permits)
  var notState: int
  var notDirectWaiters: int
  var notSelReg: bool
  var notSelWoken: bool
  var notSelOutcome: str   // "IDLE" | "WAITING" | "WON_NOTIFY" | "WON_OTHER"
  var notPermitsProduced: int // capped at 1 stored when already 1
  var notPermitsConsumed: int

  action init = all {
    barGen' = 0,
    barRem' = PARTIES,
    barWaitQ' = 0,
    barTimedInQ' = false,
    f0Est' = -1,
    f0WakeCount' = 0,
    f0Result' = "NONE",
    f0CleanupDone' = false,
    gen0Leaders' = 0,
    gen0LiveParticipants' = 0,

    notState' = 0,
    notDirectWaiters' = 0,
    notSelReg' = false,
    notSelWoken' = false,
    notSelOutcome' = "IDLE",
    notPermitsProduced' = 0,
    notPermitsConsumed' = 0,
  }

  // --- Barrier actions ---
  // F0 arrives with timeout and links timed entry under bar.lock
  action f0TimedArrive = all {
    barGen == 0,
    f0Est == -1,
    barRem > 1,
    barRem' = barRem - 1,
    barTimedInQ' = true,
    f0Est' = 0, // ARMING
    barGen' = barGen, barWaitQ' = barWaitQ, f0WakeCount' = f0WakeCount,
    f0Result' = f0Result, f0CleanupDone' = f0CleanupDone,
    gen0Leaders' = gen0Leaders, gen0LiveParticipants' = gen0LiveParticipants,
    notState' = notState, notDirectWaiters' = notDirectWaiters,
    notSelReg' = notSelReg, notSelWoken' = notSelWoken,
    notSelOutcome' = notSelOutcome, notPermitsProduced' = notPermitsProduced,
    notPermitsConsumed' = notPermitsConsumed,
  }

  // F0 finishes arming timer & transitions est: 0 -> 1 (PARKED)
  action f0Park = all {
    f0Est == 0,
    f0Est' = 1,
    barGen' = barGen, barRem' = barRem, barWaitQ' = barWaitQ,
    barTimedInQ' = barTimedInQ, f0WakeCount' = f0WakeCount,
    f0Result' = f0Result, f0CleanupDone' = f0CleanupDone,
    gen0Leaders' = gen0Leaders, gen0LiveParticipants' = gen0LiveParticipants,
    notState' = notState, notDirectWaiters' = notDirectWaiters,
    notSelReg' = notSelReg, notSelWoken' = notSelWoken,
    notSelOutcome' = notSelOutcome, notPermitsProduced' = notPermitsProduced,
    notPermitsConsumed' = notPermitsConsumed,
  }

  // Timer fires for F0 (est: 0->4 early timeout OR 1->4 parked timeout)
  action f0TimerFire = all {
    f0Est == 0 or f0Est == 1,
    val wasParked = (f0Est == 1)
    all {
      f0Est' = 4,
      f0WakeCount' = if (wasParked) f0WakeCount + 1 else f0WakeCount,
      f0Result' = "TIMEOUT",
      barGen' = barGen, barRem' = barRem, barWaitQ' = barWaitQ,
      barTimedInQ' = barTimedInQ, f0CleanupDone' = f0CleanupDone,
      gen0Leaders' = gen0Leaders, gen0LiveParticipants' = gen0LiveParticipants,
      notState' = notState, notDirectWaiters' = notDirectWaiters,
      notSelReg' = notSelReg, notSelWoken' = notSelWoken,
      notSelOutcome' = notSelOutcome, notPermitsProduced' = notPermitsProduced,
      notPermitsConsumed' = notPermitsConsumed,
    }
  }

  // F0 runs post-timeout unlink under bar.lock: refunds barRem IFF still linked!
  action f0TimeoutUnlink = all {
    f0Est == 4,
    not(f0CleanupDone),
    f0CleanupDone' = true,
    if (barTimedInQ) all {
      barTimedInQ' = false,
      barRem' = barRem + 1,
    } else all {
      barTimedInQ' = false,
      barRem' = barRem,
    },
    barGen' = barGen, barWaitQ' = barWaitQ, f0Est' = f0Est,
    f0WakeCount' = f0WakeCount, f0Result' = f0Result,
    gen0Leaders' = gen0Leaders, gen0LiveParticipants' = gen0LiveParticipants,
    notState' = notState, notDirectWaiters' = notDirectWaiters,
    notSelReg' = notSelReg, notSelWoken' = notSelWoken,
    notSelOutcome' = notSelOutcome, notPermitsProduced' = notPermitsProduced,
    notPermitsConsumed' = notPermitsConsumed,
  }

  // An untimed participant arrives under bar.lock:
  // First purges dead (est==4) timed-q entries (refunding rem), then checks if rem==1!
  action untimedArrive = all {
    barGen == 0,
    val purged = barTimedInQ and (f0Est == 4)
    val effRem = if (purged) barRem + 1 else barRem
    val effTimedInQ = if (purged) false else barTimedInQ
    if (effRem == 1) all {
      // Leader! Must claim live timed entry inside bar.lock (if present)
      val f0ClaimedParked = effTimedInQ and (f0Est == 1)
      val f0ClaimedEarly = effTimedInQ and (f0Est == 0)
      val liveTimedCount = if (f0ClaimedParked or f0ClaimedEarly) 1 else 0
      all {
        barGen' = barGen + 1,
        barRem' = PARTIES,
        barWaitQ' = 0,
        barTimedInQ' = false,
        f0Est' = if (f0ClaimedParked) 2 else if (f0ClaimedEarly) 3 else f0Est,
        f0WakeCount' = if (f0ClaimedParked) f0WakeCount + 1 else f0WakeCount,
        f0Result' = if (f0ClaimedParked or f0ClaimedEarly) "FOLLOWER" else f0Result,
        f0CleanupDone' = f0CleanupDone,
        gen0Leaders' = gen0Leaders + 1,
        gen0LiveParticipants' = 1 + barWaitQ + liveTimedCount,
        notState' = notState, notDirectWaiters' = notDirectWaiters,
        notSelReg' = notSelReg, notSelWoken' = notSelWoken,
        notSelOutcome' = notSelOutcome, notPermitsProduced' = notPermitsProduced,
        notPermitsConsumed' = notPermitsConsumed,
      }
    } else all {
      // Park as untimed follower (after purging dead timed entry if any)
      barGen' = barGen,
      barRem' = effRem - 1,
      barWaitQ' = barWaitQ + 1,
      barTimedInQ' = effTimedInQ,
      f0Est' = f0Est,
      f0WakeCount' = f0WakeCount,
      f0Result' = f0Result,
      f0CleanupDone' = f0CleanupDone,
      gen0Leaders' = gen0Leaders,
      gen0LiveParticipants' = gen0LiveParticipants,
      notState' = notState, notDirectWaiters' = notDirectWaiters,
      notSelReg' = notSelReg, notSelWoken' = notSelWoken,
      notSelOutcome' = notSelOutcome, notPermitsProduced' = notPermitsProduced,
      notPermitsConsumed' = notPermitsConsumed,
    }
  }

  // --- Cancel-Safe Notify + Select actions ---
  action selRegisterNotify = all {
    notSelOutcome == "IDLE",
    if (notState == 1) all {
      // Fast-poll immediately consumes stored permit!
      notState' = 0,
      notSelReg' = false,
      notSelWoken' = false,
      notSelOutcome' = "WON_NOTIFY",
      notPermitsConsumed' = notPermitsConsumed + 1,
    } else all {
      // Register in sel-rx and set state = 2 (WAITING)
      notState' = 2,
      notSelReg' = true,
      notSelWoken' = false,
      notSelOutcome' = "WAITING",
      notPermitsConsumed' = notPermitsConsumed,
    },
    notDirectWaiters' = notDirectWaiters,
    notPermitsProduced' = notPermitsProduced,
    barGen' = barGen, barRem' = barRem, barWaitQ' = barWaitQ,
    barTimedInQ' = barTimedInQ, f0Est' = f0Est, f0WakeCount' = f0WakeCount,
    f0Result' = f0Result, f0CleanupDone' = f0CleanupDone,
    gen0Leaders' = gen0Leaders, gen0LiveParticipants' = gen0LiveParticipants,
  }

  action notifyOne = all {
    notPermitsProduced < 3,
    if (notState == 0) all {
      notState' = 1,
      notSelReg' = false,
      notSelWoken' = notSelWoken,
      notPermitsProduced' = notPermitsProduced + 1,
    } else if (notState == 1) all {
      // Already has stored permit (coalesced per Tokio Notify::notify_one)
      notState' = 1,
      notSelReg' = notSelReg,
      notSelWoken' = notSelWoken,
      notPermitsProduced' = notPermitsProduced,
    } else all {
      // state == 2 (WAITING): wake sel-rx and store permit (state = 1) for cancel-safety!
      notState' = 1,
      notSelReg' = false,
      notSelWoken' = if (notSelReg) true else notSelWoken,
      notPermitsProduced' = notPermitsProduced + 1,
    },
    notDirectWaiters' = notDirectWaiters,
    notSelOutcome' = notSelOutcome,
    notPermitsConsumed' = notPermitsConsumed,
    barGen' = barGen, barRem' = barRem, barWaitQ' = barWaitQ,
    barTimedInQ' = barTimedInQ, f0Est' = f0Est, f0WakeCount' = f0WakeCount,
    f0Result' = f0Result, f0CleanupDone' = f0CleanupDone,
    gen0Leaders' = gen0Leaders, gen0LiveParticipants' = gen0LiveParticipants,
  }

  // Select wakes and wins notify arm (consumes stored permit 1 -> 0)
  action selWinNotify = all {
    notSelOutcome == "WAITING",
    notState == 1,
    notState' = 0,
    notSelReg' = false,
    notSelWoken' = false,
    notSelOutcome' = "WON_NOTIFY",
    notPermitsConsumed' = notPermitsConsumed + 1,
    notDirectWaiters' = notDirectWaiters,
    notPermitsProduced' = notPermitsProduced,
    barGen' = barGen, barRem' = barRem, barWaitQ' = barWaitQ,
    barTimedInQ' = barTimedInQ, f0Est' = f0Est, f0WakeCount' = f0WakeCount,
    f0Result' = f0Result, f0CleanupDone' = f0CleanupDone,
    gen0Leaders' = gen0Leaders, gen0LiveParticipants' = gen0LiveParticipants,
  }

  // Select wins another arm (cancel-safe: unregisters from sel-rx, NEVER drops stored permit!)
  action selWinOther = all {
    notSelOutcome == "WAITING",
    notSelReg' = false,
    notSelWoken' = false,
    notSelOutcome' = "WON_OTHER",
    notState' = if (notState == 2 and notDirectWaiters == 0) 0 else notState,
    notPermitsConsumed' = notPermitsConsumed,
    notDirectWaiters' = notDirectWaiters,
    notPermitsProduced' = notPermitsProduced,
    barGen' = barGen, barRem' = barRem, barWaitQ' = barWaitQ,
    barTimedInQ' = barTimedInQ, f0Est' = f0Est, f0WakeCount' = f0WakeCount,
    f0Result' = f0Result, f0CleanupDone' = f0CleanupDone,
    gen0Leaders' = gen0Leaders, gen0LiveParticipants' = gen0LiveParticipants,
  }

  // Independent try-wait consumes any stored permit (verifying zero lost permits after cancel!)
  action notifyTryWait = all {
    notState == 1,
    notState' = 0,
    notPermitsConsumed' = notPermitsConsumed + 1,
    notDirectWaiters' = notDirectWaiters,
    notSelReg' = notSelReg,
    notSelWoken' = notSelWoken,
    notSelOutcome' = notSelOutcome,
    notPermitsProduced' = notPermitsProduced,
    barGen' = barGen, barRem' = barRem, barWaitQ' = barWaitQ,
    barTimedInQ' = barTimedInQ, f0Est' = f0Est, f0WakeCount' = f0WakeCount,
    f0Result' = f0Result, f0CleanupDone' = f0CleanupDone,
    gen0Leaders' = gen0Leaders, gen0LiveParticipants' = gen0LiveParticipants,
  }

  action step = any {
    f0TimedArrive,
    f0Park,
    f0TimerFire,
    f0TimeoutUnlink,
    untimedArrive,
    selRegisterNotify,
    notifyOne,
    selWinNotify,
    selWinOther,
    notifyTryWait,
  }

  // =========================================================================
  // Global Invariants
  // =========================================================================
  val barrierInv = and {
    barRem >= 1,
    barRem <= PARTIES,
    barRem + barWaitQ + (if (barTimedInQ) 1 else 0) == PARTIES,
    f0WakeCount <= 1,
    gen0Leaders <= 1,
    (barGen >= 1) implies (gen0Leaders == 1 and gen0LiveParticipants == PARTIES),
    (barGen >= 1 and f0Result == "TIMEOUT") implies (not(barTimedInQ)),
  }

  val notifySelectInv = and {
    notPermitsConsumed <= notPermitsProduced,
    notPermitsProduced - notPermitsConsumed == (if (notState == 1) 1 else 0),
    notSelReg implies (notState == 2),
  }

  val allInv = and { barrierInv, notifySelectInv }

  // =========================================================================
  // 6 Deterministic Scenario Tests
  // =========================================================================
  run barrierTimelyCompletionTest =
    init.then(f0TimedArrive).then(f0Park).then(untimedArrive).then(untimedArrive).then(all {
      assert(barGen == 1),
      assert(f0Result == "FOLLOWER"),
      assert(f0WakeCount == 1),
      assert(gen0LiveParticipants == PARTIES),
      assert(allInv),
      init,
    })

  run barrierTimeoutThenCleanUnlinkAndReplaceTest =
    init.then(f0TimedArrive).then(f0Park).then(f0TimerFire).then(f0TimeoutUnlink)
      .then(untimedArrive).then(untimedArrive).then(untimedArrive).then(all {
      assert(barGen == 1),
      assert(f0Result == "TIMEOUT"),
      assert(gen0LiveParticipants == PARTIES),
      assert(barRem == PARTIES),
      assert(allInv),
      init,
    })

  run barrierLeaderPurgesDeadEntryBeforeUnlinkTest =
    init.then(f0TimedArrive).then(f0Park).then(untimedArrive)
      .then(f0TimerFire) // F0 timed out while rem==1, BEFORE F0 unlinks!
      .then(untimedArrive) // 2nd untimed purges dead F0 (rem: 1->2), does NOT complete yet!
      .then(all {
        assert(barGen == 0),
        assert(barRem == 1),
        assert(not(barTimedInQ)),
        assert(allInv),
        f0TimeoutUnlink, // F0 cleanup sees already unlinked: MUST NOT double-refund!
      }).then(untimedArrive).then(all {
        assert(barGen == 1),
        assert(gen0LiveParticipants == PARTIES),
        assert(barRem == PARTIES),
        assert(allInv),
        init,
      })

  run notifySelectFastPollTest =
    init.then(notifyOne).then(selRegisterNotify).then(all {
      assert(notSelOutcome == "WON_NOTIFY"),
      assert(notState == 0),
      assert(allInv),
      init,
    })

  run notifySelectParkedWakeTest =
    init.then(selRegisterNotify).then(notifyOne).then(selWinNotify).then(all {
      assert(notSelOutcome == "WON_NOTIFY"),
      assert(notState == 0),
      assert(allInv),
      init,
    })

  run notifySelectCancelPreservesPermitTest =
    init.then(selRegisterNotify).then(notifyOne).then(selWinOther).then(all {
      assert(notSelOutcome == "WON_OTHER"),
      assert(notState == 1), // Permit preserved!
      assert(allInv),
      notifyTryWait,
    }).then(all {
      assert(notState == 0),
      assert(notPermitsConsumed == 1),
      assert(allInv),
      init,
    })
}
