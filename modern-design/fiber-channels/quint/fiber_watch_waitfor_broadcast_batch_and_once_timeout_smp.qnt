// Stage M45 (Phase C98): Reactive Watch Predicate Await (fiber-watch-wait-for!),
// Batched Broadcast Pub/Sub (fiber-broadcast-send-batch! / recv-batch!), and
// Timed Poison-Free Once (fiber-once-call-timeout!) SMP Model.

module fiber_watch_waitfor_broadcast_batch_and_once_timeout_smp {

  // =========================================================================
  // 1. Reactive Watch Predicate Await (fiber-watch-wait-for!)
  // =========================================================================
  // watch state: ver (0..4), val (0..4), closed, mtxHeld
  // reader state: seen (0..4), phase: "IDLE" | "CHECKING" | "WAITING" | "DONE_MATCH" | "DONE_EOF" | "DONE_TIMEOUT"
  // target predicate: val >= 2
  var wVer: int
  var wVal: int
  var wClosed: bool
  var wMtxHeld: bool
  var rSeen: int
  var rObservedVal: int
  var rPhase: str
  var rPredViolation: bool
  var rMissedFinalMatch: bool

  // =========================================================================
  // 2. Batched Bounded Broadcast Pub/Sub (CAP = 3)
  // =========================================================================
  pure val BC_CAP = 3
  var bcTail: int
  var bcClosed: bool
  var subNext: int
  var subLagged: int
  var subConsumed: int
  var subGotEof: bool
  var subLastBatchIntegrity: bool

  // =========================================================================
  // 3. Timed Poison-Free Once (4-state + 5-state timed waiter)
  // =========================================================================
  // onceState: 0=UNINIT, 1=RUNNING, 2=DONE, 3=RUNNING_WAITERS
  // twState:   -1=NONE, 0=ARMING, 1=PARKED, 2=WOKEN, 3=EARLY_WOKEN, 4=TIMED_OUT
  var onceState: int
  var onceCommits: int
  var onceVal: int
  var onceHasTimedWaiter: bool
  var twState: int
  var twWakeCount: int
  var twOutcome: str // "NONE" | "VALUE" | "TIMEOUT" | "RETRY"

  action init = all {
    wVer' = 0,
    wVal' = 0,
    wClosed' = false,
    wMtxHeld' = false,
    rSeen' = 0,
    rObservedVal' = 0,
    rPhase' = "IDLE",
    rPredViolation' = false,
    rMissedFinalMatch' = false,

    bcTail' = 0,
    bcClosed' = false,
    subNext' = 0,
    subLagged' = 0,
    subConsumed' = 0,
    subGotEof' = false,
    subLastBatchIntegrity' = true,

    onceState' = 0,
    onceCommits' = 0,
    onceVal' = 0,
    onceHasTimedWaiter' = false,
    twState' = -1,
    twWakeCount' = 0,
    twOutcome' = "NONE",
  }

  // --- Watch actions ---
  action watchSend(v: int): bool = all {
    not(wClosed),
    not(wMtxHeld),
    wVer < 4,
    wVer' = wVer + 1,
    wVal' = v,
    wClosed' = wClosed,
    wMtxHeld' = false,
    rSeen' = rSeen,
    rObservedVal' = rObservedVal,
    rPhase' = rPhase,
    rPredViolation' = rPredViolation,
    rMissedFinalMatch' = rMissedFinalMatch,
    bcTail' = bcTail, bcClosed' = bcClosed, subNext' = subNext,
    subLagged' = subLagged, subConsumed' = subConsumed,
    subGotEof' = subGotEof, subLastBatchIntegrity' = subLastBatchIntegrity,
    onceState' = onceState, onceCommits' = onceCommits, onceVal' = onceVal,
    onceHasTimedWaiter' = onceHasTimedWaiter, twState' = twState,
    twWakeCount' = twWakeCount, twOutcome' = twOutcome,
  }

  action watchClose = all {
    not(wClosed),
    not(wMtxHeld),
    wClosed' = true,
    wVer' = wVer,
    wVal' = wVal,
    wMtxHeld' = false,
    rSeen' = rSeen,
    rObservedVal' = rObservedVal,
    rPhase' = rPhase,
    rPredViolation' = rPredViolation,
    rMissedFinalMatch' = rMissedFinalMatch,
    bcTail' = bcTail, bcClosed' = bcClosed, subNext' = subNext,
    subLagged' = subLagged, subConsumed' = subConsumed,
    subGotEof' = subGotEof, subLastBatchIntegrity' = subLastBatchIntegrity,
    onceState' = onceState, onceCommits' = onceCommits, onceVal' = onceVal,
    onceHasTimedWaiter' = onceHasTimedWaiter, twState' = twState,
    twWakeCount' = twWakeCount, twOutcome' = twOutcome,
  }

  // Reader atomically snapshots current version & evaluates pred OUTSIDE mtx
  action watchWaitForStep = all {
    rPhase == "IDLE" or rPhase == "WAITING",
    val snapVer = wVer
    val snapVal = wVal
    val updatedSeen = if (snapVer > rSeen) snapVer else rSeen
    val curVal = if (snapVer > rSeen or rPhase == "IDLE") snapVal else rObservedVal
    val predHeldViolation = wMtxHeld
    all {
      wVer' = wVer,
      wVal' = wVal,
      wClosed' = wClosed,
      wMtxHeld' = false,
      rSeen' = updatedSeen,
      rObservedVal' = curVal,
      rPredViolation' = (rPredViolation or predHeldViolation),
      if (curVal >= 2) all {
        rPhase' = "DONE_MATCH",
        rMissedFinalMatch' = rMissedFinalMatch,
      } else if (wClosed) all {
        // Re-check final snapshot before returning EOF
        if (wVal >= 2) all {
          rPhase' = "DONE_MATCH",
          rMissedFinalMatch' = rMissedFinalMatch,
        } else all {
          rPhase' = "DONE_EOF",
          rMissedFinalMatch' = (rMissedFinalMatch or (wVal >= 2)),
        }
      } else all {
        rPhase' = "WAITING",
        rMissedFinalMatch' = rMissedFinalMatch,
      },
      bcTail' = bcTail, bcClosed' = bcClosed, subNext' = subNext,
      subLagged' = subLagged, subConsumed' = subConsumed,
      subGotEof' = subGotEof, subLastBatchIntegrity' = subLastBatchIntegrity,
      onceState' = onceState, onceCommits' = onceCommits, onceVal' = onceVal,
      onceHasTimedWaiter' = onceHasTimedWaiter, twState' = twState,
      twWakeCount' = twWakeCount, twOutcome' = twOutcome,
    }
  }

  action watchWaitForTimeout = all {
    rPhase == "WAITING",
    not(wClosed),
    wVer == rSeen,
    rPhase' = "DONE_TIMEOUT",
    wVer' = wVer, wVal' = wVal, wClosed' = wClosed, wMtxHeld' = wMtxHeld,
    rSeen' = rSeen, rObservedVal' = rObservedVal,
    rPredViolation' = rPredViolation, rMissedFinalMatch' = rMissedFinalMatch,
    bcTail' = bcTail, bcClosed' = bcClosed, subNext' = subNext,
    subLagged' = subLagged, subConsumed' = subConsumed,
    subGotEof' = subGotEof, subLastBatchIntegrity' = subLastBatchIntegrity,
    onceState' = onceState, onceCommits' = onceCommits, onceVal' = onceVal,
    onceHasTimedWaiter' = onceHasTimedWaiter, twState' = twState,
    twWakeCount' = twWakeCount, twOutcome' = twOutcome,
  }

  // --- Broadcast batch actions ---
  action bcSendBatch(k: int): bool = all {
    not(bcClosed),
    k >= 1,
    bcTail + k <= 12,
    bcTail' = bcTail + k,
    bcClosed' = bcClosed,
    subNext' = subNext,
    subLagged' = subLagged,
    subConsumed' = subConsumed,
    subGotEof' = subGotEof,
    subLastBatchIntegrity' = subLastBatchIntegrity,
    wVer' = wVer, wVal' = wVal, wClosed' = wClosed, wMtxHeld' = wMtxHeld,
    rSeen' = rSeen, rObservedVal' = rObservedVal, rPhase' = rPhase,
    rPredViolation' = rPredViolation, rMissedFinalMatch' = rMissedFinalMatch,
    onceState' = onceState, onceCommits' = onceCommits, onceVal' = onceVal,
    onceHasTimedWaiter' = onceHasTimedWaiter, twState' = twState,
    twWakeCount' = twWakeCount, twOutcome' = twOutcome,
  }

  action bcClose = all {
    not(bcClosed),
    bcClosed' = true,
    bcTail' = bcTail,
    subNext' = subNext,
    subLagged' = subLagged,
    subConsumed' = subConsumed,
    subGotEof' = subGotEof,
    subLastBatchIntegrity' = subLastBatchIntegrity,
    wVer' = wVer, wVal' = wVal, wClosed' = wClosed, wMtxHeld' = wMtxHeld,
    rSeen' = rSeen, rObservedVal' = rObservedVal, rPhase' = rPhase,
    rPredViolation' = rPredViolation, rMissedFinalMatch' = rMissedFinalMatch,
    onceState' = onceState, onceCommits' = onceCommits, onceVal' = onceVal,
    onceHasTimedWaiter' = onceHasTimedWaiter, twState' = twState,
    twWakeCount' = twWakeCount, twOutcome' = twOutcome,
  }

  action bcRecvBatch(maxLen: int): bool = all {
    not(subGotEof),
    maxLen >= 1,
    val oldest = if (bcTail > BC_CAP) bcTail - BC_CAP else 0
    val lagDelta = if (subNext < oldest) oldest - subNext else 0
    val clamped = if (subNext < oldest) oldest else subNext
    val avail = bcTail - clamped
    val take = if (avail < maxLen) avail else maxLen
    all {
      bcTail' = bcTail,
      bcClosed' = bcClosed,
      subLagged' = subLagged + lagDelta,
      if (take > 0) all {
        subNext' = clamped + take,
        subConsumed' = subConsumed + take,
        subGotEof' = false,
        subLastBatchIntegrity' = (subLastBatchIntegrity and (clamped >= oldest) and (clamped + take <= bcTail)),
      } else if (bcClosed) all {
        subNext' = clamped,
        subConsumed' = subConsumed,
        subGotEof' = true,
        subLastBatchIntegrity' = (subLastBatchIntegrity and (clamped == bcTail)),
      } else all {
        subNext' = clamped,
        subConsumed' = subConsumed,
        subGotEof' = false,
        subLastBatchIntegrity' = subLastBatchIntegrity,
      },
      wVer' = wVer, wVal' = wVal, wClosed' = wClosed, wMtxHeld' = wMtxHeld,
      rSeen' = rSeen, rObservedVal' = rObservedVal, rPhase' = rPhase,
      rPredViolation' = rPredViolation, rMissedFinalMatch' = rMissedFinalMatch,
      onceState' = onceState, onceCommits' = onceCommits, onceVal' = onceVal,
      onceHasTimedWaiter' = onceHasTimedWaiter, twState' = twState,
      twWakeCount' = twWakeCount, twOutcome' = twOutcome,
    }
  }

  // --- Timed Poison-Free Once actions ---
  action onceStartInit = all {
    onceState == 0,
    onceState' = 1,
    onceCommits' = onceCommits,
    onceVal' = onceVal,
    onceHasTimedWaiter' = onceHasTimedWaiter,
    twState' = twState,
    twWakeCount' = twWakeCount,
    twOutcome' = twOutcome,
    wVer' = wVer, wVal' = wVal, wClosed' = wClosed, wMtxHeld' = wMtxHeld,
    rSeen' = rSeen, rObservedVal' = rObservedVal, rPhase' = rPhase,
    rPredViolation' = rPredViolation, rMissedFinalMatch' = rMissedFinalMatch,
    bcTail' = bcTail, bcClosed' = bcClosed, subNext' = subNext,
    subLagged' = subLagged, subConsumed' = subConsumed,
    subGotEof' = subGotEof, subLastBatchIntegrity' = subLastBatchIntegrity,
  }

  action onceTimedWaiterEnqueue = all {
    onceState == 1 or onceState == 3,
    not(onceHasTimedWaiter),
    twState == -1,
    onceState' = 3,
    onceHasTimedWaiter' = true,
    twState' = 0, // ARMING
    onceCommits' = onceCommits,
    onceVal' = onceVal,
    twWakeCount' = twWakeCount,
    twOutcome' = "NONE",
    wVer' = wVer, wVal' = wVal, wClosed' = wClosed, wMtxHeld' = wMtxHeld,
    rSeen' = rSeen, rObservedVal' = rObservedVal, rPhase' = rPhase,
    rPredViolation' = rPredViolation, rMissedFinalMatch' = rMissedFinalMatch,
    bcTail' = bcTail, bcClosed' = bcClosed, subNext' = subNext,
    subLagged' = subLagged, subConsumed' = subConsumed,
    subGotEof' = subGotEof, subLastBatchIntegrity' = subLastBatchIntegrity,
  }

  action onceTimedWaiterPark = all {
    twState == 0,
    twState' = 1, // PARKED
    onceState' = onceState,
    onceCommits' = onceCommits,
    onceVal' = onceVal,
    onceHasTimedWaiter' = onceHasTimedWaiter,
    twWakeCount' = twWakeCount,
    twOutcome' = twOutcome,
    wVer' = wVer, wVal' = wVal, wClosed' = wClosed, wMtxHeld' = wMtxHeld,
    rSeen' = rSeen, rObservedVal' = rObservedVal, rPhase' = rPhase,
    rPredViolation' = rPredViolation, rMissedFinalMatch' = rMissedFinalMatch,
    bcTail' = bcTail, bcClosed' = bcClosed, subNext' = subNext,
    subLagged' = subLagged, subConsumed' = subConsumed,
    subGotEof' = subGotEof, subLastBatchIntegrity' = subLastBatchIntegrity,
  }

  action onceTimerFire = all {
    twState == 0 or twState == 1,
    val wasParked = (twState == 1)
    all {
      twState' = 4, // TIMED_OUT
      onceHasTimedWaiter' = false,
      twWakeCount' = if (wasParked) twWakeCount + 1 else twWakeCount,
      twOutcome' = "TIMEOUT",
      onceState' = onceState,
      onceCommits' = onceCommits,
      onceVal' = onceVal,
      wVer' = wVer, wVal' = wVal, wClosed' = wClosed, wMtxHeld' = wMtxHeld,
      rSeen' = rSeen, rObservedVal' = rObservedVal, rPhase' = rPhase,
      rPredViolation' = rPredViolation, rMissedFinalMatch' = rMissedFinalMatch,
      bcTail' = bcTail, bcClosed' = bcClosed, subNext' = subNext,
      subLagged' = subLagged, subConsumed' = subConsumed,
      subGotEof' = subGotEof, subLastBatchIntegrity' = subLastBatchIntegrity,
    }
  }

  action onceCommit(v: int): bool = all {
    onceState == 1 or onceState == 3,
    val wakeFromParked = onceHasTimedWaiter and (twState == 1)
    val earlyWake = onceHasTimedWaiter and (twState == 0)
    all {
      onceState' = 2,
      onceCommits' = onceCommits + 1,
      onceVal' = v,
      onceHasTimedWaiter' = false,
      twState' = if (wakeFromParked) 2 else if (earlyWake) 3 else twState,
      twWakeCount' = if (wakeFromParked) twWakeCount + 1 else twWakeCount,
      twOutcome' = if (wakeFromParked or earlyWake) "VALUE" else twOutcome,
      wVer' = wVer, wVal' = wVal, wClosed' = wClosed, wMtxHeld' = wMtxHeld,
      rSeen' = rSeen, rObservedVal' = rObservedVal, rPhase' = rPhase,
      rPredViolation' = rPredViolation, rMissedFinalMatch' = rMissedFinalMatch,
      bcTail' = bcTail, bcClosed' = bcClosed, subNext' = subNext,
      subLagged' = subLagged, subConsumed' = subConsumed,
      subGotEof' = subGotEof, subLastBatchIntegrity' = subLastBatchIntegrity,
    }
  }

  action onceRollback = all {
    onceState == 1 or onceState == 3,
    val wakeFromParked = onceHasTimedWaiter and (twState == 1)
    val earlyWake = onceHasTimedWaiter and (twState == 0)
    all {
      onceState' = 0, // poison-free rollback!
      onceCommits' = onceCommits,
      onceVal' = onceVal,
      onceHasTimedWaiter' = false,
      twState' = if (wakeFromParked) 2 else if (earlyWake) 3 else twState,
      twWakeCount' = if (wakeFromParked) twWakeCount + 1 else twWakeCount,
      twOutcome' = if (wakeFromParked or earlyWake) "RETRY" else twOutcome,
      wVer' = wVer, wVal' = wVal, wClosed' = wClosed, wMtxHeld' = wMtxHeld,
      rSeen' = rSeen, rObservedVal' = rObservedVal, rPhase' = rPhase,
      rPredViolation' = rPredViolation, rMissedFinalMatch' = rMissedFinalMatch,
      bcTail' = bcTail, bcClosed' = bcClosed, subNext' = subNext,
      subLagged' = subLagged, subConsumed' = subConsumed,
      subGotEof' = subGotEof, subLastBatchIntegrity' = subLastBatchIntegrity,
    }
  }

  action step = any {
    watchSend(1),
    watchSend(2),
    watchSend(3),
    watchClose,
    watchWaitForStep,
    watchWaitForTimeout,
    bcSendBatch(1),
    bcSendBatch(2),
    bcSendBatch(4),
    bcClose,
    bcRecvBatch(1),
    bcRecvBatch(2),
    bcRecvBatch(3),
    onceStartInit,
    onceTimedWaiterEnqueue,
    onceTimedWaiterPark,
    onceTimerFire,
    onceCommit(42),
    onceRollback,
  }

  // =========================================================================
  // Global Invariants
  // =========================================================================
  val watchInv = and {
    not(rPredViolation),
    not(rMissedFinalMatch),
    (rPhase == "DONE_MATCH") implies (rObservedVal >= 2),
    (rPhase == "DONE_EOF") implies (wClosed and wVal < 2),
    rSeen <= wVer,
  }

  val broadcastBatchInv = and {
    subLastBatchIntegrity,
    subNext <= bcTail,
    subConsumed + subLagged == subNext,
    subGotEof implies (bcClosed and subNext == bcTail),
  }

  val onceTimeoutInv = and {
    onceCommits <= 1,
    (onceState == 2) implies (onceCommits == 1 and not(onceHasTimedWaiter)),
    (onceState == 0) implies (onceCommits == 0 and not(onceHasTimedWaiter)),
    twWakeCount <= 1,
  }

  val allInv = and { watchInv, broadcastBatchInv, onceTimeoutInv }

  // =========================================================================
  // 6 Deterministic Scenario Tests
  // =========================================================================
  run watchFastMatchTest =
    init.then(watchSend(3)).then(watchWaitForStep).then(all {
      assert(rPhase == "DONE_MATCH"),
      assert(rObservedVal == 3),
      assert(allInv),
      init,
    })

  run watchWaitThenCloseEofTest =
    init.then(watchSend(1)).then(watchWaitForStep).then(watchClose).then(watchWaitForStep).then(all {
      assert(rPhase == "DONE_EOF"),
      assert(allInv),
      init,
    })

  run watchFinalMatchBeforeCloseTest =
    init.then(watchSend(1)).then(watchWaitForStep).then(watchSend(2)).then(watchClose).then(watchWaitForStep).then(all {
      assert(rPhase == "DONE_MATCH"),
      assert(rObservedVal == 2),
      assert(allInv),
      init,
    })

  run broadcastBatchLagAndDrainTest =
    init.then(bcSendBatch(4)).then(bcRecvBatch(2)).then(bcClose).then(bcRecvBatch(2)).then(bcRecvBatch(2)).then(all {
      assert(subLagged == 1),
      assert(subConsumed == 3),
      assert(subGotEof),
      assert(allInv),
      init,
    })

  run onceTimeoutThenUnpoisonedCommitTest =
    init.then(onceStartInit).then(onceTimedWaiterEnqueue).then(onceTimedWaiterPark)
      .then(onceTimerFire).then(onceCommit(42)).then(all {
      assert(twOutcome == "TIMEOUT"),
      assert(twWakeCount == 1),
      assert(onceState == 2),
      assert(onceVal == 42),
      assert(allInv),
      init,
    })

  run onceRollbackThenRetryCommitTest =
    init.then(onceStartInit).then(onceTimedWaiterEnqueue).then(onceTimedWaiterPark)
      .then(onceRollback).then(onceStartInit).then(onceCommit(42)).then(all {
      assert(twOutcome == "RETRY"),
      assert(twWakeCount == 1),
      assert(onceState == 2),
      assert(onceCommits == 1),
      assert(allInv),
      init,
    })
}
