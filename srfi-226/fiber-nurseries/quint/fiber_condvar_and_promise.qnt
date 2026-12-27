// Protocol (Protocol): Fiber Condition Variable (5-State Unlock-Before-Park
// + Timeout Protocol) & Lock-Free One-Shot Fiber Promise Formal Model.

module fiber_condvar_and_promise {
  // Condvar waiter entry states:
  //   0 = REGISTERING, 1 = PARKED, 2 = CLAIMED, 3 = EARLY_SIGNAL, 4 = EARLY_TIMEOUT
  var cvState: int
  var cvEnqueued: bool
  var cvMtxHeldByWaiter: bool
  var cvWakeCount: int     // ghost count of %wake-fk! calls (MUST be <= 1)
  var cvOutcome: int       // 0 = pending, 1 = signaled, 2 = timed_out
  var cvReturned: bool     // waiter finished and re-acquired mutex

  // One-shot fiber-promise states:
  //   0 = PENDING, 1 = WRITING, 2 = OK, 3 = ERR
  var promState: int
  var promWrites: int      // ghost count of payload writes (MUST be <= 1)
  var promClosed: bool     // broadcast done-ch closed

  action init: bool = all {
    cvState' = 0,
    cvEnqueued' = false,
    cvMtxHeldByWaiter' = true,
    cvWakeCount' = 0,
    cvOutcome' = 0,
    cvReturned' = false,
    promState' = 0,
    promWrites' = 0,
    promClosed' = false,
  }

  // Waiter step 1: enqueue entry (state=0) then unlock mutex
  action cvEnqueueAndUnlock: bool = all {
    not(cvEnqueued),
    cvMtxHeldByWaiter,
    cvState == 0,
    cvEnqueued' = true,
    cvMtxHeldByWaiter' = false,
    cvState' = cvState,
    cvWakeCount' = cvWakeCount,
    cvOutcome' = cvOutcome,
    cvReturned' = cvReturned,
    promState' = promState,
    promWrites' = promWrites,
    promClosed' = promClosed,
  }

  // Waiter step 2: transition 0 -> 1 (PARKED) if not early-signaled/timed-out;
  // if early-signaled (3) or early-timed-out (4), abort park and re-acquire mutex.
  action cvFinishParkOrAbort: bool = all {
    cvEnqueued,
    not(cvMtxHeldByWaiter),
    not(cvReturned),
    (cvState == 0 or cvState == 3 or cvState == 4),
    if (cvState == 0) all {
      cvState' = 1,
      cvMtxHeldByWaiter' = false,
      cvOutcome' = cvOutcome,
      cvReturned' = false,
    } else if (cvState == 3) all {
      cvState' = 3,
      cvMtxHeldByWaiter' = true,
      cvOutcome' = 1,
      cvReturned' = true,
    } else all {
      cvState' = 4,
      cvMtxHeldByWaiter' = true,
      cvOutcome' = 2,
      cvReturned' = true,
    },
    cvEnqueued' = cvEnqueued,
    cvWakeCount' = cvWakeCount,
    promState' = promState,
    promWrites' = promWrites,
    promClosed' = promClosed,
  }

  // Signaller: pops enqueued entry; if 1 -> CAS 1->2 & wake; if 0 -> CAS 0->3 (EARLY_SIGNAL)
  action cvSignal: bool = all {
    cvEnqueued,
    (cvState == 0 or cvState == 1),
    if (cvState == 1) all {
      cvState' = 2,
      cvWakeCount' = cvWakeCount + 1,
      cvOutcome' = 1,
    } else all {
      cvState' = 3,
      cvWakeCount' = cvWakeCount,
      cvOutcome' = 1,
    },
    cvEnqueued' = cvEnqueued,
    cvMtxHeldByWaiter' = cvMtxHeldByWaiter,
    cvReturned' = cvReturned,
    promState' = promState,
    promWrites' = promWrites,
    promClosed' = promClosed,
  }

  // Timer: fires on entry; if 1 -> CAS 1->2 & wake; if 0 -> CAS 0->4 (EARLY_TIMEOUT)
  action cvTimeout: bool = all {
    cvEnqueued,
    (cvState == 0 or cvState == 1),
    if (cvState == 1) all {
      cvState' = 2,
      cvWakeCount' = cvWakeCount + 1,
      cvOutcome' = 2,
    } else all {
      cvState' = 4,
      cvWakeCount' = cvWakeCount,
      cvOutcome' = 2,
    },
    cvEnqueued' = cvEnqueued,
    cvMtxHeldByWaiter' = cvMtxHeldByWaiter,
    cvReturned' = cvReturned,
    promState' = promState,
    promWrites' = promWrites,
    promClosed' = promClosed,
  }

  // Resumed parked waiter re-acquires mutex and returns
  action cvResumeReacquire: bool = all {
    cvState == 2,
    not(cvReturned),
    cvMtxHeldByWaiter' = true,
    cvReturned' = true,
    cvState' = cvState,
    cvEnqueued' = cvEnqueued,
    cvWakeCount' = cvWakeCount,
    cvOutcome' = cvOutcome,
    promState' = promState,
    promWrites' = promWrites,
    promClosed' = promClosed,
  }

  // Promise deliver/fail step 1: unique CAS 0 -> 1 (WRITING)
  action promClaimWrite: bool = all {
    promState == 0,
    promState' = 1,
    promWrites' = promWrites + 1,
    promClosed' = false,
    cvState' = cvState,
    cvEnqueued' = cvEnqueued,
    cvMtxHeldByWaiter' = cvMtxHeldByWaiter,
    cvWakeCount' = cvWakeCount,
    cvOutcome' = cvOutcome,
    cvReturned' = cvReturned,
  }

  // Promise deliver/fail step 2: publish 1 -> 2 (OK) or 1 -> 3 (ERR) and close done-ch
  action promPublishOk: bool = all {
    promState == 1,
    promState' = 2,
    promWrites' = promWrites,
    promClosed' = true,
    cvState' = cvState,
    cvEnqueued' = cvEnqueued,
    cvMtxHeldByWaiter' = cvMtxHeldByWaiter,
    cvWakeCount' = cvWakeCount,
    cvOutcome' = cvOutcome,
    cvReturned' = cvReturned,
  }

  action promPublishErr: bool = all {
    promState == 1,
    promState' = 3,
    promWrites' = promWrites,
    promClosed' = true,
    cvState' = cvState,
    cvEnqueued' = cvEnqueued,
    cvMtxHeldByWaiter' = cvMtxHeldByWaiter,
    cvWakeCount' = cvWakeCount,
    cvOutcome' = cvOutcome,
    cvReturned' = cvReturned,
  }

  action step: bool = any {
    cvEnqueueAndUnlock,
    cvFinishParkOrAbort,
    cvSignal,
    cvTimeout,
    cvResumeReacquire,
    promClaimWrite,
    promPublishOk,
    promPublishErr,
  }

  // Safety Invariants
  val invCvSingleWakeAndMutexContract: bool =
    cvWakeCount <= 1 and
    ((cvState == 0 or cvState == 1 or cvState == 3 or cvState == 4) implies cvWakeCount == 0) and
    ((cvState == 2) implies cvWakeCount == 1) and
    (cvReturned implies (cvMtxHeldByWaiter and cvOutcome != 0))

  val invPromiseSingleWriteAndPublishBeforeClose: bool =
    promWrites <= 1 and
    ((promState == 0) implies (promWrites == 0 and not(promClosed))) and
    ((promState == 1) implies (promWrites == 1 and not(promClosed))) and
    ((promState == 2 or promState == 3) implies (promWrites == 1 and promClosed))

  val invAll: bool = and {
    invCvSingleWakeAndMutexContract,
    invPromiseSingleWriteAndPublishBeforeClose,
  }

  // 5 Unit Tests
  run cvEarlySignalNoLostWakeupTest = {
    init
      .then(cvEnqueueAndUnlock)
      .then(cvSignal)              // races BEFORE cvFinishParkOrAbort -> state = 3
      .then(cvFinishParkOrAbort)   // aborts park, re-acquires mutex, outcome = 1
      .then(all { assert(cvReturned and cvMtxHeldByWaiter and cvOutcome == 1 and cvWakeCount == 0), init })
  }

  run cvNormalParkAndSignalTest = {
    init
      .then(cvEnqueueAndUnlock)
      .then(cvFinishParkOrAbort)   // parks (state = 1)
      .then(cvSignal)              // wakes (state = 2, wakeCount = 1)
      .then(cvResumeReacquire)     // re-acquires mutex
      .then(all { assert(cvReturned and cvMtxHeldByWaiter and cvOutcome == 1 and cvWakeCount == 1), init })
  }

  run cvTimeoutReacquiresMutexTest = {
    init
      .then(cvEnqueueAndUnlock)
      .then(cvFinishParkOrAbort)
      .then(cvTimeout)
      .then(cvResumeReacquire)
      .then(all { assert(cvReturned and cvMtxHeldByWaiter and cvOutcome == 2 and cvWakeCount == 1), init })
  }

  run promDeliverSingleWriteTest = {
    init
      .then(promClaimWrite)
      .then(promPublishOk)
      .then(all { assert(promState == 2 and promWrites == 1 and promClosed), init })
  }

  run promFailSingleWriteTest = {
    init
      .then(promClaimWrite)
      .then(promPublishErr)
      .then(all { assert(promState == 3 and promWrites == 1 and promClosed), init })
  }
}
