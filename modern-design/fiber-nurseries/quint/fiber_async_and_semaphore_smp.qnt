// Stage M18 (Phase C71): Structured fiber-async / fiber-await + Lock-Free
// Counting fiber-semaphore (Dekker Release-Waiter Handshake & Permit Conservation)

module fiber_async_and_semaphore_smp {

  pure val INIT_PERMITS = 2
  pure val STATE_RUNNING = 0
  pure val STATE_OK      = 1
  pure val STATE_ERR     = 2

  // --- Part A: fiber-async / fiber-await state ---
  var taskState: int      // 0=RUNNING, 1=OK, 2=ERR
  var resultStored: bool  // true once result/exc written before release-store of taskState
  var doneChClosed: bool  // broadcast completion channel closed
  var awaitersParked: int
  var awaitersDone: int
  var uninitReadBug: bool

  // --- Part B: lock-free counting fiber-semaphore state ---
  var permits: int
  var held: int
  var semWaiters: int
  var lostWakeupBug: bool
  var negPermitsBug: bool

  action init = all {
    taskState' = STATE_RUNNING,
    resultStored' = false,
    doneChClosed' = false,
    awaitersParked' = 0,
    awaitersDone' = 0,
    uninitReadBug' = false,
    permits' = INIT_PERMITS,
    held' = 0,
    semWaiters' = 0,
    lostWakeupBug' = false,
    negPermitsBug' = false,
  }

  // Awaiter parks on done-ch while task is still running
  action awaitPark = all {
    taskState == STATE_RUNNING,
    not(doneChClosed),
    awaitersParked < 3,
    taskState' = taskState,
    resultStored' = resultStored,
    doneChClosed' = doneChClosed,
    awaitersParked' = awaitersParked + 1,
    awaitersDone' = awaitersDone,
    uninitReadBug' = uninitReadBug,
    permits' = permits,
    held' = held,
    semWaiters' = semWaiters,
    lostWakeupBug' = lostWakeupBug,
    negPermitsBug' = negPermitsBug,
  }

  // Task finishes OK: stores result, publishes taskState=OK (release), closes done-ch (broadcast wakes all)
  action taskFinishOk = all {
    taskState == STATE_RUNNING,
    taskState' = STATE_OK,
    resultStored' = true,
    doneChClosed' = true,
    awaitersParked' = 0,
    awaitersDone' = awaitersDone + awaitersParked,
    uninitReadBug' = uninitReadBug,
    permits' = permits,
    held' = held,
    semWaiters' = semWaiters,
    lostWakeupBug' = lostWakeupBug,
    negPermitsBug' = negPermitsBug,
  }

  // Task finishes ERR: stores exc, publishes taskState=ERR (release), closes done-ch (broadcast wakes all)
  action taskFinishErr = all {
    taskState == STATE_RUNNING,
    taskState' = STATE_ERR,
    resultStored' = true,
    doneChClosed' = true,
    awaitersParked' = 0,
    awaitersDone' = awaitersDone + awaitersParked,
    uninitReadBug' = uninitReadBug,
    permits' = permits,
    held' = held,
    semWaiters' = semWaiters,
    lostWakeupBug' = lostWakeupBug,
    negPermitsBug' = negPermitsBug,
  }

  // Post-completion fast-path await (idempotent: multiple awaiters observe stored result)
  action awaitFast = all {
    taskState != STATE_RUNNING,
    taskState' = taskState,
    resultStored' = resultStored,
    doneChClosed' = doneChClosed,
    awaitersParked' = awaitersParked,
    awaitersDone' = awaitersDone + 1,
    uninitReadBug' = (uninitReadBug or not(resultStored)),
    permits' = permits,
    held' = held,
    semWaiters' = semWaiters,
    lostWakeupBug' = lostWakeupBug,
    negPermitsBug' = negPermitsBug,
  }

  // Lock-free semaphore acquire when permits > 0
  action semAcquireFast = all {
    permits > 0,
    taskState' = taskState,
    resultStored' = resultStored,
    doneChClosed' = doneChClosed,
    awaitersParked' = awaitersParked,
    awaitersDone' = awaitersDone,
    uninitReadBug' = uninitReadBug,
    permits' = permits - 1,
    held' = held + 1,
    semWaiters' = semWaiters,
    lostWakeupBug' = lostWakeupBug,
    negPermitsBug' = (negPermitsBug or (permits - 1 < 0)),
  }

  // Semaphore acquire parks when permits == 0 (Dekker recheck confirms permits == 0)
  action semAcquirePark = all {
    permits == 0,
    semWaiters < 3,
    taskState' = taskState,
    resultStored' = resultStored,
    doneChClosed' = doneChClosed,
    awaitersParked' = awaitersParked,
    awaitersDone' = awaitersDone,
    uninitReadBug' = uninitReadBug,
    permits' = permits,
    held' = held,
    semWaiters' = semWaiters + 1,
    lostWakeupBug' = lostWakeupBug,
    negPermitsBug' = negPermitsBug,
  }

  // Semaphore release: hands permit directly to a parked waiter if present, else increments permits
  action semRelease = all {
    held > 0,
    taskState' = taskState,
    resultStored' = resultStored,
    doneChClosed' = doneChClosed,
    awaitersParked' = awaitersParked,
    awaitersDone' = awaitersDone,
    uninitReadBug' = uninitReadBug,
    permits' = if (semWaiters > 0) permits else (permits + 1),
    held' = if (semWaiters > 0) held else (held - 1), // direct handoff keeps held constant
    semWaiters' = if (semWaiters > 0) (semWaiters - 1) else 0,
    lostWakeupBug' = lostWakeupBug,
    negPermitsBug' = negPermitsBug,
  }

  action step = any {
    awaitPark,
    taskFinishOk,
    taskFinishErr,
    awaitFast,
    semAcquireFast,
    semAcquirePark,
    semRelease,
  }

  val inv = and {
    not(uninitReadBug),
    not(lostWakeupBug),
    not(negPermitsBug),
    // Task publication invariant: finished state implies result stored & done-ch closed & 0 parked awaiters
    ((taskState != STATE_RUNNING) implies (resultStored and doneChClosed and awaitersParked == 0)),
    // Exact permit conservation & Dekker no-lost-wakeup invariant
    permits >= 0,
    held >= 0,
    permits + held == INIT_PERMITS,
    not(permits > 0 and semWaiters > 0),
  }

  // 5 Unit Tests
  run multiAwaitBroadcastOnOkTest =
    init
      .then(awaitPark)
      .then(awaitPark)
      .then(taskFinishOk)
      .then(awaitFast)
      .then(all {
        assert(awaitersParked == 0),
        assert(awaitersDone == 3),
        assert(doneChClosed),
        assert(inv),
        semAcquireFast,
      })

  run multiAwaitBroadcastOnErrTest =
    init
      .then(awaitPark)
      .then(taskFinishErr)
      .then(awaitFast)
      .then(all {
        assert(taskState == STATE_ERR),
        assert(awaitersDone == 2),
        assert(inv),
        semAcquireFast,
      })

  run semaphoreDirectHandoffToWaiterTest =
    init
      .then(semAcquireFast)
      .then(semAcquireFast)
      .then(semAcquirePark)
      .then(semRelease) // direct handoff to parked waiter
      .then(all {
        assert(semWaiters == 0),
        assert(held == 2),
        assert(permits == 0),
        assert(inv),
        semRelease,
      })

  run semaphorePermitConservationCycleTest =
    init
      .then(semAcquireFast)
      .then(semAcquireFast)
      .then(semRelease)
      .then(semRelease)
      .then(all {
        assert(permits == INIT_PERMITS),
        assert(held == 0),
        assert(inv),
        taskFinishOk,
      })

  run semaphoreMultiWaiterDrainTest =
    init
      .then(semAcquireFast)
      .then(semAcquireFast)
      .then(semAcquirePark)
      .then(semAcquirePark)
      .then(semRelease)
      .then(semRelease)
      .then(semRelease)
      .then(semRelease)
      .then(all {
        assert(semWaiters == 0),
        assert(permits == INIT_PERMITS),
        assert(held == 0),
        assert(inv),
        taskFinishOk,
      })
}
