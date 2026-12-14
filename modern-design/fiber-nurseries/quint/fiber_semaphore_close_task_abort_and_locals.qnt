// // Formal Model of:
//   1. Graceful 2-Bit-Flag Semaphore Close (`fiber-semaphore-close!` / `closed?` / `add-permits!`)
//   2. Atomic 4-State Preemptive `fiber-task-abort!` vs Completion Race
//   3. Immutable Fiber-Local Context Inheritance & Shadow Isolation

module fiber_semaphore_close_task_abort_and_locals_smp {
  // -------------------------------------------------------------------------
  // 1. Semaphore Close State
  // -------------------------------------------------------------------------
  var semPermits: int
  var semClosed: bool
  var semWaiters: int
  var semTotalParked: int
  var semWokenGranted: int
  var semWokenClosed: int
  var semPostCloseGrant: bool

  // -------------------------------------------------------------------------
  // 2. Atomic 4-State Task Abort vs Completion State
  //    0=RUNNING, 1=OK, 2=ERR, 3=ABORTED
  // -------------------------------------------------------------------------
  var taskState: int
  var taskCancelTok: bool
  var taskWaiters: int
  var taskTotalWaiters: int
  var taskWakes: int
  var taskTerminalOverwritten: bool

  // -------------------------------------------------------------------------
  // 3. Immutable Persistent Fiber-Local Snapshot Isolation
  // -------------------------------------------------------------------------
  var parentLocal: int
  var childLocal: int
  var childSpawned: bool
  var siblingMutated: bool

  action init = all {
    semPermits' = 1,
    semClosed' = false,
    semWaiters' = 0,
    semTotalParked' = 0,
    semWokenGranted' = 0,
    semWokenClosed' = 0,
    semPostCloseGrant' = false,
    taskState' = 0,
    taskCancelTok' = false,
    taskWaiters' = 0,
    taskTotalWaiters' = 0,
    taskWakes' = 0,
    taskTerminalOverwritten' = false,
    parentLocal' = 10,
    childLocal' = 0,
    childSpawned' = false,
    siblingMutated' = false,
  }

  // --- Semaphore actions ---
  action semTryAcquire = all {
    not(semClosed),
    semPermits > 0,
    semWaiters == 0,
    semPermits' = semPermits - 1,
    semClosed' = semClosed, semWaiters' = semWaiters,
    semTotalParked' = semTotalParked, semWokenGranted' = semWokenGranted,
    semWokenClosed' = semWokenClosed, semPostCloseGrant' = semPostCloseGrant,
    taskState' = taskState, taskCancelTok' = taskCancelTok,
    taskWaiters' = taskWaiters, taskTotalWaiters' = taskTotalWaiters,
    taskWakes' = taskWakes, taskTerminalOverwritten' = taskTerminalOverwritten,
    parentLocal' = parentLocal, childLocal' = childLocal,
    childSpawned' = childSpawned, siblingMutated' = siblingMutated,
  }

  action semParkWaiter = all {
    not(semClosed),
    semPermits == 0,
    semWaiters < 4,
    semWaiters' = semWaiters + 1,
    semTotalParked' = semTotalParked + 1,
    semPermits' = semPermits, semClosed' = semClosed,
    semWokenGranted' = semWokenGranted, semWokenClosed' = semWokenClosed,
    semPostCloseGrant' = semPostCloseGrant,
    taskState' = taskState, taskCancelTok' = taskCancelTok,
    taskWaiters' = taskWaiters, taskTotalWaiters' = taskTotalWaiters,
    taskWakes' = taskWakes, taskTerminalOverwritten' = taskTerminalOverwritten,
    parentLocal' = parentLocal, childLocal' = childLocal,
    childSpawned' = childSpawned, siblingMutated' = siblingMutated,
  }

  action semRelease = all {
    if (semClosed) all {
      // Release/add-permits on closed semaphore is a safe no-op
      semPermits' = semPermits,
      semWaiters' = semWaiters,
      semWokenGranted' = semWokenGranted,
    } else if (semWaiters > 0) all {
      semPermits' = semPermits,
      semWaiters' = semWaiters - 1,
      semWokenGranted' = semWokenGranted + 1,
    } else all {
      semPermits' = if (semPermits < 4) semPermits + 1 else semPermits,
      semWaiters' = semWaiters,
      semWokenGranted' = semWokenGranted,
    },
    semClosed' = semClosed, semTotalParked' = semTotalParked,
    semWokenClosed' = semWokenClosed, semPostCloseGrant' = semPostCloseGrant,
    taskState' = taskState, taskCancelTok' = taskCancelTok,
    taskWaiters' = taskWaiters, taskTotalWaiters' = taskTotalWaiters,
    taskWakes' = taskWakes, taskTerminalOverwritten' = taskTerminalOverwritten,
    parentLocal' = parentLocal, childLocal' = childLocal,
    childSpawned' = childSpawned, siblingMutated' = siblingMutated,
  }

  action semClose = all {
    not(semClosed),
    semClosed' = true,
    semPermits' = 0,
    semWokenClosed' = semWokenClosed + semWaiters,
    semWaiters' = 0,
    semTotalParked' = semTotalParked, semWokenGranted' = semWokenGranted,
    semPostCloseGrant' = semPostCloseGrant,
    taskState' = taskState, taskCancelTok' = taskCancelTok,
    taskWaiters' = taskWaiters, taskTotalWaiters' = taskTotalWaiters,
    taskWakes' = taskWakes, taskTerminalOverwritten' = taskTerminalOverwritten,
    parentLocal' = parentLocal, childLocal' = childLocal,
    childSpawned' = childSpawned, siblingMutated' = siblingMutated,
  }

  // --- Task abort vs completion actions ---
  action taskAddWaiter = all {
    taskState == 0,
    taskWaiters < 3,
    taskWaiters' = taskWaiters + 1,
    taskTotalWaiters' = taskTotalWaiters + 1,
    taskState' = taskState, taskCancelTok' = taskCancelTok,
    taskWakes' = taskWakes, taskTerminalOverwritten' = taskTerminalOverwritten,
    semPermits' = semPermits, semClosed' = semClosed, semWaiters' = semWaiters,
    semTotalParked' = semTotalParked, semWokenGranted' = semWokenGranted,
    semWokenClosed' = semWokenClosed, semPostCloseGrant' = semPostCloseGrant,
    parentLocal' = parentLocal, childLocal' = childLocal,
    childSpawned' = childSpawned, siblingMutated' = siblingMutated,
  }

  action taskCompleteOk = all {
    if (taskState == 0) all {
      taskState' = 1,
      taskWakes' = taskWakes + taskWaiters,
      taskWaiters' = 0,
    } else all {
      // Late completion after abort/complete is a clean no-op
      taskState' = taskState,
      taskWakes' = taskWakes,
      taskWaiters' = taskWaiters,
    },
    taskCancelTok' = taskCancelTok, taskTotalWaiters' = taskTotalWaiters,
    taskTerminalOverwritten' = taskTerminalOverwritten,
    semPermits' = semPermits, semClosed' = semClosed, semWaiters' = semWaiters,
    semTotalParked' = semTotalParked, semWokenGranted' = semWokenGranted,
    semWokenClosed' = semWokenClosed, semPostCloseGrant' = semPostCloseGrant,
    parentLocal' = parentLocal, childLocal' = childLocal,
    childSpawned' = childSpawned, siblingMutated' = siblingMutated,
  }

  action taskAbort = all {
    if (taskState == 0) all {
      taskState' = 3,
      taskCancelTok' = true,
      taskWakes' = taskWakes + taskWaiters,
      taskWaiters' = 0,
    } else all {
      taskState' = taskState,
      taskCancelTok' = taskCancelTok,
      taskWakes' = taskWakes,
      taskWaiters' = taskWaiters,
    },
    taskTotalWaiters' = taskTotalWaiters,
    taskTerminalOverwritten' = taskTerminalOverwritten,
    semPermits' = semPermits, semClosed' = semClosed, semWaiters' = semWaiters,
    semTotalParked' = semTotalParked, semWokenGranted' = semWokenGranted,
    semWokenClosed' = semWokenClosed, semPostCloseGrant' = semPostCloseGrant,
    parentLocal' = parentLocal, childLocal' = childLocal,
    childSpawned' = childSpawned, siblingMutated' = siblingMutated,
  }

  // --- Fiber-local inheritance & shadow isolation actions ---
  action spawnChildInheritsLocal = all {
    not(childSpawned),
    childSpawned' = true,
    childLocal' = parentLocal,
    parentLocal' = parentLocal,
    siblingMutated' = siblingMutated,
    semPermits' = semPermits, semClosed' = semClosed, semWaiters' = semWaiters,
    semTotalParked' = semTotalParked, semWokenGranted' = semWokenGranted,
    semWokenClosed' = semWokenClosed, semPostCloseGrant' = semPostCloseGrant,
    taskState' = taskState, taskCancelTok' = taskCancelTok,
    taskWaiters' = taskWaiters, taskTotalWaiters' = taskTotalWaiters,
    taskWakes' = taskWakes, taskTerminalOverwritten' = taskTerminalOverwritten,
  }

  action parentShadowsLocal = all {
    parentLocal == 10,
    parentLocal' = 20,
    childLocal' = childLocal, // immutable snapshot: child unaffected!
    childSpawned' = childSpawned,
    siblingMutated' = siblingMutated,
    semPermits' = semPermits, semClosed' = semClosed, semWaiters' = semWaiters,
    semTotalParked' = semTotalParked, semWokenGranted' = semWokenGranted,
    semWokenClosed' = semWokenClosed, semPostCloseGrant' = semPostCloseGrant,
    taskState' = taskState, taskCancelTok' = taskCancelTok,
    taskWaiters' = taskWaiters, taskTotalWaiters' = taskTotalWaiters,
    taskWakes' = taskWakes, taskTerminalOverwritten' = taskTerminalOverwritten,
  }

  action step = any {
    semTryAcquire,
    semParkWaiter,
    semRelease,
    semClose,
    taskAddWaiter,
    taskCompleteOk,
    taskAbort,
    spawnChildInheritsLocal,
    parentShadowsLocal,
  }

  // -------------------------------------------------------------------------
  // Global Invariants
  // -------------------------------------------------------------------------
  val semCloseInv = and {
    semPermits >= 0,
    not(semPostCloseGrant),
    semClosed implies (semWaiters == 0 and semPermits == 0),
    semWaiters + semWokenGranted + semWokenClosed == semTotalParked,
  }

  val taskAbortInv = and {
    taskState >= 0 and taskState <= 3,
    not(taskTerminalOverwritten),
    (taskState != 0) implies (taskWaiters == 0 and taskWakes == taskTotalWaiters),
    (taskState == 3) implies taskCancelTok,
  }

  val flocalInv = and {
    not(siblingMutated),
    childSpawned implies (childLocal == 10 or childLocal == 20),
  }

  val allInv = and { semCloseInv, taskAbortInv, flocalInv }

  // -------------------------------------------------------------------------
  // 6 Deterministic Scenario Tests
  // -------------------------------------------------------------------------
  run semCloseWakesAllParkedTest =
    init.then(semTryAcquire).then(semParkWaiter).then(semParkWaiter)
        .then(semClose).then(semRelease).then(all {
      assert(semClosed),
      assert(semWaiters == 0),
      assert(semPermits == 0),
      assert(semWokenClosed == 2),
      assert(allInv),
      init,
    })

  run semGrantThenCloseRestTest =
    init.then(semTryAcquire).then(semParkWaiter).then(semParkWaiter)
        .then(semRelease).then(semClose).then(all {
      assert(semWokenGranted == 1),
      assert(semWokenClosed == 1),
      assert(semWaiters == 0),
      assert(allInv),
      init,
    })

  run taskAbortCancelsTokenAndWakesWaitersTest =
    init.then(taskAddWaiter).then(taskAddWaiter).then(taskAbort)
        .then(taskCompleteOk).then(all {
      assert(taskState == 3),
      assert(taskCancelTok),
      assert(taskWaiters == 0),
      assert(taskWakes == 2),
      assert(allInv),
      init,
    })

  run taskCompleteBlocksLateAbortTest =
    init.then(taskAddWaiter).then(taskCompleteOk).then(taskAbort).then(all {
      assert(taskState == 1),
      assert(not(taskCancelTok)),
      assert(taskWakes == 1),
      assert(allInv),
      init,
    })

  run flocalInheritsAndIsolatesShadowTest =
    init.then(spawnChildInheritsLocal).then(parentShadowsLocal).then(all {
      assert(parentLocal == 20),
      assert(childLocal == 10),
      assert(allInv),
      init,
    })

  run flocalShadowBeforeSpawnInheritedTest =
    init.then(parentShadowsLocal).then(spawnChildInheritsLocal).then(all {
      assert(parentLocal == 20),
      assert(childLocal == 20),
      assert(allInv),
      init,
    })
}
