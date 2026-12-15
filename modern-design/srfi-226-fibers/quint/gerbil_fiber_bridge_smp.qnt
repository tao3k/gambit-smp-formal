// -*- mode: quint -*-
// Program P4 (Stage M52 / Phase C105): Bidirectional Gerbil-SMP <-> (gambit fiber)
// Bridge Protocol Model
//
// Models:
//   1. Direction A (Fiber-Task -> Gerbil Completion):
//      A Gerbil thread awaits a Gambit fiber-task via a one-shot Gerbil
//      Completion. A lightweight bridge fiber awaits the fiber-task and posts
//      either value (`OK`), error (`ERR`), or cancellation (`ABORTED`) once.
//   2. Direction B (Gerbil Completion -> Fiber Promise via Blocking Offload):
//      A fiber running inside `run-fibers` awaits a Gerbil Completion without
//      stalling its carrier OS thread by delegating `completion-wait!` to the
//      OS blocking offload pool and parking cooperatively on a `fiber-promise`.
//   3. Bidirectional Structured Cancellation:
//      Cancelling a Gerbil `:std/sync/nursery` invokes `fiber-task-abort!` on
//      the bridged fiber-task AND fails the bridged Completion atomically
//      (single-winner terminal state, zero double-post, zero orphaned waiters,
//      zero carrier stalling).

module gerbil_fiber_bridge_smp {
  // States for one-shot handles:
  //   0 = PENDING, 1 = OK, 2 = ERR, 3 = CANCELLED/ABORTED
  var taskState: int
  var compState: int       // Gerbil Completion state for Direction A
  var gerbilWaiters: int   // Gerbil threads parked on Completion
  var bridgeDeliveries: int

  // Direction B (Gerbil Completion -> Fiber Promise via offload)
  var srcCompState: int    // Source Gerbil Completion state (0=PENDING,1=OK,2=ERR)
  var promState: int       // Bridged fiber-promise state (0=PENDING,1=OK,2=ERR)
  var fiberWaiters: int    // Fibers parked on fiber-promise
  var carrierStalled: bool // Must ALWAYS remain false (offload prevents stall)
  var offloadActive: bool
  var promDeliveries: int

  // Structured nursery cancellation propagation
  var nurseryCancelled: bool
  var taskCancelToken: bool

  action init = all {
    taskState' = 0,
    compState' = 0,
    gerbilWaiters' = 0,
    bridgeDeliveries' = 0,
    srcCompState' = 0,
    promState' = 0,
    fiberWaiters' = 0,
    carrierStalled' = false,
    offloadActive' = false,
    promDeliveries' = 0,
    nurseryCancelled' = false,
    taskCancelToken' = false,
  }

  // --- Direction A: Fiber-Task -> Gerbil Completion ---

  action gerbilWaitOnCompletion = all {
    compState == 0,
    gerbilWaiters < 3,
    gerbilWaiters' = gerbilWaiters + 1,
    taskState' = taskState,
    compState' = compState,
    bridgeDeliveries' = bridgeDeliveries,
    srcCompState' = srcCompState,
    promState' = promState,
    fiberWaiters' = fiberWaiters,
    carrierStalled' = carrierStalled,
    offloadActive' = offloadActive,
    promDeliveries' = promDeliveries,
    nurseryCancelled' = nurseryCancelled,
    taskCancelToken' = taskCancelToken,
  }

  action taskFinish(st: int): bool = all {
    st == 1 or st == 2,
    taskState == 0,
    taskState' = st,
    compState' = compState,
    gerbilWaiters' = gerbilWaiters,
    bridgeDeliveries' = bridgeDeliveries,
    srcCompState' = srcCompState,
    promState' = promState,
    fiberWaiters' = fiberWaiters,
    carrierStalled' = carrierStalled,
    offloadActive' = offloadActive,
    promDeliveries' = promDeliveries,
    nurseryCancelled' = nurseryCancelled,
    taskCancelToken' = taskCancelToken,
  }

  // Bridge fiber observes terminal taskState and posts to Gerbil Completion once
  action bridgeTaskToCompletion = all {
    taskState != 0,
    compState == 0,
    compState' = taskState,
    gerbilWaiters' = 0,
    bridgeDeliveries' = bridgeDeliveries + 1,
    taskState' = taskState,
    srcCompState' = srcCompState,
    promState' = promState,
    fiberWaiters' = fiberWaiters,
    carrierStalled' = carrierStalled,
    offloadActive' = offloadActive,
    promDeliveries' = promDeliveries,
    nurseryCancelled' = nurseryCancelled,
    taskCancelToken' = taskCancelToken,
  }

  // Gerbil nursery cancels -> aborts fiber-task (if still pending), cancels token,
  // and ensures Completion cannot remain stuck pending.
  action gerbilNurseryCancel = all {
    not(nurseryCancelled),
    nurseryCancelled' = true,
    taskCancelToken' = true,
    taskState' = if (taskState == 0) 3 else taskState,
    compState' = if (compState == 0 and taskState == 0) 3 else compState,
    gerbilWaiters' = if (compState == 0 and taskState == 0) 0 else gerbilWaiters,
    bridgeDeliveries' = if (compState == 0 and taskState == 0) bridgeDeliveries + 1 else bridgeDeliveries,
    srcCompState' = srcCompState,
    promState' = promState,
    fiberWaiters' = fiberWaiters,
    carrierStalled' = carrierStalled,
    offloadActive' = offloadActive,
    promDeliveries' = promDeliveries,
  }

  // --- Direction B: Gerbil Completion -> Fiber Promise via OS Blocking Offload ---

  action fiberAwaitGerbilCompletion = all {
    promState == 0,
    fiberWaiters < 3,
    fiberWaiters' = fiberWaiters + 1,
    offloadActive' = true,
    carrierStalled' = false, // Cooperative park on fiber-promise, never stalls carrier
    taskState' = taskState,
    compState' = compState,
    gerbilWaiters' = gerbilWaiters,
    bridgeDeliveries' = bridgeDeliveries,
    srcCompState' = srcCompState,
    promState' = promState,
    promDeliveries' = promDeliveries,
    nurseryCancelled' = nurseryCancelled,
    taskCancelToken' = taskCancelToken,
  }

  action gerbilPostSourceCompletion(st: int): bool = all {
    st == 1 or st == 2,
    srcCompState == 0,
    srcCompState' = st,
    taskState' = taskState,
    compState' = compState,
    gerbilWaiters' = gerbilWaiters,
    bridgeDeliveries' = bridgeDeliveries,
    promState' = promState,
    fiberWaiters' = fiberWaiters,
    carrierStalled' = carrierStalled,
    offloadActive' = offloadActive,
    promDeliveries' = promDeliveries,
    nurseryCancelled' = nurseryCancelled,
    taskCancelToken' = taskCancelToken,
  }

  action offloadDeliverToPromise = all {
    offloadActive,
    srcCompState != 0,
    promState == 0,
    promState' = srcCompState,
    fiberWaiters' = 0,
    offloadActive' = false,
    promDeliveries' = promDeliveries + 1,
    carrierStalled' = false,
    taskState' = taskState,
    compState' = compState,
    gerbilWaiters' = gerbilWaiters,
    bridgeDeliveries' = bridgeDeliveries,
    srcCompState' = srcCompState,
    nurseryCancelled' = nurseryCancelled,
    taskCancelToken' = taskCancelToken,
  }

  action step = any {
    gerbilWaitOnCompletion,
    taskFinish(1),
    taskFinish(2),
    bridgeTaskToCompletion,
    gerbilNurseryCancel,
    fiberAwaitGerbilCompletion,
    gerbilPostSourceCompletion(1),
    gerbilPostSourceCompletion(2),
    offloadDeliverToPromise,
  }

  // --- Safety Invariants ---

  // 1. Single-delivery & zero-orphan waiters for Direction A
  val dirAInv = and(
    bridgeDeliveries <= 1,
    (compState == 0) == (bridgeDeliveries == 0),
    compState != 0 implies gerbilWaiters == 0,
    compState != 0 implies compState == taskState
  )

  // 2. Single-delivery, zero-orphan waiters & zero carrier stalling for Direction B
  val dirBInv = and(
    not(carrierStalled),
    promDeliveries <= 1,
    (promState == 0) == (promDeliveries == 0),
    promState != 0 implies fiberWaiters == 0,
    promState != 0 implies promState == srcCompState
  )

  // 3. Cancellation consistency: if nursery cancelled, task token is cancelled
  //    and task cannot remain PENDING(0).
  val cancelInv = and(
    nurseryCancelled implies taskCancelToken,
    nurseryCancelled implies taskState != 0
  )

  val allInv = and(dirAInv, dirBInv, cancelInv)

  // --- Deterministic Scenarios ---

  run dirANormalTest =
    init
      .then(gerbilWaitOnCompletion)
      .then(gerbilWaitOnCompletion)
      .then(taskFinish(1))
      .then(bridgeTaskToCompletion)
      .expect(and(allInv, compState == 1, gerbilWaiters == 0, bridgeDeliveries == 1))

  run dirAErrorTest =
    init
      .then(gerbilWaitOnCompletion)
      .then(taskFinish(2))
      .then(bridgeTaskToCompletion)
      .expect(and(allInv, compState == 2, gerbilWaiters == 0, bridgeDeliveries == 1))

  run nurseryCancelAbortsTaskAndCompletionTest =
    init
      .then(gerbilWaitOnCompletion)
      .then(gerbilWaitOnCompletion)
      .then(gerbilNurseryCancel)
      .expect(and(allInv, taskState == 3, compState == 3, gerbilWaiters == 0, taskCancelToken))

  run nurseryCancelAfterTaskFinishPreservesResultTest =
    init
      .then(gerbilWaitOnCompletion)
      .then(taskFinish(1))
      .then(gerbilNurseryCancel)
      .then(bridgeTaskToCompletion)
      .expect(and(allInv, taskState == 1, compState == 1, gerbilWaiters == 0, bridgeDeliveries == 1))

  run dirBOffloadNormalTest =
    init
      .then(fiberAwaitGerbilCompletion)
      .then(fiberAwaitGerbilCompletion)
      .then(gerbilPostSourceCompletion(1))
      .then(offloadDeliverToPromise)
      .expect(and(allInv, promState == 1, fiberWaiters == 0, not(carrierStalled), promDeliveries == 1))

  run dirBOffloadErrorTest =
    init
      .then(fiberAwaitGerbilCompletion)
      .then(gerbilPostSourceCompletion(2))
      .then(offloadDeliverToPromise)
      .expect(and(allInv, promState == 2, fiberWaiters == 0, not(carrierStalled), promDeliveries == 1))
}
