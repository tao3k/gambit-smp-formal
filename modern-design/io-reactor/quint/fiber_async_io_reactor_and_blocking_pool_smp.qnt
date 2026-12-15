// Program P2 / Stage M50 (Phase C103):
// Formal Model of Native One-Shot Async I/O Reactor (io.scm) &
// Lazy Bounded OS Blocking Offload Pool (blocking.scm)

module fiber_async_io_reactor_and_blocking_pool_smp {
  // -------------------------------------------------------------------------
  // 1. One-Shot Async I/O Reactor State (EV_ONESHOT / EPOLLONESHOT)
  // -------------------------------------------------------------------------
  var fdOpen: bool
  var fdDataReady: bool
  var armed: bool
  // Single tracked timed waiter using unified 5-state waiter.scm protocol:
  // -1=NONE, 0=ARMING, 1=PARKED, 2=WOKEN, 3=EARLY_WOKEN, 4=TIMED_OUT
  var waiterEst: int
  var waiterParkedOnFd: bool
  var waiterResumed: int
  var waiterWonReady: bool
  var waiterWonTimeout: bool
  var selWaiters: int

  // -------------------------------------------------------------------------
  // 2. Lazy Bounded OS Blocking Offload Pool State (blocking.scm)
  // -------------------------------------------------------------------------
  pure val MAX_BP_WORKERS = 4
  var bpWorkers: int
  var bpQueued: int
  var bpRunning: int
  var bpCompleted: int
  var bpSubmitted: int
  var bpClosed: bool

  action init = all {
    fdOpen' = true,
    fdDataReady' = false,
    armed' = false,
    waiterEst' = -1,
    waiterParkedOnFd' = false,
    waiterResumed' = 0,
    waiterWonReady' = false,
    waiterWonTimeout' = false,
    selWaiters' = 0,
    bpWorkers' = 0,
    bpQueued' = 0,
    bpRunning' = 0,
    bpCompleted' = 0,
    bpSubmitted' = 0,
    bpClosed' = false,
  }

  // Fiber hits EAGAIN, registers timed waiter under reactor.lock, arms EV_ONESHOT
  action ioRegisterAndArm = all {
    fdOpen,
    waiterEst == -1,
    waiterEst' = 0,
    waiterParkedOnFd' = true,
    armed' = true,
    waiterResumed' = 0,
    waiterWonReady' = false,
    waiterWonTimeout' = false,
    fdOpen' = fdOpen, fdDataReady' = fdDataReady, selWaiters' = selWaiters,
    bpWorkers' = bpWorkers, bpQueued' = bpQueued, bpRunning' = bpRunning,
    bpCompleted' = bpCompleted, bpSubmitted' = bpSubmitted, bpClosed' = bpClosed,
  }

  // Fiber completes %timed-entry-park! (0->1, or observes 3/4)
  action ioWaiterPark = all {
    waiterEst == 0 or (waiterEst == 3 and waiterResumed == 0) or (waiterEst == 4 and waiterResumed == 0),
    if (waiterEst == 0) all {
      waiterEst' = 1,
      waiterResumed' = waiterResumed,
    } else all {
      // Observed EARLY_WOKEN (3) or TIMED_OUT (4) before parking: self-resumes once
      waiterEst' = waiterEst,
      waiterResumed' = waiterResumed + 1,
    },
    fdOpen' = fdOpen, fdDataReady' = fdDataReady, armed' = armed,
    waiterParkedOnFd' = waiterParkedOnFd, waiterWonReady' = waiterWonReady,
    waiterWonTimeout' = waiterWonTimeout, selWaiters' = selWaiters,
    bpWorkers' = bpWorkers, bpQueued' = bpQueued, bpRunning' = bpRunning,
    bpCompleted' = bpCompleted, bpSubmitted' = bpSubmitted, bpClosed' = bpClosed,
  }

  // fiber-select registers I/O arm and arms EV_ONESHOT
  action ioSelectRegister = all {
    fdOpen,
    selWaiters < 3,
    selWaiters' = selWaiters + 1,
    armed' = true,
    fdOpen' = fdOpen, fdDataReady' = fdDataReady, waiterEst' = waiterEst,
    waiterParkedOnFd' = waiterParkedOnFd, waiterResumed' = waiterResumed,
    waiterWonReady' = waiterWonReady, waiterWonTimeout' = waiterWonTimeout,
    bpWorkers' = bpWorkers, bpQueued' = bpQueued, bpRunning' = bpRunning,
    bpCompleted' = bpCompleted, bpSubmitted' = bpSubmitted, bpClosed' = bpClosed,
  }

  // Peer writes bytes on socket
  action ioPeerDataArrives = all {
    fdOpen,
    not(fdDataReady),
    fdDataReady' = true,
    fdOpen' = fdOpen, armed' = armed, waiterEst' = waiterEst,
    waiterParkedOnFd' = waiterParkedOnFd, waiterResumed' = waiterResumed,
    waiterWonReady' = waiterWonReady, waiterWonTimeout' = waiterWonTimeout,
    selWaiters' = selWaiters,
    bpWorkers' = bpWorkers, bpQueued' = bpQueued, bpRunning' = bpRunning,
    bpCompleted' = bpCompleted, bpSubmitted' = bpSubmitted, bpClosed' = bpClosed,
  }

  // Reactor kevent/epoll_wait fires EV_ONESHOT readiness and drains waiters
  action ioReactorDispatch = all {
    armed,
    fdDataReady,
    armed' = false,
    selWaiters' = 0,
    waiterParkedOnFd' = false,
    if (waiterParkedOnFd and waiterEst == 1) all {
      waiterEst' = 2,
      waiterResumed' = waiterResumed + 1,
      waiterWonReady' = true,
    } else if (waiterParkedOnFd and waiterEst == 0) all {
      waiterEst' = 3,
      waiterResumed' = waiterResumed,
      waiterWonReady' = true,
    } else all {
      waiterEst' = waiterEst,
      waiterResumed' = waiterResumed,
      waiterWonReady' = waiterWonReady,
    },
    fdOpen' = fdOpen, fdDataReady' = fdDataReady, waiterWonTimeout' = waiterWonTimeout,
    bpWorkers' = bpWorkers, bpQueued' = bpQueued, bpRunning' = bpRunning,
    bpCompleted' = bpCompleted, bpSubmitted' = bpSubmitted, bpClosed' = bpClosed,
  }

  // Sharded timer expires I/O waiter
  action ioTimerExpire = all {
    waiterEst == 0 or waiterEst == 1,
    not(waiterWonTimeout),
    waiterWonTimeout' = true,
    waiterEst' = 4,
    waiterResumed' = if (waiterEst == 1) waiterResumed + 1 else waiterResumed,
    fdOpen' = fdOpen, fdDataReady' = fdDataReady, armed' = armed,
    waiterParkedOnFd' = waiterParkedOnFd, waiterWonReady' = waiterWonReady,
    selWaiters' = selWaiters,
    bpWorkers' = bpWorkers, bpQueued' = bpQueued, bpRunning' = bpRunning,
    bpCompleted' = bpCompleted, bpSubmitted' = bpSubmitted, bpClosed' = bpClosed,
  }

  // fiber-tcp-close! / listener-close!: marks closed, disarms, drains ALL waiters
  action ioCloseFd = all {
    fdOpen,
    fdOpen' = false,
    armed' = false,
    selWaiters' = 0,
    waiterParkedOnFd' = false,
    if (waiterParkedOnFd and waiterEst == 1) all {
      waiterEst' = 2,
      waiterResumed' = waiterResumed + 1,
      waiterWonReady' = true,
    } else if (waiterParkedOnFd and waiterEst == 0) all {
      waiterEst' = 3,
      waiterResumed' = waiterResumed,
      waiterWonReady' = true,
    } else all {
      waiterEst' = waiterEst,
      waiterResumed' = waiterResumed,
      waiterWonReady' = waiterWonReady,
    },
    fdDataReady' = fdDataReady, waiterWonTimeout' = waiterWonTimeout,
    bpWorkers' = bpWorkers, bpQueued' = bpQueued, bpRunning' = bpRunning,
    bpCompleted' = bpCompleted, bpSubmitted' = bpSubmitted, bpClosed' = bpClosed,
  }

  // -------------------------------------------------------------------------
  // Blocking Offload Pool Actions
  // -------------------------------------------------------------------------
  action bpSubmit = all {
    not(bpClosed),
    bpSubmitted < 12,
    bpSubmitted' = bpSubmitted + 1,
    bpQueued' = bpQueued + 1,
    bpWorkers' = if (bpWorkers < MAX_BP_WORKERS and bpRunning + bpQueued >= bpWorkers)
                   bpWorkers + 1
                 else bpWorkers,
    bpRunning' = bpRunning, bpCompleted' = bpCompleted, bpClosed' = bpClosed,
    fdOpen' = fdOpen, fdDataReady' = fdDataReady, armed' = armed,
    waiterEst' = waiterEst, waiterParkedOnFd' = waiterParkedOnFd,
    waiterResumed' = waiterResumed, waiterWonReady' = waiterWonReady,
    waiterWonTimeout' = waiterWonTimeout, selWaiters' = selWaiters,
  }

  action bpWorkerStart = all {
    bpQueued > 0,
    bpRunning < bpWorkers,
    bpQueued' = bpQueued - 1,
    bpRunning' = bpRunning + 1,
    bpWorkers' = bpWorkers, bpCompleted' = bpCompleted,
    bpSubmitted' = bpSubmitted, bpClosed' = bpClosed,
    fdOpen' = fdOpen, fdDataReady' = fdDataReady, armed' = armed,
    waiterEst' = waiterEst, waiterParkedOnFd' = waiterParkedOnFd,
    waiterResumed' = waiterResumed, waiterWonReady' = waiterWonReady,
    waiterWonTimeout' = waiterWonTimeout, selWaiters' = selWaiters,
  }

  action bpWorkerComplete = all {
    bpRunning > 0,
    bpRunning' = bpRunning - 1,
    bpCompleted' = bpCompleted + 1,
    bpWorkers' = bpWorkers, bpQueued' = bpQueued,
    bpSubmitted' = bpSubmitted, bpClosed' = bpClosed,
    fdOpen' = fdOpen, fdDataReady' = fdDataReady, armed' = armed,
    waiterEst' = waiterEst, waiterParkedOnFd' = waiterParkedOnFd,
    waiterResumed' = waiterResumed, waiterWonReady' = waiterWonReady,
    waiterWonTimeout' = waiterWonTimeout, selWaiters' = selWaiters,
  }

  action bpShutdown = all {
    not(bpClosed),
    bpClosed' = true,
    bpWorkers' = bpWorkers, bpQueued' = bpQueued, bpRunning' = bpRunning,
    bpCompleted' = bpCompleted, bpSubmitted' = bpSubmitted,
    fdOpen' = fdOpen, fdDataReady' = fdDataReady, armed' = armed,
    waiterEst' = waiterEst, waiterParkedOnFd' = waiterParkedOnFd,
    waiterResumed' = waiterResumed, waiterWonReady' = waiterWonReady,
    waiterWonTimeout' = waiterWonTimeout, selWaiters' = selWaiters,
  }

  action step = any {
    ioRegisterAndArm,
    ioWaiterPark,
    ioSelectRegister,
    ioPeerDataArrives,
    ioReactorDispatch,
    ioTimerExpire,
    ioCloseFd,
    bpSubmit,
    bpWorkerStart,
    bpWorkerComplete,
    bpShutdown,
  }

  // -------------------------------------------------------------------------
  // Global Invariants
  // -------------------------------------------------------------------------
  val ioReactorInv = and {
    not(waiterWonReady and waiterWonTimeout),
    waiterResumed <= 1,
    (not(fdOpen)) implies (not(waiterParkedOnFd) and selWaiters == 0 and not(armed)),
    (fdOpen and (waiterParkedOnFd or selWaiters > 0)) implies armed,
  }

  val blockingPoolInv = and {
    bpWorkers >= 0 and bpWorkers <= MAX_BP_WORKERS,
    bpRunning <= bpWorkers,
    bpQueued + bpRunning + bpCompleted == bpSubmitted,
    (bpClosed and bpQueued == 0 and bpRunning == 0) implies (bpCompleted == bpSubmitted),
  }

  val allInv = and { ioReactorInv, blockingPoolInv }

  // -------------------------------------------------------------------------
  // 6 Deterministic Scenario Tests
  // -------------------------------------------------------------------------
  run ioNormalReadWakeTest =
    init.then(ioRegisterAndArm).then(ioWaiterPark).then(ioPeerDataArrives)
        .then(ioReactorDispatch).then(all {
      assert(waiterEst == 2),
      assert(waiterResumed == 1),
      assert(not(armed)),
      assert(allInv),
      init,
    })

  run ioEarlyDispatchBeforeParkTest =
    init.then(ioRegisterAndArm).then(ioPeerDataArrives).then(ioReactorDispatch)
        .then(ioWaiterPark).then(all {
      assert(waiterEst == 3),
      assert(waiterResumed == 1),
      assert(allInv),
      init,
    })

  run ioTimeoutBlocksReactorTest =
    init.then(ioRegisterAndArm).then(ioWaiterPark).then(ioTimerExpire)
        .then(ioPeerDataArrives).then(ioReactorDispatch).then(all {
      assert(waiterEst == 4),
      assert(waiterWonTimeout and not(waiterWonReady)),
      assert(waiterResumed == 1),
      assert(allInv),
      init,
    })

  run ioCloseDrainsWaiterAndSelectsTest =
    init.then(ioRegisterAndArm).then(ioWaiterPark).then(ioSelectRegister)
        .then(ioSelectRegister).then(ioCloseFd).then(all {
      assert(not(fdOpen)),
      assert(selWaiters == 0),
      assert(waiterResumed == 1),
      assert(allInv),
      init,
    })

  run bpLazySpawnBoundedWorkersTest =
    init.then(bpSubmit).then(bpSubmit).then(bpSubmit).then(bpSubmit).then(bpSubmit).then(all {
      assert(bpWorkers == MAX_BP_WORKERS),
      assert(bpQueued == 5),
      assert(allInv),
      init,
    })

  run bpDrainAllOnShutdownTest =
    init.then(bpSubmit).then(bpSubmit).then(bpWorkerStart).then(bpShutdown)
        .then(bpWorkerComplete).then(bpWorkerStart).then(bpWorkerComplete).then(all {
      assert(bpClosed),
      assert(bpCompleted == 2),
      assert(bpQueued == 0 and bpRunning == 0),
      assert(allInv),
      init,
    })
}
