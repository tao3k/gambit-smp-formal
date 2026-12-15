// Quint Protocol Model:
//   1. In-Band Carrier Timer Fast-Fire + Background Timer Shard (Single-Fire + Heap Mutex)
//   2. Direct Ch4 Select Fast-Park (4-state 0->1->2/3 + Exact Prefix Rollback)
//   3. Adaptive Blocking Pool Burst-Broadcast Dekker Wakeup (Zero Lost Wakeups)
//   4. 2-Level P-VM-Processor Resource Pool (BLOCKING_FFI Eviction -> Green Condvar Park;
//      Work-Conserving Zero-VM-Processor-Starvation Invariant)

module fiber_inband_timer_and_ch4_select_smp {
  pure val NUM_PROCS = 4

  // --- 1. Dual-Poller Timer Wheel State ---
  var nodeState: int        // 0=ACTIVE, 1=FIRED_OR_CANCELLED
  var nodeScheduled: bool
  var nodeExpired: bool
  var fireCount: int
  var heapLockOwner: int    // 0=FREE, 1=CARRIER, 2=SHARD
  var nextDlPublished: bool
  var timerStopped: bool

  // --- 2. Direct Ch4 Select State ---
  var selState: int         // 0=REGISTERING, 1=PARKED, 2=WOKEN, 3=EARLY
  var selRegCount: int      // 0..2 channels registered
  var selWakeCount: int
  var selUnregDone: bool

  // --- 3. Blocking Pool Burst-Broadcast Dekker State ---
  var bpQueued: int
  var bpIdle: int
  var bpWoken: bool
  var bpDrained: bool

  // --- 4. 2-Level P-VM-Processor Resource Pool State ---
  var carriersFFI: int      // carriers offline inside ___BEGIN_BLOCKING_FFI __ulock_wait
  var carriersGreen: int    // carriers parked on Gambit %bp-car-cv (VM proc released)
  var evictSent: bool       // %parker-evict-for-blocking! issued to wake sleeping FFI carriers

  action init = all {
    nodeState' = 0,
    nodeScheduled' = false,
    nodeExpired' = false,
    fireCount' = 0,
    heapLockOwner' = 0,
    nextDlPublished' = false,
    timerStopped' = false,
    selState' = 0,
    selRegCount' = 0,
    selWakeCount' = 0,
    selUnregDone' = false,
    bpQueued' = 0,
    bpIdle' = 0,
    bpWoken' = false,
    bpDrained' = false,
    carriersFFI' = 0,
    carriersGreen' = 0,
    evictSent' = false,
  }

  // --- Timer transitions ---
  action timerSchedule = all {
    not(nodeScheduled),
    nodeScheduled' = true,
    nextDlPublished' = true,
    nodeState' = nodeState, nodeExpired' = nodeExpired, fireCount' = fireCount,
    heapLockOwner' = heapLockOwner, timerStopped' = timerStopped,
    selState' = selState, selRegCount' = selRegCount, selWakeCount' = selWakeCount, selUnregDone' = selUnregDone,
    bpQueued' = bpQueued, bpIdle' = bpIdle, bpWoken' = bpWoken, bpDrained' = bpDrained,
    carriersFFI' = carriersFFI, carriersGreen' = carriersGreen, evictSent' = evictSent,
  }

  action timerExpire = all {
    nodeScheduled,
    not(nodeExpired),
    nodeExpired' = true,
    nodeState' = nodeState, nodeScheduled' = nodeScheduled, fireCount' = fireCount,
    heapLockOwner' = heapLockOwner, nextDlPublished' = nextDlPublished, timerStopped' = timerStopped,
    selState' = selState, selRegCount' = selRegCount, selWakeCount' = selWakeCount, selUnregDone' = selUnregDone,
    bpQueued' = bpQueued, bpIdle' = bpIdle, bpWoken' = bpWoken, bpDrained' = bpDrained,
    carriersFFI' = carriersFFI, carriersGreen' = carriersGreen, evictSent' = evictSent,
  }

  action timerCancel = all {
    nodeScheduled,
    nodeState == 0,
    nodeState' = 1,
    nodeScheduled' = nodeScheduled, nodeExpired' = nodeExpired, fireCount' = fireCount,
    heapLockOwner' = heapLockOwner, nextDlPublished' = nextDlPublished, timerStopped' = timerStopped,
    selState' = selState, selRegCount' = selRegCount, selWakeCount' = selWakeCount, selUnregDone' = selUnregDone,
    bpQueued' = bpQueued, bpIdle' = bpIdle, bpWoken' = bpWoken, bpDrained' = bpDrained,
    carriersFFI' = carriersFFI, carriersGreen' = carriersGreen, evictSent' = evictSent,
  }

  action carrierAcquireTrylock = all {
    nextDlPublished,
    nodeExpired,
    heapLockOwner == 0,
    heapLockOwner' = 1,
    nodeState' = nodeState, nodeScheduled' = nodeScheduled, nodeExpired' = nodeExpired,
    fireCount' = fireCount, nextDlPublished' = nextDlPublished, timerStopped' = timerStopped,
    selState' = selState, selRegCount' = selRegCount, selWakeCount' = selWakeCount, selUnregDone' = selUnregDone,
    bpQueued' = bpQueued, bpIdle' = bpIdle, bpWoken' = bpWoken, bpDrained' = bpDrained,
    carriersFFI' = carriersFFI, carriersGreen' = carriersGreen, evictSent' = evictSent,
  }

  action shardAcquireLock = all {
    not(timerStopped),
    heapLockOwner == 0,
    heapLockOwner' = 2,
    nodeState' = nodeState, nodeScheduled' = nodeScheduled, nodeExpired' = nodeExpired,
    fireCount' = fireCount, nextDlPublished' = nextDlPublished, timerStopped' = timerStopped,
    selState' = selState, selRegCount' = selRegCount, selWakeCount' = selWakeCount, selUnregDone' = selUnregDone,
    bpQueued' = bpQueued, bpIdle' = bpIdle, bpWoken' = bpWoken, bpDrained' = bpDrained,
    carriersFFI' = carriersFFI, carriersGreen' = carriersGreen, evictSent' = evictSent,
  }

  action holderFireAndRelease = all {
    heapLockOwner != 0,
    nodeScheduled,
    nodeExpired,
    if (nodeState == 0) all {
      nodeState' = 1,
      fireCount' = fireCount + 1,
      nextDlPublished' = false,
    } else all {
      nodeState' = nodeState,
      fireCount' = fireCount,
      nextDlPublished' = false,
    },
    heapLockOwner' = 0,
    nodeScheduled' = nodeScheduled, nodeExpired' = nodeExpired, timerStopped' = timerStopped,
    selState' = selState, selRegCount' = selRegCount, selWakeCount' = selWakeCount, selUnregDone' = selUnregDone,
    bpQueued' = bpQueued, bpIdle' = bpIdle, bpWoken' = bpWoken, bpDrained' = bpDrained,
    carriersFFI' = carriersFFI, carriersGreen' = carriersGreen, evictSent' = evictSent,
  }

  action holderReleaseIdle = all {
    heapLockOwner != 0,
    heapLockOwner' = 0,
    nodeState' = nodeState, nodeScheduled' = nodeScheduled, nodeExpired' = nodeExpired,
    fireCount' = fireCount, nextDlPublished' = nextDlPublished, timerStopped' = timerStopped,
    selState' = selState, selRegCount' = selRegCount, selWakeCount' = selWakeCount, selUnregDone' = selUnregDone,
    bpQueued' = bpQueued, bpIdle' = bpIdle, bpWoken' = bpWoken, bpDrained' = bpDrained,
    carriersFFI' = carriersFFI, carriersGreen' = carriersGreen, evictSent' = evictSent,
  }

  // --- Direct Ch4 Select transitions ---
  action selRegisterNext = all {
    selState == 0,
    selRegCount < 2,
    selRegCount' = selRegCount + 1,
    selState' = selState, selWakeCount' = selWakeCount, selUnregDone' = selUnregDone,
    nodeState' = nodeState, nodeScheduled' = nodeScheduled, nodeExpired' = nodeExpired,
    fireCount' = fireCount, heapLockOwner' = heapLockOwner, nextDlPublished' = nextDlPublished, timerStopped' = timerStopped,
    bpQueued' = bpQueued, bpIdle' = bpIdle, bpWoken' = bpWoken, bpDrained' = bpDrained,
    carriersFFI' = carriersFFI, carriersGreen' = carriersGreen, evictSent' = evictSent,
  }

  action selSignalEarly = all {
    selRegCount > 0,
    selState == 0,
    selState' = 3,
    selWakeCount' = selWakeCount,
    selRegCount' = selRegCount, selUnregDone' = selUnregDone,
    nodeState' = nodeState, nodeScheduled' = nodeScheduled, nodeExpired' = nodeExpired,
    fireCount' = fireCount, heapLockOwner' = heapLockOwner, nextDlPublished' = nextDlPublished, timerStopped' = timerStopped,
    bpQueued' = bpQueued, bpIdle' = bpIdle, bpWoken' = bpWoken, bpDrained' = bpDrained,
    carriersFFI' = carriersFFI, carriersGreen' = carriersGreen, evictSent' = evictSent,
  }

  action selSignalParked = all {
    selRegCount > 0,
    selState == 1,
    selState' = 2,
    selWakeCount' = selWakeCount + 1,
    selRegCount' = selRegCount, selUnregDone' = selUnregDone,
    nodeState' = nodeState, nodeScheduled' = nodeScheduled, nodeExpired' = nodeExpired,
    fireCount' = fireCount, heapLockOwner' = heapLockOwner, nextDlPublished' = nextDlPublished, timerStopped' = timerStopped,
    bpQueued' = bpQueued, bpIdle' = bpIdle, bpWoken' = bpWoken, bpDrained' = bpDrained,
    carriersFFI' = carriersFFI, carriersGreen' = carriersGreen, evictSent' = evictSent,
  }

  action selCommitPark = all {
    selRegCount == 2,
    selState == 0,
    selState' = 1,
    selUnregDone' = selUnregDone,
    selRegCount' = selRegCount,
    selWakeCount' = selWakeCount,
    nodeState' = nodeState, nodeScheduled' = nodeScheduled, nodeExpired' = nodeExpired,
    fireCount' = fireCount, heapLockOwner' = heapLockOwner, nextDlPublished' = nextDlPublished, timerStopped' = timerStopped,
    bpQueued' = bpQueued, bpIdle' = bpIdle, bpWoken' = bpWoken, bpDrained' = bpDrained,
    carriersFFI' = carriersFFI, carriersGreen' = carriersGreen, evictSent' = evictSent,
  }

  action selAbortEarly = all {
    selRegCount == 2,
    selState == 3,
    selState' = 3,
    selUnregDone' = true,
    selRegCount' = 0,
    selWakeCount' = selWakeCount,
    nodeState' = nodeState, nodeScheduled' = nodeScheduled, nodeExpired' = nodeExpired,
    fireCount' = fireCount, heapLockOwner' = heapLockOwner, nextDlPublished' = nextDlPublished, timerStopped' = timerStopped,
    bpQueued' = bpQueued, bpIdle' = bpIdle, bpWoken' = bpWoken, bpDrained' = bpDrained,
    carriersFFI' = carriersFFI, carriersGreen' = carriersGreen, evictSent' = evictSent,
  }

  action selCleanupAfterWake = all {
    selState == 2,
    not(selUnregDone),
    selRegCount' = 0,
    selUnregDone' = true,
    selState' = selState, selWakeCount' = selWakeCount,
    nodeState' = nodeState, nodeScheduled' = nodeScheduled, nodeExpired' = nodeExpired,
    fireCount' = fireCount, heapLockOwner' = heapLockOwner, nextDlPublished' = nextDlPublished, timerStopped' = timerStopped,
    bpQueued' = bpQueued, bpIdle' = bpIdle, bpWoken' = bpWoken, bpDrained' = bpDrained,
    carriersFFI' = carriersFFI, carriersGreen' = carriersGreen, evictSent' = evictSent,
  }

  // --- Blocking Pool + 2-Level P-VM-Processor transitions ---
  action bpSubmit = all {
    bpQueued < 2,
    bpQueued' = bpQueued + 1,
    bpWoken' = if (bpIdle > 0) true else bpWoken,
    evictSent' = if (carriersFFI > 0) true else evictSent,
    bpIdle' = bpIdle, bpDrained' = false,
    carriersFFI' = carriersFFI, carriersGreen' = carriersGreen,
    nodeState' = nodeState, nodeScheduled' = nodeScheduled, nodeExpired' = nodeExpired,
    fireCount' = fireCount, heapLockOwner' = heapLockOwner, nextDlPublished' = nextDlPublished, timerStopped' = timerStopped,
    selState' = selState, selRegCount' = selRegCount, selWakeCount' = selWakeCount, selUnregDone' = selUnregDone,
  }

  action bpWorkerParkCheck = all {
    bpIdle < 2,
    if (bpQueued > 0) all {
      bpQueued' = bpQueued - 1,
      bpIdle' = bpIdle,
      bpWoken' = bpWoken,
      bpDrained' = true,
    } else all {
      bpQueued' = bpQueued,
      bpIdle' = bpIdle + 1,
      bpWoken' = bpWoken,
      bpDrained' = bpDrained,
    },
    carriersFFI' = carriersFFI, carriersGreen' = carriersGreen, evictSent' = evictSent,
    nodeState' = nodeState, nodeScheduled' = nodeScheduled, nodeExpired' = nodeExpired,
    fireCount' = fireCount, heapLockOwner' = heapLockOwner, nextDlPublished' = nextDlPublished, timerStopped' = timerStopped,
    selState' = selState, selRegCount' = selRegCount, selWakeCount' = selWakeCount, selUnregDone' = selUnregDone,
  }

  action bpWorkerWakeDrain = all {
    bpIdle > 0,
    bpWoken,
    bpIdle' = bpIdle - 1,
    bpQueued' = if (bpQueued > 0) bpQueued - 1 else 0,
    bpWoken' = if (bpIdle - 1 == 0) false else bpWoken,
    bpDrained' = true,
    carriersFFI' = carriersFFI, carriersGreen' = carriersGreen, evictSent' = evictSent,
    nodeState' = nodeState, nodeScheduled' = nodeScheduled, nodeExpired' = nodeExpired,
    fireCount' = fireCount, heapLockOwner' = heapLockOwner, nextDlPublished' = nextDlPublished, timerStopped' = timerStopped,
    selState' = selState, selRegCount' = selRegCount, selWakeCount' = selWakeCount, selUnregDone' = selUnregDone,
  }

  action carrierParkFFI = all {
    bpQueued == 0,
    carriersFFI + carriersGreen < NUM_PROCS,
    carriersFFI' = carriersFFI + 1,
    carriersGreen' = carriersGreen,
    evictSent' = evictSent,
    bpQueued' = bpQueued, bpIdle' = bpIdle, bpWoken' = bpWoken, bpDrained' = bpDrained,
    nodeState' = nodeState, nodeScheduled' = nodeScheduled, nodeExpired' = nodeExpired,
    fireCount' = fireCount, heapLockOwner' = heapLockOwner, nextDlPublished' = nextDlPublished, timerStopped' = timerStopped,
    selState' = selState, selRegCount' = selRegCount, selWakeCount' = selWakeCount, selUnregDone' = selUnregDone,
  }

  action carrierParkGreen = all {
    bpQueued > 0,
    carriersFFI + carriersGreen < NUM_PROCS,
    carriersGreen' = carriersGreen + 1,
    carriersFFI' = carriersFFI,
    evictSent' = evictSent,
    bpQueued' = bpQueued, bpIdle' = bpIdle, bpWoken' = bpWoken, bpDrained' = bpDrained,
    nodeState' = nodeState, nodeScheduled' = nodeScheduled, nodeExpired' = nodeExpired,
    fireCount' = fireCount, heapLockOwner' = heapLockOwner, nextDlPublished' = nextDlPublished, timerStopped' = timerStopped,
    selState' = selState, selRegCount' = selRegCount, selWakeCount' = selWakeCount, selUnregDone' = selUnregDone,
  }

  action carrierEvictToGreen = all {
    carriersFFI > 0,
    evictSent,
    carriersFFI' = carriersFFI - 1,
    carriersGreen' = carriersGreen + 1,
    evictSent' = if (carriersFFI - 1 == 0) false else true,
    bpQueued' = bpQueued, bpIdle' = bpIdle, bpWoken' = bpWoken, bpDrained' = bpDrained,
    nodeState' = nodeState, nodeScheduled' = nodeScheduled, nodeExpired' = nodeExpired,
    fireCount' = fireCount, heapLockOwner' = heapLockOwner, nextDlPublished' = nextDlPublished, timerStopped' = timerStopped,
    selState' = selState, selRegCount' = selRegCount, selWakeCount' = selWakeCount, selUnregDone' = selUnregDone,
  }

  action carrierWakeFromGreen = all {
    carriersGreen > 0,
    carriersGreen' = carriersGreen - 1,
    carriersFFI' = carriersFFI,
    evictSent' = evictSent,
    bpQueued' = bpQueued, bpIdle' = bpIdle, bpWoken' = bpWoken, bpDrained' = bpDrained,
    nodeState' = nodeState, nodeScheduled' = nodeScheduled, nodeExpired' = nodeExpired,
    fireCount' = fireCount, heapLockOwner' = heapLockOwner, nextDlPublished' = nextDlPublished, timerStopped' = timerStopped,
    selState' = selState, selRegCount' = selRegCount, selWakeCount' = selWakeCount, selUnregDone' = selUnregDone,
  }

  action carrierWakeFromFFI = all {
    carriersFFI > 0,
    carriersFFI' = carriersFFI - 1,
    carriersGreen' = carriersGreen,
    evictSent' = if (carriersFFI - 1 == 0) false else evictSent,
    bpQueued' = bpQueued, bpIdle' = bpIdle, bpWoken' = bpWoken, bpDrained' = bpDrained,
    nodeState' = nodeState, nodeScheduled' = nodeScheduled, nodeExpired' = nodeExpired,
    fireCount' = fireCount, heapLockOwner' = heapLockOwner, nextDlPublished' = nextDlPublished, timerStopped' = timerStopped,
    selState' = selState, selRegCount' = selRegCount, selWakeCount' = selWakeCount, selUnregDone' = selUnregDone,
  }

  action step = any {
    timerSchedule,
    timerExpire,
    timerCancel,
    carrierAcquireTrylock,
    shardAcquireLock,
    holderFireAndRelease,
    holderReleaseIdle,
    selRegisterNext,
    selSignalEarly,
    selSignalParked,
    selCommitPark,
    selAbortEarly,
    selCleanupAfterWake,
    bpSubmit,
    bpWorkerParkCheck,
    bpWorkerWakeDrain,
    carrierParkFFI,
    carrierParkGreen,
    carrierEvictToGreen,
    carrierWakeFromGreen,
    carrierWakeFromFFI,
  }

  // Safety & 2-Level VM-Processor Work-Conservation Invariants
  val invTimerAtMostOnceFire = fireCount <= 1
  val invTimerNoFireBeforeExpire = (fireCount > 0) implies (nodeScheduled and nodeExpired and nodeState == 1)
  val invHeapMutexExclusive = (heapLockOwner >= 0) and (heapLockOwner <= 2)
  val invSelAtMostOnceWake = selWakeCount <= 1
  val invSelCleanupClean = selUnregDone implies (selRegCount == 0)
  val invBpNoLostWakeup = (bpQueued > 0 and bpIdle > 0) implies bpWoken
  val invProcConserved = (carriersFFI + carriersGreen) <= NUM_PROCS
  val invNoVMProcStarvation = (bpQueued > 0 and carriersFFI > 0) implies evictSent

  val Inv = all {
    invTimerAtMostOnceFire,
    invTimerNoFireBeforeExpire,
    invHeapMutexExclusive,
    invSelAtMostOnceWake,
    invSelCleanupClean,
    invBpNoLostWakeup,
    invProcConserved,
    invNoVMProcStarvation,
  }

  run smokeTest = init
    .then(carrierParkFFI)
    .then(carrierParkFFI)
    .then(bpSubmit)
    .then(carrierEvictToGreen)
    .then(carrierEvictToGreen)
    .then(timerSchedule)
    .then(timerExpire)
    .then(carrierAcquireTrylock)
    .then(holderFireAndRelease)
    .then(selRegisterNext)
    .then(selRegisterNext)
    .then(selCommitPark)
    .then(selSignalParked)
    .then(selCleanupAfterWake)
    .expect(Inv and carriersFFI == 0 and carriersGreen == 2)
}
