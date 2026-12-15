// -*- mode: quint -*-
// Program P5 (Stage M53 / Phase C106):
//   1. Lock-Free Blocking-Offload Pool (`blocking.scm`) Dekker Wakeup & Shutdown Drain
//   2. Select Unregister `rx_wait` / `tx_wait` Bit Clearing Safety (`select.scm`)

module fiber_lockfree_blocking_and_select_waitbit_smp {
  // --- Part 1: Lock-Free Blocking Offload Pool ---
  pure val MAX_WORKERS = 3
  var bpQueueLen: int      // Jobs currently in lock-free lf-queue
  var bpSubmitted: int     // Total admitted jobs
  var bpCompleted: int     // Total completed jobs
  var bpWorkers: int       // Total spawned worker threads (<= MAX_WORKERS)
  var bpBusy: int          // Workers currently executing a job
  var bpIdle: int          // Workers parked on bp-cv
  var bpClosed: bool       // Shutdown flag
  var bpSignaled: bool     // Wakeup signal pending on bp-cv

  // --- Part 2: Select Wait-Bit Clearing on Bounded Channel ---
  var chDirectWaiters: int // Direct recv_waiters count
  var chSelWaiters: int    // Select sel_recv_waiters count
  var chWaitBit: bool      // Published rx_wait bit in channel cursor

  action init = all {
    bpQueueLen' = 0,
    bpSubmitted' = 0,
    bpCompleted' = 0,
    bpWorkers' = 0,
    bpBusy' = 0,
    bpIdle' = 0,
    bpClosed' = false,
    bpSignaled' = false,
    chDirectWaiters' = 0,
    chSelWaiters' = 0,
    chWaitBit' = false,
  }

  // Lock-free enqueue on fiber carrier:
  // Enqueues into lf-queue, increments submitted; signals if bpIdle > 0;
  // lazily spawns worker if bpWorkers < MAX_WORKERS and bpIdle == 0 and
  // (bpWorkers == 0 or (bpBusy >= bpWorkers and bpQueueLen + 1 > bpWorkers)).
  action bpSubmit = {
    val newQ = bpQueueLen + 1
    val needSpawn = and(bpWorkers < MAX_WORKERS, bpIdle == 0,
                        or(bpWorkers == 0, and(bpBusy >= bpWorkers, newQ > bpWorkers)))
    all {
      not(bpClosed),
      bpSubmitted < 8,
      bpQueueLen' = newQ,
      bpSubmitted' = bpSubmitted + 1,
      bpWorkers' = if (needSpawn) bpWorkers + 1 else bpWorkers,
      bpSignaled' = if (bpIdle > 0) true else bpSignaled,
      bpCompleted' = bpCompleted,
      bpBusy' = bpBusy,
      bpIdle' = bpIdle,
      bpClosed' = bpClosed,
      chDirectWaiters' = chDirectWaiters,
      chSelWaiters' = chSelWaiters,
      chWaitBit' = chWaitBit,
    }
  }

  // Awake worker (neither busy nor idle) dequeues lock-free & starts executing
  action bpWorkerTake = all {
    bpQueueLen > 0,
    bpBusy + bpIdle < bpWorkers,
    bpQueueLen' = bpQueueLen - 1,
    bpBusy' = bpBusy + 1,
    bpSubmitted' = bpSubmitted,
    bpCompleted' = bpCompleted,
    bpWorkers' = bpWorkers,
    bpIdle' = bpIdle,
    bpClosed' = bpClosed,
    bpSignaled' = bpSignaled,
    chDirectWaiters' = chDirectWaiters,
    chSelWaiters' = chSelWaiters,
    chWaitBit' = chWaitBit,
  }

  // Executing worker completes job (returns to active draining state)
  action bpWorkerComplete = all {
    bpBusy > 0,
    bpBusy' = bpBusy - 1,
    bpCompleted' = bpCompleted + 1,
    bpQueueLen' = bpQueueLen,
    bpSubmitted' = bpSubmitted,
    bpWorkers' = bpWorkers,
    bpIdle' = bpIdle,
    bpClosed' = bpClosed,
    bpSignaled' = bpSignaled,
    chDirectWaiters' = chDirectWaiters,
    chSelWaiters' = chSelWaiters,
    chWaitBit' = chWaitBit,
  }

  // Active worker parks ONLY after Dekker re-check confirms queue empty & open
  action bpWorkerPark = all {
    bpBusy + bpIdle < bpWorkers,
    bpQueueLen == 0,
    not(bpClosed),
    bpIdle' = bpIdle + 1,
    bpQueueLen' = bpQueueLen,
    bpSubmitted' = bpSubmitted,
    bpCompleted' = bpCompleted,
    bpWorkers' = bpWorkers,
    bpBusy' = bpBusy,
    bpClosed' = bpClosed,
    bpSignaled' = bpSignaled,
    chDirectWaiters' = chDirectWaiters,
    chSelWaiters' = chSelWaiters,
    chWaitBit' = chWaitBit,
  }

  // Parked worker wakes on signal or shutdown broadcast
  action bpWorkerWake = all {
    bpIdle > 0,
    or(bpSignaled, bpClosed),
    bpIdle' = bpIdle - 1,
    bpSignaled' = if (bpIdle == 1) false else bpSignaled,
    bpQueueLen' = bpQueueLen,
    bpSubmitted' = bpSubmitted,
    bpCompleted' = bpCompleted,
    bpWorkers' = bpWorkers,
    bpBusy' = bpBusy,
    bpClosed' = bpClosed,
    chDirectWaiters' = chDirectWaiters,
    chSelWaiters' = chSelWaiters,
    chWaitBit' = chWaitBit,
  }

  // Shutdown sets bpClosed and broadcasts cv (queued jobs still drained!)
  action bpShutdown = all {
    not(bpClosed),
    bpClosed' = true,
    bpSignaled' = if (bpIdle > 0) true else bpSignaled,
    bpQueueLen' = bpQueueLen,
    bpSubmitted' = bpSubmitted,
    bpCompleted' = bpCompleted,
    bpWorkers' = bpWorkers,
    bpBusy' = bpBusy,
    bpIdle' = bpIdle,
    chDirectWaiters' = chDirectWaiters,
    chSelWaiters' = chSelWaiters,
    chWaitBit' = chWaitBit,
  }

  // --- Part 2: Channel Wait-Bit Register & Clear ---

  action chDirectPark = all {
    chDirectWaiters < 3,
    chDirectWaiters' = chDirectWaiters + 1,
    chWaitBit' = true,
    chSelWaiters' = chSelWaiters,
    bpQueueLen' = bpQueueLen,
    bpSubmitted' = bpSubmitted,
    bpCompleted' = bpCompleted,
    bpWorkers' = bpWorkers,
    bpBusy' = bpBusy,
    bpIdle' = bpIdle,
    bpClosed' = bpClosed,
    bpSignaled' = bpSignaled,
  }

  action chSelectRegister = all {
    chSelWaiters < 3,
    chSelWaiters' = chSelWaiters + 1,
    chWaitBit' = true,
    chDirectWaiters' = chDirectWaiters,
    bpQueueLen' = bpQueueLen,
    bpSubmitted' = bpSubmitted,
    bpCompleted' = bpCompleted,
    bpWorkers' = bpWorkers,
    bpBusy' = bpBusy,
    bpIdle' = bpIdle,
    bpClosed' = bpClosed,
    bpSignaled' = bpSignaled,
  }

  action chDirectWake = {
    val nd = chDirectWaiters - 1
    all {
      chDirectWaiters > 0,
      chDirectWaiters' = nd,
      chWaitBit' = if (nd == 0 and chSelWaiters == 0) false else chWaitBit,
      chSelWaiters' = chSelWaiters,
      bpQueueLen' = bpQueueLen,
      bpSubmitted' = bpSubmitted,
      bpCompleted' = bpCompleted,
      bpWorkers' = bpWorkers,
      bpBusy' = bpBusy,
      bpIdle' = bpIdle,
      bpClosed' = bpClosed,
      bpSignaled' = bpSignaled,
    }
  }

  // Select unregister clears chWaitBit IFF both direct and select queues are empty
  action chSelectUnregister = {
    val ns = chSelWaiters - 1
    all {
      chSelWaiters > 0,
      chSelWaiters' = ns,
      chWaitBit' = if (chDirectWaiters == 0 and ns == 0) false else chWaitBit,
      chDirectWaiters' = chDirectWaiters,
      bpQueueLen' = bpQueueLen,
      bpSubmitted' = bpSubmitted,
      bpCompleted' = bpCompleted,
      bpWorkers' = bpWorkers,
      bpBusy' = bpBusy,
      bpIdle' = bpIdle,
      bpClosed' = bpClosed,
      bpSignaled' = bpSignaled,
    }
  }

  action step = any {
    bpSubmit,
    bpWorkerTake,
    bpWorkerComplete,
    bpWorkerPark,
    bpWorkerWake,
    bpShutdown,
    chDirectPark,
    chSelectRegister,
    chDirectWake,
    chSelectUnregister,
  }

  // --- Safety Invariants ---

  // 1. Exact job conservation, bounded workers, and zero lost wakeups
  val bpInv = and(
    bpWorkers >= 0,
    bpWorkers <= MAX_WORKERS,
    bpBusy >= 0,
    bpIdle >= 0,
    bpBusy + bpIdle <= bpWorkers,
    bpSubmitted == bpQueueLen + bpBusy + bpCompleted,
    // No lost wakeup: if jobs sit in queue, either a worker is active/busy OR a signal is pending
    bpQueueLen > 0 implies or(bpIdle < bpWorkers, bpSignaled)
  )

  // 2. Exact wait-bit soundness & zero stale wait-bit after unregister
  val chWaitBitInv = and(
    (chDirectWaiters + chSelWaiters > 0) implies chWaitBit,
    (chDirectWaiters == 0 and chSelWaiters == 0) implies not(chWaitBit)
  )

  val allInv = and(bpInv, chWaitBitInv)

  // --- Deterministic Scenarios ---

  run bpBurstDrainAndReuseTest =
    init
      .then(bpSubmit)
      .then(bpSubmit)
      .then(bpWorkerTake)
      .then(bpWorkerComplete)
      .then(bpWorkerTake)
      .then(bpWorkerComplete)
      .then(bpWorkerPark)
      .then(bpSubmit)
      .then(bpWorkerWake)
      .then(bpWorkerTake)
      .then(bpWorkerComplete)
      .expect(and(allInv, bpSubmitted == 3, bpCompleted == 3, bpQueueLen == 0))

  run bpShutdownDrainsQueuedTest =
    init
      .then(bpSubmit)
      .then(bpSubmit)
      .then(bpShutdown)
      .then(bpWorkerTake)
      .then(bpWorkerComplete)
      .then(bpWorkerTake)
      .then(bpWorkerComplete)
      .expect(and(allInv, bpClosed, bpSubmitted == 2, bpCompleted == 2, bpQueueLen == 0))

  run bpCapEnforcedTest =
    init
      .then(bpSubmit)
      .then(bpWorkerTake)
      .then(bpSubmit)
      .then(bpSubmit)
      .then(bpWorkerTake)
      .then(bpSubmit)
      .then(bpSubmit)
      .then(bpWorkerTake)
      .then(bpSubmit)
      .expect(and(allInv, bpWorkers <= MAX_WORKERS))

  run selectUnregisterClearsStaleWaitBitTest =
    init
      .then(chSelectRegister)
      .then(chSelectRegister)
      .then(chSelectUnregister)
      .then(chSelectUnregister)
      .expect(and(allInv, chSelWaiters == 0, not(chWaitBit)))

  run selectUnregisterPreservesWaitBitForDirectWaiterTest =
    init
      .then(chDirectPark)
      .then(chSelectRegister)
      .then(chSelectUnregister)
      .expect(and(allInv, chDirectWaiters == 1, chSelWaiters == 0, chWaitBit))

  run mixedDrainClearsWaitBitTest =
    init
      .then(chDirectPark)
      .then(chSelectRegister)
      .then(chSelectUnregister)
      .then(chDirectWake)
      .expect(and(allInv, chDirectWaiters == 0, chSelWaiters == 0, not(chWaitBit)))
}
