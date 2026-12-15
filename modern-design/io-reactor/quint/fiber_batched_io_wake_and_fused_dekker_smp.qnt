// Quint Protocol Model (Program P19):
//   1. Busy-Aware Single-Shot Batched Quiet I/O Wakeup:
//      `%sched-push-lifo-quiet!` + trailing `wake_n(wasBusy ? woken : woken - 1)`
//   2. Fused C-Side Dekker `peek_gen(ACQUIRE) -> read/write(EAGAIN) -> park(has_waiter + recheck gen)`
//   3. Unconditional `(thread-yield!)` before OS park (2-Level P-VM-Processor Fairness)

module fiber_batched_io_wake_and_fused_dekker_smp {
  pure val NUM_PROCS = 3

  // --- 1. Busy-Aware Batched Quiet I/O Dispatch ---
  var wasBusy: bool          // carrier already had local work (lifo or dq) before poll
  var readyEvents: int       // events harvested by kevent batch (1..3)
  var quietPushed: int       // tasks pushed quietly to local LIFO + deque
  var parkedCarriers: int    // carriers sleeping on OS parker
  var wakeNSent: int         // trailing wake_n count issued after batch
  var batchFinished: bool

  // --- 2. Fused Dekker peek_gen + EAGAIN park ---
  var cGen: int              // C-side monotonic readiness epoch
  var seenGen: int           // snapshot taken BEFORE syscall inside fused C block
  var eagainDone: bool
  var hasWaiter: bool
  var fiberParked: bool
  var fiberWoken: bool

  // --- 3. 2-Level P-VM-Processor Yield Before OS Park ---
  var yieldedBeforePark: bool
  var parkedWithoutYield: bool

  action init = all {
    wasBusy' = false,
    readyEvents' = 0,
    quietPushed' = 0,
    parkedCarriers' = 2,
    wakeNSent' = 0,
    batchFinished' = false,
    cGen' = 0,
    seenGen' = -1,
    eagainDone' = false,
    hasWaiter' = false,
    fiberParked' = false,
    fiberWoken' = false,
    yieldedBeforePark' = false,
    parkedWithoutYield' = false,
  }

  // --- Busy-aware batched quiet I/O dispatch transitions ---
  action harvestIdleBatch = all {
    readyEvents == 0,
    not(batchFinished),
    wasBusy' = false,
    readyEvents' = 3,
    quietPushed' = 0,
    wakeNSent' = 0,
    parkedCarriers' = parkedCarriers, batchFinished' = false,
    cGen' = cGen, seenGen' = seenGen, eagainDone' = eagainDone,
    hasWaiter' = hasWaiter, fiberParked' = fiberParked, fiberWoken' = fiberWoken,
    yieldedBeforePark' = yieldedBeforePark, parkedWithoutYield' = parkedWithoutYield,
  }

  action harvestBusySingle = all {
    readyEvents == 0,
    not(batchFinished),
    wasBusy' = true,
    readyEvents' = 1,
    quietPushed' = 0,
    wakeNSent' = 0,
    parkedCarriers' = parkedCarriers, batchFinished' = false,
    cGen' = cGen, seenGen' = seenGen, eagainDone' = eagainDone,
    hasWaiter' = hasWaiter, fiberParked' = fiberParked, fiberWoken' = fiberWoken,
    yieldedBeforePark' = yieldedBeforePark, parkedWithoutYield' = parkedWithoutYield,
  }

  action dispatchOneQuiet = all {
    quietPushed < readyEvents,
    quietPushed' = quietPushed + 1,
    wasBusy' = wasBusy, readyEvents' = readyEvents, parkedCarriers' = parkedCarriers,
    wakeNSent' = wakeNSent, batchFinished' = batchFinished,
    cGen' = cGen, seenGen' = seenGen, eagainDone' = eagainDone,
    hasWaiter' = hasWaiter, fiberParked' = fiberParked, fiberWoken' = fiberWoken,
    yieldedBeforePark' = yieldedBeforePark, parkedWithoutYield' = parkedWithoutYield,
  }

  action finishBatchWakeN = all {
    readyEvents > 0,
    quietPushed == readyEvents,
    not(batchFinished),
    val surplus = if (wasBusy) quietPushed else (if (quietPushed > 1) quietPushed - 1 else 0)
    all {
      batchFinished' = true,
      wakeNSent' = surplus,
      parkedCarriers' = if (surplus > 0)
                          (if (parkedCarriers >= surplus) parkedCarriers - surplus else 0)
                        else parkedCarriers,
    },
    wasBusy' = wasBusy, readyEvents' = readyEvents, quietPushed' = quietPushed,
    cGen' = cGen, seenGen' = seenGen, eagainDone' = eagainDone,
    hasWaiter' = hasWaiter, fiberParked' = fiberParked, fiberWoken' = fiberWoken,
    yieldedBeforePark' = yieldedBeforePark, parkedWithoutYield' = parkedWithoutYield,
  }

  // --- Fused Dekker peek_gen + read/write(EAGAIN) + park transitions ---
  action fusedPeekAndEagain = all {
    not(eagainDone),
    seenGen' = cGen,
    eagainDone' = true,
    cGen' = cGen, hasWaiter' = hasWaiter, fiberParked' = fiberParked, fiberWoken' = fiberWoken,
    wasBusy' = wasBusy, readyEvents' = readyEvents, quietPushed' = quietPushed,
    parkedCarriers' = parkedCarriers, wakeNSent' = wakeNSent, batchFinished' = batchFinished,
    yieldedBeforePark' = yieldedBeforePark, parkedWithoutYield' = parkedWithoutYield,
  }

  action kernelEdgeArrive = all {
    cGen < 3,
    cGen' = cGen + 1,
    fiberWoken' = if (hasWaiter and fiberParked) true else fiberWoken,
    seenGen' = seenGen, eagainDone' = eagainDone, hasWaiter' = hasWaiter, fiberParked' = fiberParked,
    wasBusy' = wasBusy, readyEvents' = readyEvents, quietPushed' = quietPushed,
    parkedCarriers' = parkedCarriers, wakeNSent' = wakeNSent, batchFinished' = batchFinished,
    yieldedBeforePark' = yieldedBeforePark, parkedWithoutYield' = parkedWithoutYield,
  }

  action dekkerParkCheck = all {
    eagainDone,
    not(fiberParked),
    if (cGen != seenGen) all {
      hasWaiter' = false,
      fiberParked' = false,
      fiberWoken' = true,
    } else all {
      hasWaiter' = true,
      fiberParked' = true,
      fiberWoken' = fiberWoken,
    },
    cGen' = cGen, seenGen' = seenGen, eagainDone' = eagainDone,
    wasBusy' = wasBusy, readyEvents' = readyEvents, quietPushed' = quietPushed,
    parkedCarriers' = parkedCarriers, wakeNSent' = wakeNSent, batchFinished' = batchFinished,
    yieldedBeforePark' = yieldedBeforePark, parkedWithoutYield' = parkedWithoutYield,
  }

  // --- Unconditional yield before OS park ---
  action carrierYieldBeforePark = all {
    yieldedBeforePark' = true,
    parkedWithoutYield' = false,
    wasBusy' = wasBusy, readyEvents' = readyEvents, quietPushed' = quietPushed,
    parkedCarriers' = parkedCarriers, wakeNSent' = wakeNSent, batchFinished' = batchFinished,
    cGen' = cGen, seenGen' = seenGen, eagainDone' = eagainDone,
    hasWaiter' = hasWaiter, fiberParked' = fiberParked, fiberWoken' = fiberWoken,
  }

  action step = any {
    harvestIdleBatch,
    harvestBusySingle,
    dispatchOneQuiet,
    finishBatchWakeN,
    fusedPeekAndEagain,
    kernelEdgeArrive,
    dekkerParkCheck,
    carrierYieldBeforePark,
  }

  // Safety & Work-Conservation Invariants
  val invBatchedWakeComplete =
    (batchFinished and not(wasBusy) and quietPushed > 1) implies (wakeNSent == quietPushed - 1)

  val invBusySingleWakesPeer =
    (batchFinished and wasBusy and quietPushed >= 1) implies (wakeNSent == quietPushed)

  val invNoLostFusedDekkerEdge =
    (fiberParked and cGen > seenGen) implies fiberWoken

  val invNoUnsafeYieldElision =
    not(parkedWithoutYield)

  val invAll = all {
    invBatchedWakeComplete,
    invBusySingleWakesPeer,
    invNoLostFusedDekkerEdge,
    invNoUnsafeYieldElision,
  }

  run smokeTest =
    init
      .then(harvestBusySingle)
      .then(dispatchOneQuiet)
      .then(finishBatchWakeN)
      .then(fusedPeekAndEagain)
      .then(kernelEdgeArrive)
      .then(dekkerParkCheck)
      .then(carrierYieldBeforePark)
      .expect(invAll and wakeNSent == 1 and fiberWoken)
}
