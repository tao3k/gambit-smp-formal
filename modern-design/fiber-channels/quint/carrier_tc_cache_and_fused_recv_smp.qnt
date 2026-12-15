// Stage M12 (Phase C65): Carrier-Local %tc-state Single-Slot Recycling &
// Fused Single-C-Block fiber-recv! Dekker Sender Wakeup Protocol.

module carrier_tc_cache_and_fused_recv_smp {

  // Fiber carrier state
  // carrierPhase: "IDLE" | "RUNNING"
  var carrierPhase: str
  var activeTcId: int        // 0 = none, >0 = tc object id
  var activeMarks: int       // bitmask of marks on active tc
  var activeHandlers: int    // bitmask of handlers on active tc
  var activeMcLen: int
  var activeBarriers: int
  var activeCapLive: bool
  var cachedTcId: int        // 0 = empty, >0 = recycled tc id
  var cachedDirty: bool      // true if cached tc had unwiped fields
  var yieldedTcId: int       // 0 = none, >0 = tc pinned in %fk-tc of yielded fiber
  var nextTcId: int
  var tcAllocs: int

  // Fused channel recv vs park-send Dekker state (cap=1 bounded ring)
  var ringFull: bool
  var txFastParked: bool
  var recvSawTxWaiter: bool
  var senderLostWakeup: bool

  // Safety violation flags
  var aliasedYieldedTc: bool
  var staleCtxLeak: bool
  var zombieCapReuse: bool

  action init = all {
    carrierPhase' = "IDLE",
    activeTcId' = 0,
    activeMarks' = 0,
    activeHandlers' = 0,
    activeMcLen' = 0,
    activeBarriers' = 0,
    activeCapLive' = false,
    cachedTcId' = 0,
    cachedDirty' = false,
    yieldedTcId' = 0,
    nextTcId' = 1,
    tcAllocs' = 0,
    ringFull' = true,
    txFastParked' = false,
    recvSawTxWaiter' = false,
    senderLostWakeup' = false,
    aliasedYieldedTc' = false,
    staleCtxLeak' = false,
    zombieCapReuse' = false,
  }

  // Launch a context-inheriting child fiber: reuses cachedTcId with 0 heap allocs when available
  action fiberEnterPctx = {
    val reuse = cachedTcId > 0
    val tid = if (reuse) cachedTcId else nextTcId
    all {
      carrierPhase == "IDLE",
      carrierPhase' = "RUNNING",
      activeTcId' = tid,
      activeMarks' = 1,
      activeHandlers' = 2,
      activeMcLen' = 0,
      activeBarriers' = 0,
      activeCapLive' = false,
      cachedTcId' = 0,
      cachedDirty' = false,
      yieldedTcId' = yieldedTcId,
      nextTcId' = if (reuse) nextTcId else nextTcId + 1,
      tcAllocs' = if (reuse) tcAllocs else tcAllocs + 1,
      ringFull' = ringFull,
      txFastParked' = txFastParked,
      recvSawTxWaiter' = recvSawTxWaiter,
      senderLostWakeup' = senderLostWakeup,
      aliasedYieldedTc' = (aliasedYieldedTc or (yieldedTcId > 0 and tid == yieldedTcId)),
      staleCtxLeak' = (staleCtxLeak or (reuse and cachedDirty)),
      zombieCapReuse' = zombieCapReuse,
    }
  }

  // Fiber creates & exits a scoped tail capability (always deactivates before exit)
  action fiberUseAndExitCap = all {
    carrierPhase == "RUNNING",
    carrierPhase' = "RUNNING",
    activeTcId' = activeTcId,
    activeMarks' = activeMarks,
    activeHandlers' = activeHandlers,
    activeMcLen' = activeMcLen,
    activeBarriers' = activeBarriers,
    activeCapLive' = false,
    cachedTcId' = cachedTcId,
    cachedDirty' = cachedDirty,
    yieldedTcId' = yieldedTcId,
    nextTcId' = nextTcId,
    tcAllocs' = tcAllocs,
    ringFull' = ringFull,
    txFastParked' = txFastParked,
    recvSawTxWaiter' = recvSawTxWaiter,
    senderLostWakeup' = senderLostWakeup,
    aliasedYieldedTc' = aliasedYieldedTc,
    staleCtxLeak' = staleCtxLeak,
    zombieCapReuse' = zombieCapReuse,
  }

  // Fiber yields: transfers activeTcId to %fk-tc (yieldedTcId); NEVER caches into cachedTcId
  action fiberYield = all {
    carrierPhase == "RUNNING",
    yieldedTcId == 0,
    carrierPhase' = "IDLE",
    activeTcId' = 0,
    activeMarks' = 0,
    activeHandlers' = 0,
    activeMcLen' = 0,
    activeBarriers' = 0,
    activeCapLive' = false,
    cachedTcId' = cachedTcId,
    cachedDirty' = cachedDirty,
    yieldedTcId' = activeTcId,
    nextTcId' = nextTcId,
    tcAllocs' = tcAllocs,
    ringFull' = ringFull,
    txFastParked' = txFastParked,
    recvSawTxWaiter' = recvSawTxWaiter,
    senderLostWakeup' = senderLostWakeup,
    aliasedYieldedTc' = aliasedYieldedTc,
    staleCtxLeak' = staleCtxLeak,
    zombieCapReuse' = zombieCapReuse,
  }

  // Resume previously yielded fiber on carrier
  action fiberResumeYielded = all {
    carrierPhase == "IDLE",
    yieldedTcId > 0,
    carrierPhase' = "RUNNING",
    activeTcId' = yieldedTcId,
    activeMarks' = 1,
    activeHandlers' = 2,
    activeMcLen' = 0,
    activeBarriers' = 0,
    activeCapLive' = false,
    cachedTcId' = cachedTcId,
    cachedDirty' = cachedDirty,
    yieldedTcId' = 0,
    nextTcId' = nextTcId,
    tcAllocs' = tcAllocs,
    ringFull' = ringFull,
    txFastParked' = txFastParked,
    recvSawTxWaiter' = recvSawTxWaiter,
    senderLostWakeup' = senderLostWakeup,
    aliasedYieldedTc' = aliasedYieldedTc,
    staleCtxLeak' = staleCtxLeak,
    zombieCapReuse' = zombieCapReuse,
  }

  // Fiber finishes cleanly (or aborts after unwinding guards): wipes all 12 fields & caches iff mc==0 && barriers==0
  action fiberExitRecycle = {
    val canRecycle = (activeTcId > 0 and activeMcLen == 0 and activeBarriers == 0 and cachedTcId == 0)
    all {
      carrierPhase == "RUNNING",
      carrierPhase' = "IDLE",
      activeTcId' = 0,
      activeMarks' = 0,
      activeHandlers' = 0,
      activeMcLen' = 0,
      activeBarriers' = 0,
      activeCapLive' = false,
      cachedTcId' = if (canRecycle) activeTcId else cachedTcId,
      cachedDirty' = false, // wiped clean before stashing
      yieldedTcId' = yieldedTcId,
      nextTcId' = nextTcId,
      tcAllocs' = tcAllocs,
      ringFull' = ringFull,
      txFastParked' = txFastParked,
      recvSawTxWaiter' = recvSawTxWaiter,
      senderLostWakeup' = senderLostWakeup,
      aliasedYieldedTc' = aliasedYieldedTc,
      staleCtxLeak' = staleCtxLeak,
      zombieCapReuse' = (zombieCapReuse or (canRecycle and activeCapLive)),
    }
  }

  // Sender parks in tx-fast under Dekker seq_cst re-check of ringFull
  action senderParkOnFull = all {
    ringFull,
    not(txFastParked),
    carrierPhase' = carrierPhase,
    activeTcId' = activeTcId,
    activeMarks' = activeMarks,
    activeHandlers' = activeHandlers,
    activeMcLen' = activeMcLen,
    activeBarriers' = activeBarriers,
    activeCapLive' = activeCapLive,
    cachedTcId' = cachedTcId,
    cachedDirty' = cachedDirty,
    yieldedTcId' = yieldedTcId,
    nextTcId' = nextTcId,
    tcAllocs' = tcAllocs,
    ringFull' = ringFull,
    txFastParked' = true,
    recvSawTxWaiter' = false,
    senderLostWakeup' = senderLostWakeup,
    aliasedYieldedTc' = aliasedYieldedTc,
    staleCtxLeak' = staleCtxLeak,
    zombieCapReuse' = zombieCapReuse,
  }

  // Fused single-C-block fiber-recv!: frees ring slot (seq_cst) and checks txFastParked in same block
  action fusedRecvPopAndCheck = {
    val sawTx = txFastParked
    all {
      ringFull,
      carrierPhase' = carrierPhase,
      activeTcId' = activeTcId,
      activeMarks' = activeMarks,
      activeHandlers' = activeHandlers,
      activeMcLen' = activeMcLen,
      activeBarriers' = activeBarriers,
      activeCapLive' = activeCapLive,
      cachedTcId' = cachedTcId,
      cachedDirty' = cachedDirty,
      yieldedTcId' = yieldedTcId,
      nextTcId' = nextTcId,
      tcAllocs' = tcAllocs,
      ringFull' = false,
      txFastParked' = if (sawTx) false else txFastParked,
      recvSawTxWaiter' = sawTx,
      senderLostWakeup' = (senderLostWakeup or (txFastParked and not(sawTx))),
      aliasedYieldedTc' = aliasedYieldedTc,
      staleCtxLeak' = staleCtxLeak,
      zombieCapReuse' = zombieCapReuse,
    }
  }

  // Refill ring for repeated Dekker cycles
  action senderPushRefill = all {
    not(ringFull),
    not(txFastParked),
    carrierPhase' = carrierPhase,
    activeTcId' = activeTcId,
    activeMarks' = activeMarks,
    activeHandlers' = activeHandlers,
    activeMcLen' = activeMcLen,
    activeBarriers' = activeBarriers,
    activeCapLive' = activeCapLive,
    cachedTcId' = cachedTcId,
    cachedDirty' = cachedDirty,
    yieldedTcId' = yieldedTcId,
    nextTcId' = nextTcId,
    tcAllocs' = tcAllocs,
    ringFull' = true,
    txFastParked' = false,
    recvSawTxWaiter' = false,
    senderLostWakeup' = senderLostWakeup,
    aliasedYieldedTc' = aliasedYieldedTc,
    staleCtxLeak' = staleCtxLeak,
    zombieCapReuse' = zombieCapReuse,
  }

  action step = any {
    fiberEnterPctx,
    fiberUseAndExitCap,
    fiberYield,
    fiberResumeYielded,
    fiberExitRecycle,
    senderParkOnFull,
    fusedRecvPopAndCheck,
    senderPushRefill,
  }

  val inv = and {
    not(aliasedYieldedTc),
    not(staleCtxLeak),
    not(zombieCapReuse),
    not(senderLostWakeup),
    not(cachedTcId > 0 and cachedTcId == yieldedTcId),
    not(not(ringFull) and txFastParked),
  }

  // 5 Unit Tests
  run recycleZeroSecondAllocTest =
    init
      .then(fiberEnterPctx)
      .then(fiberExitRecycle)
      .then(fiberEnterPctx)
      .then(all {
        assert(tcAllocs == 1),
        assert(activeTcId == 1),
        assert(inv),
        fiberExitRecycle,
      })

  run yieldNeverAliasesCacheTest =
    init
      .then(fiberEnterPctx)
      .then(fiberYield)
      .then(fiberEnterPctx)
      .then(all {
        assert(tcAllocs == 2),
        assert(activeTcId == 2),
        assert(yieldedTcId == 1),
        assert(inv),
        fiberExitRecycle,
      })

  run yieldResumeThenRecycleTest =
    init
      .then(fiberEnterPctx)
      .then(fiberYield)
      .then(fiberResumeYielded)
      .then(fiberExitRecycle)
      .then(all {
        assert(cachedTcId == 1),
        assert(yieldedTcId == 0),
        assert(inv),
        fiberEnterPctx,
      })

  run fusedRecvWakesParkedSenderTest =
    init
      .then(senderParkOnFull)
      .then(fusedRecvPopAndCheck)
      .then(all {
        assert(recvSawTxWaiter),
        assert(not(txFastParked)),
        assert(not(ringFull)),
        assert(inv),
        senderPushRefill,
      })

  run fusedRecvUnparkedFastPathTest =
    init
      .then(fusedRecvPopAndCheck)
      .then(all {
        assert(not(recvSawTxWaiter)),
        assert(not(ringFull)),
        assert(inv),
        senderPushRefill,
      })
}
