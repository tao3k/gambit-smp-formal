// Program P90 (Stage M138 / Phase C191) Unified Formal Model:
//   1) Demand-proportional wake cascade immune to stalled high32 (km) wakers,
//      concurrent-steal qlen skips, batch-steal own-deque surplus, and nursery-pop surplus.
//   2) Bulk-stream (EVFILT_WRITE / read >= 4KiB / nev >= 4) idle-P-core-first spread
//      preserving the half_p XNU lock sweet spot on micro-RPCs.
//   3) Two-phase grace-period deep-idle state machine for persistent fiber-runtime.
//
// Scaled-up topology: 6 workers (4 P-cores 0..3 + 2 E-cores 4..5), 2 I/O shards.

module fiber_p90_wake_cascade_bulk_spread_deep_idle {
  pure val NUM_WORKERS: int = 6
  pure val NUM_PCORES: int = 4
  pure val HALF_P: int = 2
  pure val WORKERS: Set[int] = Set(0, 1, 2, 3, 4, 5)
  pure val PCORES: Set[int] = Set(0, 1, 2, 3)
  pure val ECORES: Set[int] = Set(4, 5)
  pure val MAX_Q: int = 8

  // Worker lifecycle states:
  //   "ACTIVE"     : running or dispatching tasks
  //   "PARKING"    : set low32 bit, about to recheck work before sleeping
  //   "PARKED"     : sleeping in native parker (low32 bit set)
  //   "WAKING"     : signaled (high32 km bit set, low32 cleared), OS wakeup in-flight
  //   "DEEP_IDLE"  : sleeping in green-thread condvar after grace period
  //   "EXITED"     : terminated after shutdown
  var wState: int -> str
  var dqLen: int -> int
  var inboxLen: int -> int
  var graceDone: int -> bool     // true iff worker completed 1 native parker cycle while rt_idle
  var stalledKm: int -> bool     // adversarial OS preemption stalling a WAKING worker in high32

  // Parker 64-bit tier bitmasks modeled as explicit sets
  var pLow: Set[int]
  var pHigh: Set[int]
  var eLow: Set[int]
  var eHigh: Set[int]

  // Runtime & dispatch state
  var rtIdle: bool               // caller-slot == 0
  var admitCount: int            // active block-on / external admissions
  var shutdownFlag: bool
  var searching: int
  var lastMicroRpcActiveP: int   // tracks active_p after micro-RPC dispatch
  var lastBulkExpanded: bool     // tracks whether bulk spread claimed an idle P-core when available
  var bulkViolation: bool
  var microRpcViolation: bool
  var prematureDeepIdle: bool

  pure def minInt(a: int, b: int): int = if (a < b) a else b
  pure def maxInt(a: int, b: int): int = if (a > b) a else b

  def totalQueued: int =
    WORKERS.fold(0, (acc, w) => acc + dqLen.get(w) + inboxLen.get(w))

  def activePCount: int =
    PCORES.filter(w => wState.get(w) == "ACTIVE" or wState.get(w) == "WAKING").size()

  def anyWorkVisible: bool =
    totalQueued > 0

  action init = all {
    wState' = WORKERS.mapBy(_ => "ACTIVE"),
    dqLen' = WORKERS.mapBy(_ => 0),
    inboxLen' = WORKERS.mapBy(_ => 0),
    graceDone' = WORKERS.mapBy(_ => false),
    stalledKm' = WORKERS.mapBy(_ => false),
    pLow' = Set(),
    pHigh' = Set(),
    eLow' = Set(),
    eHigh' = Set(),
    rtIdle' = false,
    admitCount' = 1,
    shutdownFlag' = false,
    searching' = 0,
    lastMicroRpcActiveP' = 1,
    lastBulkExpanded' = true,
    bulkViolation' = false,
    microRpcViolation' = false,
    prematureDeepIdle' = false,
  }

  // Helper: demand-proportional wake_n(want) honoring in-flight k = size(high32).
  // Claims delta_p = max(0, want - size(pHigh)) from pLow, then remaining from eLow.
  def claimNFromSet(low: Set[int], k: int, want: int): Set[int] =
    val delta = want - k
    if (delta <= 0 or low.size() == 0) Set()
    else low.fold(Set(), (acc, w) => if (acc.size() < delta) acc.union(Set(w)) else acc)

  // Action 1: Spawn 1 task onto worker w's deque with demand-proportional wake_n(qlen)
  // when qlen >= 2 (immune to qlen skips and stalled km), or wake_one when qlen == 1.
  action spawnTask(w: int): bool = all {
    not(shutdownFlag),
    not(rtIdle),
    wState.get(w) == "ACTIVE",
    dqLen.get(w) < MAX_Q,
    val newQ = dqLen.get(w) + 1
    val claimP =
      if (newQ == 1)
        if (searching == 0 and pHigh.size() == 0 and pLow.size() > 0)
          claimNFromSet(pLow, 0, 1)
        else Set()
      else
        claimNFromSet(pLow, pHigh.size(), newQ)
    val pCov = pHigh.size() + claimP.size()
    val remNeed = newQ - pCov
    val claimE =
      if (newQ == 1)
        if (searching == 0 and pHigh.size() == 0 and pLow.size() == 0 and eHigh.size() == 0 and eLow.size() > 0)
          claimNFromSet(eLow, 0, 1)
        else Set()
      else if (remNeed > 0)
        claimNFromSet(eLow, eHigh.size(), remNeed)
      else Set()
    val allClaimed = claimP.union(claimE)
    all {
      dqLen' = dqLen.set(w, newQ),
      pLow' = pLow.exclude(claimP),
      pHigh' = pHigh.union(claimP),
      eLow' = eLow.exclude(claimE),
      eHigh' = eHigh.union(claimE),
      wState' = WORKERS.mapBy(u => if (allClaimed.contains(u)) "WAKING" else wState.get(u)),
      graceDone' = WORKERS.mapBy(u => if (allClaimed.contains(u)) false else graceDone.get(u)),
      inboxLen' = inboxLen,
      stalledKm' = stalledKm,
      rtIdle' = rtIdle,
      admitCount' = admitCount,
      shutdownFlag' = shutdownFlag,
      searching' = searching,
      lastMicroRpcActiveP' = lastMicroRpcActiveP,
      lastBulkExpanded' = lastBulkExpanded,
      bulkViolation' = bulkViolation,
      microRpcViolation' = microRpcViolation,
      prematureDeepIdle' = prematureDeepIdle,
    }
  }

  // Action 2: Worker w steals a batch from victim v (depositing surplus into own dq)
  // and cascades demand-proportional wake using max(victim_rem, own_rem).
  action stealBatch(w: int, v: int, batchSz: int): bool = all {
    not(shutdownFlag),
    w != v,
    wState.get(w) == "ACTIVE",
    dqLen.get(w) == 0,
    dqLen.get(v) >= batchSz,
    batchSz >= 1,
    batchSz <= 3,
    val vRem = dqLen.get(v) - batchSz
    val ownRem = batchSz - 1   // 1 task executed immediately, batchSz-1 placed in own dq
    val rem = maxInt(vRem, ownRem)
    val claimP =
      if (rem >= 2) claimNFromSet(pLow, pHigh.size(), rem)
      else if (rem == 1 and searching == 0 and pHigh.size() == 0) claimNFromSet(pLow, 0, 1)
      else Set()
    val pCov = pHigh.size() + claimP.size()
    val claimE =
      if (rem >= 2 and rem > pCov) claimNFromSet(eLow, eHigh.size(), rem - pCov)
      else if (rem == 1 and searching == 0 and pHigh.size() == 0 and pLow.size() == 0 and eHigh.size() == 0)
        claimNFromSet(eLow, 0, 1)
      else Set()
    val allClaimed = claimP.union(claimE)
    all {
      dqLen' = dqLen.set(v, vRem).set(w, ownRem),
      pLow' = pLow.exclude(claimP),
      pHigh' = pHigh.union(claimP),
      eLow' = eLow.exclude(claimE),
      eHigh' = eHigh.union(claimE),
      wState' = WORKERS.mapBy(u => if (allClaimed.contains(u)) "WAKING" else wState.get(u)),
      graceDone' = WORKERS.mapBy(u => if (allClaimed.contains(u)) false else graceDone.get(u)),
      inboxLen' = inboxLen,
      stalledKm' = stalledKm,
      rtIdle' = rtIdle,
      admitCount' = admitCount,
      shutdownFlag' = shutdownFlag,
      searching' = searching,
      lastMicroRpcActiveP' = lastMicroRpcActiveP,
      lastBulkExpanded' = lastBulkExpanded,
      bulkViolation' = bulkViolation,
      microRpcViolation' = microRpcViolation,
      prematureDeepIdle' = prematureDeepIdle,
    }
  }

  // Action 3: Worker w finishes a nursery task and pops next from own dq;
  // if rem > 0 remains in own dq, wakes min(rem, 4) parked workers.
  action finishNurseryPopOwn(w: int): bool = all {
    not(shutdownFlag),
    wState.get(w) == "ACTIVE",
    dqLen.get(w) > 0,
    val rem = dqLen.get(w) - 1
    val want = minInt(rem, 4)
    val claimP = if (want > 0) claimNFromSet(pLow, pHigh.size(), want) else Set()
    val pCov = pHigh.size() + claimP.size()
    val claimE = if (want > pCov) claimNFromSet(eLow, eHigh.size(), want - pCov) else Set()
    val allClaimed = claimP.union(claimE)
    all {
      dqLen' = dqLen.set(w, rem),
      pLow' = pLow.exclude(claimP),
      pHigh' = pHigh.union(claimP),
      eLow' = eLow.exclude(claimE),
      eHigh' = eHigh.union(claimE),
      wState' = WORKERS.mapBy(u => if (allClaimed.contains(u)) "WAKING" else wState.get(u)),
      graceDone' = WORKERS.mapBy(u => if (allClaimed.contains(u)) false else graceDone.get(u)),
      inboxLen' = inboxLen,
      stalledKm' = stalledKm,
      rtIdle' = rtIdle,
      admitCount' = admitCount,
      shutdownFlag' = shutdownFlag,
      searching' = searching,
      lastMicroRpcActiveP' = lastMicroRpcActiveP,
      lastBulkExpanded' = lastBulkExpanded,
      bulkViolation' = bulkViolation,
      microRpcViolation' = microRpcViolation,
      prematureDeepIdle' = prematureDeepIdle,
    }
  }

  // Action 4: Worker w pops 1 item from its own inbox
  action popOwnInbox(w: int): bool = all {
    wState.get(w) == "ACTIVE",
    inboxLen.get(w) > 0,
    inboxLen' = inboxLen.set(w, inboxLen.get(w) - 1),
    wState' = wState,
    dqLen' = dqLen,
    graceDone' = graceDone,
    stalledKm' = stalledKm,
    pLow' = pLow,
    pHigh' = pHigh,
    eLow' = eLow,
    eHigh' = eHigh,
    rtIdle' = rtIdle,
    admitCount' = admitCount,
    shutdownFlag' = shutdownFlag,
    searching' = searching,
    lastMicroRpcActiveP' = lastMicroRpcActiveP,
    lastBulkExpanded' = lastBulkExpanded,
    bulkViolation' = bulkViolation,
    microRpcViolation' = microRpcViolation,
    prematureDeepIdle' = prematureDeepIdle,
  }

  // Action 5: I/O Reactor dispatch of a ready event for owner `own` on driver `drv`.
  // `isBulk`: true for EVFILT_WRITE / read >= 4KiB / nev >= 4 (spread_p = true, target_p = NUM_PCORES).
  // `isBulk`: false for micro-RPC (spread_p = false, target_p = HALF_P).
  action ioDispatchEvent(drv: int, own: int, isBulk: bool): bool = all {
    not(shutdownFlag),
    not(rtIdle),
    PCORES.contains(drv),
    PCORES.contains(own),
    wState.get(drv) == "ACTIVE",
    val pmFree = pLow.exclude(Set(drv))
    val activeP = PCORES.filter(u => not(pLow.contains(u))).size()
    val targetP = if (isBulk) NUM_PCORES else HALF_P
    val ownOk = own != drv
    val ownAwakeEmpty = ownOk and not(pLow.contains(own)) and inboxLen.get(own) == 0
    val ownIdle = ownOk and pmFree.contains(own)
    // Pillar 2 routing policy:
    //   - When isBulk and activeP < targetP and pmFree != {}: prefer idle P-core FIRST!
    //   - Otherwise: awake own with empty inbox -> activeP < targetP & pmFree -> awake own inbox < 2.
    val tgt =
      if (isBulk and activeP < targetP and pmFree.size() > 0)
        if (ownIdle) own else pmFree.fold(NUM_PCORES, (a, b) => minInt(a, b))
      else if (ownAwakeEmpty) own
      else if (activeP < targetP and pmFree.size() > 0)
        if (ownIdle) own else pmFree.fold(NUM_PCORES, (a, b) => minInt(a, b))
      else if (ownOk and not(pLow.contains(own)) and inboxLen.get(own) < 2) own
      else -1
    val wokeNew = tgt >= 0 and pLow.contains(tgt)
    val badBulk = isBulk and activeP < NUM_PCORES and pmFree.size() > 0 and not(wokeNew)
    val badMicro = not(isBulk) and activeP >= HALF_P and wokeNew
    all {
      inboxLen' = if (tgt >= 0 and inboxLen.get(tgt) < MAX_Q) inboxLen.set(tgt, inboxLen.get(tgt) + 1) else inboxLen,
      dqLen' = if (tgt < 0 and dqLen.get(drv) < MAX_Q) dqLen.set(drv, dqLen.get(drv) + 1) else dqLen,
      pLow' = if (wokeNew) pLow.exclude(Set(tgt)) else pLow,
      pHigh' = if (wokeNew) pHigh.union(Set(tgt)) else pHigh,
      wState' = if (wokeNew) wState.set(tgt, "WAKING") else wState,
      graceDone' = if (wokeNew) graceDone.set(tgt, false) else graceDone,
      bulkViolation' = (bulkViolation or badBulk),
      microRpcViolation' = (microRpcViolation or badMicro),
      lastBulkExpanded' = if (isBulk and activeP < NUM_PCORES and pmFree.size() > 0) wokeNew else lastBulkExpanded,
      lastMicroRpcActiveP' = if (not(isBulk)) (if (wokeNew) activeP + 1 else activeP) else lastMicroRpcActiveP,
      stalledKm' = stalledKm,
      eLow' = eLow,
      eHigh' = eHigh,
      rtIdle' = rtIdle,
      admitCount' = admitCount,
      shutdownFlag' = shutdownFlag,
      searching' = searching,
      prematureDeepIdle' = prematureDeepIdle,
    }
  }

  // Action 6: Worker w enters native parker (sets low32 bit and rechecks work).
  action parkNative(w: int): bool = all {
    not(shutdownFlag),
    wState.get(w) == "ACTIVE",
    not(anyWorkVisible),
    // Persistent runtime worker 0 does not park in deep-idle when caller-slot == 0; model background w >= 1 or active
    val isP = PCORES.contains(w)
    all {
      wState' = wState.set(w, "PARKED"),
      pLow' = if (isP) pLow.union(Set(w)) else pLow,
      pHigh' = if (isP) pHigh.exclude(Set(w)) else pHigh,
      eLow' = if (not(isP)) eLow.union(Set(w)) else eLow,
      eHigh' = if (not(isP)) eHigh.exclude(Set(w)) else eHigh,
      stalledKm' = stalledKm.set(w, false),
      dqLen' = dqLen,
      inboxLen' = inboxLen,
      graceDone' = graceDone,
      rtIdle' = rtIdle,
      admitCount' = admitCount,
      shutdownFlag' = shutdownFlag,
      searching' = searching,
      lastMicroRpcActiveP' = lastMicroRpcActiveP,
      lastBulkExpanded' = lastBulkExpanded,
      bulkViolation' = bulkViolation,
      microRpcViolation' = microRpcViolation,
      prematureDeepIdle' = prematureDeepIdle,
    }
  }

  // Action 7: Native parker timeout (2ms) on idle worker -> marks graceDone = true when rtIdle
  action parkerTimeout(w: int): bool = all {
    wState.get(w) == "PARKED",
    val isP = PCORES.contains(w)
    all {
      wState' = wState.set(w, "ACTIVE"),
      pLow' = if (isP) pLow.exclude(Set(w)) else pLow,
      pHigh' = if (isP) pHigh.exclude(Set(w)) else pHigh,
      eLow' = if (not(isP)) eLow.exclude(Set(w)) else eLow,
      eHigh' = if (not(isP)) eHigh.exclude(Set(w)) else eHigh,
      graceDone' = graceDone.set(w, rtIdle),
      stalledKm' = stalledKm.set(w, false),
      dqLen' = dqLen,
      inboxLen' = inboxLen,
      rtIdle' = rtIdle,
      admitCount' = admitCount,
      shutdownFlag' = shutdownFlag,
      searching' = searching,
      lastMicroRpcActiveP' = lastMicroRpcActiveP,
      lastBulkExpanded' = lastBulkExpanded,
      bulkViolation' = bulkViolation,
      microRpcViolation' = microRpcViolation,
      prematureDeepIdle' = prematureDeepIdle,
    }
  }

  // Action 8: Worker w completes wakeup from WAKING (clears high32 bit -> ACTIVE)
  action finishWakeup(w: int): bool = all {
    wState.get(w) == "WAKING",
    val isP = PCORES.contains(w)
    all {
      wState' = wState.set(w, "ACTIVE"),
      pHigh' = if (isP) pHigh.exclude(Set(w)) else pHigh,
      eHigh' = if (not(isP)) eHigh.exclude(Set(w)) else eHigh,
      stalledKm' = stalledKm.set(w, false),
      graceDone' = graceDone.set(w, false),
      pLow' = pLow,
      eLow' = eLow,
      dqLen' = dqLen,
      inboxLen' = inboxLen,
      rtIdle' = rtIdle,
      admitCount' = admitCount,
      shutdownFlag' = shutdownFlag,
      searching' = searching,
      lastMicroRpcActiveP' = lastMicroRpcActiveP,
      lastBulkExpanded' = lastBulkExpanded,
      bulkViolation' = bulkViolation,
      microRpcViolation' = microRpcViolation,
      prematureDeepIdle' = prematureDeepIdle,
    }
  }

  // Action 9: Adversarial OS preemption stalls a WAKING worker in high32
  action stallWakingWorker(w: int): bool = all {
    wState.get(w) == "WAKING",
    not(stalledKm.get(w)),
    stalledKm' = stalledKm.set(w, true),
    wState' = wState,
    dqLen' = dqLen,
    inboxLen' = inboxLen,
    graceDone' = graceDone,
    pLow' = pLow,
    pHigh' = pHigh,
    eLow' = eLow,
    eHigh' = eHigh,
    rtIdle' = rtIdle,
    admitCount' = admitCount,
    shutdownFlag' = shutdownFlag,
    searching' = searching,
    lastMicroRpcActiveP' = lastMicroRpcActiveP,
    lastBulkExpanded' = lastBulkExpanded,
    bulkViolation' = bulkViolation,
    microRpcViolation' = microRpcViolation,
    prematureDeepIdle' = prematureDeepIdle,
  }

  // Action 10: Two-phase deep-idle entry (ONLY permitted after graceDone == true AND rtIdle && !work)
  action enterDeepIdle(w: int): bool = all {
    w >= 1,
    not(shutdownFlag),
    wState.get(w) == "ACTIVE",
    rtIdle,
    admitCount == 0,
    not(anyWorkVisible),
    graceDone.get(w),
    all {
      wState' = wState.set(w, "DEEP_IDLE"),
      prematureDeepIdle' = (prematureDeepIdle or not(graceDone.get(w))),
      dqLen' = dqLen,
      inboxLen' = inboxLen,
      graceDone' = graceDone,
      stalledKm' = stalledKm,
      pLow' = pLow,
      pHigh' = pHigh,
      eLow' = eLow,
      eHigh' = eHigh,
      rtIdle' = rtIdle,
      admitCount' = admitCount,
      shutdownFlag' = shutdownFlag,
      searching' = searching,
      lastMicroRpcActiveP' = lastMicroRpcActiveP,
      lastBulkExpanded' = lastBulkExpanded,
      bulkViolation' = bulkViolation,
      microRpcViolation' = microRpcViolation,
    }
  }

  // Action 11: Persistent runtime transitions between block-on active and rt_idle
  action endBlockOn: bool = all {
    not(shutdownFlag),
    not(rtIdle),
    admitCount == 1,
    not(anyWorkVisible),
    all {
      rtIdle' = true,
      admitCount' = 0,
      wState' = wState,
      dqLen' = dqLen,
      inboxLen' = inboxLen,
      graceDone' = graceDone,
      stalledKm' = stalledKm,
      pLow' = pLow,
      pHigh' = pHigh,
      eLow' = eLow,
      eHigh' = eHigh,
      shutdownFlag' = shutdownFlag,
      searching' = searching,
      lastMicroRpcActiveP' = lastMicroRpcActiveP,
      lastBulkExpanded' = lastBulkExpanded,
      bulkViolation' = bulkViolation,
      microRpcViolation' = microRpcViolation,
      prematureDeepIdle' = prematureDeepIdle,
    }
  }

  // Action 12: New block-on starts: admit++ -> slot=1 (rtIdle=false) -> ep_wake_all(DEEP_IDLE)
  action startBlockOn: bool = all {
    not(shutdownFlag),
    rtIdle,
    all {
      rtIdle' = false,
      admitCount' = admitCount + 1,
      wState' = WORKERS.mapBy(u => if (wState.get(u) == "DEEP_IDLE") "ACTIVE" else wState.get(u)),
      graceDone' = WORKERS.mapBy(_ => false),
      dqLen' = dqLen,
      inboxLen' = inboxLen,
      stalledKm' = stalledKm,
      pLow' = pLow,
      pHigh' = pHigh,
      eLow' = eLow,
      eHigh' = eHigh,
      shutdownFlag' = shutdownFlag,
      searching' = searching,
      lastMicroRpcActiveP' = lastMicroRpcActiveP,
      lastBulkExpanded' = lastBulkExpanded,
      bulkViolation' = bulkViolation,
      microRpcViolation' = microRpcViolation,
      prematureDeepIdle' = prematureDeepIdle,
    }
  }

  // Action 13: Runtime shutdown wakes BOTH deep-idle and parker tiers
  action triggerShutdown: bool = all {
    not(shutdownFlag),
    not(anyWorkVisible),
    all {
      shutdownFlag' = true,
      wState' = WORKERS.mapBy(u =>
        if (wState.get(u) == "DEEP_IDLE" or wState.get(u) == "PARKED") "WAKING"
        else wState.get(u)),
      pHigh' = pHigh.union(pLow),
      pLow' = Set(),
      eHigh' = eHigh.union(eLow),
      eLow' = Set(),
      dqLen' = dqLen,
      inboxLen' = inboxLen,
      graceDone' = graceDone,
      stalledKm' = stalledKm,
      rtIdle' = rtIdle,
      admitCount' = admitCount,
      searching' = searching,
      lastMicroRpcActiveP' = lastMicroRpcActiveP,
      lastBulkExpanded' = lastBulkExpanded,
      bulkViolation' = bulkViolation,
      microRpcViolation' = microRpcViolation,
      prematureDeepIdle' = prematureDeepIdle,
    }
  }

  // Action 14: Active worker exits once shutdownFlag is set
  action workerExit(w: int): bool = all {
    shutdownFlag,
    wState.get(w) == "ACTIVE",
    wState' = wState.set(w, "EXITED"),
    dqLen' = dqLen,
    inboxLen' = inboxLen,
    graceDone' = graceDone,
    stalledKm' = stalledKm,
    pLow' = pLow,
    pHigh' = pHigh,
    eLow' = eLow,
    eHigh' = eHigh,
    rtIdle' = rtIdle,
    admitCount' = admitCount,
    shutdownFlag' = shutdownFlag,
    searching' = searching,
    lastMicroRpcActiveP' = lastMicroRpcActiveP,
    lastBulkExpanded' = lastBulkExpanded,
    bulkViolation' = bulkViolation,
    microRpcViolation' = microRpcViolation,
    prematureDeepIdle' = prematureDeepIdle,
  }

  action step = any {
    nondet w = WORKERS.oneOf()
    spawnTask(w),
    nondet w = WORKERS.oneOf()
    nondet v = WORKERS.oneOf()
    nondet b = Set(1, 2, 3).oneOf()
    stealBatch(w, v, b),
    nondet w = WORKERS.oneOf()
    finishNurseryPopOwn(w),
    nondet w = WORKERS.oneOf()
    popOwnInbox(w),
    nondet drv = PCORES.oneOf()
    nondet own = PCORES.oneOf()
    nondet blk = Set(true, false).oneOf()
    ioDispatchEvent(drv, own, blk),
    nondet w = WORKERS.oneOf()
    parkNative(w),
    nondet w = WORKERS.oneOf()
    parkerTimeout(w),
    nondet w = WORKERS.oneOf()
    finishWakeup(w),
    nondet w = WORKERS.oneOf()
    stallWakingWorker(w),
    nondet w = WORKERS.oneOf()
    enterDeepIdle(w),
    endBlockOn,
    startBlockOn,
    triggerShutdown,
    nondet w = WORKERS.oneOf()
    workerExit(w),
  }

  // === 7 COUPLED SAFETY & BOUNDED-PROGRESS INVARIANTS ===

  // 1. Disjoint low32 / high32 tier bitmasks and tier membership
  val InvBitsDisjoint: bool = all {
    pLow.intersect(pHigh).size() == 0,
    eLow.intersect(eHigh).size() == 0,
    pLow.subseteq(PCORES),
    pHigh.subseteq(PCORES),
    eLow.subseteq(ECORES),
    eHigh.subseteq(ECORES),
  }

  // 2. Parker bitmasks match worker states faithfully
  val InvParkerStateSync: bool = WORKERS.forall(w =>
    val isP = PCORES.contains(w)
    val inLow = if (isP) pLow.contains(w) else eLow.contains(w)
    val inHigh = if (isP) pHigh.contains(w) else eHigh.contains(w)
    and(
      (wState.get(w) == "PARKED") == inLow,
      if (wState.get(w) == "ACTIVE" or wState.get(w) == "DEEP_IDLE" or wState.get(w) == "EXITED") not(inHigh) else true
    )
  )

  // 3. No stranded runnable work: whenever any deque/inbox is non-empty,
  //    at least one worker is ACTIVE or WAKING (never all PARKED / DEEP_IDLE).
  val InvNoStrandedWork: bool =
    anyWorkVisible implies WORKERS.exists(w => wState.get(w) == "ACTIVE" or wState.get(w) == "WAKING")

  // 4. Bulk-stream spread always claims an idle P-core while active_p < NUM_PCORES
  val InvBulkSpreadProgress: bool = not(bulkViolation)

  // 5. Micro-RPC dispatch never wakes an idle P-core once active_p >= HALF_P
  val InvMicroRpcNoOverwake: bool = not(microRpcViolation)

  // 6. No premature deep-idle entry and no worker stuck in DEEP_IDLE while active block-on or shutdown
  val InvDeepIdleSafety: bool = all {
    not(prematureDeepIdle),
    (not(rtIdle) or admitCount > 0 or shutdownFlag) implies WORKERS.forall(w => wState.get(w) != "DEEP_IDLE"),
  }

  // 7. Shutdown never leaves any worker stranded in PARKED or DEEP_IDLE
  val InvShutdownNoStranded: bool =
    shutdownFlag implies WORKERS.forall(w => wState.get(w) != "PARKED" and wState.get(w) != "DEEP_IDLE")

  val InvAll: bool = all {
    InvBitsDisjoint,
    InvParkerStateSync,
    InvNoStrandedWork,
    InvBulkSpreadProgress,
    InvMicroRpcNoOverwake,
    InvDeepIdleSafety,
    InvShutdownNoStranded,
  }
}
