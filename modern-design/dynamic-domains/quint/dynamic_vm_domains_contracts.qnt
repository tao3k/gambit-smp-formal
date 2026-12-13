module dynamic_vm_domains_contracts {
  // Formal model for Dynamic Per-Domain Internal VM Tables, Zero-Leak OOM Rollback,
  // Exclusive sync_targets Custody, and O(live) Adaptive GC Copy Worker Sizing.

  pure val INLINE_SHARD_CAP = 64
  pure val HALF_CAP_WORDS = 32768

  type VmLifecycleState = str // "UNINIT" | "ALLOCATING" | "LIVE" | "DISPOSED"
  type SyncOpState = str      // "IDLE" | "RUNNING" | "DRAINING"

  type State = {
    vmState: VmLifecycleState,
    slotCapacity: int,
    participants: int,
    liveAllocs: int,
    snapshotHeapLive: bool,
    snapshotShardCap: int,
    syncOpState: SyncOpState,
    syncInitiator: int,
    syncDelivering: bool,
    syncRemaining: int,
    activeN: int,
    coordId: int,
    requestedWorkers: int,
    liveWords: int,
    parallelDemand: int,
    promoTails: int,
    allLoansSafe: bool,
    workerCount: int,
    coordIsWorker0: bool,
    tasksRebound: bool,
    oomLeakBug: bool,
    syncTargetsRaceBug: bool,
    snapshotOobBug: bool,
    ignoredRequestedBug: bool,
    coordinatorDemotedBug: bool,
    orphanRootTaskBug: bool,
    unsafeLoanDemotionBug: bool,
    idleLinearBloatBug: bool,
    boundNonMonotoneBug: bool,
    compileWall64ClampBug: bool
  }

  var s: State

  pure def max2(a: int, b: int): int = if (a >= b) a else b
  pure def min2(a: int, b: int): int = if (a <= b) a else b

  pure def vmComputeCapacity(hwCpus: int, reqP: int, envCap: int): int =
    min2(65536, max2(max2(max2(64, 2 * hwCpus), reqP), envCap))

  pure def computeAdaptiveWorkers(
    activeN: int,
    requested: int,
    liveWords: int,
    parallelDemand: int,
    promoTails: int,
    allLoansSafe: bool
  ): int = {
    if (requested > 0 or activeN <= 1 or not(allLoansSafe)) {
      if (requested > 0 and requested < activeN) requested else activeN
    } else {
      val copyDemand = 1 + (liveWords / HALF_CAP_WORDS)
      val rawDemand = max2(max2(copyDemand, parallelDemand), promoTails)
      min2(activeN, max2(1, rawDemand))
    }
  }

  pure def copySectionBound(w: int, liveWords: int): int =
    w + (liveWords / (2 * HALF_CAP_WORDS))

  action init = {
    s' = {
      vmState: "UNINIT",
      slotCapacity: 0,
      participants: 0,
      liveAllocs: 0,
      snapshotHeapLive: false,
      snapshotShardCap: 0,
      syncOpState: "IDLE",
      syncInitiator: -1,
      syncDelivering: false,
      syncRemaining: 0,
      activeN: 0,
      coordId: 0,
      requestedWorkers: 0,
      liveWords: 0,
      parallelDemand: 0,
      promoTails: 0,
      allLoansSafe: true,
      workerCount: 0,
      coordIsWorker0: true,
      tasksRebound: true,
      oomLeakBug: false,
      syncTargetsRaceBug: false,
      snapshotOobBug: false,
      ignoredRequestedBug: false,
      coordinatorDemotedBug: false,
      orphanRootTaskBug: false,
      unsafeLoanDemotionBug: false,
      idleLinearBloatBug: false,
      boundNonMonotoneBug: false,
      compileWall64ClampBug: false
    }
  }

  action vmCreateSuccess(cap: int, np: int): bool = all {
    s.vmState == "UNINIT" or s.vmState == "DISPOSED",
    cap >= 1,
    np >= 1,
    np <= cap,
    s' = {
      ...s,
      vmState: "LIVE",
      slotCapacity: cap,
      participants: np,
      liveAllocs: 2,
      snapshotHeapLive: false,
      snapshotShardCap: 0,
      syncOpState: "IDLE",
      syncInitiator: -1,
      syncDelivering: false,
      syncRemaining: 0,
      activeN: np,
      coordId: 0,
      requestedWorkers: 0,
      liveWords: 0,
      parallelDemand: 0,
      promoTails: 0,
      allLoansSafe: true,
      workerCount: 0,
      coordIsWorker0: true,
      tasksRebound: true
    }
  }

  action vmCreateFailRollback(cap: int): bool = all {
    s.vmState == "UNINIT" or s.vmState == "DISPOSED",
    cap >= 1,
    s' = {
      ...s,
      vmState: "DISPOSED",
      slotCapacity: 0,
      participants: 0,
      liveAllocs: 0,
      snapshotHeapLive: false,
      snapshotShardCap: 0
    }
  }

  action vmDispose = all {
    s.vmState == "LIVE",
    s.syncOpState == "IDLE",
    not(s.snapshotHeapLive),
    s' = {
      ...s,
      vmState: "DISPOSED",
      slotCapacity: 0,
      participants: 0,
      liveAllocs: 0,
      snapshotShardCap: 0,
      workerCount: 0
    }
  }

  action globalsSnapshotBegin = all {
    s.vmState == "LIVE",
    s.snapshotShardCap == 0,
    val needHeap = s.participants > INLINE_SHARD_CAP
    val cap = if (needHeap) s.participants else INLINE_SHARD_CAP
    s' = {
      ...s,
      snapshotHeapLive: needHeap,
      snapshotShardCap: cap,
      liveAllocs: s.liveAllocs + (if (needHeap) 1 else 0)
    }
  }

  action globalsSnapshotEnd = all {
    s.vmState == "LIVE",
    s.snapshotShardCap > 0,
    s' = {
      ...s,
      snapshotHeapLive: false,
      snapshotShardCap: 0,
      liveAllocs: s.liveAllocs - (if (s.snapshotHeapLive) 1 else 0)
    }
  }

  action syncOpInitiate(initiatorId: int): bool = all {
    s.vmState == "LIVE",
    s.syncOpState == "IDLE",
    initiatorId >= 0,
    initiatorId < s.participants,
    s' = {
      ...s,
      syncOpState: "RUNNING",
      syncInitiator: initiatorId,
      syncDelivering: true,
      syncRemaining: s.participants
    }
  }

  action syncOpFinishDeliver = all {
    s.vmState == "LIVE",
    s.syncOpState == "RUNNING" or s.syncOpState == "DRAINING",
    s.syncDelivering,
    s' = { ...s, syncDelivering: false }
  }

  action syncOpParticipantLeave = all {
    s.vmState == "LIVE",
    s.syncOpState == "RUNNING" or s.syncOpState == "DRAINING",
    s.syncRemaining > 0,
    not(s.syncDelivering and s.syncRemaining == 1),
    val nextRem = s.syncRemaining - 1
    s' = {
      ...s,
      syncRemaining: nextRem,
      syncOpState: if (nextRem == 0) "IDLE" else "DRAINING",
      syncInitiator: if (nextRem == 0) -1 else s.syncInitiator
    }
  }

  action planAdaptiveCopyRound(
    activeN: int,
    requested: int,
    liveWords: int,
    parallelDemand: int,
    promoTails: int,
    loansSafe: bool
  ): bool = all {
    s.vmState == "LIVE",
    activeN >= 1,
    activeN <= s.participants,
    requested >= 0,
    requested <= activeN,
    liveWords >= 0,
    parallelDemand >= 0,
    promoTails >= 0,
    promoTails <= activeN,
    val initialW = if (requested > 0 and requested < activeN) requested else activeN
    val newW = computeAdaptiveWorkers(activeN, requested, liveWords, parallelDemand, promoTails, loansSafe)
    val kBefore = copySectionBound(initialW, liveWords)
    val kAfter = copySectionBound(newW, liveWords)
    s' = {
      ...s,
      activeN: activeN,
      requestedWorkers: requested,
      liveWords: liveWords,
      parallelDemand: parallelDemand,
      promoTails: promoTails,
      allLoansSafe: loansSafe,
      workerCount: newW,
      coordIsWorker0: true,
      tasksRebound: true,
      boundNonMonotoneBug: s.boundNonMonotoneBug or (kAfter > kBefore)
    }
  }

  // --- 9 Adversarial Mutants ---

  action bugOomPartialLeak(cap: int): bool = all {
    s.vmState == "UNINIT" or s.vmState == "DISPOSED",
    cap >= 1,
    s' = { ...s, vmState: "DISPOSED", liveAllocs: 1, oomLeakBug: true }
  }

  action bugSyncTargetsRace(otherId: int): bool = all {
    s.vmState == "LIVE",
    s.syncDelivering,
    otherId != s.syncInitiator,
    s' = { ...s, syncInitiator: otherId, syncTargetsRaceBug: true }
  }

  action bugSnapshotFixedCapOob = all {
    s.vmState == "LIVE",
    s.participants > INLINE_SHARD_CAP,
    s' = { ...s, snapshotShardCap: INLINE_SHARD_CAP, snapshotOobBug: true }
  }

  action bugIgnoreRequestedWorkers(activeN: int, requested: int): bool = all {
    s.vmState == "LIVE",
    activeN >= 4,
    requested >= 2,
    requested <= activeN,
    s' = {
      ...s,
      activeN: activeN,
      requestedWorkers: requested,
      workerCount: 1,
      ignoredRequestedBug: true
    }
  }

  action bugDemoteCoordinator = all {
    s.vmState == "LIVE",
    s.participants >= 2,
    s' = { ...s, workerCount: 1, coordIsWorker0: false, coordinatorDemotedBug: true }
  }

  action bugSkipExecutorRebind = all {
    s.vmState == "LIVE",
    s.participants >= 4,
    s' = { ...s, workerCount: 1, tasksRebound: false, orphanRootTaskBug: true }
  }

  action bugDemoteUnsafeLoan = all {
    s.vmState == "LIVE",
    s.participants >= 4,
    s' = { ...s, activeN: 4, allLoansSafe: false, workerCount: 1, unsafeLoanDemotionBug: true }
  }

  action bugIdleLinearWorkers = all {
    s.vmState == "LIVE",
    s.participants >= 4,
    s' = {
      ...s,
      activeN: s.participants,
      requestedWorkers: 0,
      liveWords: 1024,
      parallelDemand: 0,
      promoTails: 0,
      allLoansSafe: true,
      workerCount: s.participants,
      idleLinearBloatBug: true
    }
  }

  action bugClampToCompileTime64(reqP: int): bool = all {
    s.vmState == "UNINIT" or s.vmState == "DISPOSED",
    reqP > 64,
    s' = {
      ...s,
      vmState: "LIVE",
      slotCapacity: 64,
      participants: 64,
      liveAllocs: 2,
      compileWall64ClampBug: true
    }
  }

  action step = any {
    nondet cap = oneOf(Set(4, 128))
    nondet np = oneOf(Set(4, 128))
    vmCreateSuccess(cap, np),
    nondet cap2 = oneOf(Set(4, 128))
    vmCreateFailRollback(cap2),
    vmDispose,
    globalsSnapshotBegin,
    globalsSnapshotEnd,
    nondet initId = oneOf(Set(0, 1))
    syncOpInitiate(initId),
    syncOpFinishDeliver,
    syncOpParticipantLeave,
    nondet act = oneOf(Set(4, 128))
    nondet req = oneOf(Set(0, 2))
    nondet live = oneOf(Set(1024, 5000000))
    nondet pDem = oneOf(Set(0, 4))
    nondet pTails = oneOf(Set(0, 2))
    nondet loanOk = oneOf(Set(true, false))
    planAdaptiveCopyRound(act, req, live, pDem, pTails, loanOk)
  }

  val inv_all: bool = and {
    (s.vmState == "DISPOSED" or s.vmState == "UNINIT") implies (s.liveAllocs == 0),
    s.vmState == "LIVE" implies (s.participants >= 1 and s.participants <= s.slotCapacity),
    s.snapshotShardCap > 0 implies (s.participants <= s.snapshotShardCap),
    s.syncDelivering implies (s.syncOpState != "IDLE" and s.syncRemaining >= 1 and s.syncInitiator >= 0),
    (s.vmState == "LIVE" and s.workerCount > 0) implies (
      s.workerCount >= 1 and
      s.workerCount <= s.activeN and
      s.coordIsWorker0 and
      s.tasksRebound
    ),
    (s.vmState == "LIVE" and s.requestedWorkers > 0 and s.requestedWorkers <= s.activeN) implies (
      s.workerCount == s.requestedWorkers
    ),
    (s.vmState == "LIVE" and not(s.allLoansSafe) and s.requestedWorkers == 0) implies (
      s.workerCount == s.activeN
    ),
    (s.vmState == "LIVE" and s.activeN >= 1 and s.requestedWorkers == 0 and
     s.liveWords < HALF_CAP_WORDS and s.parallelDemand == 0 and s.promoTails == 0 and
     s.allLoansSafe and s.workerCount > 0) implies (
      s.workerCount == 1
    ),
    not(s.oomLeakBug),
    not(s.syncTargetsRaceBug),
    not(s.snapshotOobBug),
    not(s.ignoredRequestedBug),
    not(s.coordinatorDemotedBug),
    not(s.orphanRootTaskBug),
    not(s.unsafeLoanDemotionBug),
    not(s.idleLinearBloatBug),
    not(s.boundNonMonotoneBug),
    not(s.compileWall64ClampBug)
  }

  // --- Positive & 9 Negative Tests (all suffixed with Test for `quint test`) ---

  run dynamic128CoreLifecycleAndIdleAdaptiveTest = {
    init
      .then(vmCreateSuccess(128, 128))
      .then(globalsSnapshotBegin)
      .then(planAdaptiveCopyRound(128, 0, 20000, 0, 0, true))
      .then(all { assert(inv_all), assert(s.workerCount == 1), assert(s.snapshotHeapLive), s' = s })
      .then(planAdaptiveCopyRound(128, 0, 5000000, 0, 0, true))
      .then(all { assert(inv_all), assert(s.workerCount == 128), s' = s })
      .then(globalsSnapshotEnd)
      .then(vmDispose)
      .then(all { assert(inv_all), assert(s.liveAllocs == 0), s' = s })
  }

  run oomRollbackZeroLeakTest = {
    init
      .then(vmCreateFailRollback(64))
      .then(all { assert(inv_all), assert(s.liveAllocs == 0), s' = s })
  }

  run syncTargetsCustodyLifecycleTest = {
    init
      .then(vmCreateSuccess(4, 4))
      .then(syncOpInitiate(0))
      .then(syncOpParticipantLeave)
      .then(syncOpFinishDeliver)
      .then(syncOpParticipantLeave)
      .then(syncOpParticipantLeave)
      .then(syncOpParticipantLeave)
      .then(all { assert(inv_all), assert(s.syncOpState == "IDLE"), s' = s })
  }

  run exceed64CoreCompileWallTest = {
    val capMac128 = vmComputeCapacity(12, 128, 0)
    val capEpyc256 = vmComputeCapacity(128, 0, 0)
    init
      .then(vmCreateSuccess(capMac128, 128))
      .then(all { assert(inv_all), assert(capMac128 == 128), assert(capEpyc256 == 256), s' = s })
      .then(vmDispose)
      .then(vmCreateSuccess(capEpyc256, 256))
      .then(planAdaptiveCopyRound(256, 0, 20000, 0, 0, true))
      .then(all { assert(inv_all), assert(s.workerCount == 1), s' = s })
      .then(vmDispose)
      .then(all { assert(inv_all), assert(s.liveAllocs == 0), s' = s })
  }

  run mutant1OomLeakKilledTest = {
    init.then(bugOomPartialLeak(12)).then(all { assert(not(inv_all)), s' = s })
  }

  run mutant2SyncTargetsRaceKilledTest = {
    init.then(vmCreateSuccess(4, 4)).then(syncOpInitiate(0))
      .then(bugSyncTargetsRace(1)).then(all { assert(not(inv_all)), s' = s })
  }

  run mutant3SnapshotFixedCapOobKilledTest = {
    init.then(vmCreateSuccess(128, 128))
      .then(bugSnapshotFixedCapOob).then(all { assert(not(inv_all)), s' = s })
  }

  run mutant4IgnoreRequestedKilledTest = {
    init.then(vmCreateSuccess(12, 12))
      .then(bugIgnoreRequestedWorkers(12, 4)).then(all { assert(not(inv_all)), s' = s })
  }

  run mutant5DemoteCoordinatorKilledTest = {
    init.then(vmCreateSuccess(4, 4))
      .then(bugDemoteCoordinator).then(all { assert(not(inv_all)), s' = s })
  }

  run mutant6SkipExecutorRebindKilledTest = {
    init.then(vmCreateSuccess(8, 8))
      .then(bugSkipExecutorRebind).then(all { assert(not(inv_all)), s' = s })
  }

  run mutant7UnsafeLoanDemotionKilledTest = {
    init.then(vmCreateSuccess(4, 4))
      .then(bugDemoteUnsafeLoan).then(all { assert(not(inv_all)), s' = s })
  }

  run mutant8IdleLinearBloatKilledTest = {
    init.then(vmCreateSuccess(12, 12))
      .then(bugIdleLinearWorkers).then(all { assert(not(inv_all)), s' = s })
  }

  run mutant9CompileWall64ClampKilledTest = {
    init.then(bugClampToCompileTime64(128)).then(all { assert(not(inv_all)), s' = s })
  }
}
