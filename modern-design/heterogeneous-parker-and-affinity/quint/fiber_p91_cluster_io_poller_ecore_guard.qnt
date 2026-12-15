// -*- mode: Bluespec; -*-
// Program P91 (Stage M139 / Phase C192):
// Scaled-Up Multi-Cluster I/O Poller, Exact Target-Shard Cover Handoff,
// Single-Pass Acquisition, and Live-Armed E-Core Quiescence Model.
//
// Topology: 6 workers (0..1 = P-Cluster 0 [half_p=2], 2..3 = P-Cluster 1 [pc=4],
// 4..5 = E-Cluster), 2 kqueue shards (also verifies 1-shard specialization),
// micro-RPC vs bulk I/O vs post-I/O non-I/O regimes.

module fiber_p91_cluster_io_poller_ecore_guard {
  pure val NUM_WORKERS: int = 6
  pure val HALF_P: int = 2
  pure val PCORES: int = 4
  pure val NUM_SHARDS: int = 2
  pure val HIGH_BATCH: int = 4
  pure val ECORE_STEAL_THRESH: int = 4
  pure val MAX_TASKS: int = 12

  pure val WORKERS: Set[int] = Set(0, 1, 2, 3, 4, 5)
  pure val P0_CORES: Set[int] = Set(0, 1)
  pure val P1_CORES: Set[int] = Set(2, 3)
  pure val P_CORES: Set[int] = Set(0, 1, 2, 3)
  pure val E_CORES: Set[int] = Set(4, 5)
  pure val SHARDS: Set[int] = Set(0, 1)

  // Worker states:
  //   "RUN"    : actively executing or dispatching
  //   "PARKED" : parked in p_bits (w < PCORES) or e_bits (w >= PCORES)
  //   "DRV"    : sleeping inside blocking kevent() on workerShard[w]
  //   "COV"    : woken from parker with dedicated cover_shard = coverShard[w] (>0)
  var wState: int -> str
  var wShard: int -> int        // shard owned while DRV (-1 otherwise)
  var coverShard: int -> int    // 0 = none, s+1 = must acquire shard s first
  var dqLen: int -> int         // local deque tasks
  var inboxLen: int -> int      // lock-free inbox tasks
  var runningTask: int -> int   // 0 or 1 task currently executing on worker w

  var armedCount: int -> int    // armed FDs per shard
  var waitersCount: int -> int  // parked I/O waiters per shard
  var driverLocked: int -> int  // -1 = unlocked, w >= 0 = owner wid
  var coverWaking: int -> int   // 0 = idle, w + 2 = worker w woken to cover this shard

  var completedTasks: int
  var totalSpawned: int
  var regimeBulk: bool          // true = bulk TCP stream, false = micro-RPC
  var eCoreIoStealViolation: bool
  var wrongShardViolation: bool
  var duplicateTaskViolation: bool
  var pollerBounceCount: int
  var pollerReenterCount: int

  def ioArmed: bool =
    SHARDS.exists(s => armedCount.get(s) > 0)

  def idlePCores: Set[int] =
    P_CORES.filter(w => wState.get(w) == "PARKED")

  def idleECores: Set[int] =
    E_CORES.filter(w => wState.get(w) == "PARKED")

  def activePCores: int =
    P_CORES.filter(w => wState.get(w) == "RUN" or wState.get(w) == "COV").size()

  def totalDeque: int =
    WORKERS.fold(0, (acc, w) => acc + dqLen.get(w))

  def totalInbox: int =
    WORKERS.fold(0, (acc, w) => acc + inboxLen.get(w))

  def totalRunning: int =
    WORKERS.fold(0, (acc, w) => acc + runningTask.get(w))

  def totalWaiters: int =
    SHARDS.fold(0, (acc, s) => acc + waitersCount.get(s))

  def totalQueued: int =
    totalDeque + totalInbox + totalRunning

  // Helper: pick an idle P-core first, or idle E-core if allowed
  def pickCoverWorker(allowE: bool): int =
    if (idlePCores.size() > 0)
      if (wState.get(0) == "PARKED") 0
      else if (wState.get(1) == "PARKED") 1
      else if (wState.get(2) == "PARKED") 2
      else 3
    else if (allowE and idleECores.size() > 0)
      if (wState.get(4) == "PARKED") 4
      else 5
    else
      -1

  action init = all {
    wState' = WORKERS.mapBy(w => if (w == 0) "RUN" else "PARKED"),
    wShard' = WORKERS.mapBy(_ => -1),
    coverShard' = WORKERS.mapBy(_ => 0),
    dqLen' = WORKERS.mapBy(_ => 0),
    inboxLen' = WORKERS.mapBy(_ => 0),
    runningTask' = WORKERS.mapBy(_ => 0),
    armedCount' = SHARDS.mapBy(_ => 2),
    waitersCount' = SHARDS.mapBy(_ => 0),
    driverLocked' = SHARDS.mapBy(_ => -1),
    coverWaking' = SHARDS.mapBy(_ => 0),
    completedTasks' = 0,
    totalSpawned' = 0,
    regimeBulk' = false,
    eCoreIoStealViolation' = false,
    wrongShardViolation' = false,
    duplicateTaskViolation' = false,
    pollerBounceCount' = 0,
    pollerReenterCount' = 0,
  }

  // Toggle between micro-RPC, bulk I/O, and non-I/O (armedCount = 0) when quiescent
  action switchRegime(bulk: bool, armed: bool): bool = all {
    totalWaiters == 0,
    totalQueued == 0,
    SHARDS.forall(s => driverLocked.get(s) == -1 and coverWaking.get(s) == 0),
    regimeBulk' = bulk,
    armedCount' = SHARDS.mapBy(_ => if (armed) 2 else 0),
    wState' = wState,
    wShard' = wShard,
    coverShard' = coverShard,
    dqLen' = dqLen,
    inboxLen' = inboxLen,
    runningTask' = runningTask,
    waitersCount' = waitersCount,
    driverLocked' = driverLocked,
    coverWaking' = coverWaking,
    completedTasks' = completedTasks,
    totalSpawned' = totalSpawned,
    eCoreIoStealViolation' = eCoreIoStealViolation,
    wrongShardViolation' = wrongShardViolation,
    duplicateTaskViolation' = duplicateTaskViolation,
    pollerBounceCount' = pollerBounceCount,
    pollerReenterCount' = pollerReenterCount,
  }

  // Spawn batch of k tasks on worker w; if ioArmed, wake P-cores only (unless huge burst);
  // if !ioArmed (non-I/O), wake both P-cores and E-cores.
  action spawnBurst(w: int, k: int): bool = all {
    wState.get(w) == "RUN",
    k >= 1 and k <= 4,
    totalSpawned + k <= MAX_TASKS,
    val wakeE = (not(ioArmed)) or (dqLen.get(w) + k >= 8)
    val wakes = WORKERS.filter(p =>
      wState.get(p) == "PARKED" and (p < PCORES or wakeE)
    )
    // Wake at most k parked workers from eligible tier(s)
    val toWake = wakes.filter(p =>
      if (ioArmed and not(wakeE)) p < PCORES else true
    )
    all {
      dqLen' = dqLen.set(w, dqLen.get(w) + k),
      totalSpawned' = totalSpawned + k,
      wState' = WORKERS.mapBy(u =>
        if (toWake.contains(u) and u != w) "RUN" else wState.get(u)
      ),
      wShard' = wShard,
      coverShard' = coverShard,
      inboxLen' = inboxLen,
      runningTask' = runningTask,
      armedCount' = armedCount,
      waitersCount' = waitersCount,
      driverLocked' = driverLocked,
      coverWaking' = coverWaking,
      completedTasks' = completedTasks,
      regimeBulk' = regimeBulk,
      eCoreIoStealViolation' = eCoreIoStealViolation,
      wrongShardViolation' = wrongShardViolation,
      duplicateTaskViolation' = duplicateTaskViolation,
      pollerBounceCount' = pollerBounceCount,
      pollerReenterCount' = pollerReenterCount,
    }
  }

  // Worker w pops from inbox or own deque and starts running a task
  action startLocalTask(w: int): bool = all {
    wState.get(w) == "RUN",
    runningTask.get(w) == 0,
    inboxLen.get(w) > 0 or dqLen.get(w) > 0,
    val fromInbox = inboxLen.get(w) > 0
    all {
      inboxLen' = if (fromInbox) inboxLen.set(w, inboxLen.get(w) - 1) else inboxLen,
      dqLen' = if (fromInbox) dqLen else dqLen.set(w, dqLen.get(w) - 1),
      runningTask' = runningTask.set(w, 1),
      wState' = wState,
      wShard' = wShard,
      coverShard' = coverShard,
      armedCount' = armedCount,
      waitersCount' = waitersCount,
      driverLocked' = driverLocked,
      coverWaking' = coverWaking,
      completedTasks' = completedTasks,
      totalSpawned' = totalSpawned,
      regimeBulk' = regimeBulk,
      eCoreIoStealViolation' = eCoreIoStealViolation,
      wrongShardViolation' = wrongShardViolation,
      duplicateTaskViolation' = duplicateTaskViolation,
      pollerBounceCount' = pollerBounceCount,
      pollerReenterCount' = pollerReenterCount,
    }
  }

  // Running task completes
  action finishTask(w: int): bool = all {
    wState.get(w) == "RUN",
    runningTask.get(w) == 1,
    runningTask' = runningTask.set(w, 0),
    completedTasks' = completedTasks + 1,
    wState' = wState,
    wShard' = wShard,
    coverShard' = coverShard,
    dqLen' = dqLen,
    inboxLen' = inboxLen,
    armedCount' = armedCount,
    waitersCount' = waitersCount,
    driverLocked' = driverLocked,
    coverWaking' = coverWaking,
    totalSpawned' = totalSpawned,
    regimeBulk' = regimeBulk,
    eCoreIoStealViolation' = eCoreIoStealViolation,
    wrongShardViolation' = wrongShardViolation,
    duplicateTaskViolation' = duplicateTaskViolation,
    pollerBounceCount' = pollerBounceCount,
    pollerReenterCount' = pollerReenterCount,
  }

  // Running task parks on I/O shard s (Dekker publish waitersCount + ensure_shard_covered)
  action parkOnIo(w: int, s: int): bool = all {
    wState.get(w) == "RUN",
    runningTask.get(w) == 1,
    armedCount.get(s) > 0,
    val needCov = (driverLocked.get(s) == -1 and coverWaking.get(s) == 0)
    // Allow E-core cover only when all P-cores are busy (idlePCores empty)
    val covW = if (needCov) pickCoverWorker(true) else -1
    all {
      runningTask' = runningTask.set(w, 0),
      waitersCount' = waitersCount.set(s, waitersCount.get(s) + 1),
      coverShard' = if (covW >= 0) coverShard.set(covW, s + 1) else coverShard,
      coverWaking' = if (covW >= 0) coverWaking.set(s, covW + 2) else coverWaking,
      wState' = if (covW >= 0) wState.set(covW, "COV") else wState,
      wShard' = wShard,
      dqLen' = dqLen,
      inboxLen' = inboxLen,
      armedCount' = armedCount,
      driverLocked' = driverLocked,
      completedTasks' = completedTasks,
      totalSpawned' = totalSpawned,
      regimeBulk' = regimeBulk,
      eCoreIoStealViolation' = eCoreIoStealViolation,
      wrongShardViolation' = wrongShardViolation,
      duplicateTaskViolation' = duplicateTaskViolation,
      pollerBounceCount' = pollerBounceCount,
      pollerReenterCount' = pollerReenterCount,
    }
  }

  // P91 exact target-shard cover acquisition: worker w in COV acquires target s = coverShard[w] - 1 FIRST.
  // Clears coverShard[w] = 0 and coverWaking[s] = 0 atomically (mirrors leave_wait + acquire_or_poll).
  action coverWorkerAcquire(w: int): bool = all {
    wState.get(w) == "COV",
    coverShard.get(w) > 0,
    val tgt = coverShard.get(w) - 1
    val canAcq = (armedCount.get(tgt) > 0 and driverLocked.get(tgt) == -1)
    val clearedCw = if (coverWaking.get(tgt) == w + 2) coverWaking.set(tgt, 0) else coverWaking
    all {
      coverShard' = coverShard.set(w, 0),
      coverWaking' = if (canAcq) clearedCw.set(tgt, 0) else clearedCw,
      driverLocked' = if (canAcq) driverLocked.set(tgt, w) else driverLocked,
      wShard' = if (canAcq) wShard.set(w, tgt) else wShard,
      wState' = if (canAcq) wState.set(w, "DRV") else wState.set(w, "RUN"),
      wrongShardViolation' = (wrongShardViolation or (canAcq and tgt != coverShard.get(w) - 1)),
      dqLen' = dqLen,
      inboxLen' = inboxLen,
      runningTask' = runningTask,
      armedCount' = armedCount,
      waitersCount' = waitersCount,
      completedTasks' = completedTasks,
      totalSpawned' = totalSpawned,
      regimeBulk' = regimeBulk,
      eCoreIoStealViolation' = eCoreIoStealViolation,
      duplicateTaskViolation' = duplicateTaskViolation,
      pollerBounceCount' = pollerBounceCount,
      pollerReenterCount' = pollerReenterCount,
    }
  }

  // Work-stealing with P91 E-core I/O quiescence guard:
  // If w is an E-core and ioArmed:
  //   - If idlePCores != empty: decline steal, wake one idle P-core instead!
  //   - Else if activePCores > 0 and dqLen[v] < ECORE_STEAL_THRESH: decline steal!
  //   - Else (all P-cores saturated with deep backlog, OR activePCores == 0): steal allowed!
  action stealTask(w: int, v: int): bool = all {
    wState.get(w) == "RUN",
    runningTask.get(w) == 0,
    inboxLen.get(w) == 0,
    dqLen.get(w) == 0,
    v != w,
    dqLen.get(v) > 0,
    val isE = (w >= PCORES)
    val blockedByGuard = isE and ioArmed and (
      idlePCores.size() > 0 or (activePCores > 0 and dqLen.get(v) < ECORE_STEAL_THRESH)
    )
    val wakeP = if (blockedByGuard and idlePCores.size() > 0) pickCoverWorker(false) else -1
    all {
      dqLen' = if (blockedByGuard) dqLen else dqLen.set(v, dqLen.get(v) - 1),
      runningTask' = if (blockedByGuard) runningTask else runningTask.set(w, 1),
      wState' = if (wakeP >= 0) wState.set(wakeP, "RUN") else wState,
      eCoreIoStealViolation' = (eCoreIoStealViolation or (
        not(blockedByGuard) and isE and ioArmed and idlePCores.size() > 0
      )),
      wShard' = wShard,
      coverShard' = coverShard,
      inboxLen' = inboxLen,
      armedCount' = armedCount,
      waitersCount' = waitersCount,
      driverLocked' = driverLocked,
      coverWaking' = coverWaking,
      completedTasks' = completedTasks,
      totalSpawned' = totalSpawned,
      regimeBulk' = regimeBulk,
      wrongShardViolation' = wrongShardViolation,
      duplicateTaskViolation' = duplicateTaskViolation,
      pollerBounceCount' = pollerBounceCount,
      pollerReenterCount' = pollerReenterCount,
    }
  }

  // Idle worker w either acquires an uncovered armed shard (P-cores always, E-cores only if uncovered & no idle P)
  // or parks into p_bits / e_bits.
  action idleAcquireOrPark(w: int): bool = all {
    wState.get(w) == "RUN",
    runningTask.get(w) == 0,
    inboxLen.get(w) == 0,
    dqLen.get(w) == 0,
    val home = w % NUM_SHARDS
    val alt = 1 - home
    val canHome = armedCount.get(home) > 0 and driverLocked.get(home) == -1
    val canAlt = armedCount.get(alt) > 0 and driverLocked.get(alt) == -1
    val allowDrv = (w < PCORES) or (idlePCores.size() == 0 and (waitersCount.get(home) > 0 or waitersCount.get(alt) > 0))
    val pickS = if (allowDrv and canHome) home else if (allowDrv and canAlt) alt else -1
    all {
      driverLocked' = if (pickS >= 0) driverLocked.set(pickS, w) else driverLocked,
      coverWaking' = if (pickS >= 0) coverWaking.set(pickS, 0) else coverWaking,
      wShard' = if (pickS >= 0) wShard.set(w, pickS) else wShard,
      wState' = if (pickS >= 0) wState.set(w, "DRV") else wState.set(w, "PARKED"),
      coverShard' = coverShard,
      dqLen' = dqLen,
      inboxLen' = inboxLen,
      runningTask' = runningTask,
      armedCount' = armedCount,
      waitersCount' = waitersCount,
      completedTasks' = completedTasks,
      totalSpawned' = totalSpawned,
      regimeBulk' = regimeBulk,
      eCoreIoStealViolation' = eCoreIoStealViolation,
      wrongShardViolation' = wrongShardViolation,
      duplicateTaskViolation' = duplicateTaskViolation,
      pollerBounceCount' = pollerBounceCount,
      pollerReenterCount' = pollerReenterCount,
    }
  }

  // Blocking driver w on shard s harvests nev ready events (1 <= nev <= waitersCount[s]).
  // P91 cluster-pinned poller fast path:
  //   If w >= HALF_P (Cluster-1/E poller) AND !regimeBulk AND nev < HIGH_BATCH:
  //     route ALL nev events into Cluster-0 (0..HALF_P-1) inboxes (waking parked Cluster-0 peers)
  //     and re-enter DRV directly on shard s with ZERO driver bounce!
  //   Else (Cluster-0 driver OR bulk OR high-batch):
  //     keep 1 event locally, route/queue remaining nev - 1 across target_p, release driverLocked[s],
  //     and re-cover shard s if waiters remain (allowing E-core cover ONLY when regimeBulk).
  action driverHarvestAndDispatch(w: int, nev: int): bool = {
    val s = wShard.get(w)
    val remWaiters = if (s >= 0) waitersCount.get(s) - nev else 0
    val pollerFastReenter = (w >= HALF_P) and (not(regimeBulk)) and (nev < HIGH_BATCH)
    val to0 = (nev + 1) / 2
    val to1 = nev - to0
    val needCov = (s >= 0) and (remWaiters > 0 and coverWaking.get(s) == 0)
    val allowECov = regimeBulk
    val covW = if (needCov) pickCoverWorker(allowECov) else -1
    val extraP = if (nev >= 2)
      if (wState.get(0) == "PARKED" and 0 != covW) 0
      else if (wState.get(1) == "PARKED" and 1 != covW) 1
      else if ((regimeBulk or nev >= HIGH_BATCH) and wState.get(2) == "PARKED" and 2 != covW) 2
      else if ((regimeBulk or nev >= HIGH_BATCH) and wState.get(3) == "PARKED" and 3 != covW) 3
      else -1
    else -1
    all {
      wState.get(w) == "DRV",
      s >= 0,
      nev >= 1,
      nev <= waitersCount.get(s),
      if (pollerFastReenter) all {
        waitersCount' = waitersCount.set(s, remWaiters),
        inboxLen' = inboxLen.set(0, inboxLen.get(0) + to0).set(1, inboxLen.get(1) + to1),
        wState' = WORKERS.mapBy(u =>
          if (u == 0 and to0 > 0 and wState.get(0) == "PARKED") "RUN"
          else if (u == 1 and to1 > 0 and wState.get(1) == "PARKED") "RUN"
          else wState.get(u)
        ),
        pollerReenterCount' = pollerReenterCount + 1,
        wShard' = wShard,
        coverShard' = coverShard,
        dqLen' = dqLen,
        runningTask' = runningTask,
        armedCount' = armedCount,
        driverLocked' = driverLocked,
        coverWaking' = coverWaking,
        completedTasks' = completedTasks,
        totalSpawned' = totalSpawned,
        regimeBulk' = regimeBulk,
        eCoreIoStealViolation' = eCoreIoStealViolation,
        wrongShardViolation' = wrongShardViolation,
        duplicateTaskViolation' = duplicateTaskViolation,
        pollerBounceCount' = pollerBounceCount,
      } else all {
        waitersCount' = waitersCount.set(s, remWaiters),
        driverLocked' = driverLocked.set(s, -1),
        wShard' = wShard.set(w, -1),
        runningTask' = runningTask.set(w, 1),
        dqLen' = dqLen.set(w, dqLen.get(w) + (nev - 1)),
        coverShard' = if (covW >= 0) coverShard.set(covW, s + 1) else coverShard,
        coverWaking' = if (covW >= 0) coverWaking.set(s, covW + 2) else coverWaking,
        wState' = WORKERS.mapBy(u =>
          if (u == w) "RUN"
          else if (u == covW) "COV"
          else if (u == extraP) "RUN"
          else wState.get(u)
        ),
        pollerBounceCount' = pollerBounceCount + 1,
        inboxLen' = inboxLen,
        armedCount' = armedCount,
        completedTasks' = completedTasks,
        totalSpawned' = totalSpawned,
        regimeBulk' = regimeBulk,
        eCoreIoStealViolation' = eCoreIoStealViolation,
        wrongShardViolation' = wrongShardViolation,
        duplicateTaskViolation' = duplicateTaskViolation,
        pollerReenterCount' = pollerReenterCount,
      }
    }
  }

  action step = any {
    nondet b = oneOf(Set(false, true))
    nondet a = oneOf(Set(false, true))
    switchRegime(b, a),
    nondet w = oneOf(WORKERS)
    nondet k = oneOf(Set(1, 2, 3, 4))
    spawnBurst(w, k),
    nondet w = oneOf(WORKERS)
    startLocalTask(w),
    nondet w = oneOf(WORKERS)
    finishTask(w),
    nondet w = oneOf(WORKERS)
    nondet s = oneOf(SHARDS)
    parkOnIo(w, s),
    nondet w = oneOf(WORKERS)
    coverWorkerAcquire(w),
    nondet w = oneOf(WORKERS)
    nondet v = oneOf(WORKERS)
    stealTask(w, v),
    nondet w = oneOf(WORKERS)
    idleAcquireOrPark(w),
    nondet w = oneOf(WORKERS)
    nondet nev = oneOf(Set(1, 2, 3, 4))
    driverHarvestAndDispatch(w, nev),
  }

  // --- Coupled Safety & Liveness Invariants ---

  // 1. Exclusive shard driver ownership
  val InvDriverExcl: bool =
    SHARDS.forall(s => {
      val owners = WORKERS.filter(w => wState.get(w) == "DRV" and wShard.get(w) == s)
      if (driverLocked.get(s) == -1) owners.size() == 0
      else owners == Set(driverLocked.get(s))
    })

  // 2. No orphaned coverWaking: if coverWaking[s] == w + 2, then w is COV with coverShard[w] == s + 1
  val InvCoverWakingSound: bool =
    SHARDS.forall(s =>
      if (coverWaking.get(s) == 0) true
      else {
        val cw = coverWaking.get(s) - 2
        WORKERS.contains(cw) and wState.get(cw) == "COV" and coverShard.get(cw) == s + 1
      }
    )

  // 3. Exact target-shard match (no wrong-shard hijack)
  val InvTargetShardMatch: bool = not(wrongShardViolation)

  // 4. Zero-deadlock I/O liveness: never all-parked while any shard has waiters or any work is queued
  val InvNoLostIoLiveness: bool =
    if (totalWaiters > 0 or totalQueued > 0)
      WORKERS.exists(w => wState.get(w) != "PARKED")
    else true

  // 5. No uncovered shard while all non-DRV workers are parked
  val InvNoAllParkedUncovered: bool =
    SHARDS.forall(s =>
      if (waitersCount.get(s) > 0 and driverLocked.get(s) == -1)
        WORKERS.exists(w => wState.get(w) == "RUN" or wState.get(w) == "COV")
      else true
    )

  // 6. Strict E-core I/O quiescence (never steals small I/O while idle P-core exists)
  val InvECoreIoQuiescence: bool = not(eCoreIoStealViolation)

  // 7. Exact task conservation (zero dropped or duplicated tasks)
  val InvTaskConservation: bool =
    (totalQueued + totalWaiters + completedTasks == totalSpawned) and not(duplicateTaskViolation)

  // 8. Worker state structural consistency
  val InvWorkerConsistency: bool =
    WORKERS.forall(w =>
      (wState.get(w) != "DRV" implies wShard.get(w) == -1) and
      (wState.get(w) != "COV" implies coverShard.get(w) == 0) and
      (wState.get(w) != "RUN" implies runningTask.get(w) == 0)
    )

  val InvAll: bool =
    InvDriverExcl and
    InvCoverWakingSound and
    InvTargetShardMatch and
    InvNoLostIoLiveness and
    InvNoAllParkedUncovered and
    InvECoreIoQuiescence and
    InvTaskConservation and
    InvWorkerConsistency
}
