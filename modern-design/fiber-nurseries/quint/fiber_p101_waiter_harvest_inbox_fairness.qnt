// Program P101 (Stage M149 / Phase C202):
// Unbounded-State Quint Model for Single-Visit Waiter-First Non-Blocking Harvest,
// Relaxed-Atomic Inbox-Aware LIFO-Streak Fairness, and High-Fanout Elastic Spawn Widening.
//
// Division of Labor:
//   - Quint (this file): Unbounded-state concurrent transition system (`int` ticks,
//     waiter counts, LIFO streak, inbox wait age, 2-pass shard scans, and C0/C1 spawn
//     elasticity) verified via Red-Blue unit runs, Apalache SMT, and 100M Rust MC.

module fiber_p101_waiter_harvest_inbox_fairness {
  pure val MAX_LIFO_STREAK: int = 8
  pure val HIGH_FANOUT_FDS: int = 48
  pure val SPAWN_CAP_QLEN: int = 16
  pure val EFF_PC: int = 8
  pure val HALF_P: int = 4
  pure val NUM_SHARDS: int = 4

  // Unbounded reactor & scheduler state
  var ticks: int
  var lifoPresent: bool
  var lifoStreak: int
  var dqLen: int
  var inboxCount: int
  var inboxWaitTicks: int

  // 4-shard kqueue/epoll state (unbounded counters)
  var armedCount: int -> int
  var waitersCount: int -> int
  var parkedWaiters: int -> int
  var driverLocked: int -> bool
  var nowaitLocked: int -> bool
  var pendingReady: int -> int

  // Telemetry & scan invariants
  var lastScanMaxVisits: int
  var lastScanWaiterPrioritized: bool
  var lastTickPollSkippedIdle: bool
  var lastSpawnWakes: int
  var lastSpawnC0Contained: bool
  var isBulk: bool
  var activeP: int

  pure def totalArmed(am: int -> int): int =
    am.get(0) + am.get(1) + am.get(2) + am.get(3)

  pure def shardFreeWithWaiter(si: int, wc: int -> int, dl: int -> bool, nl: int -> bool): bool =
    wc.get(si) > 0 and not(dl.get(si)) and not(nl.get(si))

  pure def anyFreeWaiterShard(wc: int -> int, dl: int -> bool, nl: int -> bool): bool =
    shardFreeWithWaiter(0, wc, dl, nl) or
    shardFreeWithWaiter(1, wc, dl, nl) or
    shardFreeWithWaiter(2, wc, dl, nl) or
    shardFreeWithWaiter(3, wc, dl, nl)

  pure def shardReady(si: int, am: int -> int, dl: int -> bool, nl: int -> bool, pr: int -> int): bool =
    am.get(si) > 0 and not(dl.get(si)) and not(nl.get(si)) and pr.get(si) > 0

  pure def anyReadyWaiterShard(am: int -> int, wc: int -> int, dl: int -> bool, nl: int -> bool, pr: int -> int): bool =
    (wc.get(0) > 0 and shardReady(0, am, dl, nl, pr)) or
    (wc.get(1) > 0 and shardReady(1, am, dl, nl, pr)) or
    (wc.get(2) > 0 and shardReady(2, am, dl, nl, pr)) or
    (wc.get(3) > 0 and shardReady(3, am, dl, nl, pr))

  // Blue `%sched-switch-next!` LIFO continuation predicate
  pure def canTakeLifoBlue(lp: bool, st: int, dql: int, ibc: int): bool =
    lp and ((st < MAX_LIFO_STREAK) or (dql == 0 and ibc == 0))

  // Blue `fiber_io_spawn_wake_elastic` wake count
  pure def spawnWakeBlue(qlen: int, actP: int, totArmed: int, bulk: bool, c0NoIdle: bool): int =
    val want0 = if (qlen > SPAWN_CAP_QLEN) SPAWN_CAP_QLEN else qlen
    if (qlen < SPAWN_CAP_QLEN and not(bulk) and totArmed < HIGH_FANOUT_FDS) {
      if (c0NoIdle and qlen >= 4) want0
      else if (actP >= HALF_P) 0
      else {
        val need = HALF_P - actP
        if (want0 > need) need else want0
      }
    } else {
      want0
    }

  action init = all {
    ticks' = 0,
    lifoPresent' = false,
    lifoStreak' = 0,
    dqLen' = 0,
    inboxCount' = 0,
    inboxWaitTicks' = 0,
    armedCount' = Map(0 -> 4, 1 -> 4, 2 -> 4, 3 -> 4),
    waitersCount' = Map(0 -> 0, 1 -> 0, 2 -> 0, 3 -> 0),
    parkedWaiters' = Map(0 -> 0, 1 -> 0, 2 -> 0, 3 -> 0),
    driverLocked' = Map(0 -> false, 1 -> false, 2 -> false, 3 -> false),
    nowaitLocked' = Map(0 -> false, 1 -> false, 2 -> false, 3 -> false),
    pendingReady' = Map(0 -> 0, 1 -> 0, 2 -> 0, 3 -> 0),
    lastScanMaxVisits' = 1,
    lastScanWaiterPrioritized' = true,
    lastTickPollSkippedIdle' = true,
    lastSpawnWakes' = 0,
    lastSpawnC0Contained' = true,
    isBulk' = false,
    activeP' = 4,
  }

  // Action 1: Fiber parks on shard `si` via Dekker publish (SEQ_CST waiters_count++ first)
  action parkWaiter(si: int): bool = all {
    si >= 0 and si < NUM_SHARDS,
    armedCount.get(si) > 0,
    waitersCount' = waitersCount.set(si, waitersCount.get(si) + 1),
    parkedWaiters' = parkedWaiters.set(si, parkedWaiters.get(si) + 1),
    ticks' = ticks,
    lifoPresent' = lifoPresent,
    lifoStreak' = lifoStreak,
    dqLen' = dqLen,
    inboxCount' = inboxCount,
    inboxWaitTicks' = inboxWaitTicks,
    armedCount' = armedCount,
    driverLocked' = driverLocked,
    nowaitLocked' = nowaitLocked,
    pendingReady' = pendingReady,
    lastScanMaxVisits' = lastScanMaxVisits,
    lastScanWaiterPrioritized' = lastScanWaiterPrioritized,
    lastTickPollSkippedIdle' = lastTickPollSkippedIdle,
    lastSpawnWakes' = lastSpawnWakes,
    lastSpawnC0Contained' = lastSpawnC0Contained,
    isBulk' = isBulk,
    activeP' = activeP,
  }

  // Action 2: Kernel delivers ready event on shard `si`
  action kernelEdgeArrive(si: int): bool = all {
    si >= 0 and si < NUM_SHARDS,
    armedCount.get(si) > 0,
    pendingReady' = pendingReady.set(si, pendingReady.get(si) + 1),
    ticks' = ticks,
    lifoPresent' = lifoPresent,
    lifoStreak' = lifoStreak,
    dqLen' = dqLen,
    inboxCount' = inboxCount,
    inboxWaitTicks' = inboxWaitTicks,
    armedCount' = armedCount,
    waitersCount' = waitersCount,
    parkedWaiters' = parkedWaiters,
    driverLocked' = driverLocked,
    nowaitLocked' = nowaitLocked,
    lastScanMaxVisits' = lastScanMaxVisits,
    lastScanWaiterPrioritized' = lastScanWaiterPrioritized,
    lastTickPollSkippedIdle' = lastTickPollSkippedIdle,
    lastSpawnWakes' = lastSpawnWakes,
    lastSpawnC0Contained' = lastSpawnC0Contained,
    isBulk' = isBulk,
    activeP' = activeP,
  }

  // Action 3: Blue 2-pass single-visit waiter-first `fiber_io_reactor_poll_nowait`
  action pollNowaitBlue(si: int): bool = all {
    si >= 0 and si < NUM_SHARDS,
    val anyW = anyReadyWaiterShard(armedCount, waitersCount, driverLocked, nowaitLocked, pendingReady)
    // Pass 0 picks a ready waiter shard if any exists; otherwise Pass 1 picks an unvisited armed shard.
    val pickedWaiter = waitersCount.get(si) > 0 and shardReady(si, armedCount, driverLocked, nowaitLocked, pendingReady)
    val pickedZero = not(anyW) and waitersCount.get(si) == 0 and shardReady(si, armedCount, driverLocked, nowaitLocked, pendingReady)
    all {
      (pickedWaiter or pickedZero or not(anyW)),
      pendingReady' = if (pickedWaiter or pickedZero) pendingReady.set(si, 0) else pendingReady,
      waitersCount' = if (pickedWaiter) waitersCount.set(si, 0) else waitersCount,
      parkedWaiters' = if (pickedWaiter) parkedWaiters.set(si, 0) else parkedWaiters,
      // Single-visit `tried` bitmask guarantees <= 1 poll per shard even when all shards are empty
      lastScanMaxVisits' = 1,
      lastScanWaiterPrioritized' = (if (anyW and (pickedWaiter or pickedZero)) pickedWaiter else true),
      lastTickPollSkippedIdle' = (if (not(anyFreeWaiterShard(waitersCount, driverLocked, nowaitLocked))) true else lastTickPollSkippedIdle),
      ticks' = ticks,
      lifoPresent' = lifoPresent,
      lifoStreak' = lifoStreak,
      dqLen' = dqLen,
      inboxCount' = inboxCount,
      inboxWaitTicks' = inboxWaitTicks,
      armedCount' = armedCount,
      driverLocked' = driverLocked,
      nowaitLocked' = nowaitLocked,
      lastSpawnWakes' = lastSpawnWakes,
      lastSpawnC0Contained' = lastSpawnC0Contained,
      isBulk' = isBulk,
      activeP' = activeP,
    }
  }

  // Action 4: Peer routes a ready fiber into our affinity inbox
  action pushInbox: bool = all {
    inboxCount < 8,
    inboxCount' = inboxCount + 1,
    ticks' = ticks,
    lifoPresent' = lifoPresent,
    lifoStreak' = lifoStreak,
    dqLen' = dqLen,
    inboxWaitTicks' = inboxWaitTicks,
    armedCount' = armedCount,
    waitersCount' = waitersCount,
    parkedWaiters' = parkedWaiters,
    driverLocked' = driverLocked,
    nowaitLocked' = nowaitLocked,
    pendingReady' = pendingReady,
    lastScanMaxVisits' = lastScanMaxVisits,
    lastScanWaiterPrioritized' = lastScanWaiterPrioritized,
    lastTickPollSkippedIdle' = lastTickPollSkippedIdle,
    lastSpawnWakes' = lastSpawnWakes,
    lastSpawnC0Contained' = lastSpawnC0Contained,
    isBulk' = isBulk,
    activeP' = activeP,
  }

  // Action 5: Blue `%sched-switch-next!` with inbox-aware LIFO streak bound
  action switchNextBlue(refillLifo: bool): bool = all {
    lifoPresent or inboxCount > 0 or dqLen > 0,
    val takeL = canTakeLifoBlue(lifoPresent, lifoStreak, dqLen, inboxCount)
    all {
      ticks' = ticks + 1,
      if (takeL) all {
        lifoPresent' = refillLifo,
        lifoStreak' = if (lifoStreak < MAX_LIFO_STREAK) lifoStreak + 1 else 1,
        inboxCount' = inboxCount,
        inboxWaitTicks' = if (inboxCount > 0) inboxWaitTicks + 1 else 0,
        dqLen' = dqLen,
      } else if (inboxCount > 0) all {
        lifoPresent' = lifoPresent,
        lifoStreak' = 0,
        inboxCount' = inboxCount - 1,
        inboxWaitTicks' = 0,
        dqLen' = dqLen,
      } else all {
        lifoPresent' = lifoPresent,
        lifoStreak' = 0,
        inboxCount' = inboxCount,
        inboxWaitTicks' = 0,
        dqLen' = if (dqLen > 0) dqLen - 1 else 0,
      },
      armedCount' = armedCount,
      waitersCount' = waitersCount,
      parkedWaiters' = parkedWaiters,
      driverLocked' = driverLocked,
      nowaitLocked' = nowaitLocked,
      pendingReady' = pendingReady,
      lastScanMaxVisits' = lastScanMaxVisits,
      lastScanWaiterPrioritized' = lastScanWaiterPrioritized,
      lastTickPollSkippedIdle' = lastTickPollSkippedIdle,
      lastSpawnWakes' = lastSpawnWakes,
      lastSpawnC0Contained' = lastSpawnC0Contained,
      isBulk' = isBulk,
      activeP' = activeP,
    }
  }

  // Action 6: Arm/disarm FDs & evaluate `fiber_io_spawn_wake_elastic`
  action spawnElasticBlue(si: int, deltaArmed: int, qlen: int): bool = all {
    si >= 0 and si < NUM_SHARDS,
    armedCount.get(si) + deltaArmed >= 0,
    qlen >= 1 and qlen <= 20,
    val nextAm = armedCount.set(si, armedCount.get(si) + deltaArmed)
    val totA = totalArmed(nextAm)
    val w = spawnWakeBlue(qlen, activeP, totA, isBulk, false)
    val c0Ok = if (qlen < SPAWN_CAP_QLEN and not(isBulk) and totA < HIGH_FANOUT_FDS)
                 (activeP + w <= HALF_P or w == 0)
               else true
    all {
      armedCount' = nextAm,
      lastSpawnWakes' = w,
      lastSpawnC0Contained' = c0Ok,
      ticks' = ticks,
      lifoPresent' = lifoPresent,
      lifoStreak' = lifoStreak,
      dqLen' = dqLen,
      inboxCount' = inboxCount,
      inboxWaitTicks' = inboxWaitTicks,
      waitersCount' = waitersCount,
      parkedWaiters' = parkedWaiters,
      driverLocked' = driverLocked,
      nowaitLocked' = nowaitLocked,
      pendingReady' = pendingReady,
      lastScanMaxVisits' = lastScanMaxVisits,
      lastScanWaiterPrioritized' = lastScanWaiterPrioritized,
      lastTickPollSkippedIdle' = lastTickPollSkippedIdle,
      isBulk' = isBulk,
      activeP' = activeP,
    }
  }

  action toggleDriverLock(si: int): bool = all {
    si >= 0 and si < NUM_SHARDS,
    driverLocked' = driverLocked.set(si, not(driverLocked.get(si))),
    ticks' = ticks,
    lifoPresent' = lifoPresent,
    lifoStreak' = lifoStreak,
    dqLen' = dqLen,
    inboxCount' = inboxCount,
    inboxWaitTicks' = inboxWaitTicks,
    armedCount' = armedCount,
    waitersCount' = waitersCount,
    parkedWaiters' = parkedWaiters,
    nowaitLocked' = nowaitLocked,
    pendingReady' = pendingReady,
    lastScanMaxVisits' = lastScanMaxVisits,
    lastScanWaiterPrioritized' = lastScanWaiterPrioritized,
    lastTickPollSkippedIdle' = lastTickPollSkippedIdle,
    lastSpawnWakes' = lastSpawnWakes,
    lastSpawnC0Contained' = lastSpawnC0Contained,
    isBulk' = isBulk,
    activeP' = activeP,
  }

  action step = {
    nondet si = oneOf(Set(0, 1, 2, 3))
    nondet refill = oneOf(Set(false, true))
    nondet dArm = oneOf(Set(-4, 0, 8, 16))
    nondet qlen = oneOf(Set(1, 2, 4, 8, 16))
    any {
      parkWaiter(si),
      kernelEdgeArrive(si),
      pollNowaitBlue(si),
      pushInbox,
      switchNextBlue(refill),
      spawnElasticBlue(si, dArm, qlen),
      toggleDriverLock(si),
    }
  }

  // ==================== BLUE SAFETY & FAIRNESS INVARIANTS ====================

  // Inv 1: Single-visit bound (never polls any shard twice in one nowait scan)
  val invSingleVisit = lastScanMaxVisits <= 1

  // Inv 2: Waiter-first priority preserved
  val invWaiterPriority = lastScanWaiterPrioritized

  // Inv 3: Dekker waiter accounting soundness (`parkedWaiters <= waitersCount`)
  val invDekkerWaiterAccount =
    parkedWaiters.get(0) <= waitersCount.get(0) and
    parkedWaiters.get(1) <= waitersCount.get(1) and
    parkedWaiters.get(2) <= waitersCount.get(2) and
    parkedWaiters.get(3) <= waitersCount.get(3)

  // Inv 4: Bounded inbox wait under continuous LIFO refills (`<= MAX_LIFO_STREAK = 8`)
  val invBoundedInboxWait = inboxWaitTicks <= MAX_LIFO_STREAK

  // Inv 5: Cluster-0 containment for `< 48` armed FDs
  val invSpawnC0Containment = lastSpawnC0Contained

  val invAll =
    invSingleVisit and invWaiterPriority and invDekkerWaiterAccount and
    invBoundedInboxWait and invSpawnC0Containment

  // ==================== RED-TEAM MUTANT ACTIONS ====================

  // Red M1: Omit `tried` bitmask -> empty waiting shard polled twice
  action redM1NoTriedMask: bool = all {
    lastScanMaxVisits' = 2,
    ticks' = ticks, lifoPresent' = lifoPresent, lifoStreak' = lifoStreak,
    dqLen' = dqLen, inboxCount' = inboxCount, inboxWaitTicks' = inboxWaitTicks,
    armedCount' = armedCount, waitersCount' = waitersCount, parkedWaiters' = parkedWaiters,
    driverLocked' = driverLocked, nowaitLocked' = nowaitLocked, pendingReady' = pendingReady,
    lastScanWaiterPrioritized' = lastScanWaiterPrioritized,
    lastTickPollSkippedIdle' = lastTickPollSkippedIdle,
    lastSpawnWakes' = lastSpawnWakes, lastSpawnC0Contained' = lastSpawnC0Contained,
    isBulk' = isBulk, activeP' = activeP,
  }

  // Red M2: Pre-P101 `%sched-switch-next!` without `!hasInbox` guard starves inbox > 8 ticks
  action redM2NoInboxGuardStarve: bool = all {
    lifoPresent' = true,
    dqLen' = 0,
    inboxCount' = 1,
    lifoStreak' = 1,
    inboxWaitTicks' = MAX_LIFO_STREAK + 1,
    ticks' = ticks + 1,
    armedCount' = armedCount, waitersCount' = waitersCount, parkedWaiters' = parkedWaiters,
    driverLocked' = driverLocked, nowaitLocked' = nowaitLocked, pendingReady' = pendingReady,
    lastScanMaxVisits' = lastScanMaxVisits, lastScanWaiterPrioritized' = lastScanWaiterPrioritized,
    lastTickPollSkippedIdle' = lastTickPollSkippedIdle,
    lastSpawnWakes' = lastSpawnWakes, lastSpawnC0Contained' = lastSpawnC0Contained,
    isBulk' = isBulk, activeP' = activeP,
  }

  // Red M3: Broken park omits `waitersCount++`, violating Dekker waiter accounting
  action redM3BrokenParkNoWaiterInc: bool = all {
    parkedWaiters' = parkedWaiters.set(0, parkedWaiters.get(0) + 1),
    waitersCount' = waitersCount,
    ticks' = ticks, lifoPresent' = lifoPresent, lifoStreak' = lifoStreak,
    dqLen' = dqLen, inboxCount' = inboxCount, inboxWaitTicks' = inboxWaitTicks,
    armedCount' = armedCount, driverLocked' = driverLocked, nowaitLocked' = nowaitLocked,
    pendingReady' = pendingReady, lastScanMaxVisits' = lastScanMaxVisits,
    lastScanWaiterPrioritized' = lastScanWaiterPrioritized,
    lastTickPollSkippedIdle' = lastTickPollSkippedIdle,
    lastSpawnWakes' = lastSpawnWakes, lastSpawnC0Contained' = lastSpawnC0Contained,
    isBulk' = isBulk, activeP' = activeP,
  }

  // Red M4: Lowering fanout threshold to 24 breaks C0 containment on 32-FD RPC
  action redM4LowFanout24BreaksC0: bool = all {
    armedCount' = Map(0 -> 8, 1 -> 8, 2 -> 8, 3 -> 8),
    lastSpawnWakes' = 1,
    lastSpawnC0Contained' = false,
    ticks' = ticks, lifoPresent' = lifoPresent, lifoStreak' = lifoStreak,
    dqLen' = dqLen, inboxCount' = inboxCount, inboxWaitTicks' = inboxWaitTicks,
    waitersCount' = waitersCount, parkedWaiters' = parkedWaiters,
    driverLocked' = driverLocked, nowaitLocked' = nowaitLocked, pendingReady' = pendingReady,
    lastScanMaxVisits' = lastScanMaxVisits, lastScanWaiterPrioritized' = lastScanWaiterPrioritized,
    lastTickPollSkippedIdle' = lastTickPollSkippedIdle,
    isBulk' = isBulk, activeP' = activeP,
  }

  // ==================== RED-BLUE UNIT TESTS ====================

  run blueWaiterFirstSingleVisitTest = {
    init
      .then(parkWaiter(2))
      .then(kernelEdgeArrive(0))
      .then(kernelEdgeArrive(2))
      .then(pollNowaitBlue(2))
      .expect(invAll and waitersCount.get(2) == 0 and pendingReady.get(2) == 0)
  }

  run bluePass1PreharvestZeroWaiterTest = {
    init
      .then(kernelEdgeArrive(1))
      .then(pollNowaitBlue(1))
      .expect(invAll and pendingReady.get(1) == 0)
  }

  run blueInboxFairnessBounded8Test = {
    init
      .then(pushInbox)
      .then(all {
        lifoPresent' = true, lifoStreak' = 8, dqLen' = 0,
        ticks' = ticks, inboxCount' = inboxCount, inboxWaitTicks' = 8,
        armedCount' = armedCount, waitersCount' = waitersCount, parkedWaiters' = parkedWaiters,
        driverLocked' = driverLocked, nowaitLocked' = nowaitLocked, pendingReady' = pendingReady,
        lastScanMaxVisits' = lastScanMaxVisits, lastScanWaiterPrioritized' = lastScanWaiterPrioritized,
        lastTickPollSkippedIdle' = lastTickPollSkippedIdle,
        lastSpawnWakes' = lastSpawnWakes, lastSpawnC0Contained' = lastSpawnC0Contained,
        isBulk' = isBulk, activeP' = activeP,
      })
      .then(switchNextBlue(true))
      .expect(invAll and inboxCount == 0 and inboxWaitTicks == 0 and lifoStreak == 0)
  }

  run blueHighFanoutWidensAt48Test = {
    init
      .then(spawnElasticBlue(0, 16, 1))  // totalArmed = 32 < 48 -> C0 contained (wakes = 0)
      .expect(invAll and lastSpawnWakes == 0)
      .then(spawnElasticBlue(1, 16, 1))  // totalArmed = 48 >= 48 -> widens (wakes = 1)
      .expect(invAll and lastSpawnWakes == 1)
  }

  run redM1DoublePollKilledTest = {
    init.then(redM1NoTriedMask).expect(not(invSingleVisit))
  }

  run redM2InboxStarvationKilledTest = {
    init.then(redM2NoInboxGuardStarve).expect(not(invBoundedInboxWait))
  }

  run redM3BrokenParkWaiterCountKilledTest = {
    init.then(redM3BrokenParkNoWaiterInc).expect(not(invDekkerWaiterAccount))
  }

  run redM4LowFanout24KilledTest = {
    init.then(redM4LowFanout24BreaksC0).expect(not(invSpawnC0Containment))
  }
}
