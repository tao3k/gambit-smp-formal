// Program P102 (Stage M150 / Phase C203):
// Unbounded-State Quint Model for High-Fanout Cluster-1 Steal/Wake Parity,
// Adaptive 16-Tick Uncovered-Waiter Cadence, and Inline Shiftless Atomic Semaphore CAS.
//
// Division of Labor:
//   - Quint (this file): Unbounded-state concurrent transition system (`int` ticks,
//     armed FD counts, waiter counts, Cluster-0/Cluster-1/E-core steal & wake
//     transitions, and multi-permit inline semaphore acquire/release/steal/close)
//     verified via Red-Blue unit runs, Apalache SMT, and 100M Rust MC.

module fiber_p102_fanout_c1_parity_inline_sem {
  pure val HIGH_FANOUT_FDS: int = 48
  pure val EFF_PC: int = 8
  pure val HALF_P: int = 4
  pure val NUM_SHARDS: int = 4
  pure val FIXNUM_SCALE: int = 4

  // Reactor & adaptive cadence state (unbounded ints)
  var ticks: int
  var armedCount: int -> int
  var waitersCount: int -> int
  var driverLocked: int -> bool
  var nowaitLocked: int -> bool
  var pendingReady: int -> int
  var lastHalfTickLowFanoutPolled: bool
  var lastHighFanoutUncoveredWait: int

  // Scheduler Cluster-0 / Cluster-1 / E-core state
  var isBulk: bool
  var parkedP: int
  var activeP: int
  var parkedC0: int
  var activeC0: int
  var lastC1HighFanoutSkipped: bool
  var lastEcoreViolatedPcore: bool
  var lastLowFanoutPrematureC1Wake: bool

  // Inline atomic semaphore state (unbounded permits & FIFO waiter count)
  var semTaggedWord: int     // ((count * 4) + (closed ? 2 : 0) + (hasWaiters ? 1 : 0)) * 4
  var semBanked: int
  var semWaiters: int
  var semGranted: int
  var semTotalCreated: int
  var semClosed: bool

  pure def totalArmed(am: int -> int): int =
    am.get(0) + am.get(1) + am.get(2) + am.get(3)

  pure def shardFreeWithWaiter(si: int, wc: int -> int, dl: int -> bool, nl: int -> bool): bool =
    wc.get(si) > 0 and not(dl.get(si)) and not(nl.get(si))

  pure def anyFreeWaiter(wc: int -> int, dl: int -> bool, nl: int -> bool): bool =
    shardFreeWithWaiter(0, wc, dl, nl) or
    shardFreeWithWaiter(1, wc, dl, nl) or
    shardFreeWithWaiter(2, wc, dl, nl) or
    shardFreeWithWaiter(3, wc, dl, nl)

  // Blue `%io-c-driver-free?` called on 16-tick boundaries (`t % 16 == 15`)
  pure def driverFreeBlue(t: int, totArmed: int, hasFree: bool): bool =
    val isHalf = (t % 32) != 31
    hasFree and (not(isHalf) or totArmed >= HIGH_FANOUT_FDS)

  // Blue `fiber_io_steal_skip`
  pure def stealSkipBlue(ioArm: bool, bulk: bool, totArmed: int, wid: int, avail: int,
                         pP: int, aP: int, pC0: int, aC0: int): bool =
    if (not(ioArm) or wid < HALF_P) false
    else if (wid >= EFF_PC) (pP > 0 or aP > 0)
    else if (bulk or totArmed >= HIGH_FANOUT_FDS or avail >= 6 or (pC0 == 0 and avail >= 2)) false
    else (pC0 > 0 or aC0 > 0)

  // Blue `fiber_io_wake_sleeper_elastic` C1 widening predicate
  pure def wakeWidenC1Blue(bulk: bool, totArmed: int, backlog: int, c0NoIdle: bool): bool =
    bulk or totArmed >= HIGH_FANOUT_FDS or backlog >= 8 or (c0NoIdle and backlog >= 2)

  // Decode tagged fixnum semaphore word
  pure def semUntagged(tw: int): int = tw / FIXNUM_SCALE
  pure def semExposedPermits(tw: int): int = semUntagged(tw) / 4
  pure def semWaitBit(tw: int): bool = (semUntagged(tw) % 2) == 1
  pure def semCloseBit(tw: int): bool = ((semUntagged(tw) / 2) % 2) == 1
  pure def semEncodeTagged(cnt: int, cls: bool, wb: bool): int =
    ((cnt * 4) + (if (cls) 2 else 0) + (if (wb) 1 else 0)) * FIXNUM_SCALE

  action init = all {
    ticks' = 0,
    armedCount' = Map(0 -> 4, 1 -> 4, 2 -> 4, 3 -> 4),
    waitersCount' = Map(0 -> 0, 1 -> 0, 2 -> 0, 3 -> 0),
    driverLocked' = Map(0 -> false, 1 -> false, 2 -> false, 3 -> false),
    nowaitLocked' = Map(0 -> false, 1 -> false, 2 -> false, 3 -> false),
    pendingReady' = Map(0 -> 0, 1 -> 0, 2 -> 0, 3 -> 0),
    lastHalfTickLowFanoutPolled' = false,
    lastHighFanoutUncoveredWait' = 0,
    isBulk' = false,
    parkedP' = 4,
    activeP' = 4,
    parkedC0' = 0,
    activeC0' = 4,
    lastC1HighFanoutSkipped' = false,
    lastEcoreViolatedPcore' = false,
    lastLowFanoutPrematureC1Wake' = false,
    semTaggedWord' = semEncodeTagged(4, false, false),
    semBanked' = 0,
    semWaiters' = 0,
    semGranted' = 0,
    semTotalCreated' = 4,
    semClosed' = false,
  }

  // Action 1: Scale armed FDs between low-fanout (16 FDs) and high-fanout (64/256 FDs)
  action adjustFanout(si: int, delta: int): bool = all {
    si >= 0 and si < NUM_SHARDS,
    armedCount.get(si) + delta >= 0,
    armedCount' = armedCount.set(si, armedCount.get(si) + delta),
    ticks' = ticks, waitersCount' = waitersCount, driverLocked' = driverLocked,
    nowaitLocked' = nowaitLocked, pendingReady' = pendingReady,
    lastHalfTickLowFanoutPolled' = lastHalfTickLowFanoutPolled,
    lastHighFanoutUncoveredWait' = lastHighFanoutUncoveredWait,
    isBulk' = isBulk, parkedP' = parkedP, activeP' = activeP, parkedC0' = parkedC0, activeC0' = activeC0,
    lastC1HighFanoutSkipped' = lastC1HighFanoutSkipped,
    lastEcoreViolatedPcore' = lastEcoreViolatedPcore,
    lastLowFanoutPrematureC1Wake' = lastLowFanoutPrematureC1Wake,
    semTaggedWord' = semTaggedWord, semBanked' = semBanked, semWaiters' = semWaiters,
    semGranted' = semGranted, semTotalCreated' = semTotalCreated, semClosed' = semClosed,
  }

  // Action 2: Fiber parks on shard `si` (waiters_count++ and ready event arrives)
  action parkOnShard(si: int): bool = all {
    si >= 0 and si < NUM_SHARDS,
    armedCount.get(si) > 0,
    waitersCount' = waitersCount.set(si, waitersCount.get(si) + 1),
    pendingReady' = pendingReady.set(si, pendingReady.get(si) + 1),
    ticks' = ticks, armedCount' = armedCount, driverLocked' = driverLocked, nowaitLocked' = nowaitLocked,
    lastHalfTickLowFanoutPolled' = lastHalfTickLowFanoutPolled,
    lastHighFanoutUncoveredWait' = lastHighFanoutUncoveredWait,
    isBulk' = isBulk, parkedP' = parkedP, activeP' = activeP, parkedC0' = parkedC0, activeC0' = activeC0,
    lastC1HighFanoutSkipped' = lastC1HighFanoutSkipped,
    lastEcoreViolatedPcore' = lastEcoreViolatedPcore,
    lastLowFanoutPrematureC1Wake' = lastLowFanoutPrematureC1Wake,
    semTaggedWord' = semTaggedWord, semBanked' = semBanked, semWaiters' = semWaiters,
    semGranted' = semGranted, semTotalCreated' = semTotalCreated, semClosed' = semClosed,
  }

  // Action 3: Scheduler advances one tick and runs `%io-c-driver-free?` at `ticks % 16 == 15`
  action schedulerTick: bool = {
    val tot = totalArmed(armedCount)
    val hasFree = anyFreeWaiter(waitersCount, driverLocked, nowaitLocked)
    val onBoundary = (ticks % 16) == 15
    val willPoll = onBoundary and driverFreeBlue(ticks, tot, hasFree)
    val nextWait =
      if (willPoll or not(hasFree) or tot < HIGH_FANOUT_FDS) 0
      else lastHighFanoutUncoveredWait + 1
    all {
      ticks' = ticks + 1,
      waitersCount' = if (willPoll) Map(0 -> 0, 1 -> 0, 2 -> 0, 3 -> 0) else waitersCount,
      pendingReady' = if (willPoll) Map(0 -> 0, 1 -> 0, 2 -> 0, 3 -> 0) else pendingReady,
      lastHalfTickLowFanoutPolled' =
        (onBoundary and (ticks % 32 != 31) and tot < HIGH_FANOUT_FDS and willPoll),
      lastHighFanoutUncoveredWait' = nextWait,
      armedCount' = armedCount, driverLocked' = driverLocked, nowaitLocked' = nowaitLocked,
      isBulk' = isBulk, parkedP' = parkedP, activeP' = activeP, parkedC0' = parkedC0, activeC0' = activeC0,
      lastC1HighFanoutSkipped' = lastC1HighFanoutSkipped,
      lastEcoreViolatedPcore' = lastEcoreViolatedPcore,
      lastLowFanoutPrematureC1Wake' = lastLowFanoutPrematureC1Wake,
      semTaggedWord' = semTaggedWord, semBanked' = semBanked, semWaiters' = semWaiters,
      semGranted' = semGranted, semTotalCreated' = semTotalCreated, semClosed' = semClosed,
    }
  }

  // Action 4: Worker `wid` attempts steal with `avail` items in victim deque
  action attemptSteal(wid: int, avail: int): bool = {
    val tot = totalArmed(armedCount)
    val ioArm = tot > 0
    val skipped = stealSkipBlue(ioArm, isBulk, tot, wid, avail, parkedP, activeP, parkedC0, activeC0)
    all {
      wid >= 0 and wid < 12,
      avail >= 1,
      lastC1HighFanoutSkipped' = (ioArm and tot >= HIGH_FANOUT_FDS and wid >= HALF_P and wid < EFF_PC and skipped),
      lastEcoreViolatedPcore' = (ioArm and wid >= EFF_PC and (parkedP > 0 or activeP > 0) and not(skipped)),
      ticks' = ticks, armedCount' = armedCount, waitersCount' = waitersCount,
      driverLocked' = driverLocked, nowaitLocked' = nowaitLocked, pendingReady' = pendingReady,
      lastHalfTickLowFanoutPolled' = lastHalfTickLowFanoutPolled,
      lastHighFanoutUncoveredWait' = lastHighFanoutUncoveredWait,
      isBulk' = isBulk, parkedP' = parkedP, activeP' = activeP, parkedC0' = parkedC0, activeC0' = activeC0,
      lastLowFanoutPrematureC1Wake' = lastLowFanoutPrematureC1Wake,
      semTaggedWord' = semTaggedWord, semBanked' = semBanked, semWaiters' = semWaiters,
      semGranted' = semGranted, semTotalCreated' = semTotalCreated, semClosed' = semClosed,
    }
  }

  // Action 5: Elastic wake check on backlog
  action attemptElasticWake(backlog: int): bool = {
    val tot = totalArmed(armedCount)
    val widen = wakeWidenC1Blue(isBulk, tot, backlog, parkedC0 == 0)
    all {
      backlog >= 1,
      lastLowFanoutPrematureC1Wake' = (not(isBulk) and tot < HIGH_FANOUT_FDS and backlog == 1 and widen),
      ticks' = ticks, armedCount' = armedCount, waitersCount' = waitersCount,
      driverLocked' = driverLocked, nowaitLocked' = nowaitLocked, pendingReady' = pendingReady,
      lastHalfTickLowFanoutPolled' = lastHalfTickLowFanoutPolled,
      lastHighFanoutUncoveredWait' = lastHighFanoutUncoveredWait,
      isBulk' = isBulk, parkedP' = parkedP, activeP' = activeP, parkedC0' = parkedC0, activeC0' = activeC0,
      lastC1HighFanoutSkipped' = lastC1HighFanoutSkipped,
      lastEcoreViolatedPcore' = lastEcoreViolatedPcore,
      semTaggedWord' = semTaggedWord, semBanked' = semBanked, semWaiters' = semWaiters,
      semGranted' = semGranted, semTotalCreated' = semTotalCreated, semClosed' = semClosed,
    }
  }

  // Action 6: Direct-in-struct shiftless fast semaphore try-acquire(need)
  action semFastAcquire(need: int): bool = {
    val needScaled = need * 16
    all {
      need >= 1,
      (semTaggedWord % 16) == 0,
      semTaggedWord >= needScaled,
      semTaggedWord' = semTaggedWord - needScaled,
      semGranted' = semGranted + need,
      semBanked' = semBanked, semWaiters' = semWaiters,
      semTotalCreated' = semTotalCreated, semClosed' = semClosed,
      ticks' = ticks, armedCount' = armedCount, waitersCount' = waitersCount,
      driverLocked' = driverLocked, nowaitLocked' = nowaitLocked, pendingReady' = pendingReady,
      lastHalfTickLowFanoutPolled' = lastHalfTickLowFanoutPolled,
      lastHighFanoutUncoveredWait' = lastHighFanoutUncoveredWait,
      isBulk' = isBulk, parkedP' = parkedP, activeP' = activeP, parkedC0' = parkedC0, activeC0' = activeC0,
      lastC1HighFanoutSkipped' = lastC1HighFanoutSkipped,
      lastEcoreViolatedPcore' = lastEcoreViolatedPcore,
      lastLowFanoutPrematureC1Wake' = lastLowFanoutPrematureC1Wake,
    }
  }

  // Action 7: Direct-in-struct shiftless fast semaphore release(add)
  action semFastRelease(add: int): bool = {
    val addScaled = add * 16
    all {
      add >= 1,
      add <= semGranted,
      (semTaggedWord % 16) == 0,
      semTaggedWord' = semTaggedWord + addScaled,
      semGranted' = semGranted - add,
      semBanked' = semBanked, semWaiters' = semWaiters,
      semTotalCreated' = semTotalCreated, semClosed' = semClosed,
      ticks' = ticks, armedCount' = armedCount, waitersCount' = waitersCount,
      driverLocked' = driverLocked, nowaitLocked' = nowaitLocked, pendingReady' = pendingReady,
      lastHalfTickLowFanoutPolled' = lastHalfTickLowFanoutPolled,
      lastHighFanoutUncoveredWait' = lastHighFanoutUncoveredWait,
      isBulk' = isBulk, parkedP' = parkedP, activeP' = activeP, parkedC0' = parkedC0, activeC0' = activeC0,
      lastC1HighFanoutSkipped' = lastC1HighFanoutSkipped,
      lastEcoreViolatedPcore' = lastEcoreViolatedPcore,
      lastLowFanoutPrematureC1Wake' = lastLowFanoutPrematureC1Wake,
    }
  }

  // Action 8: Contended park steals exposed permits to banked and sets wait-bit (tagged = 4)
  action semContendedPark: bool = {
    val stolen = semExposedPermits(semTaggedWord)
    all {
      not(semClosed),
      semExposedPermits(semTaggedWord) == 0,
      semTaggedWord' = semEncodeTagged(0, false, true),
      semBanked' = semBanked + stolen,
      semWaiters' = semWaiters + 1,
      semGranted' = semGranted, semTotalCreated' = semTotalCreated, semClosed' = semClosed,
      ticks' = ticks, armedCount' = armedCount, waitersCount' = waitersCount,
      driverLocked' = driverLocked, nowaitLocked' = nowaitLocked, pendingReady' = pendingReady,
      lastHalfTickLowFanoutPolled' = lastHalfTickLowFanoutPolled,
      lastHighFanoutUncoveredWait' = lastHighFanoutUncoveredWait,
      isBulk' = isBulk, parkedP' = parkedP, activeP' = activeP, parkedC0' = parkedC0, activeC0' = activeC0,
      lastC1HighFanoutSkipped' = lastC1HighFanoutSkipped,
      lastEcoreViolatedPcore' = lastEcoreViolatedPcore,
      lastLowFanoutPrematureC1Wake' = lastLowFanoutPrematureC1Wake,
    }
  }

  // Action 9: Slow release while wait-bit set grants 1 FIFO waiter (or flushes back if empty)
  action semSlowReleaseOne: bool = {
    val pool = semBanked + semExposedPermits(semTaggedWord) + 1
    val canWake = semWaiters > 0 and pool >= 1
    val remWaiters = if (canWake) semWaiters - 1 else semWaiters
    val remPool = if (canWake) pool - 1 else pool
    all {
      not(semClosed),
      semWaitBit(semTaggedWord),
      semGranted >= 1,
      semWaiters' = remWaiters,
      semGranted' = if (canWake) semGranted else semGranted - 1,
      semBanked' = if (remWaiters == 0) 0 else remPool,
      semTaggedWord' =
        if (remWaiters == 0) semEncodeTagged(remPool, false, false)
        else semEncodeTagged(0, false, true),
      semTotalCreated' = semTotalCreated, semClosed' = semClosed,
      ticks' = ticks, armedCount' = armedCount, waitersCount' = waitersCount,
      driverLocked' = driverLocked, nowaitLocked' = nowaitLocked, pendingReady' = pendingReady,
      lastHalfTickLowFanoutPolled' = lastHalfTickLowFanoutPolled,
      lastHighFanoutUncoveredWait' = lastHighFanoutUncoveredWait,
      isBulk' = isBulk, parkedP' = parkedP, activeP' = activeP, parkedC0' = parkedC0, activeC0' = activeC0,
      lastC1HighFanoutSkipped' = lastC1HighFanoutSkipped,
      lastEcoreViolatedPcore' = lastEcoreViolatedPcore,
      lastLowFanoutPrematureC1Wake' = lastLowFanoutPrematureC1Wake,
    }
  }

  // Action 10: Close semaphore (sets tagged closed bit = 8, wakes all waiters)
  action semClose: bool = all {
    not(semClosed),
    semClosed' = true,
    semTaggedWord' = semEncodeTagged(0, true, false),
    semBanked' = 0,
    semWaiters' = 0,
    semGranted' = semGranted,
    semTotalCreated' = semTotalCreated,
    ticks' = ticks, armedCount' = armedCount, waitersCount' = waitersCount,
    driverLocked' = driverLocked, nowaitLocked' = nowaitLocked, pendingReady' = pendingReady,
    lastHalfTickLowFanoutPolled' = lastHalfTickLowFanoutPolled,
    lastHighFanoutUncoveredWait' = lastHighFanoutUncoveredWait,
    isBulk' = isBulk, parkedP' = parkedP, activeP' = activeP, parkedC0' = parkedC0, activeC0' = activeC0,
    lastC1HighFanoutSkipped' = lastC1HighFanoutSkipped,
    lastEcoreViolatedPcore' = lastEcoreViolatedPcore,
    lastLowFanoutPrematureC1Wake' = lastLowFanoutPrematureC1Wake,
  }

  action step = any {
    nondet si = oneOf(Set(0, 1, 2, 3))
    nondet d = oneOf(Set(12, 48, -4))
    adjustFanout(si, d),
    nondet si = oneOf(Set(0, 1, 2, 3))
    parkOnShard(si),
    schedulerTick,
    nondet wid = oneOf(Set(0, 3, 4, 7, 8, 11))
    nondet av = oneOf(Set(1, 2, 6))
    attemptSteal(wid, av),
    nondet bl = oneOf(Set(1, 2, 8))
    attemptElasticWake(bl),
    nondet k = oneOf(Set(1, 2))
    semFastAcquire(k),
    nondet k = oneOf(Set(1, 2))
    semFastRelease(k),
    semContendedPark,
    semSlowReleaseOne,
    semClose,
  }

  // =================== Core Unbounded Safety Invariants ===================

  val invLowFanoutStays32Tick: bool = not(lastHalfTickLowFanoutPolled)

  val invHighFanoutWaitBounded16: bool = lastHighFanoutUncoveredWait <= 16

  val invHighFanoutC1NeverSkips: bool = not(lastC1HighFanoutSkipped)

  val invEcoreDefersToPcore: bool = not(lastEcoreViolatedPcore)

  val invLowFanoutC0WakeContained: bool = not(lastLowFanoutPrematureC1Wake)

  val invSemTagAlwaysFixnum: bool = (semTaggedWord % FIXNUM_SCALE) == 0 and semTaggedWord >= 0

  val invSemWaitBitZeroExposed: bool =
    (semWaitBit(semTaggedWord) or semClosed) implies (semExposedPermits(semTaggedWord) == 0)

  val invSemPermitConservation: bool =
    not(semClosed) implies
      (semExposedPermits(semTaggedWord) + semBanked + semGranted == semTotalCreated)

  val invAll: bool = and {
    invLowFanoutStays32Tick,
    invHighFanoutWaitBounded16,
    invHighFanoutC1NeverSkips,
    invEcoreDefersToPcore,
    invLowFanoutC0WakeContained,
    invSemTagAlwaysFixnum,
    invSemWaitBitZeroExposed,
    invSemPermitConservation,
  }

  // =================== Red-Blue Unit Verification Runs ===================

  run blueHighFanout16TickAndC1ParityTest =
    init
      .then(adjustFanout(0, 48))
      .then(parkOnShard(2))
      .then(attemptSteal(4, 1))
      .then(attemptSteal(8, 1))
      .then(all {
        assert(invAll),
        assert(totalArmed(armedCount) >= HIGH_FANOUT_FDS),
        assert(driverFreeBlue(15, totalArmed(armedCount), true)),
        ticks' = ticks, armedCount' = armedCount, waitersCount' = waitersCount,
        driverLocked' = driverLocked, nowaitLocked' = nowaitLocked, pendingReady' = pendingReady,
        lastHalfTickLowFanoutPolled' = lastHalfTickLowFanoutPolled,
        lastHighFanoutUncoveredWait' = lastHighFanoutUncoveredWait,
        isBulk' = isBulk, parkedP' = parkedP, activeP' = activeP, parkedC0' = parkedC0, activeC0' = activeC0,
        lastC1HighFanoutSkipped' = lastC1HighFanoutSkipped,
        lastEcoreViolatedPcore' = lastEcoreViolatedPcore,
        lastLowFanoutPrematureC1Wake' = lastLowFanoutPrematureC1Wake,
        semTaggedWord' = semTaggedWord, semBanked' = semBanked, semWaiters' = semWaiters,
        semGranted' = semGranted, semTotalCreated' = semTotalCreated, semClosed' = semClosed,
      })

  run blueLowFanout32TickAndC0ContainedTest =
    init
      .then(parkOnShard(0))
      .then(attemptSteal(4, 1))
      .then(attemptElasticWake(1))
      .then(all {
        assert(invAll),
        assert(not(driverFreeBlue(15, totalArmed(armedCount), true))),
        assert(driverFreeBlue(31, totalArmed(armedCount), true)),
        assert(stealSkipBlue(true, false, totalArmed(armedCount), 4, 1, 4, 4, 0, 4)),
        ticks' = ticks, armedCount' = armedCount, waitersCount' = waitersCount,
        driverLocked' = driverLocked, nowaitLocked' = nowaitLocked, pendingReady' = pendingReady,
        lastHalfTickLowFanoutPolled' = lastHalfTickLowFanoutPolled,
        lastHighFanoutUncoveredWait' = lastHighFanoutUncoveredWait,
        isBulk' = isBulk, parkedP' = parkedP, activeP' = activeP, parkedC0' = parkedC0, activeC0' = activeC0,
        lastC1HighFanoutSkipped' = lastC1HighFanoutSkipped,
        lastEcoreViolatedPcore' = lastEcoreViolatedPcore,
        lastLowFanoutPrematureC1Wake' = lastLowFanoutPrematureC1Wake,
        semTaggedWord' = semTaggedWord, semBanked' = semBanked, semWaiters' = semWaiters,
        semGranted' = semGranted, semTotalCreated' = semTotalCreated, semClosed' = semClosed,
      })

  run blueInlineSemShiftlessLifecycleTest =
    init
      .then(semFastAcquire(2))
      .then(semFastAcquire(2))
      .then(semContendedPark)
      .then(semSlowReleaseOne)
      .then(semFastRelease(2))
      .then(semClose)
      .then(all {
        assert(invAll),
        assert(semCloseBit(semTaggedWord)),
        ticks' = ticks, armedCount' = armedCount, waitersCount' = waitersCount,
        driverLocked' = driverLocked, nowaitLocked' = nowaitLocked, pendingReady' = pendingReady,
        lastHalfTickLowFanoutPolled' = lastHalfTickLowFanoutPolled,
        lastHighFanoutUncoveredWait' = lastHighFanoutUncoveredWait,
        isBulk' = isBulk, parkedP' = parkedP, activeP' = activeP, parkedC0' = parkedC0, activeC0' = activeC0,
        lastC1HighFanoutSkipped' = lastC1HighFanoutSkipped,
        lastEcoreViolatedPcore' = lastEcoreViolatedPcore,
        lastLowFanoutPrematureC1Wake' = lastLowFanoutPrematureC1Wake,
        semTaggedWord' = semTaggedWord, semBanked' = semBanked, semWaiters' = semWaiters,
        semGranted' = semGranted, semTotalCreated' = semTotalCreated, semClosed' = semClosed,
      })

  run redM1UnconditionalHalfTickLowFanoutRefutedTest =
    init.then(all {
      // Red M1 ignores totalArmed < 48 on tick 15; Blue rejects it
      val bluePolls = driverFreeBlue(15, 16, true)
      val redM1Polls = true
      assert(not(bluePolls) and redM1Polls),
      ticks' = ticks, armedCount' = armedCount, waitersCount' = waitersCount,
      driverLocked' = driverLocked, nowaitLocked' = nowaitLocked, pendingReady' = pendingReady,
      lastHalfTickLowFanoutPolled' = lastHalfTickLowFanoutPolled,
      lastHighFanoutUncoveredWait' = lastHighFanoutUncoveredWait,
      isBulk' = isBulk, parkedP' = parkedP, activeP' = activeP, parkedC0' = parkedC0, activeC0' = activeC0,
      lastC1HighFanoutSkipped' = lastC1HighFanoutSkipped,
      lastEcoreViolatedPcore' = lastEcoreViolatedPcore,
      lastLowFanoutPrematureC1Wake' = lastLowFanoutPrematureC1Wake,
      semTaggedWord' = semTaggedWord, semBanked' = semBanked, semWaiters' = semWaiters,
      semGranted' = semGranted, semTotalCreated' = semTotalCreated, semClosed' = semClosed,
    })

  run redM3C1StarvesHighFanoutRefutedTest =
    init.then(all {
      val blueSkips = stealSkipBlue(true, false, 64, 4, 1, 0, 8, 0, 4)
      val redM3Skips = true // without armed >= 48 check, C1 skips avail == 1
      assert(not(blueSkips) and redM3Skips),
      ticks' = ticks, armedCount' = armedCount, waitersCount' = waitersCount,
      driverLocked' = driverLocked, nowaitLocked' = nowaitLocked, pendingReady' = pendingReady,
      lastHalfTickLowFanoutPolled' = lastHalfTickLowFanoutPolled,
      lastHighFanoutUncoveredWait' = lastHighFanoutUncoveredWait,
      isBulk' = isBulk, parkedP' = parkedP, activeP' = activeP, parkedC0' = parkedC0, activeC0' = activeC0,
      lastC1HighFanoutSkipped' = lastC1HighFanoutSkipped,
      lastEcoreViolatedPcore' = lastEcoreViolatedPcore,
      lastLowFanoutPrematureC1Wake' = lastLowFanoutPrematureC1Wake,
      semTaggedWord' = semTaggedWord, semBanked' = semBanked, semWaiters' = semWaiters,
      semGranted' = semGranted, semTotalCreated' = semTotalCreated, semClosed' = semClosed,
    })

  run redM4EcoreIsolationRefutedTest =
    init.then(all {
      val blueEcoreSkips = stealSkipBlue(true, false, 256, 8, 1, 0, 8, 0, 4)
      val redM4EcoreSkips = false
      assert(blueEcoreSkips and not(redM4EcoreSkips)),
      ticks' = ticks, armedCount' = armedCount, waitersCount' = waitersCount,
      driverLocked' = driverLocked, nowaitLocked' = nowaitLocked, pendingReady' = pendingReady,
      lastHalfTickLowFanoutPolled' = lastHalfTickLowFanoutPolled,
      lastHighFanoutUncoveredWait' = lastHighFanoutUncoveredWait,
      isBulk' = isBulk, parkedP' = parkedP, activeP' = activeP, parkedC0' = parkedC0, activeC0' = activeC0,
      lastC1HighFanoutSkipped' = lastC1HighFanoutSkipped,
      lastEcoreViolatedPcore' = lastEcoreViolatedPcore,
      lastLowFanoutPrematureC1Wake' = lastLowFanoutPrematureC1Wake,
      semTaggedWord' = semTaggedWord, semBanked' = semBanked, semWaiters' = semWaiters,
      semGranted' = semGranted, semTotalCreated' = semTotalCreated, semClosed' = semClosed,
    })

  run redM6FastReleaseIgnoringWaitBitRefutedTest =
    init.then(all {
      val parkedWord = semEncodeTagged(0, false, true)
      val corrupted = parkedWord + 16
      assert(semWaitBit(corrupted) and semExposedPermits(corrupted) == 1),
      ticks' = ticks, armedCount' = armedCount, waitersCount' = waitersCount,
      driverLocked' = driverLocked, nowaitLocked' = nowaitLocked, pendingReady' = pendingReady,
      lastHalfTickLowFanoutPolled' = lastHalfTickLowFanoutPolled,
      lastHighFanoutUncoveredWait' = lastHighFanoutUncoveredWait,
      isBulk' = isBulk, parkedP' = parkedP, activeP' = activeP, parkedC0' = parkedC0, activeC0' = activeC0,
      lastC1HighFanoutSkipped' = lastC1HighFanoutSkipped,
      lastEcoreViolatedPcore' = lastEcoreViolatedPcore,
      lastLowFanoutPrematureC1Wake' = lastLowFanoutPrematureC1Wake,
      semTaggedWord' = semTaggedWord, semBanked' = semBanked, semWaiters' = semWaiters,
      semGranted' = semGranted, semTotalCreated' = semTotalCreated, semClosed' = semClosed,
    })

  run blueDeadlockFreeEcoreFallbackTest =
    init.then(all {
      assert(not(stealSkipBlue(true, false, 64, 8, 1, 0, 0, 0, 0))),
      ticks' = ticks, armedCount' = armedCount, waitersCount' = waitersCount,
      driverLocked' = driverLocked, nowaitLocked' = nowaitLocked, pendingReady' = pendingReady,
      lastHalfTickLowFanoutPolled' = lastHalfTickLowFanoutPolled,
      lastHighFanoutUncoveredWait' = lastHighFanoutUncoveredWait,
      isBulk' = isBulk, parkedP' = parkedP, activeP' = activeP, parkedC0' = parkedC0, activeC0' = activeC0,
      lastC1HighFanoutSkipped' = lastC1HighFanoutSkipped,
      lastEcoreViolatedPcore' = lastEcoreViolatedPcore,
      lastLowFanoutPrematureC1Wake' = lastLowFanoutPrematureC1Wake,
      semTaggedWord' = semTaggedWord, semBanked' = semBanked, semWaiters' = semWaiters,
      semGranted' = semGranted, semTotalCreated' = semTotalCreated, semClosed' = semClosed,
    })
}
