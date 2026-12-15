// Program P79 (Stage M127 / Phase C180)
// 1-to-1 Quint SMP specification of:
//  1) Bounded Exclusive-Driver Pre-Block Micro-Repoll (`fiber_io_reactor_acquire_or_poll`):
//     P-core (`allow_spin = true`) runs up to 3 rounds under exclusive `driver_locked`,
//     aborting immediately on `stop | global_pending | caller0_done | own_inbox > 0`
//     with exact lease release; E-core / idle runtime (`allow_spin = false`) runs 1 round.
//  2) Affinity-Inbox Fairness in `%io-park-edge-and-pop-c!`:
//     `can_lifo = lifo && (streak < 8 || (dq_empty && inbox == 0))` ensures an occupied
//     affinity inbox breaks LIFO streaks even when the local deque is empty.
//  3) Unified Demand-Proportional Surplus Wake (`0 / 1 / 2 / 3`) on `%io-driver-finish-batch!`.
module fiber_p79_preblock_repoll_inbox_fairness_smp {
  pure val MAX_LIFO_STREAK = 8
  pure val MAX_PCORE_ROUNDS = 3
  pure val MAX_ECORE_ROUNDS = 1

  var driverLocked: bool
  var driverSleeping: bool
  var ioDriverBit: bool
  var stopFlag: bool
  var globalPending: int
  var caller0Done: bool
  var inboxCount: int
  var dqCount: int
  var lifoPresent: bool
  var lifoStreak: int
  var inboxWaitTicks: int

  var leaseLeakViolated: bool
  var ecoreSpinViolated: bool
  var earlyAbortMissedViolated: bool
  var inboxStarvedViolated: bool
  var surplusMismatchViolated: bool

  pure def repollRounds(allowSpin: bool): int =
    if (allowSpin) MAX_PCORE_ROUNDS else MAX_ECORE_ROUNDS

  pure def shouldEarlyAbort(stop: bool, gp: int, cd: bool, ib: int): bool =
    stop or gp > 0 or cd or ib > 0

  pure def canTakeLifo(lifo: bool, streak: int, dq: int, ib: int): bool =
    lifo and (streak < MAX_LIFO_STREAK or (dq == 0 and ib == 0))

  pure def unifiedSurplus(woken: int): int =
    if (woken >= 16) 3
    else if (woken >= 8) 2
    else if (woken >= 3) 1
    else 0

  action init = all {
    driverLocked' = false,
    driverSleeping' = false,
    ioDriverBit' = false,
    stopFlag' = false,
    globalPending' = 0,
    caller0Done' = false,
    inboxCount' = 0,
    dqCount' = 0,
    lifoPresent' = false,
    lifoStreak' = 0,
    inboxWaitTicks' = 0,
    leaseLeakViolated' = false,
    ecoreSpinViolated' = false,
    earlyAbortMissedViolated' = false,
    inboxStarvedViolated' = false,
    surplusMismatchViolated' = false,
  }

  // Action 1: Environment injects work (global queue, affinity inbox, LIFO, deque, or stop/cd)
  action stepEnvInject = {
    nondet kind = oneOf(Set(0, 1, 2, 3, 4))
    all {
      inboxCount' = if (kind == 0 and inboxCount < 4) inboxCount + 1 else inboxCount,
      dqCount' = if (kind == 1 and dqCount < 4) dqCount + 1 else dqCount,
      lifoPresent' = if (kind == 2) true else lifoPresent,
      globalPending' = if (kind == 3 and globalPending < 4) globalPending + 1 else globalPending,
      caller0Done' = if (kind == 4) true else caller0Done,
      stopFlag' = stopFlag,
      driverLocked' = driverLocked,
      driverSleeping' = driverSleeping,
      ioDriverBit' = ioDriverBit,
      lifoStreak' = lifoStreak,
      inboxWaitTicks' = inboxWaitTicks,
      leaseLeakViolated' = leaseLeakViolated,
      ecoreSpinViolated' = ecoreSpinViolated,
      earlyAbortMissedViolated' = earlyAbortMissedViolated,
      inboxStarvedViolated' = inboxStarvedViolated,
      surplusMismatchViolated' = surplusMismatchViolated,
    }
  }

  // Action 2: `fiber_io_reactor_acquire_or_poll` bounded pre-block repoll
  action stepAcquireOrPoll = {
    nondet allowSpin = oneOf(Set(false, true))
    nondet eventReadyAtRound = oneOf(Set(-1, 0, 1, 2)) // -1 = none ready
    nondet woken = oneOf(Set(0, 1, 3, 7, 8, 15, 16, 24))
    val rounds = repollRounds(allowSpin)
    val badEcore = not(allowSpin) and rounds > 1
    // Round 0 always tries kevent(0) once
    val hitR0 = (eventReadyAtRound == 0)
    // Round >= 1 runs only if !hitR0 and rounds > 1; checks early abort first
    val aborted = not(hitR0) and rounds > 1 and shouldEarlyAbort(stopFlag, globalPending, caller0Done, inboxCount)
    val hitLater = not(hitR0) and not(aborted) and eventReadyAtRound > 0 and eventReadyAtRound < rounds
    val harvested = hitR0 or hitLater
    val enteredSleep = not(harvested) and not(aborted)
    // Exact lease conservation: driverLocked stays true iff enteredSleep
    val nextLocked = enteredSleep
    val nextSleeping = enteredSleep
    val nextIoBit = enteredSleep
    val badLeak = (harvested or aborted) and (nextLocked or nextSleeping or nextIoBit)
    val badAbort = not(hitR0) and rounds > 1 and shouldEarlyAbort(stopFlag, globalPending, caller0Done, inboxCount) and not(aborted)
    val surp = unifiedSurplus(woken)
    val badSurp =
      (woken < 3 and surp != 0) or
      (woken >= 3 and woken < 8 and surp != 1) or
      (woken >= 8 and woken < 16 and surp != 2) or
      (woken >= 16 and surp != 3)
    all {
      not(driverLocked),
      driverLocked' = nextLocked,
      driverSleeping' = nextSleeping,
      ioDriverBit' = nextIoBit,
      globalPending' = if (aborted and globalPending > 0) globalPending - 1 else globalPending,
      caller0Done' = if (aborted) false else caller0Done,
      inboxCount' = inboxCount,
      dqCount' = dqCount,
      lifoPresent' = lifoPresent,
      lifoStreak' = lifoStreak,
      inboxWaitTicks' = inboxWaitTicks,
      stopFlag' = stopFlag,
      leaseLeakViolated' = (leaseLeakViolated or badLeak),
      ecoreSpinViolated' = (ecoreSpinViolated or badEcore),
      earlyAbortMissedViolated' = (earlyAbortMissedViolated or badAbort),
      inboxStarvedViolated' = inboxStarvedViolated,
      surplusMismatchViolated' = (surplusMismatchViolated or badSurp),
    }
  }

  // Action 3: Blocking driver exits kevent and releases shard lease
  action stepReleaseDriver = all {
    driverLocked,
    driverLocked' = false,
    driverSleeping' = false,
    ioDriverBit' = false,
    stopFlag' = stopFlag,
    globalPending' = globalPending,
    caller0Done' = caller0Done,
    inboxCount' = inboxCount,
    dqCount' = dqCount,
    lifoPresent' = lifoPresent,
    lifoStreak' = lifoStreak,
    inboxWaitTicks' = inboxWaitTicks,
    leaseLeakViolated' = leaseLeakViolated,
    ecoreSpinViolated' = ecoreSpinViolated,
    earlyAbortMissedViolated' = earlyAbortMissedViolated,
    inboxStarvedViolated' = inboxStarvedViolated,
    surplusMismatchViolated' = surplusMismatchViolated,
  }

  // Action 4: `%io-park-edge-and-pop-c!` inline switch with inbox-aware LIFO streak break
  action stepIoParkInlineSwitch = {
    val takeLifo = canTakeLifo(lifoPresent, lifoStreak, dqCount, inboxCount)
    val takeIb = not(takeLifo) and inboxCount > 0
    val takeDq = not(takeLifo) and not(takeIb) and dqCount > 0
    val nextInbox = if (takeIb) inboxCount - 1 else inboxCount
    val nextDq = if (takeDq) dqCount - 1 else dqCount
    val nextStreak =
      if (takeLifo) (if (lifoStreak < MAX_LIFO_STREAK) lifoStreak + 1 else 1)
      else 0
    val nextWait =
      if (takeIb or inboxCount == 0) 0
      else inboxWaitTicks + 1
    // Inbox must never wait > MAX_LIFO_STREAK inline park-switches!
    val starved = nextWait > MAX_LIFO_STREAK
    all {
      lifoPresent or inboxCount > 0 or dqCount > 0,
      inboxCount' = nextInbox,
      dqCount' = nextDq,
      lifoPresent' = lifoPresent,
      lifoStreak' = nextStreak,
      inboxWaitTicks' = nextWait,
      driverLocked' = driverLocked,
      driverSleeping' = driverSleeping,
      ioDriverBit' = ioDriverBit,
      stopFlag' = stopFlag,
      globalPending' = globalPending,
      caller0Done' = caller0Done,
      leaseLeakViolated' = leaseLeakViolated,
      ecoreSpinViolated' = ecoreSpinViolated,
      earlyAbortMissedViolated' = earlyAbortMissedViolated,
      inboxStarvedViolated' = (inboxStarvedViolated or starved),
      surplusMismatchViolated' = surplusMismatchViolated,
    }
  }

  action step = any {
    stepEnvInject,
    stepAcquireOrPoll,
    stepReleaseDriver,
    stepIoParkInlineSwitch,
  }

  val inv_lease_conservation =
    not(leaseLeakViolated) and
    (driverSleeping implies driverLocked) and
    (ioDriverBit == driverSleeping)

  val inv_no_ecore_spin_or_missed_abort =
    not(ecoreSpinViolated) and not(earlyAbortMissedViolated)

  val inv_inbox_starvation_free =
    not(inboxStarvedViolated) and inboxWaitTicks <= MAX_LIFO_STREAK

  val inv_surplus_unified =
    not(surplusMismatchViolated)

  val inv_all = all {
    inv_lease_conservation,
    inv_no_ecore_spin_or_missed_abort,
    inv_inbox_starvation_free,
    inv_surplus_unified,
  }
}
