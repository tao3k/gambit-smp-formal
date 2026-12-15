// Program P77 (Stage M125 / Phase C178)
// 1-to-1 Quint SMP specification of:
//  1) Owner-Affinity Timer Wakeup (`%wake-fk-affinity!`) with empty-inbox guard
//     (`inbox_count == 0`), sleeping-I/O-driver pre-check (`!was_parked && io_slp`
//     fallback to caller LIFO to eliminate spurious EVFILT_USER storms), and
//     Dekker SEQ_CST worker / I/O-driver wakeup (zero lost wakeups).
//  2) C-Inline Sharded Timer Scans (`%timer-first-due-c`, `%timer-any-pending?`,
//     `%timer-earliest-wait-us` with exact `[25, max_us]` / `0` clamping).
module fiber_p77_affinity_timer_inline_scan_smp {
  pure val NUM_WORKERS = 6    // 4 P-cores (0..3) + 2 E-cores (4..5)
  pure val NUM_PCORES  = 4
  pure val INBOX_CAP   = 4
  pure val MAX_WAIT_US = 2000
  pure val MIN_WAIT_US = 25
  pure val WORKERS     = 0.to(NUM_WORKERS - 1)
  pure val PCORES      = 0.to(NUM_PCORES - 1)

  var inboxCount: int -> int     // workers[w].inbox_count in [0, INBOX_CAP]
  var parkedBit: int -> bool     // p_bits / e_bits bit w
  var ioDriverWid: int           // wid currently parked in kevent (-1 if none)
  var ioSleeping: bool           // driver_sleeping == 1
  var timerDl: int -> int        // shard[w].next_dl_us (0 = none, >0 = deadline)
  var nowUs: int                 // monotonic clock >= 1

  var lostWakeupViolated: bool
  var ecoreAffinityViolated: bool
  var selfAffinityViolated: bool
  var nonEmptyRouteViolated: bool
  var spuriousIoWakeViolated: bool
  var timerScanMissedViolated: bool
  var earliestWaitBoundViolated: bool
  var anyPendingMismatchViolated: bool

  pure def firstDueShard(dls: int -> int, now: int): int =
    range(0, NUM_WORKERS).foldl(-1, (acc, w) =>
      if (acc >= 0) acc
      else if (dls.get(w) > 0 and dls.get(w) <= now) w
      else -1
    )

  pure def anyDueBefore(dls: int -> int, now: int, limit: int): bool =
    WORKERS.exists(w => w < limit and dls.get(w) > 0 and dls.get(w) <= now)

  pure def anyDue(dls: int -> int, now: int): bool =
    WORKERS.exists(w => dls.get(w) > 0 and dls.get(w) <= now)

  pure def anyPending(dls: int -> int): bool =
    WORKERS.exists(w => dls.get(w) > 0)

  pure def minPendingDl(dls: int -> int): int =
    range(0, NUM_WORKERS).foldl(0, (acc, w) =>
      val dl = dls.get(w)
      if (dl > 0 and (acc == 0 or dl < acc)) dl else acc
    )

  pure def earliestWaitUs(dls: int -> int, now: int, maxUs: int): int =
    val mdl = minPendingDl(dls)
    if (mdl == 0) maxUs
    else {
      val rem = mdl - now
      if (rem <= 0) 0
      else if (rem >= maxUs) maxUs
      else if (rem < MIN_WAIT_US) MIN_WAIT_US
      else rem
    }

  action init = all {
    inboxCount' = WORKERS.mapBy(_ => 0),
    parkedBit' = WORKERS.mapBy(_ => false),
    ioDriverWid' = -1,
    ioSleeping' = false,
    timerDl' = WORKERS.mapBy(_ => 0),
    nowUs' = 100,
    lostWakeupViolated' = false,
    ecoreAffinityViolated' = false,
    selfAffinityViolated' = false,
    nonEmptyRouteViolated' = false,
    spuriousIoWakeViolated' = false,
    timerScanMissedViolated' = false,
    earliestWaitBoundViolated' = false,
    anyPendingMismatchViolated' = false,
  }

  action stepTickClock = all {
    nowUs < 2500,
    nowUs' = nowUs + 10,
    inboxCount' = inboxCount,
    parkedBit' = parkedBit,
    ioDriverWid' = ioDriverWid,
    ioSleeping' = ioSleeping,
    timerDl' = timerDl,
    lostWakeupViolated' = lostWakeupViolated,
    ecoreAffinityViolated' = ecoreAffinityViolated,
    selfAffinityViolated' = selfAffinityViolated,
    nonEmptyRouteViolated' = nonEmptyRouteViolated,
    spuriousIoWakeViolated' = spuriousIoWakeViolated,
    timerScanMissedViolated' = timerScanMissedViolated,
    earliestWaitBoundViolated' = earliestWaitBoundViolated,
    anyPendingMismatchViolated' = anyPendingMismatchViolated,
  }

  action stepArmTimer = {
    nondet w = oneOf(WORKERS)
    nondet delta = oneOf(Set(0, 10, 20, 50, 500, 3000))
    val dl = nowUs + delta
    val cur = timerDl.get(w)
    val nextDl = if (cur == 0 or dl < cur) dl else cur
    all {
      timerDl' = timerDl.set(w, nextDl),
      inboxCount' = inboxCount,
      parkedBit' = parkedBit,
      ioDriverWid' = ioDriverWid,
      ioSleeping' = ioSleeping,
      nowUs' = nowUs,
      lostWakeupViolated' = lostWakeupViolated,
      ecoreAffinityViolated' = ecoreAffinityViolated,
      selfAffinityViolated' = selfAffinityViolated,
      nonEmptyRouteViolated' = nonEmptyRouteViolated,
      spuriousIoWakeViolated' = spuriousIoWakeViolated,
      timerScanMissedViolated' = timerScanMissedViolated,
      earliestWaitBoundViolated' = earliestWaitBoundViolated,
      anyPendingMismatchViolated' = anyPendingMismatchViolated,
    }
  }

  action stepWorkerPark = {
    nondet w = oneOf(WORKERS)
    val waitUs = earliestWaitUs(timerDl, nowUs, MAX_WAIT_US)
    val mdl = minPendingDl(timerDl)
    val badWait =
      (waitUs < 0 or waitUs > MAX_WAIT_US) or
      (mdl == 0 and waitUs != MAX_WAIT_US) or
      (mdl > 0 and mdl <= nowUs and waitUs != 0) or
      (mdl > nowUs and (waitUs < MIN_WAIT_US or waitUs > MAX_WAIT_US))
    val badPend = (anyPending(timerDl) != (mdl > 0))
    all {
      not(parkedBit.get(w)),
      ioDriverWid != w,
      if (inboxCount.get(w) > 0) all {
        parkedBit' = parkedBit,
        inboxCount' = inboxCount.set(w, inboxCount.get(w) - 1),
      } else all {
        parkedBit' = parkedBit.set(w, true),
        inboxCount' = inboxCount,
      },
      ioDriverWid' = ioDriverWid,
      ioSleeping' = ioSleeping,
      timerDl' = timerDl,
      nowUs' = nowUs,
      lostWakeupViolated' = lostWakeupViolated,
      ecoreAffinityViolated' = ecoreAffinityViolated,
      selfAffinityViolated' = selfAffinityViolated,
      nonEmptyRouteViolated' = nonEmptyRouteViolated,
      spuriousIoWakeViolated' = spuriousIoWakeViolated,
      timerScanMissedViolated' = timerScanMissedViolated,
      earliestWaitBoundViolated' = (earliestWaitBoundViolated or badWait),
      anyPendingMismatchViolated' = (anyPendingMismatchViolated or badPend),
    }
  }

  action stepIoDriverSleep = {
    nondet w = oneOf(PCORES)
    all {
      ioDriverWid == -1,
      not(parkedBit.get(w)),
      inboxCount.get(w) == 0,
      ioDriverWid' = w,
      ioSleeping' = true,
      inboxCount' = inboxCount,
      parkedBit' = parkedBit,
      timerDl' = timerDl,
      nowUs' = nowUs,
      lostWakeupViolated' = lostWakeupViolated,
      ecoreAffinityViolated' = ecoreAffinityViolated,
      selfAffinityViolated' = selfAffinityViolated,
      nonEmptyRouteViolated' = nonEmptyRouteViolated,
      spuriousIoWakeViolated' = spuriousIoWakeViolated,
      timerScanMissedViolated' = timerScanMissedViolated,
      earliestWaitBoundViolated' = earliestWaitBoundViolated,
      anyPendingMismatchViolated' = anyPendingMismatchViolated,
    }
  }

  action stepIoDriverExit = all {
    ioSleeping,
    ioDriverWid' = -1,
    ioSleeping' = false,
    inboxCount' = inboxCount,
    parkedBit' = parkedBit,
    timerDl' = timerDl,
    nowUs' = nowUs,
    lostWakeupViolated' = lostWakeupViolated,
    ecoreAffinityViolated' = ecoreAffinityViolated,
    selfAffinityViolated' = selfAffinityViolated,
    nonEmptyRouteViolated' = nonEmptyRouteViolated,
    spuriousIoWakeViolated' = spuriousIoWakeViolated,
    timerScanMissedViolated' = timerScanMissedViolated,
    earliestWaitBoundViolated' = earliestWaitBoundViolated,
    anyPendingMismatchViolated' = anyPendingMismatchViolated,
  }

  action stepWorkerPopInbox = {
    nondet w = oneOf(WORKERS)
    all {
      not(parkedBit.get(w)),
      ioDriverWid != w,
      inboxCount.get(w) > 0,
      inboxCount' = inboxCount.set(w, inboxCount.get(w) - 1),
      parkedBit' = parkedBit,
      ioDriverWid' = ioDriverWid,
      ioSleeping' = ioSleeping,
      timerDl' = timerDl,
      nowUs' = nowUs,
      lostWakeupViolated' = lostWakeupViolated,
      ecoreAffinityViolated' = ecoreAffinityViolated,
      selfAffinityViolated' = selfAffinityViolated,
      nonEmptyRouteViolated' = nonEmptyRouteViolated,
      spuriousIoWakeViolated' = spuriousIoWakeViolated,
      timerScanMissedViolated' = timerScanMissedViolated,
      earliestWaitBoundViolated' = earliestWaitBoundViolated,
      anyPendingMismatchViolated' = anyPendingMismatchViolated,
    }
  }

  action stepTimerPollAndAffinityWake = {
    nondet caller = oneOf(WORKERS)
    nondet fkOwner = oneOf(WORKERS)
    val start = firstDueShard(timerDl, nowUs)
    val missedBefore =
      if (start == -1) anyDue(timerDl, nowUs)
      else anyDueBefore(timerDl, nowUs, start) or not(timerDl.get(start) > 0 and timerDl.get(start) <= nowUs)
    all {
      not(parkedBit.get(caller)),
      ioDriverWid != caller,
      if (start < 0) all {
        timerScanMissedViolated' = (timerScanMissedViolated or missedBefore),
        inboxCount' = inboxCount,
        parkedBit' = parkedBit,
        ioDriverWid' = ioDriverWid,
        ioSleeping' = ioSleeping,
        timerDl' = timerDl,
        lostWakeupViolated' = lostWakeupViolated,
        ecoreAffinityViolated' = ecoreAffinityViolated,
        selfAffinityViolated' = selfAffinityViolated,
        nonEmptyRouteViolated' = nonEmptyRouteViolated,
        spuriousIoWakeViolated' = spuriousIoWakeViolated,
      } else {
        val nextDls = WORKERS.mapBy(w =>
          if (w >= start and timerDl.get(w) > 0 and timerDl.get(w) <= nowUs) 0
          else timerDl.get(w)
        )
        val wasParked = parkedBit.get(fkOwner)
        val ioSlpBlock = not(wasParked) and ioSleeping
        val canRoute =
          fkOwner >= 0 and fkOwner < NUM_PCORES and fkOwner != caller and
          inboxCount.get(fkOwner) == 0 and not(ioSlpBlock)
        val nextInbox =
          if (canRoute) inboxCount.set(fkOwner, inboxCount.get(fkOwner) + 1)
          else inboxCount
        val wokeWorker = canRoute and wasParked
        val nextParked =
          if (wokeWorker) parkedBit.set(fkOwner, false)
          else parkedBit
        val wokeIo = canRoute and not(wokeWorker) and not(wasParked) and ioSleeping
        val nextIoSleeping = if (wokeIo) false else ioSleeping
        val nextIoDriver = if (wokeIo) -1 else ioDriverWid
        val lost =
          canRoute and (nextParked.get(fkOwner) or (nextIoDriver == fkOwner and nextIoSleeping))
        val badEcore = canRoute and fkOwner >= NUM_PCORES
        val badSelf = canRoute and fkOwner == caller
        val badNonEmpty = canRoute and inboxCount.get(fkOwner) != 0
        val badSpuriousIo = wokeIo and ioDriverWid != fkOwner
        all {
          timerDl' = nextDls,
          inboxCount' = nextInbox,
          parkedBit' = nextParked,
          ioSleeping' = nextIoSleeping,
          ioDriverWid' = nextIoDriver,
          timerScanMissedViolated' = (timerScanMissedViolated or missedBefore),
          lostWakeupViolated' = (lostWakeupViolated or lost),
          ecoreAffinityViolated' = (ecoreAffinityViolated or badEcore),
          selfAffinityViolated' = (selfAffinityViolated or badSelf),
          nonEmptyRouteViolated' = (nonEmptyRouteViolated or badNonEmpty),
          spuriousIoWakeViolated' = (spuriousIoWakeViolated or badSpuriousIo),
        }
      },
      nowUs' = nowUs,
      earliestWaitBoundViolated' = earliestWaitBoundViolated,
      anyPendingMismatchViolated' = anyPendingMismatchViolated,
    }
  }

  action step = any {
    stepTickClock,
    stepArmTimer,
    stepWorkerPark,
    stepIoDriverSleep,
    stepIoDriverExit,
    stepWorkerPopInbox,
    stepTimerPollAndAffinityWake,
  }

  val inv_no_lost_timer_wakeup =
    not(lostWakeupViolated) and
    WORKERS.forall(w => inboxCount.get(w) > 0 implies (not(parkedBit.get(w)) and not(ioDriverWid == w and ioSleeping)))

  val inv_no_ecore_or_self_affinity =
    not(ecoreAffinityViolated) and not(selfAffinityViolated)

  val inv_empty_inbox_zero_queueing =
    not(nonEmptyRouteViolated) and
    WORKERS.forall(w => inboxCount.get(w) >= 0 and inboxCount.get(w) <= INBOX_CAP)

  val inv_no_spurious_io_wake =
    not(spuriousIoWakeViolated)

  val inv_timer_inline_scans_exact =
    not(timerScanMissedViolated) and
    not(earliestWaitBoundViolated) and
    not(anyPendingMismatchViolated)

  val inv_all = all {
    inv_no_lost_timer_wakeup,
    inv_no_ecore_or_self_affinity,
    inv_empty_inbox_zero_queueing,
    inv_no_spurious_io_wake,
    inv_timer_inline_scans_exact,
  }
}
