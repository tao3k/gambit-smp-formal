// Program P89 (Stage M137 / Phase C190) — Scaled-Up Coupled Verification Model
// Unified 4-Pillar Redesign:
//   1) Exact per-shard waiters_count + SEQ_CST parker/driver Dekker handoff
//      (covers nev==1, timeout/EINTR, abort, and idle-shard zero-wake gating)
//   2) O(1) collision-free per-worker wCoverShard[w] + bounded retry-loop
//      ensure_shard_covered + high32-aware targeted inbox wake
//   3) FIBER_TIMER_SCAN_BIT steady-state read-only tighten + bounded-retry
//      lock-free republish (eliminates BUG-3 CAS starvation & stale spin)
//
// State space: 4 workers (3 P-cores + 1 E-core) x 2 shards x 3 FDs x parker x
//              inbox x timer wheels x timer_state.
// Target: 100,000 traces x 120 steps, 0 violations across ALL 7 invariants.

module fiber_p89_unified_reactor_timer_spsc_smp {
  pure val WORKERS = Set(0, 1, 2, 3)
  pure val PCORES  = Set(0, 1, 2)
  pure val ECORES  = Set(3)

  pure val SHARDS = Set(0, 1)

  pure val FDS = Set(0, 1, 2)
  pure def fdShard(fd: int): int = if (fd == 2) 1 else 0

  // Worker phases:
  //   "RUN", "DRV_ACQ", "DRV_SLEEP", "DRV_DISPATCH",
  //   "PARK_BEGIN", "PARK_SLEEP", "COVER_CLAIM"
  var wPhase: int -> str
  var wShard: int -> int        // shard held by worker in DRV_ACQ/DRV_SLEEP/DRV_DISPATCH (-1 if none)
  var wInbox: int -> int        // 0..2
  var wGotCover: int -> int     // 0=none, s+1=cover shard received from leave_wait
  var wCoverShard: int -> int   // p->workers[w].cover_shard: 0=free, s+1=owned by shard s
  var wClaimedTgt: int -> int   // wid claimed during COVER_CLAIM (-1 if none)
  var wClaimedShard: int -> int // shard being covered during COVER_CLAIM (-1 if none)

  // Reactor shards (fiber_io_shard_t)
  var shArmed: int -> int        // armed_count
  var shWaitersCount: int -> int // exact count of FDs on shard s with fdHasWaiter==true
  var shDrvLocked: int -> bool   // driver_locked
  var shCoverWaking: int -> int  // 0=idle, 1=claiming, wid+2=dedicated cover sleeper
  var shDrvSleeping: int -> int  // 0=not sleeping, 1=sleeping, 2=woken
  var shDrvWid: int -> int       // driver_wid (-1 if none)
  var shWakePending: int -> bool // EVFILT_USER triggered

  // Parker bitmasks (fiber_os_parker_t)
  var pParked: Set[int]
  var pWaking: Set[int]
  var eParked: Set[int]
  var eWaking: Set[int]
  var ioDrvBits: Set[int]
  var ulockSignal: int -> bool

  // FDs
  var fdKernelReady: int -> bool
  var fdEdgePending: int -> bool
  var fdHasWaiter: int -> bool
  var fdGen: int -> int

  // Timer state (packed [63:49]=ep | [48]=SCAN_BIT | [47:0]=min_dl)
  var nowTick: int
  var timerEpoch: int
  var timerScanBit: bool
  var timerMinDl: int
  var twNextDl: int -> int
  var wRepubOldEp: int -> int
  var wRepubActive: int -> bool
  var wRepubSnapshotMin: int -> int
  var timerSpinAborts: int

  // Bug detection flags
  var bugUncoveredStall: bool
  var bugStaleCoverLockout: bool
  var bugLostInboxWake: bool
  var bugTimerStaleSpin: bool
  var bugLostTimerDl: bool

  pure def minSet(xs: Set[int]): int =
    xs.fold(999999, (a, x) => if (x < a) x else a)

  pure def pickParked(pp: Set[int], ep: Set[int]): int =
    if (pp.size() > 0) minSet(pp)
    else if (ep.size() > 0) minSet(ep)
    else -1

  // Atomic ensure_shard_covered (synchronous fast path when claim+publish completes
  // without preemption, plus split COVER_CLAIM path in workerParkFiberOnFd).
  // Models bounded retry loop skipping any worker whose wCoverShard != 0.
  pure def pickFreeCoverWorker(pp: Set[int], ep: Set[int], wcs: int -> int): int = {
    val freeP = pp.filter(w => wcs.get(w) == 0)
    val freeE = ep.filter(w => wcs.get(w) == 0)
    if (freeP.size() > 0) minSet(freeP)
    else if (freeE.size() > 0) minSet(freeE)
    else -1
  }

  action init = all {
    wPhase' = WORKERS.mapBy(_ => "RUN"),
    wShard' = WORKERS.mapBy(_ => -1),
    wInbox' = WORKERS.mapBy(_ => 0),
    wGotCover' = WORKERS.mapBy(_ => 0),
    wCoverShard' = WORKERS.mapBy(_ => 0),
    wClaimedTgt' = WORKERS.mapBy(_ => -1),
    wClaimedShard' = WORKERS.mapBy(_ => -1),

    shArmed' = Map(0 -> 2, 1 -> 1),
    shWaitersCount' = SHARDS.mapBy(_ => 0),
    shDrvLocked' = SHARDS.mapBy(_ => false),
    shCoverWaking' = SHARDS.mapBy(_ => 0),
    shDrvSleeping' = SHARDS.mapBy(_ => 0),
    shDrvWid' = SHARDS.mapBy(_ => -1),
    shWakePending' = SHARDS.mapBy(_ => false),

    pParked' = Set(),
    pWaking' = Set(),
    eParked' = Set(),
    eWaking' = Set(),
    ioDrvBits' = Set(),
    ulockSignal' = WORKERS.mapBy(_ => false),

    fdKernelReady' = FDS.mapBy(_ => false),
    fdEdgePending' = FDS.mapBy(_ => false),
    fdHasWaiter' = FDS.mapBy(_ => false),
    fdGen' = FDS.mapBy(_ => 0),

    nowTick' = 1,
    timerEpoch' = 0,
    timerScanBit' = false,
    timerMinDl' = 0,
    twNextDl' = WORKERS.mapBy(_ => 0),
    wRepubOldEp' = WORKERS.mapBy(_ => 0),
    wRepubActive' = WORKERS.mapBy(_ => false),
    wRepubSnapshotMin' = WORKERS.mapBy(_ => 0),
    timerSpinAborts' = 0,

    bugUncoveredStall' = false,
    bugStaleCoverLockout' = false,
    bugLostInboxWake' = false,
    bugTimerStaleSpin' = false,
    bugLostTimerDl' = false,
  }

  // 1. Kernel delivers data to an FD
  action kernelDeliver(fd: int): bool = all {
    not(fdKernelReady.get(fd)),
    fdKernelReady' = fdKernelReady.set(fd, true),
    fdEdgePending' = fdEdgePending.set(fd, true),
    wPhase' = wPhase, wShard' = wShard, wInbox' = wInbox, wGotCover' = wGotCover,
    wCoverShard' = wCoverShard, wClaimedTgt' = wClaimedTgt, wClaimedShard' = wClaimedShard,
    shArmed' = shArmed, shWaitersCount' = shWaitersCount, shDrvLocked' = shDrvLocked,
    shCoverWaking' = shCoverWaking, shDrvSleeping' = shDrvSleeping, shDrvWid' = shDrvWid,
    shWakePending' = shWakePending, pParked' = pParked, pWaking' = pWaking,
    eParked' = eParked, eWaking' = eWaking, ioDrvBits' = ioDrvBits, ulockSignal' = ulockSignal,
    fdHasWaiter' = fdHasWaiter, fdGen' = fdGen,
    nowTick' = nowTick, timerEpoch' = timerEpoch, timerScanBit' = timerScanBit,
    timerMinDl' = timerMinDl, twNextDl' = twNextDl, wRepubOldEp' = wRepubOldEp,
    wRepubActive' = wRepubActive, wRepubSnapshotMin' = wRepubSnapshotMin,
    timerSpinAborts' = timerSpinAborts,
    bugUncoveredStall' = bugUncoveredStall, bugStaleCoverLockout' = bugStaleCoverLockout,
    bugLostInboxWake' = bugLostInboxWake, bugTimerStaleSpin' = bugTimerStaleSpin,
    bugLostTimerDl' = bugLostTimerDl,
  }

  // 2. Running worker parks a fiber on an FD:
  //    - Publishes fdHasWaiter 0 -> 1 & increments shWaitersCount[s] (SEQ_CST)
  //    - Reads shDrvLocked[s] with SEQ_CST; if unlocked & shCoverWaking==0,
  //      starts ensure_shard_covered (split into COVER_CLAIM to expose preemption races!)
  action workerParkFiberOnFd(w: int, fd: int): bool = {
    val s = fdShard(fd)
    val tgt = pickParked(pParked, eParked)
    all {
      wPhase.get(w) == "RUN",
      not(fdHasWaiter.get(fd)),
      not(fdKernelReady.get(fd)),
      fdHasWaiter' = fdHasWaiter.set(fd, true),
      shWaitersCount' = shWaitersCount.set(s, shWaitersCount.get(s) + 1),
      if (not(shDrvLocked.get(s)) and shCoverWaking.get(s) == 0 and tgt >= 0) {
        all {
          shCoverWaking' = shCoverWaking.set(s, 1),
          pParked' = if (PCORES.contains(tgt)) pParked.exclude(Set(tgt)) else pParked,
          pWaking' = if (PCORES.contains(tgt)) pWaking.union(Set(tgt)) else pWaking,
          eParked' = if (ECORES.contains(tgt)) eParked.exclude(Set(tgt)) else eParked,
          eWaking' = if (ECORES.contains(tgt)) eWaking.union(Set(tgt)) else eWaking,
          wPhase' = wPhase.set(w, "COVER_CLAIM"),
          wClaimedTgt' = wClaimedTgt.set(w, tgt),
          wClaimedShard' = wClaimedShard.set(w, s),
        }
      } else {
        all {
          shCoverWaking' = shCoverWaking,
          pParked' = pParked, pWaking' = pWaking, eParked' = eParked, eWaking' = eWaking,
          wPhase' = wPhase, wClaimedTgt' = wClaimedTgt, wClaimedShard' = wClaimedShard,
        }
      },
      wShard' = wShard, wInbox' = wInbox, wGotCover' = wGotCover, wCoverShard' = wCoverShard,
      shArmed' = shArmed, shDrvLocked' = shDrvLocked, shDrvSleeping' = shDrvSleeping,
      shDrvWid' = shDrvWid, shWakePending' = shWakePending,
      ioDrvBits' = ioDrvBits, ulockSignal' = ulockSignal,
      fdKernelReady' = fdKernelReady, fdEdgePending' = fdEdgePending, fdGen' = fdGen,
      nowTick' = nowTick, timerEpoch' = timerEpoch, timerScanBit' = timerScanBit,
      timerMinDl' = timerMinDl, twNextDl' = twNextDl, wRepubOldEp' = wRepubOldEp,
      wRepubActive' = wRepubActive, wRepubSnapshotMin' = wRepubSnapshotMin,
      timerSpinAborts' = timerSpinAborts,
      bugUncoveredStall' = bugUncoveredStall, bugStaleCoverLockout' = bugStaleCoverLockout,
      bugLostInboxWake' = bugLostInboxWake, bugTimerStaleSpin' = bugTimerStaleSpin,
      bugLostTimerDl' = bugLostTimerDl,
    }
  }

  // 3. Complete ensure_shard_covered (P89 collision-free wCoverShard CAS + retry loop):
  //    - If shard now locked or waiters==0: signal tgt (never strand high32), clear cover_waking=0.
  //    - Else try CAS(wCoverShard[tgt], 0 -> s+1):
  //        * If tgt still in waking AND wCoverShard[tgt]==0: bind wCoverShard[tgt]=s+1,
  //          set shCoverWaking[s]=tgt+2, signal tgt, return!
  //        * Else (tgt exited spuriously OR already owns another shard): signal tgt anyway,
  //          and RETRY claiming next free parked worker in bounded loop!
  action finishCoverClaim(w: int): bool = {
    val tgt = wClaimedTgt.get(w)
    val s = wClaimedShard.get(w)
    val stillWaking = pWaking.contains(tgt) or eWaking.contains(tgt)
    val canBind = (not(shDrvLocked.get(s)) and shWaitersCount.get(s) > 0 and
                   stillWaking and wCoverShard.get(tgt) == 0)
    // Retry candidate if tgt cannot be bound and shard still needs coverage
    val retryTgt = pickFreeCoverWorker(pParked, eParked, wCoverShard)
    val doRetry = (not(canBind) and not(shDrvLocked.get(s)) and
                   shWaitersCount.get(s) > 0 and retryTgt >= 0)
    all {
      wPhase.get(w) == "COVER_CLAIM",
      wPhase' = wPhase.set(w, "RUN"),
      wClaimedTgt' = wClaimedTgt.set(w, -1),
      wClaimedShard' = wClaimedShard.set(w, -1),
      if (canBind) {
        all {
          wCoverShard' = wCoverShard.set(tgt, s + 1),
          shCoverWaking' = shCoverWaking.set(s, tgt + 2),
          ulockSignal' = ulockSignal.set(tgt, true),
          pParked' = pParked, pWaking' = pWaking, eParked' = eParked, eWaking' = eWaking,
        }
      } else if (doRetry) {
        // Bounded retry succeeds on retryTgt! Also signal original tgt if still waking.
        all {
          wCoverShard' = wCoverShard.set(retryTgt, s + 1),
          shCoverWaking' = shCoverWaking.set(s, retryTgt + 2),
          ulockSignal' = ulockSignal.set(tgt, true).set(retryTgt, true),
          pParked' = if (PCORES.contains(retryTgt)) pParked.exclude(Set(retryTgt)) else pParked,
          pWaking' = if (PCORES.contains(retryTgt)) pWaking.union(Set(retryTgt)) else pWaking,
          eParked' = if (ECORES.contains(retryTgt)) eParked.exclude(Set(retryTgt)) else eParked,
          eWaking' = if (ECORES.contains(retryTgt)) eWaking.union(Set(retryTgt)) else eWaking,
        }
      } else {
        // Shard already covered or no free parked workers left: clear cover_waking, signal tgt.
        all {
          wCoverShard' = wCoverShard,
          shCoverWaking' = shCoverWaking.set(s, 0),
          ulockSignal' = ulockSignal.set(tgt, true),
          pParked' = pParked, pWaking' = pWaking, eParked' = eParked, eWaking' = eWaking,
        }
      },
      wShard' = wShard, wInbox' = wInbox, wGotCover' = wGotCover,
      shArmed' = shArmed, shWaitersCount' = shWaitersCount, shDrvLocked' = shDrvLocked,
      shDrvSleeping' = shDrvSleeping, shDrvWid' = shDrvWid, shWakePending' = shWakePending,
      ioDrvBits' = ioDrvBits,
      fdKernelReady' = fdKernelReady, fdEdgePending' = fdEdgePending,
      fdHasWaiter' = fdHasWaiter, fdGen' = fdGen,
      nowTick' = nowTick, timerEpoch' = timerEpoch, timerScanBit' = timerScanBit,
      timerMinDl' = timerMinDl, twNextDl' = twNextDl, wRepubOldEp' = wRepubOldEp,
      wRepubActive' = wRepubActive, wRepubSnapshotMin' = wRepubSnapshotMin,
      timerSpinAborts' = timerSpinAborts,
      bugUncoveredStall' = bugUncoveredStall, bugStaleCoverLockout' = bugStaleCoverLockout,
      bugLostInboxWake' = bugLostInboxWake, bugTimerStaleSpin' = bugTimerStaleSpin,
      bugLostTimerDl' = bugLostTimerDl,
    }
  }

  // 4. Worker acquires shard driver_locked
  //    If w held a cover token for another shard s2 != s, ensure s2 is handed off!
  action workerAcquireDriver(w: int, s: int): bool = {
    val prevCov = wGotCover.get(w)
    val needHandoffOther = (prevCov > 0 and prevCov - 1 != s)
    val otherS = if (needHandoffOther) prevCov - 1 else 0
    val tgt = if (needHandoffOther and shWaitersCount.get(otherS) > 0 and
                  not(shDrvLocked.get(otherS)) and shCoverWaking.get(otherS) == 0)
                pickFreeCoverWorker(pParked, eParked, wCoverShard)
              else -1
    all {
      wPhase.get(w) == "RUN",
      wInbox.get(w) == 0,
      shArmed.get(s) > 0,
      not(shDrvLocked.get(s)),
      // If w held a dedicated cover token for shard prevCov-1, prefer acquiring that shard if unlocked!
      (prevCov == 0 or prevCov - 1 == s or shDrvLocked.get(prevCov - 1) or shWaitersCount.get(prevCov - 1) == 0),
      shDrvLocked' = shDrvLocked.set(s, true),
      shCoverWaking' = shCoverWaking.set(s, 0),
      wPhase' = wPhase.set(w, "DRV_ACQ"),
      wShard' = wShard.set(w, s),
      wGotCover' = wGotCover.set(w, 0),
      wInbox' = wInbox, wCoverShard' = wCoverShard,
      wClaimedTgt' = wClaimedTgt, wClaimedShard' = wClaimedShard,
      shArmed' = shArmed, shWaitersCount' = shWaitersCount,
      shDrvSleeping' = shDrvSleeping, shDrvWid' = shDrvWid, shWakePending' = shWakePending,
      pParked' = pParked, pWaking' = pWaking, eParked' = eParked, eWaking' = eWaking,
      ioDrvBits' = ioDrvBits, ulockSignal' = ulockSignal,
      fdKernelReady' = fdKernelReady, fdEdgePending' = fdEdgePending,
      fdHasWaiter' = fdHasWaiter, fdGen' = fdGen,
      nowTick' = nowTick, timerEpoch' = timerEpoch, timerScanBit' = timerScanBit,
      timerMinDl' = timerMinDl, twNextDl' = twNextDl, wRepubOldEp' = wRepubOldEp,
      wRepubActive' = wRepubActive, wRepubSnapshotMin' = wRepubSnapshotMin,
      timerSpinAborts' = timerSpinAborts,
      bugUncoveredStall' = bugUncoveredStall, bugStaleCoverLockout' = bugStaleCoverLockout,
      bugLostInboxWake' = bugLostInboxWake, bugTimerStaleSpin' = bugTimerStaleSpin,
      bugLostTimerDl' = bugLostTimerDl,
    }
  }

  // 5a. Non-blocking kevent(0) harvest in DRV_ACQ:
  //     Releases driver_locked=0, decrements shWaitersCount[s] for woken FDs,
  //     and enters DRV_DISPATCH on shard s.
  action driverPollNowaitHit(w: int): bool = {
    val s = wShard.get(w)
    val readyFds = FDS.filter(fd => fdShard(fd) == s and fdEdgePending.get(fd))
    val wokenFds = readyFds.filter(fd => fdHasWaiter.get(fd))
    all {
      wPhase.get(w) == "DRV_ACQ",
      readyFds.size() > 0,
      shDrvLocked' = shDrvLocked.set(s, false),
      shWaitersCount' = shWaitersCount.set(s, shWaitersCount.get(s) - wokenFds.size()),
      fdEdgePending' = FDS.mapBy(fd => if (readyFds.contains(fd)) false else fdEdgePending.get(fd)),
      fdKernelReady' = FDS.mapBy(fd => if (wokenFds.contains(fd)) false else fdKernelReady.get(fd)),
      fdHasWaiter' = FDS.mapBy(fd => if (wokenFds.contains(fd)) false else fdHasWaiter.get(fd)),
      fdGen' = FDS.mapBy(fd => if (readyFds.contains(fd)) fdGen.get(fd) + 1 else fdGen.get(fd)),
      wPhase' = wPhase.set(w, "DRV_DISPATCH"),
      wShard' = wShard, // keep wShard=s until finishDispatch completes handoff!
      wInbox' = wInbox, wGotCover' = wGotCover, wCoverShard' = wCoverShard,
      wClaimedTgt' = wClaimedTgt, wClaimedShard' = wClaimedShard,
      shArmed' = shArmed, shCoverWaking' = shCoverWaking, shDrvSleeping' = shDrvSleeping,
      shDrvWid' = shDrvWid, shWakePending' = shWakePending,
      pParked' = pParked, pWaking' = pWaking, eParked' = eParked, eWaking' = eWaking,
      ioDrvBits' = ioDrvBits, ulockSignal' = ulockSignal,
      nowTick' = nowTick, timerEpoch' = timerEpoch, timerScanBit' = timerScanBit,
      timerMinDl' = timerMinDl, twNextDl' = twNextDl, wRepubOldEp' = wRepubOldEp,
      wRepubActive' = wRepubActive, wRepubSnapshotMin' = wRepubSnapshotMin,
      timerSpinAborts' = timerSpinAborts,
      bugUncoveredStall' = bugUncoveredStall, bugStaleCoverLockout' = bugStaleCoverLockout,
      bugLostInboxWake' = bugLostInboxWake, bugTimerStaleSpin' = bugTimerStaleSpin,
      bugLostTimerDl' = bugLostTimerDl,
    }
  }

  // 5b. P89 UNIFIED driverFinishDispatch:
  //     NO fragile nev==1 / active_p >= half_p bypass!
  //     Checks EVERY shard s: if shWaitersCount[s] > 0 && !shDrvLocked[s] && shCoverWaking[s] == 0,
  //     wakes a distinct free parked worker via wCoverShard[tgt] = s + 1!
  action driverFinishDispatch(w: int): bool = {
    val uncov0 = (shWaitersCount.get(0) > 0 and not(shDrvLocked.get(0)) and shCoverWaking.get(0) == 0)
    val uncov1 = (shWaitersCount.get(1) > 0 and not(shDrvLocked.get(1)) and shCoverWaking.get(1) == 0)
    val t0 = if (uncov0) pickFreeCoverWorker(pParked, eParked, wCoverShard) else -1
    val pp1 = if (t0 >= 0 and PCORES.contains(t0)) pParked.exclude(Set(t0)) else pParked
    val ep1 = if (t0 >= 0 and ECORES.contains(t0)) eParked.exclude(Set(t0)) else eParked
    val wcs1 = if (t0 >= 0) wCoverShard.set(t0, 1) else wCoverShard
    val t1 = if (uncov1) pickFreeCoverWorker(pp1, ep1, wcs1) else -1
    val pp2 = if (t1 >= 0 and PCORES.contains(t1)) pp1.exclude(Set(t1)) else pp1
    val ep2 = if (t1 >= 0 and ECORES.contains(t1)) ep1.exclude(Set(t1)) else ep1
    val pw1 = if (t0 >= 0 and PCORES.contains(t0)) pWaking.union(Set(t0)) else pWaking
    val ew1 = if (t0 >= 0 and ECORES.contains(t0)) eWaking.union(Set(t0)) else eWaking
    val pw2 = if (t1 >= 0 and PCORES.contains(t1)) pw1.union(Set(t1)) else pw1
    val ew2 = if (t1 >= 0 and ECORES.contains(t1)) ew1.union(Set(t1)) else ew1
    val wcs2 = if (t1 >= 0) wcs1.set(t1, 2) else wcs1
    val cw1 = if (t0 >= 0) shCoverWaking.set(0, t0 + 2) else shCoverWaking
    val cw2 = if (t1 >= 0) cw1.set(1, t1 + 2) else cw1
    val sig1 = if (t0 >= 0) ulockSignal.set(t0, true) else ulockSignal
    val sig2 = if (t1 >= 0) sig1.set(t1, true) else sig1
    all {
      wPhase.get(w) == "DRV_DISPATCH",
      wPhase' = wPhase.set(w, "RUN"),
      wShard' = wShard.set(w, -1),
      pParked' = pp2, eParked' = ep2, pWaking' = pw2, eWaking' = ew2,
      wCoverShard' = wcs2, shCoverWaking' = cw2, ulockSignal' = sig2,
      wInbox' = wInbox, wGotCover' = wGotCover,
      wClaimedTgt' = wClaimedTgt, wClaimedShard' = wClaimedShard,
      shArmed' = shArmed, shWaitersCount' = shWaitersCount, shDrvLocked' = shDrvLocked,
      shDrvSleeping' = shDrvSleeping, shDrvWid' = shDrvWid, shWakePending' = shWakePending,
      ioDrvBits' = ioDrvBits,
      fdKernelReady' = fdKernelReady, fdEdgePending' = fdEdgePending,
      fdHasWaiter' = fdHasWaiter, fdGen' = fdGen,
      nowTick' = nowTick, timerEpoch' = timerEpoch, timerScanBit' = timerScanBit,
      timerMinDl' = timerMinDl, twNextDl' = twNextDl, wRepubOldEp' = wRepubOldEp,
      wRepubActive' = wRepubActive, wRepubSnapshotMin' = wRepubSnapshotMin,
      timerSpinAborts' = timerSpinAborts,
      bugUncoveredStall' = bugUncoveredStall, bugStaleCoverLockout' = bugStaleCoverLockout,
      bugLostInboxWake' = bugLostInboxWake, bugTimerStaleSpin' = bugTimerStaleSpin,
      bugLostTimerDl' = bugLostTimerDl,
    }
  }

  // 5c. Driver in DRV_ACQ saw 0 events -> either abort (with unified waiters_count handoff!)
  //     or enter DRV_SLEEP (and ensure the other shard is covered!).
  action driverEnterSleep(w: int): bool = {
    val s = wShard.get(w)
    val other = 1 - s
    val readyFds = FDS.filter(fd => fdShard(fd) == s and fdEdgePending.get(fd))
    val abortInbox = wInbox.get(w) > 0
    val abortTimer = (timerMinDl > 0 and timerMinDl <= nowTick)
    val tgtSelf = pickFreeCoverWorker(pParked, eParked, wCoverShard)
    val needSelfCov = (shWaitersCount.get(s) > 0 and shCoverWaking.get(s) == 0 and tgtSelf >= 0)
    val needOtherCov = (shWaitersCount.get(other) > 0 and not(shDrvLocked.get(other)) and
                        shCoverWaking.get(other) == 0 and tgtSelf >= 0)
    all {
      wPhase.get(w) == "DRV_ACQ",
      readyFds.size() == 0,
      if (abortInbox or abortTimer) {
        // Abort driver: release driver_locked=0 AND immediately hand off coverage if waiters_count > 0!
        // On abortTimer, if no shard actually has a due timer, atomically trigger immediate republish
        // (matching io/reactor.scm:936 %timer-poll-all-due! + P89 retry republish!).
        val anyActuallyDue = WORKERS.exists(i => twNextDl.get(i) > 0 and twNextDl.get(i) <= nowTick)
        val activeDls = WORKERS.map(i => twNextDl.get(i)).filter(d => d > 0)
        val freshMin = if (activeDls.size() == 0) 0 else minSet(activeDls)
        all {
          shDrvLocked' = shDrvLocked.set(s, false),
          shDrvSleeping' = shDrvSleeping,
          shDrvWid' = shDrvWid,
          ioDrvBits' = ioDrvBits,
          wPhase' = wPhase.set(w, "RUN"),
          wShard' = wShard.set(w, -1),
          if (needSelfCov) {
            all {
              wCoverShard' = wCoverShard.set(tgtSelf, s + 1),
              shCoverWaking' = shCoverWaking.set(s, tgtSelf + 2),
              ulockSignal' = ulockSignal.set(tgtSelf, true),
              pParked' = if (PCORES.contains(tgtSelf)) pParked.exclude(Set(tgtSelf)) else pParked,
              pWaking' = if (PCORES.contains(tgtSelf)) pWaking.union(Set(tgtSelf)) else pWaking,
              eParked' = if (ECORES.contains(tgtSelf)) eParked.exclude(Set(tgtSelf)) else eParked,
              eWaking' = if (ECORES.contains(tgtSelf)) eWaking.union(Set(tgtSelf)) else eWaking,
            }
          } else {
            all {
              wCoverShard' = wCoverShard, shCoverWaking' = shCoverWaking, ulockSignal' = ulockSignal,
              pParked' = pParked, pWaking' = pWaking, eParked' = eParked, eWaking' = eWaking,
            }
          },
          // On timer abort, %timer-poll-all-due! drains & republishes with bounded retry -> resets stale spin!
          if (abortTimer and not(anyActuallyDue)) {
            all {
              timerMinDl' = freshMin,
              timerEpoch' = (timerEpoch + 1) % 32,
              timerScanBit' = false,
              timerSpinAborts' = 0,
              bugTimerStaleSpin' = bugTimerStaleSpin,
            }
          } else {
            all {
              timerMinDl' = timerMinDl,
              timerEpoch' = timerEpoch,
              timerScanBit' = timerScanBit,
              timerSpinAborts' = if (abortTimer) timerSpinAborts + 1 else timerSpinAborts,
              bugTimerStaleSpin' = (bugTimerStaleSpin or
                (abortTimer and timerSpinAborts + 1 >= 3 and not(anyActuallyDue))),
            }
          },
        }
      } else {
        // Enter blocking kevent on shard s; also ensure the OTHER shard is covered!
        all {
          shDrvLocked' = shDrvLocked,
          shDrvSleeping' = shDrvSleeping.set(s, 1),
          shDrvWid' = shDrvWid.set(s, w),
          ioDrvBits' = ioDrvBits.union(Set(w)),
          wPhase' = wPhase.set(w, "DRV_SLEEP"),
          wShard' = wShard,
          if (needOtherCov) {
            all {
              wCoverShard' = wCoverShard.set(tgtSelf, other + 1),
              shCoverWaking' = shCoverWaking.set(other, tgtSelf + 2),
              ulockSignal' = ulockSignal.set(tgtSelf, true),
              pParked' = if (PCORES.contains(tgtSelf)) pParked.exclude(Set(tgtSelf)) else pParked,
              pWaking' = if (PCORES.contains(tgtSelf)) pWaking.union(Set(tgtSelf)) else pWaking,
              eParked' = if (ECORES.contains(tgtSelf)) eParked.exclude(Set(tgtSelf)) else eParked,
              eWaking' = if (ECORES.contains(tgtSelf)) eWaking.union(Set(tgtSelf)) else eWaking,
            }
          } else {
            all {
              wCoverShard' = wCoverShard, shCoverWaking' = shCoverWaking, ulockSignal' = ulockSignal,
              pParked' = pParked, pWaking' = pWaking, eParked' = eParked, eWaking' = eWaking,
            }
          },
          timerMinDl' = timerMinDl, timerEpoch' = timerEpoch, timerScanBit' = timerScanBit,
          timerSpinAborts' = timerSpinAborts, bugTimerStaleSpin' = bugTimerStaleSpin,
        }
      },
      wInbox' = wInbox, wGotCover' = wGotCover,
      wClaimedTgt' = wClaimedTgt, wClaimedShard' = wClaimedShard,
      shArmed' = shArmed, shWaitersCount' = shWaitersCount, shWakePending' = shWakePending,
      fdKernelReady' = fdKernelReady, fdEdgePending' = fdEdgePending,
      fdHasWaiter' = fdHasWaiter, fdGen' = fdGen,
      nowTick' = nowTick, twNextDl' = twNextDl, wRepubOldEp' = wRepubOldEp,
      wRepubActive' = wRepubActive, wRepubSnapshotMin' = wRepubSnapshotMin,
      bugUncoveredStall' = bugUncoveredStall, bugStaleCoverLockout' = bugStaleCoverLockout,
      bugLostInboxWake' = bugLostInboxWake, bugLostTimerDl' = bugLostTimerDl,
    }
  }

  // 5d. Blocking driver in DRV_SLEEP wakes (FD event, EVFILT_USER wake, OR timeout/EINTR!)
  //     P89 FIX: when n == 0 (for ANY reason, including timeout/EINTR!), if shWaitersCount[s] > 0,
  //     ALWAYS calls ensure_shard_covered(s)!
  action driverWakeFromSleep(w: int, isTimeout: bool): bool = {
    val s = wShard.get(w)
    val readyFds = FDS.filter(fd => fdShard(fd) == s and fdEdgePending.get(fd))
    val wokenFds = readyFds.filter(fd => fdHasWaiter.get(fd))
    val sawWake = shWakePending.get(s)
    val tgt = pickFreeCoverWorker(pParked, eParked, wCoverShard)
    val needCov = (shWaitersCount.get(s) > 0 and shCoverWaking.get(s) == 0 and tgt >= 0)
    all {
      wPhase.get(w) == "DRV_SLEEP",
      isTimeout or readyFds.size() > 0 or sawWake,
      shDrvSleeping' = shDrvSleeping.set(s, 0),
      shDrvWid' = shDrvWid.set(s, -1),
      ioDrvBits' = ioDrvBits.exclude(Set(w)),
      shDrvLocked' = shDrvLocked.set(s, false),
      shWakePending' = shWakePending.set(s, false),
      if (readyFds.size() > 0) {
        all {
          shWaitersCount' = shWaitersCount.set(s, shWaitersCount.get(s) - wokenFds.size()),
          fdEdgePending' = FDS.mapBy(fd => if (readyFds.contains(fd)) false else fdEdgePending.get(fd)),
          fdKernelReady' = FDS.mapBy(fd => if (wokenFds.contains(fd)) false else fdKernelReady.get(fd)),
          fdHasWaiter' = FDS.mapBy(fd => if (wokenFds.contains(fd)) false else fdHasWaiter.get(fd)),
          fdGen' = FDS.mapBy(fd => if (readyFds.contains(fd)) fdGen.get(fd) + 1 else fdGen.get(fd)),
          wPhase' = wPhase.set(w, "DRV_DISPATCH"),
          wShard' = wShard, // stays s until driverFinishDispatch
          wCoverShard' = wCoverShard, shCoverWaking' = shCoverWaking,
          pParked' = pParked, pWaking' = pWaking, eParked' = eParked, eWaking' = eWaking,
          ulockSignal' = ulockSignal,
        }
      } else {
        all {
          shWaitersCount' = shWaitersCount,
          fdEdgePending' = fdEdgePending, fdKernelReady' = fdKernelReady,
          fdHasWaiter' = fdHasWaiter, fdGen' = fdGen,
          wPhase' = wPhase.set(w, "RUN"),
          wShard' = wShard.set(w, -1),
          // P89: ALWAYS cover shard if waiters_count > 0, even on timeout/EINTR!
          if (needCov) {
            all {
              wCoverShard' = wCoverShard.set(tgt, s + 1),
              shCoverWaking' = shCoverWaking.set(s, tgt + 2),
              pParked' = if (PCORES.contains(tgt)) pParked.exclude(Set(tgt)) else pParked,
              pWaking' = if (PCORES.contains(tgt)) pWaking.union(Set(tgt)) else pWaking,
              eParked' = if (ECORES.contains(tgt)) eParked.exclude(Set(tgt)) else eParked,
              eWaking' = if (ECORES.contains(tgt)) eWaking.union(Set(tgt)) else eWaking,
              ulockSignal' = ulockSignal.set(tgt, true),
            }
          } else {
            all {
              wCoverShard' = wCoverShard, shCoverWaking' = shCoverWaking,
              pParked' = pParked, pWaking' = pWaking, eParked' = eParked, eWaking' = eWaking,
              ulockSignal' = ulockSignal,
            }
          }
        }
      },
      wInbox' = wInbox, wGotCover' = wGotCover,
      wClaimedTgt' = wClaimedTgt, wClaimedShard' = wClaimedShard,
      shArmed' = shArmed,
      nowTick' = nowTick, timerEpoch' = timerEpoch, timerScanBit' = timerScanBit,
      timerMinDl' = timerMinDl, twNextDl' = twNextDl, wRepubOldEp' = wRepubOldEp,
      wRepubActive' = wRepubActive, wRepubSnapshotMin' = wRepubSnapshotMin,
      timerSpinAborts' = timerSpinAborts,
      bugUncoveredStall' = bugUncoveredStall, bugStaleCoverLockout' = bugStaleCoverLockout,
      bugLostInboxWake' = bugLostInboxWake, bugTimerStaleSpin' = bugTimerStaleSpin,
      bugLostTimerDl' = bugLostTimerDl,
    }
  }

  // 6a. Worker begins OS park
  action workerBeginPark(w: int): bool = all {
    wPhase.get(w) == "RUN",
    wInbox.get(w) == 0,
    SHARDS.forall(s => shArmed.get(s) == 0 or shDrvLocked.get(s)),
    pParked' = if (PCORES.contains(w)) pParked.union(Set(w)) else pParked,
    eParked' = if (ECORES.contains(w)) eParked.union(Set(w)) else eParked,
    ulockSignal' = ulockSignal.set(w, false),
    wPhase' = wPhase.set(w, "PARK_BEGIN"),
    wShard' = wShard, wInbox' = wInbox, wGotCover' = wGotCover, wCoverShard' = wCoverShard,
    wClaimedTgt' = wClaimedTgt, wClaimedShard' = wClaimedShard,
    shArmed' = shArmed, shWaitersCount' = shWaitersCount, shDrvLocked' = shDrvLocked,
    shCoverWaking' = shCoverWaking, shDrvSleeping' = shDrvSleeping, shDrvWid' = shDrvWid,
    shWakePending' = shWakePending, pWaking' = pWaking, eWaking' = eWaking, ioDrvBits' = ioDrvBits,
    fdKernelReady' = fdKernelReady, fdEdgePending' = fdEdgePending,
    fdHasWaiter' = fdHasWaiter, fdGen' = fdGen,
    nowTick' = nowTick, timerEpoch' = timerEpoch, timerScanBit' = timerScanBit,
    timerMinDl' = timerMinDl, twNextDl' = twNextDl, wRepubOldEp' = wRepubOldEp,
    wRepubActive' = wRepubActive, wRepubSnapshotMin' = wRepubSnapshotMin,
    timerSpinAborts' = timerSpinAborts,
    bugUncoveredStall' = bugUncoveredStall, bugStaleCoverLockout' = bugStaleCoverLockout,
    bugLostInboxWake' = bugLostInboxWake, bugTimerStaleSpin' = bugTimerStaleSpin,
    bugLostTimerDl' = bugLostTimerDl,
  }

  // 6b. Worker in PARK_BEGIN runs Dekker check & either aborts (O(1) leave_wait) or sleeps
  action workerDekkerPark(w: int): bool = {
    val uncov = SHARDS.exists(s => shArmed.get(s) > 0 and not(shDrvLocked.get(s)))
    val hasWork = wInbox.get(w) > 0
    val cs = wCoverShard.get(w)
    val mine = w + 2
    all {
      wPhase.get(w) == "PARK_BEGIN",
      if (hasWork or uncov or cs > 0) {
        all {
          pParked' = pParked.exclude(Set(w)),
          pWaking' = pWaking.exclude(Set(w)),
          eParked' = eParked.exclude(Set(w)),
          eWaking' = eWaking.exclude(Set(w)),
          wCoverShard' = wCoverShard.set(w, 0),
          shCoverWaking' = if (cs > 0 and shCoverWaking.get(cs - 1) == mine)
                             shCoverWaking.set(cs - 1, 0)
                           else shCoverWaking,
          wPhase' = wPhase.set(w, "RUN"),
          wGotCover' = wGotCover.set(w, cs),
        }
      } else {
        all {
          pParked' = pParked, pWaking' = pWaking, eParked' = eParked, eWaking' = eWaking,
          wCoverShard' = wCoverShard, shCoverWaking' = shCoverWaking,
          wPhase' = wPhase.set(w, "PARK_SLEEP"),
          wGotCover' = wGotCover,
        }
      },
      wShard' = wShard, wInbox' = wInbox,
      wClaimedTgt' = wClaimedTgt, wClaimedShard' = wClaimedShard,
      shArmed' = shArmed, shWaitersCount' = shWaitersCount, shDrvLocked' = shDrvLocked,
      shDrvSleeping' = shDrvSleeping, shDrvWid' = shDrvWid, shWakePending' = shWakePending,
      ioDrvBits' = ioDrvBits, ulockSignal' = ulockSignal,
      fdKernelReady' = fdKernelReady, fdEdgePending' = fdEdgePending,
      fdHasWaiter' = fdHasWaiter, fdGen' = fdGen,
      nowTick' = nowTick, timerEpoch' = timerEpoch, timerScanBit' = timerScanBit,
      timerMinDl' = timerMinDl, twNextDl' = twNextDl, wRepubOldEp' = wRepubOldEp,
      wRepubActive' = wRepubActive, wRepubSnapshotMin' = wRepubSnapshotMin,
      timerSpinAborts' = timerSpinAborts,
      bugUncoveredStall' = bugUncoveredStall, bugStaleCoverLockout' = bugStaleCoverLockout,
      bugLostInboxWake' = bugLostInboxWake, bugTimerStaleSpin' = bugTimerStaleSpin,
      bugLostTimerDl' = bugLostTimerDl,
    }
  }

  // 6c. Worker leaves PARK_SLEEP via O(1) atomic exchange on wCoverShard[w]
  action workerLeavePark(w: int, spurious: bool): bool = {
    val cs = wCoverShard.get(w)
    val mine = w + 2
    all {
      wPhase.get(w) == "PARK_SLEEP",
      ulockSignal.get(w) or spurious,
      pParked' = pParked.exclude(Set(w)),
      pWaking' = pWaking.exclude(Set(w)),
      eParked' = eParked.exclude(Set(w)),
      eWaking' = eWaking.exclude(Set(w)),
      wCoverShard' = wCoverShard.set(w, 0),
      shCoverWaking' = if (cs > 0 and shCoverWaking.get(cs - 1) == mine)
                         shCoverWaking.set(cs - 1, 0)
                       else shCoverWaking,
      ulockSignal' = ulockSignal.set(w, false),
      wPhase' = wPhase.set(w, "RUN"),
      wGotCover' = wGotCover.set(w, cs),
      wShard' = wShard, wInbox' = wInbox,
      wClaimedTgt' = wClaimedTgt, wClaimedShard' = wClaimedShard,
      shArmed' = shArmed, shWaitersCount' = shWaitersCount, shDrvLocked' = shDrvLocked,
      shDrvSleeping' = shDrvSleeping, shDrvWid' = shDrvWid, shWakePending' = shWakePending,
      ioDrvBits' = ioDrvBits,
      fdKernelReady' = fdKernelReady, fdEdgePending' = fdEdgePending,
      fdHasWaiter' = fdHasWaiter, fdGen' = fdGen,
      nowTick' = nowTick, timerEpoch' = timerEpoch, timerScanBit' = timerScanBit,
      timerMinDl' = timerMinDl, twNextDl' = twNextDl, wRepubOldEp' = wRepubOldEp,
      wRepubActive' = wRepubActive, wRepubSnapshotMin' = wRepubSnapshotMin,
      timerSpinAborts' = timerSpinAborts,
      bugUncoveredStall' = bugUncoveredStall, bugStaleCoverLockout' = bugStaleCoverLockout,
      bugLostInboxWake' = bugLostInboxWake, bugTimerStaleSpin' = bugTimerStaleSpin,
      bugLostTimerDl' = bugLostTimerDl,
    }
  }

  // 7. Cross-worker inbox push + P89 high32-aware targeted wake (fixes BUG-5!)
  action routeToInbox(src: int, dst: int): bool = all {
    wPhase.get(src) == "RUN",
    src != dst,
    PCORES.contains(dst),
    wInbox.get(dst) < 2,
    wInbox' = wInbox.set(dst, wInbox.get(dst) + 1),
    if (pParked.contains(dst)) {
      all {
        pParked' = pParked.exclude(Set(dst)),
        pWaking' = pWaking.union(Set(dst)),
        ulockSignal' = ulockSignal.set(dst, true),
        shDrvSleeping' = shDrvSleeping,
        shWakePending' = shWakePending,
      }
    } else if (pWaking.contains(dst)) {
      // P89 BUG-5 FIX: dst is in high32 waking (e.g. preempted COVER_CLAIM) -> signal immediately!
      all {
        pParked' = pParked, pWaking' = pWaking,
        ulockSignal' = ulockSignal.set(dst, true),
        shDrvSleeping' = shDrvSleeping,
        shWakePending' = shWakePending,
      }
    } else if (ioDrvBits.contains(dst)) {
      all {
        pParked' = pParked, pWaking' = pWaking, ulockSignal' = ulockSignal,
        shDrvSleeping' = SHARDS.mapBy(s =>
          if (shDrvWid.get(s) == dst and shDrvSleeping.get(s) == 1) 2 else shDrvSleeping.get(s)),
        shWakePending' = SHARDS.mapBy(s =>
          if (shDrvWid.get(s) == dst and shDrvSleeping.get(s) == 1) true else shWakePending.get(s)),
      }
    } else {
      all {
        pParked' = pParked, pWaking' = pWaking, ulockSignal' = ulockSignal,
        shDrvSleeping' = shDrvSleeping, shWakePending' = shWakePending,
      }
    },
    wPhase' = wPhase, wShard' = wShard, wGotCover' = wGotCover, wCoverShard' = wCoverShard,
    wClaimedTgt' = wClaimedTgt, wClaimedShard' = wClaimedShard,
    shArmed' = shArmed, shWaitersCount' = shWaitersCount, shDrvLocked' = shDrvLocked,
    shCoverWaking' = shCoverWaking, shDrvWid' = shDrvWid,
    eParked' = eParked, eWaking' = eWaking, ioDrvBits' = ioDrvBits,
    fdKernelReady' = fdKernelReady, fdEdgePending' = fdEdgePending,
    fdHasWaiter' = fdHasWaiter, fdGen' = fdGen,
    nowTick' = nowTick, timerEpoch' = timerEpoch, timerScanBit' = timerScanBit,
    timerMinDl' = timerMinDl, twNextDl' = twNextDl, wRepubOldEp' = wRepubOldEp,
    wRepubActive' = wRepubActive, wRepubSnapshotMin' = wRepubSnapshotMin,
    timerSpinAborts' = timerSpinAborts,
    bugUncoveredStall' = bugUncoveredStall, bugStaleCoverLockout' = bugStaleCoverLockout,
    bugLostInboxWake' = bugLostInboxWake, bugTimerStaleSpin' = bugTimerStaleSpin,
    bugLostTimerDl' = bugLostTimerDl,
  }

  action popOwnInbox(w: int): bool = all {
    wPhase.get(w) == "RUN",
    wInbox.get(w) > 0,
    wInbox' = wInbox.set(w, wInbox.get(w) - 1),
    wPhase' = wPhase, wShard' = wShard, wGotCover' = wGotCover, wCoverShard' = wCoverShard,
    wClaimedTgt' = wClaimedTgt, wClaimedShard' = wClaimedShard,
    shArmed' = shArmed, shWaitersCount' = shWaitersCount, shDrvLocked' = shDrvLocked,
    shCoverWaking' = shCoverWaking, shDrvSleeping' = shDrvSleeping, shDrvWid' = shDrvWid,
    shWakePending' = shWakePending, pParked' = pParked, pWaking' = pWaking,
    eParked' = eParked, eWaking' = eWaking, ioDrvBits' = ioDrvBits, ulockSignal' = ulockSignal,
    fdKernelReady' = fdKernelReady, fdEdgePending' = fdEdgePending,
    fdHasWaiter' = fdHasWaiter, fdGen' = fdGen,
    nowTick' = nowTick, timerEpoch' = timerEpoch, timerScanBit' = timerScanBit,
    timerMinDl' = timerMinDl, twNextDl' = twNextDl, wRepubOldEp' = wRepubOldEp,
    wRepubActive' = wRepubActive, wRepubSnapshotMin' = wRepubSnapshotMin,
    timerSpinAborts' = timerSpinAborts,
    bugUncoveredStall' = bugUncoveredStall, bugStaleCoverLockout' = bugStaleCoverLockout,
    bugLostInboxWake' = bugLostInboxWake, bugTimerStaleSpin' = bugTimerStaleSpin,
    bugLostTimerDl' = bugLostTimerDl,
  }

  // 8. P89 Livelock-Free Timer Subsystem (FIBER_TIMER_SCAN_BIT + bounded retry):
  //    8a. scheduleTimer: read-only fast-skip when (timerMinDl > 0 && dl >= timerMinDl && !timerScanBit)!
  action scheduleTimer(w: int, delta: int): bool = {
    val dl = nowTick + delta
    val curTw = twNextDl.get(w)
    val nextTw = if (curTw == 0 or dl < curTw) dl else curTw
    val tighten = (timerMinDl == 0 or dl < timerMinDl)
    val mustWrite = (tighten or timerScanBit)
    all {
      wPhase.get(w) == "RUN",
      twNextDl' = twNextDl.set(w, nextTw),
      timerEpoch' = if (mustWrite) (timerEpoch + 1) % 32 else timerEpoch,
      timerMinDl' = if (tighten) dl else timerMinDl,
      timerScanBit' = timerScanBit,
      wPhase' = wPhase, wShard' = wShard, wInbox' = wInbox, wGotCover' = wGotCover,
      wCoverShard' = wCoverShard, wClaimedTgt' = wClaimedTgt, wClaimedShard' = wClaimedShard,
      shArmed' = shArmed, shWaitersCount' = shWaitersCount, shDrvLocked' = shDrvLocked,
      shCoverWaking' = shCoverWaking, shDrvSleeping' = shDrvSleeping, shDrvWid' = shDrvWid,
      shWakePending' = shWakePending, pParked' = pParked, pWaking' = pWaking,
      eParked' = eParked, eWaking' = eWaking, ioDrvBits' = ioDrvBits, ulockSignal' = ulockSignal,
      fdKernelReady' = fdKernelReady, fdEdgePending' = fdEdgePending,
      fdHasWaiter' = fdHasWaiter, fdGen' = fdGen,
      nowTick' = nowTick, wRepubOldEp' = wRepubOldEp, wRepubActive' = wRepubActive,
      wRepubSnapshotMin' = wRepubSnapshotMin, timerSpinAborts' = timerSpinAborts,
      bugUncoveredStall' = bugUncoveredStall, bugStaleCoverLockout' = bugStaleCoverLockout,
      bugLostInboxWake' = bugLostInboxWake, bugTimerStaleSpin' = bugTimerStaleSpin,
      bugLostTimerDl' = bugLostTimerDl,
    }
  }

  //    8b. Drain expired shards, set FIBER_TIMER_SCAN_BIT, snapshot epoch & scan shards
  action timerDrainAndBeginRepub(w: int): bool = {
    val drainedTw = WORKERS.mapBy(i =>
      if (twNextDl.get(i) > 0 and twNextDl.get(i) <= nowTick) 0 else twNextDl.get(i))
    val activeDls = WORKERS.map(i => drainedTw.get(i)).filter(d => d > 0)
    val snapMin = if (activeDls.size() == 0) 0 else minSet(activeDls)
    all {
      wPhase.get(w) == "RUN",
      not(wRepubActive.get(w)),
      timerMinDl > 0,
      timerMinDl <= nowTick,
      twNextDl' = drainedTw,
      timerScanBit' = true,
      wRepubOldEp' = wRepubOldEp.set(w, timerEpoch),
      wRepubSnapshotMin' = wRepubSnapshotMin.set(w, snapMin),
      wRepubActive' = wRepubActive.set(w, true),
      wPhase' = wPhase, wShard' = wShard, wInbox' = wInbox, wGotCover' = wGotCover,
      wCoverShard' = wCoverShard, wClaimedTgt' = wClaimedTgt, wClaimedShard' = wClaimedShard,
      shArmed' = shArmed, shWaitersCount' = shWaitersCount, shDrvLocked' = shDrvLocked,
      shCoverWaking' = shCoverWaking, shDrvSleeping' = shDrvSleeping, shDrvWid' = shDrvWid,
      shWakePending' = shWakePending, pParked' = pParked, pWaking' = pWaking,
      eParked' = eParked, eWaking' = eWaking, ioDrvBits' = ioDrvBits, ulockSignal' = ulockSignal,
      fdKernelReady' = fdKernelReady, fdEdgePending' = fdEdgePending,
      fdHasWaiter' = fdHasWaiter, fdGen' = fdGen,
      nowTick' = nowTick, timerEpoch' = timerEpoch, timerMinDl' = timerMinDl,
      timerSpinAborts' = timerSpinAborts,
      bugUncoveredStall' = bugUncoveredStall, bugStaleCoverLockout' = bugStaleCoverLockout,
      bugLostInboxWake' = bugLostInboxWake, bugTimerStaleSpin' = bugTimerStaleSpin,
      bugLostTimerDl' = bugLostTimerDl,
    }
  }

  //    8c. Finish republish CAS (with bounded in-C retry if epoch bumped during scan!)
  action timerFinishRepub(w: int): bool = {
    val snapMin = wRepubSnapshotMin.get(w)
    val liveDls = WORKERS.map(i => twNextDl.get(i)).filter(d => d > 0)
    val liveMin = if (liveDls.size() == 0) 0 else minSet(liveDls)
    val casOk = (timerScanBit and timerEpoch == wRepubOldEp.get(w))
    all {
      wRepubActive.get(w),
      wRepubActive' = wRepubActive.set(w, false),
      if (casOk) {
        all {
          timerMinDl' = snapMin,
          timerEpoch' = (timerEpoch + 1) % 32,
          timerScanBit' = false,
          timerSpinAborts' = 0,
        }
      } else if (timerMinDl > 0 and timerMinDl <= nowTick) {
        // Bounded retry in C immediately rescans live shards (50ns) and succeeds!
        all {
          timerMinDl' = liveMin,
          timerEpoch' = (timerEpoch + 1) % 32,
          timerScanBit' = false,
          timerSpinAborts' = 0,
        }
      } else {
        // Another worker already published a valid future timerMinDl > nowTick!
        // Tighten if liveMin < timerMinDl; never regress.
        all {
          timerMinDl' = if (liveMin > 0 and (timerMinDl == 0 or liveMin < timerMinDl)) liveMin else timerMinDl,
          timerEpoch' = (timerEpoch + 1) % 32,
          timerScanBit' = false,
          timerSpinAborts' = 0,
        }
      },
      wPhase' = wPhase, wShard' = wShard, wInbox' = wInbox, wGotCover' = wGotCover,
      wCoverShard' = wCoverShard, wClaimedTgt' = wClaimedTgt, wClaimedShard' = wClaimedShard,
      shArmed' = shArmed, shWaitersCount' = shWaitersCount, shDrvLocked' = shDrvLocked,
      shCoverWaking' = shCoverWaking, shDrvSleeping' = shDrvSleeping, shDrvWid' = shDrvWid,
      shWakePending' = shWakePending, pParked' = pParked, pWaking' = pWaking,
      eParked' = eParked, eWaking' = eWaking, ioDrvBits' = ioDrvBits, ulockSignal' = ulockSignal,
      fdKernelReady' = fdKernelReady, fdEdgePending' = fdEdgePending,
      fdHasWaiter' = fdHasWaiter, fdGen' = fdGen,
      nowTick' = nowTick, twNextDl' = twNextDl,
      wRepubOldEp' = wRepubOldEp, wRepubSnapshotMin' = wRepubSnapshotMin,
      bugUncoveredStall' = bugUncoveredStall, bugStaleCoverLockout' = bugStaleCoverLockout,
      bugLostInboxWake' = bugLostInboxWake, bugTimerStaleSpin' = bugTimerStaleSpin,
      bugLostTimerDl' = bugLostTimerDl,
    }
  }

  // 9. Advance monotonic clock & check all structural properties
  action tickClock = {
    // True production stall: FD has parked waiter + ready kernel data, shard has NO driver,
    // NO cover_waking, NO in-flight DRV_DISPATCH/COVER_CLAIM for shard s, AND idle workers are parked!
    val anyUncovStall = FDS.exists(fd => {
      val s = fdShard(fd)
      val inFlightHandoff = WORKERS.exists(w =>
        (wPhase.get(w) == "DRV_DISPATCH" and wShard.get(w) == s) or
        (wPhase.get(w) == "COVER_CLAIM" and wClaimedShard.get(w) == s) or
        (wPhase.get(w) == "RUN" and wGotCover.get(w) == s + 1))
      fdHasWaiter.get(fd) and fdKernelReady.get(fd) and
      not(shDrvLocked.get(s)) and shCoverWaking.get(s) == 0 and
      not(inFlightHandoff) and (pParked.size() > 0 or eParked.size() > 0)
    })
    // Stale cover_waking: cover_waking == w+2, yet w is RUN with wGotCover==0 and not parked/waking
    val anyStaleCover = SHARDS.exists(s => {
      val cw = shCoverWaking.get(s)
      if (cw >= 2) {
        val tw = cw - 2
        not(pParked.contains(tw)) and not(pWaking.contains(tw)) and
        not(eParked.contains(tw)) and not(eWaking.contains(tw)) and
        wGotCover.get(tw) == 0 and wPhase.get(tw) == "RUN"
      } else false
    })
    // Lost inbox wake: sleeping worker has inbox > 0 and no signal pending
    val anyLostInbox = WORKERS.exists(w =>
      wInbox.get(w) > 0 and (
        (wPhase.get(w) == "PARK_SLEEP" and not(ulockSignal.get(w))) or
        (wPhase.get(w) == "DRV_SLEEP" and not(shWakePending.get(wShard.get(w))))
      )
    )
    // Lost timer deadline: when not scanning, timerMinDl must be <= every active twNextDl[w]
    val anyLostTimer = (not(timerScanBit) and WORKERS.exists(w =>
      twNextDl.get(w) > 0 and (timerMinDl == 0 or timerMinDl > twNextDl.get(w))
    ))
    all {
      nowTick < 24,
      nowTick' = nowTick + 1,
      bugUncoveredStall' = (bugUncoveredStall or anyUncovStall),
      bugStaleCoverLockout' = (bugStaleCoverLockout or anyStaleCover),
      bugLostInboxWake' = (bugLostInboxWake or anyLostInbox),
      bugLostTimerDl' = (bugLostTimerDl or anyLostTimer),
      wPhase' = wPhase, wShard' = wShard, wInbox' = wInbox, wGotCover' = wGotCover,
      wCoverShard' = wCoverShard, wClaimedTgt' = wClaimedTgt, wClaimedShard' = wClaimedShard,
      shArmed' = shArmed, shWaitersCount' = shWaitersCount, shDrvLocked' = shDrvLocked,
      shCoverWaking' = shCoverWaking, shDrvSleeping' = shDrvSleeping, shDrvWid' = shDrvWid,
      shWakePending' = shWakePending, pParked' = pParked, pWaking' = pWaking,
      eParked' = eParked, eWaking' = eWaking, ioDrvBits' = ioDrvBits, ulockSignal' = ulockSignal,
      fdKernelReady' = fdKernelReady, fdEdgePending' = fdEdgePending,
      fdHasWaiter' = fdHasWaiter, fdGen' = fdGen,
      timerEpoch' = timerEpoch, timerScanBit' = timerScanBit, timerMinDl' = timerMinDl,
      twNextDl' = twNextDl, wRepubOldEp' = wRepubOldEp, wRepubActive' = wRepubActive,
      wRepubSnapshotMin' = wRepubSnapshotMin, timerSpinAborts' = timerSpinAborts,
      bugTimerStaleSpin' = bugTimerStaleSpin,
    }
  }

  action step = any {
    nondet fd = oneOf(FDS)
    kernelDeliver(fd),

    nondet w = oneOf(WORKERS)
    nondet fd = oneOf(FDS)
    workerParkFiberOnFd(w, fd),

    nondet w = oneOf(WORKERS)
    finishCoverClaim(w),

    nondet w = oneOf(WORKERS)
    nondet s = oneOf(SHARDS)
    workerAcquireDriver(w, s),

    nondet w = oneOf(WORKERS)
    driverPollNowaitHit(w),

    nondet w = oneOf(WORKERS)
    driverFinishDispatch(w),

    nondet w = oneOf(WORKERS)
    driverEnterSleep(w),

    nondet w = oneOf(WORKERS)
    nondet isTo = oneOf(Set(true, false))
    driverWakeFromSleep(w, isTo),

    nondet w = oneOf(WORKERS)
    workerBeginPark(w),

    nondet w = oneOf(WORKERS)
    workerDekkerPark(w),

    nondet w = oneOf(WORKERS)
    nondet sp = oneOf(Set(true, false))
    workerLeavePark(w, sp),

    nondet src = oneOf(WORKERS)
    nondet dst = oneOf(WORKERS)
    routeToInbox(src, dst),

    nondet w = oneOf(WORKERS)
    popOwnInbox(w),

    nondet w = oneOf(WORKERS)
    nondet delta = oneOf(Set(1, 2, 3))
    scheduleTimer(w, delta),

    nondet w = oneOf(WORKERS)
    timerDrainAndBeginRepub(w),

    nondet w = oneOf(WORKERS)
    timerFinishRepub(w),

    tickClock,
  }

  // ALL 7 coupled invariants verified simultaneously!
  val invWaitersCountExact =
    SHARDS.forall(s => shWaitersCount.get(s) == FDS.filter(fd => fdShard(fd) == s and fdHasWaiter.get(fd)).size())

  val invNoDoubleShardSameCoverWorker =
    SHARDS.forall(s1 => SHARDS.forall(s2 =>
      s1 == s2 or shCoverWaking.get(s1) < 2 or shCoverWaking.get(s1) != shCoverWaking.get(s2)))

  val invNoUncoveredStall    = not(bugUncoveredStall)
  val invNoStaleCoverLockout = not(bugStaleCoverLockout)
  val invNoLostInboxWake     = not(bugLostInboxWake)
  val invNoTimerStaleSpin    = not(bugTimerStaleSpin)
  val invNoLostTimerDeadline = not(bugLostTimerDl)

  val invAll = (invWaitersCountExact and
                invNoDoubleShardSameCoverWorker and
                invNoUncoveredStall and
                invNoStaleCoverLockout and
                invNoLostInboxWake and
                invNoTimerStaleSpin and
                invNoLostTimerDeadline)
}
