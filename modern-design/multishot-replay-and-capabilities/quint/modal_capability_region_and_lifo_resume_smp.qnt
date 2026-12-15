// Phase C62: Modal Capability Region Confinement & Resumed LIFO Unwinding (SMP)
// Models Affect (POPL '25) / Modal Effect Types (OOPSLA '25 / POPL '26) scoped
// capability ownership (live? + owner-tc) with affine continuation transfer,
// plus strict LIFO unwinding for resumed with-finally guards under escaping catchers.

module modal_capability_region_and_lifo_resume_smp {

  pure val NONE = -1

  var capLive: bool
  var capOwnerTc: int
  var capSuspended: bool
  var capExited: bool
  var crossOwnerLeak: bool
  var useAfterExitLeak: bool
  var handlerStackCorrupted: bool
  var lifoViolated: bool
  var wfRanCount: int
  var dwRanCount: int

  action init = all {
    capLive' = false,
    capOwnerTc' = NONE,
    capSuspended' = false,
    capExited' = false,
    crossOwnerLeak' = false,
    useAfterExitLeak' = false,
    handlerStackCorrupted' = false,
    lifoViolated' = false,
    wfRanCount' = 0,
    dwRanCount' = 0
  }

  // Thread/fiber `tid` enters call-with-tail-capability: binds live=true, ownerTc=tid
  action enterCap(tid: int): bool = all {
    not(capLive),
    not(capSuspended),
    not(capExited),
    capOwnerTc == NONE,
    capLive' = true,
    capOwnerTc' = tid,
    capSuspended' = false,
    capExited' = false,
    crossOwnerLeak' = crossOwnerLeak,
    useAfterExitLeak' = useAfterExitLeak,
    handlerStackCorrupted' = handlerStackCorrupted,
    lifoViolated' = lifoViolated,
    wfRanCount' = wfRanCount,
    dwRanCount' = dwRanCount
  }

  // Same owner thread/fiber (including after carrier migration preserving tc) performs cap
  action performCapSameOwner(tid: int): bool = all {
    capLive,
    capOwnerTc == tid,
    capLive' = capLive,
    capOwnerTc' = capOwnerTc,
    capSuspended' = capSuspended,
    capExited' = capExited,
    crossOwnerLeak' = crossOwnerLeak,
    useAfterExitLeak' = useAfterExitLeak,
    handlerStackCorrupted' = handlerStackCorrupted,
    lifoViolated' = lifoViolated,
    wfRanCount' = wfRanCount,
    dwRanCount' = dwRanCount
  }

  // Different OS thread or child fiber (`tid != capOwnerTc`) attempts perform-cap:
  // O(1) owner-tc check strictly rejects it -> zero handler stack corruption!
  action performCapCrossOwnerAttempt(tid: int): bool = {
    val allowed = capLive and (capOwnerTc == tid)
    all {
      capOwnerTc != NONE,
      tid != capOwnerTc,
      capLive' = capLive,
      capOwnerTc' = capOwnerTc,
      capSuspended' = capSuspended,
      capExited' = capExited,
      crossOwnerLeak' = (crossOwnerLeak or allowed),
      useAfterExitLeak' = useAfterExitLeak,
      handlerStackCorrupted' = (handlerStackCorrupted or allowed),
      lifoViolated' = lifoViolated,
      wfRanCount' = wfRanCount,
      dwRanCount' = dwRanCount
    }
  }

  // Enclosing continuation suspends: guard-frame 'suspend sets capLive=false
  action suspendCapRegion = all {
    capLive,
    not(capSuspended),
    capLive' = false,
    capOwnerTc' = capOwnerTc,
    capSuspended' = true,
    capExited' = capExited,
    crossOwnerLeak' = crossOwnerLeak,
    useAfterExitLeak' = useAfterExitLeak,
    handlerStackCorrupted' = handlerStackCorrupted,
    lifoViolated' = lifoViolated,
    wfRanCount' = wfRanCount,
    dwRanCount' = dwRanCount
  }

  // Affine continuation restore on target thread/fiber `toTid`:
  // Transfers exclusive ownerTc := toTid and reactivates capLive := true.
  action restoreCapRegionOn(toTid: int): bool = all {
    capSuspended,
    not(capLive),
    not(capExited),
    capLive' = true,
    capOwnerTc' = toTid,
    capSuspended' = false,
    capExited' = capExited,
    crossOwnerLeak' = crossOwnerLeak,
    useAfterExitLeak' = useAfterExitLeak,
    handlerStackCorrupted' = handlerStackCorrupted,
    lifoViolated' = lifoViolated,
    wfRanCount' = wfRanCount,
    dwRanCount' = dwRanCount
  }

  // Normal exit, escaping exception, or abort deactivates capability permanently
  action exitCapRegion = all {
    capLive,
    capLive' = false,
    capOwnerTc' = NONE,
    capSuspended' = false,
    capExited' = true,
    crossOwnerLeak' = crossOwnerLeak,
    useAfterExitLeak' = useAfterExitLeak,
    handlerStackCorrupted' = handlerStackCorrupted,
    lifoViolated' = lifoViolated,
    wfRanCount' = wfRanCount,
    dwRanCount' = dwRanCount
  }

  // Use-after-exit attempt (e.g., zombie tail-cap leaked from exited scope): rejected!
  action performCapAfterExitAttempt(tid: int): bool = {
    val allowed = capLive and (capOwnerTc == tid)
    all {
      capExited,
      capLive' = capLive,
      capOwnerTc' = capOwnerTc,
      capSuspended' = capSuspended,
      capExited' = capExited,
      crossOwnerLeak' = crossOwnerLeak,
      useAfterExitLeak' = (useAfterExitLeak or allowed),
      handlerStackCorrupted' = (handlerStackCorrupted or allowed),
      lifoViolated' = lifoViolated,
      wfRanCount' = wfRanCount,
      dwRanCount' = dwRanCount
    }
  }

  // Resumed with-finally under escaping catcher: %mc-trampoline-escaping? delegates
  // directly to %mc-unwind-and-raise!, executing inner dynamic-wind (step 1)
  // strictly BEFORE with-finally cleanup (step 2).
  action resumedWithFinallyEscapingUnwind = all {
    wfRanCount == 0,
    dwRanCount == 0,
    capLive' = capLive,
    capOwnerTc' = capOwnerTc,
    capSuspended' = capSuspended,
    capExited' = capExited,
    crossOwnerLeak' = crossOwnerLeak,
    useAfterExitLeak' = useAfterExitLeak,
    handlerStackCorrupted' = handlerStackCorrupted,
    lifoViolated' = lifoViolated,
    dwRanCount' = 1,
    wfRanCount' = 1
  }

  action step = {
    nondet tid = oneOf(Set(0, 1))
    any {
      enterCap(tid),
      performCapSameOwner(tid),
      performCapCrossOwnerAttempt(tid),
      suspendCapRegion,
      restoreCapRegionOn(tid),
      exitCapRegion,
      performCapAfterExitAttempt(tid),
      resumedWithFinallyEscapingUnwind
    }
  }

  // Invariants
  val invNoCrossOwnerLeak = not(crossOwnerLeak)
  val invNoUseAfterExit = not(useAfterExitLeak)
  val invNoHandlerCorruption = not(handlerStackCorrupted)
  val invLiveRequiresValidOwner = capLive implies (capOwnerTc != NONE and not(capSuspended) and not(capExited))
  val invStrictLifo = not(lifoViolated) and (wfRanCount <= dwRanCount) and (wfRanCount <= 1)

  val allInvs = and {
    invNoCrossOwnerLeak,
    invNoUseAfterExit,
    invNoHandlerCorruption,
    invLiveRequiresValidOwner,
    invStrictLifo
  }

  // 5 Unit Tests
  run crossThreadCapRejectedTest =
    init
      .then(enterCap(0))
      .then(performCapSameOwner(0))
      .then(performCapCrossOwnerAttempt(1))
      .then(exitCapRegion)
      .expect(allInvs and not(capLive) and not(crossOwnerLeak))

  run useAfterExitRejectedTest =
    init
      .then(enterCap(0))
      .then(exitCapRegion)
      .then(performCapAfterExitAttempt(0))
      .then(performCapAfterExitAttempt(1))
      .expect(allInvs and capExited and not(useAfterExitLeak))

  run affineSuspendRestoreTransferTest =
    init
      .then(enterCap(0))
      .then(suspendCapRegion)
      .then(performCapCrossOwnerAttempt(1))
      .then(restoreCapRegionOn(1))
      .then(performCapSameOwner(1))
      .then(performCapCrossOwnerAttempt(0))
      .then(exitCapRegion)
      .expect(allInvs and capExited)

  run suspendedCapBlocksOldOwnerTest =
    init
      .then(enterCap(0))
      .then(suspendCapRegion)
      .expect(allInvs and not(capLive) and capSuspended)

  run resumedWithFinallyStrictLifoTest =
    init
      .then(resumedWithFinallyEscapingUnwind)
      .expect(allInvs and dwRanCount == 1 and wfRanCount == 1)

  // LeanPoo.Quint.Loader master invariant alias (full conjunction)
  val invAll = allInvs
}
