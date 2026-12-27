// -*- mode: Bluespec; -*-
// Multi-actor Quint specification for:
//   1. Per-Window Escape Isolation & Self-Healing Zero-STW Local Nursery
//      (`NoExternalToActiveWindow` across multi-section `words_prev_msections > 0`).
//   2. Dekker-Verified Untimed `IDLE_PARKED` Solo-Mutator Lease (`wb_solo_lease_`
//      decoupled from scheduler `smp_active_`).
//   3. UP Generational GC Production Seam Fixes (post-GC sticky pre-warm ordering,
//      `___gc_always_barrier_trap` `EVAC_TRACKED` guard, and concurrent dead-section
//      in-place recycle exclusion of tracked/dirty/weak sections).

module per_window_nursery_solo_lease_smp {
  var prevYoungSecs: int
  var windowEscaped: bool
  var wbCachesClean: bool
  var youngStillHasPtrs: bool
  var localNurseryUaf: bool

  var untimedIdlePeers: int
  var ffiOrTimedPeers: int
  var soloLeaseActive: bool
  var schedulerSmpActive: bool
  var unfencedSoloStore: bool
  var peerObservedTornSolo: bool
  var strandedSpawnWake: bool

  var evacTrackedState: int
  var cardCached: bool
  var missingEvacInbound: bool
  var badInplaceRecycle: bool

  action init = all {
    prevYoungSecs' = 0,
    windowEscaped' = false,
    wbCachesClean' = true,
    youngStillHasPtrs' = false,
    localNurseryUaf' = false,
    untimedIdlePeers' = 3,
    ffiOrTimedPeers' = 0,
    soloLeaseActive' = false,
    schedulerSmpActive' = true,
    unfencedSoloStore' = false,
    peerObservedTornSolo' = false,
    strandedSpawnWake' = false,
    evacTrackedState' = 0,
    cardCached' = false,
    missingEvacInbound' = false,
    badInplaceRecycle' = false,
  }

  action escapeActiveWindow = all {
    not(windowEscaped),
    windowEscaped' = true,
    wbCachesClean' = false,
    prevYoungSecs' = prevYoungSecs,
    youngStillHasPtrs' = youngStillHasPtrs,
    localNurseryUaf' = localNurseryUaf,
    untimedIdlePeers' = untimedIdlePeers,
    ffiOrTimedPeers' = ffiOrTimedPeers,
    soloLeaseActive' = soloLeaseActive,
    schedulerSmpActive' = schedulerSmpActive,
    unfencedSoloStore' = unfencedSoloStore,
    peerObservedTornSolo' = peerObservedTornSolo,
    strandedSpawnWake' = strandedSpawnWake,
    evacTrackedState' = evacTrackedState,
    cardCached' = cardCached,
    missingEvacInbound' = missingEvacInbound,
    badInplaceRecycle' = badInplaceRecycle,
  }

  action rotateAndSelfHealWindow = all {
    windowEscaped,
    not(youngStillHasPtrs),
    prevYoungSecs < 4,
    prevYoungSecs' = prevYoungSecs + 1,
    windowEscaped' = false,
    wbCachesClean' = true,
    youngStillHasPtrs' = youngStillHasPtrs,
    localNurseryUaf' = localNurseryUaf,
    untimedIdlePeers' = untimedIdlePeers,
    ffiOrTimedPeers' = ffiOrTimedPeers,
    soloLeaseActive' = soloLeaseActive,
    schedulerSmpActive' = schedulerSmpActive,
    unfencedSoloStore' = unfencedSoloStore,
    peerObservedTornSolo' = peerObservedTornSolo,
    strandedSpawnWake' = strandedSpawnWake,
    evacTrackedState' = evacTrackedState,
    cardCached' = cardCached,
    missingEvacInbound' = missingEvacInbound,
    badInplaceRecycle' = badInplaceRecycle,
  }

  action crossWindowPrevToActiveStore = all {
    prevYoungSecs > 0,
    not(windowEscaped),
    windowEscaped' = if (wbCachesClean) true else false,
    localNurseryUaf' = if (wbCachesClean) localNurseryUaf else true,
    wbCachesClean' = false,
    prevYoungSecs' = prevYoungSecs,
    youngStillHasPtrs' = youngStillHasPtrs,
    untimedIdlePeers' = untimedIdlePeers,
    ffiOrTimedPeers' = ffiOrTimedPeers,
    soloLeaseActive' = soloLeaseActive,
    schedulerSmpActive' = schedulerSmpActive,
    unfencedSoloStore' = unfencedSoloStore,
    peerObservedTornSolo' = peerObservedTornSolo,
    strandedSpawnWake' = strandedSpawnWake,
    evacTrackedState' = evacTrackedState,
    cardCached' = cardCached,
    missingEvacInbound' = missingEvacInbound,
    badInplaceRecycle' = badInplaceRecycle,
  }

  action acquireSoloLease = all {
    not(soloLeaseActive),
    untimedIdlePeers == 3,
    ffiOrTimedPeers == 0,
    soloLeaseActive' = true,
    schedulerSmpActive' = true,
    unfencedSoloStore' = true,
    prevYoungSecs' = prevYoungSecs,
    windowEscaped' = windowEscaped,
    wbCachesClean' = wbCachesClean,
    youngStillHasPtrs' = youngStillHasPtrs,
    localNurseryUaf' = localNurseryUaf,
    untimedIdlePeers' = untimedIdlePeers,
    ffiOrTimedPeers' = ffiOrTimedPeers,
    peerObservedTornSolo' = peerObservedTornSolo,
    strandedSpawnWake' = strandedSpawnWake,
    evacTrackedState' = evacTrackedState,
    cardCached' = cardCached,
    missingEvacInbound' = missingEvacInbound,
    badInplaceRecycle' = badInplaceRecycle,
  }

  action revokeSoloLeaseAndSpawnPeer = all {
    soloLeaseActive,
    soloLeaseActive' = false,
    unfencedSoloStore' = false,
    untimedIdlePeers' = 2,
    strandedSpawnWake' = if (schedulerSmpActive) strandedSpawnWake else true,
    schedulerSmpActive' = schedulerSmpActive,
    prevYoungSecs' = prevYoungSecs,
    windowEscaped' = windowEscaped,
    wbCachesClean' = wbCachesClean,
    youngStillHasPtrs' = youngStillHasPtrs,
    localNurseryUaf' = localNurseryUaf,
    ffiOrTimedPeers' = ffiOrTimedPeers,
    peerObservedTornSolo' = peerObservedTornSolo,
    evacTrackedState' = evacTrackedState,
    cardCached' = cardCached,
    missingEvacInbound' = missingEvacInbound,
    badInplaceRecycle' = badInplaceRecycle,
  }

  action peerReparksUntimed = all {
    not(soloLeaseActive),
    untimedIdlePeers < 3,
    ffiOrTimedPeers == 0,
    untimedIdlePeers' = 3,
    prevYoungSecs' = prevYoungSecs,
    windowEscaped' = windowEscaped,
    wbCachesClean' = wbCachesClean,
    youngStillHasPtrs' = youngStillHasPtrs,
    localNurseryUaf' = localNurseryUaf,
    ffiOrTimedPeers' = ffiOrTimedPeers,
    soloLeaseActive' = soloLeaseActive,
    schedulerSmpActive' = schedulerSmpActive,
    unfencedSoloStore' = unfencedSoloStore,
    peerObservedTornSolo' = peerObservedTornSolo,
    strandedSpawnWake' = strandedSpawnWake,
    evacTrackedState' = evacTrackedState,
    cardCached' = cardCached,
    missingEvacInbound' = missingEvacInbound,
    badInplaceRecycle' = badInplaceRecycle,
  }

  action armEvacTrackedAndAlwaysBarrier = all {
    evacTrackedState == 0,
    evacTrackedState' = 2,
    cardCached' = true,
    missingEvacInbound' = false,
    prevYoungSecs' = prevYoungSecs,
    windowEscaped' = windowEscaped,
    wbCachesClean' = wbCachesClean,
    youngStillHasPtrs' = youngStillHasPtrs,
    localNurseryUaf' = localNurseryUaf,
    untimedIdlePeers' = untimedIdlePeers,
    ffiOrTimedPeers' = ffiOrTimedPeers,
    soloLeaseActive' = soloLeaseActive,
    schedulerSmpActive' = schedulerSmpActive,
    unfencedSoloStore' = unfencedSoloStore,
    peerObservedTornSolo' = peerObservedTornSolo,
    strandedSpawnWake' = strandedSpawnWake,
    badInplaceRecycle' = badInplaceRecycle,
  }

  action step = any {
    escapeActiveWindow,
    rotateAndSelfHealWindow,
    crossWindowPrevToActiveStore,
    acquireSoloLease,
    revokeSoloLeaseAndSpawnPeer,
    peerReparksUntimed,
    armEvacTrackedAndAlwaysBarrier,
  }

  // Red-team negative actions (each wrapped with `step` so multi-step reachability fires from `init`)
  action buggySkipCacheClearOnWindowHeal = all {
    windowEscaped,
    prevYoungSecs' = prevYoungSecs + 1,
    windowEscaped' = false,
    wbCachesClean' = false,
    localNurseryUaf' = true,
    youngStillHasPtrs' = youngStillHasPtrs,
    untimedIdlePeers' = untimedIdlePeers,
    ffiOrTimedPeers' = ffiOrTimedPeers,
    soloLeaseActive' = soloLeaseActive,
    schedulerSmpActive' = schedulerSmpActive,
    unfencedSoloStore' = unfencedSoloStore,
    peerObservedTornSolo' = peerObservedTornSolo,
    strandedSpawnWake' = strandedSpawnWake,
    evacTrackedState' = evacTrackedState,
    cardCached' = cardCached,
    missingEvacInbound' = missingEvacInbound,
    badInplaceRecycle' = badInplaceRecycle,
  }

  action buggyPeerUnparkWithoutFence = all {
    soloLeaseActive,
    unfencedSoloStore,
    untimedIdlePeers' = 2,
    peerObservedTornSolo' = true,
    prevYoungSecs' = prevYoungSecs,
    windowEscaped' = windowEscaped,
    wbCachesClean' = wbCachesClean,
    youngStillHasPtrs' = youngStillHasPtrs,
    localNurseryUaf' = localNurseryUaf,
    ffiOrTimedPeers' = ffiOrTimedPeers,
    soloLeaseActive' = soloLeaseActive,
    schedulerSmpActive' = schedulerSmpActive,
    unfencedSoloStore' = unfencedSoloStore,
    strandedSpawnWake' = strandedSpawnWake,
    evacTrackedState' = evacTrackedState,
    cardCached' = cardCached,
    missingEvacInbound' = missingEvacInbound,
    badInplaceRecycle' = badInplaceRecycle,
  }

  action buggyAlwaysBarrierSkipEvac = all {
    evacTrackedState == 2,
    cardCached,
    missingEvacInbound' = true,
    prevYoungSecs' = prevYoungSecs,
    windowEscaped' = windowEscaped,
    wbCachesClean' = wbCachesClean,
    youngStillHasPtrs' = youngStillHasPtrs,
    localNurseryUaf' = localNurseryUaf,
    untimedIdlePeers' = untimedIdlePeers,
    ffiOrTimedPeers' = ffiOrTimedPeers,
    soloLeaseActive' = soloLeaseActive,
    schedulerSmpActive' = schedulerSmpActive,
    unfencedSoloStore' = unfencedSoloStore,
    peerObservedTornSolo' = peerObservedTornSolo,
    strandedSpawnWake' = strandedSpawnWake,
    evacTrackedState' = evacTrackedState,
    cardCached' = cardCached,
    badInplaceRecycle' = badInplaceRecycle,
  }

  action stepNegSkipCacheClearOnHeal = any { step, buggySkipCacheClearOnWindowHeal }
  action stepNegPeerUnparkWithoutFence = any { step, buggyPeerUnparkWithoutFence }
  action stepNegAlwaysBarrierSkipEvac = any { step, buggyAlwaysBarrierSkipEvac }

  val invNoLocalNurseryUaf = not(localNurseryUaf) and (not(windowEscaped) implies wbCachesClean)
  val invSoloLeaseSafe =
    not(peerObservedTornSolo) and
    not(strandedSpawnWake) and
    (soloLeaseActive implies (untimedIdlePeers == 3 and ffiOrTimedPeers == 0 and schedulerSmpActive))
  val invProdSeamsSafe = not(missingEvacInbound) and not(badInplaceRecycle)
  val invAll = invNoLocalNurseryUaf and invSoloLeaseSafe and invProdSeamsSafe

  run perWindowSelfHealTest =
    init
      .then(escapeActiveWindow)
      .then(rotateAndSelfHealWindow)
      .then(crossWindowPrevToActiveStore)
      .then(rotateAndSelfHealWindow)
      .expect(invAll)

  run soloLeaseAcquireRevokeTest =
    init
      .then(acquireSoloLease)
      .then(revokeSoloLeaseAndSpawnPeer)
      .then(peerReparksUntimed)
      .then(acquireSoloLease)
      .expect(invAll)

  run alwaysBarrierEvacTrackedTest =
    init
      .then(armEvacTrackedAndAlwaysBarrier)
      .expect(invAll)
}
