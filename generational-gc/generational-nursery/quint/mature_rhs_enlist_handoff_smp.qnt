// -*- mode: Bluespec; -*-
// Multi-actor Quint specification for:
//   1. Unified `wb_fast_base_` bijection (`wb_fast_base_ <= 1 <-> satb || evac`),
//      Mature/Perm RHS write-barrier short-circuiting, and un-escaped private
//      nursery relaxed stores with PSO release upgrade on escape.
//   2. Work-proportional `IDLE_PARKED` STW enlistment and decoupled `-:nSIZE` /
//      `-:mSIZE` young nursery runway floor.
//   3. Single-waiter local L1 scheduler handoff (`0 -> 1` deferred wake vs
//      `>= 1 -> >= 2` immediate fan-out) with safepoint anti-starvation flush.

module mature_rhs_enlist_handoff_smp {
  var satbActive: bool
  var evacTracked: bool
  var allocBaseZero: bool
  var wbFastBaseGtOne: bool
  var satbOrEvacEdgeLost: bool
  var nurseryEscaped: bool
  var peerObservedTornYoung: bool

  var dormantMatureSecs: int
  var minorWorkSecs: int
  var enlistedIdleWorkers: int
  var ffiOrZeroGcDisturbed: bool
  var minHeapExplicit: bool
  var youngRunwaySecs: int

  var runqDepth: int
  var unnotifiedLocalWork: bool
  var notifiedPeers: int
  var pingPongKernelWakes: int

  pure def syncWbFastBaseGtOne(satb: bool, evac: bool): bool =
    not(satb or evac)

  action init = all {
    satbActive' = false,
    evacTracked' = false,
    allocBaseZero' = false,
    wbFastBaseGtOne' = true,
    satbOrEvacEdgeLost' = false,
    nurseryEscaped' = false,
    peerObservedTornYoung' = false,
    dormantMatureSecs' = 120,
    minorWorkSecs' = 2,
    enlistedIdleWorkers' = 0,
    ffiOrZeroGcDisturbed' = false,
    minHeapExplicit' = false,
    youngRunwaySecs' = 4,
    runqDepth' = 0,
    unnotifiedLocalWork' = false,
    notifiedPeers' = 0,
    pingPongKernelWakes' = 0,
  }

  action clearAllocBaseTopSentinel = all {
    allocBaseZero' = true,
    wbFastBaseGtOne' = syncWbFastBaseGtOne(satbActive, evacTracked),
    satbActive' = satbActive,
    evacTracked' = evacTracked,
    satbOrEvacEdgeLost' = satbOrEvacEdgeLost,
    nurseryEscaped' = nurseryEscaped,
    peerObservedTornYoung' = peerObservedTornYoung,
    dormantMatureSecs' = dormantMatureSecs,
    minorWorkSecs' = minorWorkSecs,
    enlistedIdleWorkers' = enlistedIdleWorkers,
    ffiOrZeroGcDisturbed' = ffiOrZeroGcDisturbed,
    minHeapExplicit' = minHeapExplicit,
    youngRunwaySecs' = youngRunwaySecs,
    runqDepth' = runqDepth,
    unnotifiedLocalWork' = unnotifiedLocalWork,
    notifiedPeers' = notifiedPeers,
    pingPongKernelWakes' = pingPongKernelWakes,
  }

  action armSatbOrEvac = all {
    not(satbActive),
    satbActive' = true,
    evacTracked' = true,
    wbFastBaseGtOne' = false,
    allocBaseZero' = allocBaseZero,
    satbOrEvacEdgeLost' = satbOrEvacEdgeLost,
    nurseryEscaped' = nurseryEscaped,
    peerObservedTornYoung' = peerObservedTornYoung,
    dormantMatureSecs' = dormantMatureSecs,
    minorWorkSecs' = minorWorkSecs,
    enlistedIdleWorkers' = enlistedIdleWorkers,
    ffiOrZeroGcDisturbed' = ffiOrZeroGcDisturbed,
    minHeapExplicit' = minHeapExplicit,
    youngRunwaySecs' = youngRunwaySecs,
    runqDepth' = runqDepth,
    unnotifiedLocalWork' = unnotifiedLocalWork,
    notifiedPeers' = notifiedPeers,
    pingPongKernelWakes' = pingPongKernelWakes,
  }

  action disarmSatbAndEvac = all {
    satbActive or evacTracked,
    satbActive' = false,
    evacTracked' = false,
    wbFastBaseGtOne' = true,
    allocBaseZero' = allocBaseZero,
    satbOrEvacEdgeLost' = satbOrEvacEdgeLost,
    nurseryEscaped' = nurseryEscaped,
    peerObservedTornYoung' = peerObservedTornYoung,
    dormantMatureSecs' = dormantMatureSecs,
    minorWorkSecs' = minorWorkSecs,
    enlistedIdleWorkers' = enlistedIdleWorkers,
    ffiOrZeroGcDisturbed' = ffiOrZeroGcDisturbed,
    minHeapExplicit' = minHeapExplicit,
    youngRunwaySecs' = youngRunwaySecs,
    runqDepth' = runqDepth,
    unnotifiedLocalWork' = unnotifiedLocalWork,
    notifiedPeers' = notifiedPeers,
    pingPongKernelWakes' = pingPongKernelWakes,
  }

  action storeMatureToMatureGuarded = all {
    satbOrEvacEdgeLost' = if (wbFastBaseGtOne and (satbActive or evacTracked)) true else satbOrEvacEdgeLost,
    satbActive' = satbActive,
    evacTracked' = evacTracked,
    allocBaseZero' = allocBaseZero,
    wbFastBaseGtOne' = wbFastBaseGtOne,
    nurseryEscaped' = nurseryEscaped,
    peerObservedTornYoung' = peerObservedTornYoung,
    dormantMatureSecs' = dormantMatureSecs,
    minorWorkSecs' = minorWorkSecs,
    enlistedIdleWorkers' = enlistedIdleWorkers,
    ffiOrZeroGcDisturbed' = ffiOrZeroGcDisturbed,
    minHeapExplicit' = minHeapExplicit,
    youngRunwaySecs' = youngRunwaySecs,
    runqDepth' = runqDepth,
    unnotifiedLocalWork' = unnotifiedLocalWork,
    notifiedPeers' = notifiedPeers,
    pingPongKernelWakes' = pingPongKernelWakes,
  }

  action publishNurseryEscapeAndMutateRelease = all {
    nurseryEscaped' = true,
    peerObservedTornYoung' = false,
    satbActive' = satbActive,
    evacTracked' = evacTracked,
    allocBaseZero' = allocBaseZero,
    wbFastBaseGtOne' = wbFastBaseGtOne,
    satbOrEvacEdgeLost' = satbOrEvacEdgeLost,
    dormantMatureSecs' = dormantMatureSecs,
    minorWorkSecs' = minorWorkSecs,
    enlistedIdleWorkers' = enlistedIdleWorkers,
    ffiOrZeroGcDisturbed' = ffiOrZeroGcDisturbed,
    minHeapExplicit' = minHeapExplicit,
    youngRunwaySecs' = youngRunwaySecs,
    runqDepth' = runqDepth,
    unnotifiedLocalWork' = unnotifiedLocalWork,
    notifiedPeers' = notifiedPeers,
    pingPongKernelWakes' = pingPongKernelWakes,
  }

  action runSmallMinorWorkProportional = all {
    minorWorkSecs < 8,
    enlistedIdleWorkers' = 0,
    ffiOrZeroGcDisturbed' = false,
    minHeapExplicit' = true,
    youngRunwaySecs' = 8,
    satbActive' = satbActive,
    evacTracked' = evacTracked,
    allocBaseZero' = allocBaseZero,
    wbFastBaseGtOne' = wbFastBaseGtOne,
    satbOrEvacEdgeLost' = satbOrEvacEdgeLost,
    nurseryEscaped' = nurseryEscaped,
    peerObservedTornYoung' = peerObservedTornYoung,
    dormantMatureSecs' = dormantMatureSecs,
    minorWorkSecs' = minorWorkSecs,
    runqDepth' = runqDepth,
    unnotifiedLocalWork' = unnotifiedLocalWork,
    notifiedPeers' = notifiedPeers,
    pingPongKernelWakes' = pingPongKernelWakes,
  }

  action enqueueSingleWaiterLocalHandoff = all {
    runqDepth == 0,
    runqDepth' = 1,
    unnotifiedLocalWork' = true,
    notifiedPeers' = 0,
    pingPongKernelWakes' = pingPongKernelWakes,
    satbActive' = satbActive,
    evacTracked' = evacTracked,
    allocBaseZero' = allocBaseZero,
    wbFastBaseGtOne' = wbFastBaseGtOne,
    satbOrEvacEdgeLost' = satbOrEvacEdgeLost,
    nurseryEscaped' = nurseryEscaped,
    peerObservedTornYoung' = peerObservedTornYoung,
    dormantMatureSecs' = dormantMatureSecs,
    minorWorkSecs' = minorWorkSecs,
    enlistedIdleWorkers' = enlistedIdleWorkers,
    ffiOrZeroGcDisturbed' = ffiOrZeroGcDisturbed,
    minHeapExplicit' = minHeapExplicit,
    youngRunwaySecs' = youngRunwaySecs,
  }

  action consumeSingleWaiterLocally = all {
    runqDepth == 1,
    runqDepth' = 0,
    unnotifiedLocalWork' = false,
    notifiedPeers' = 0,
    pingPongKernelWakes' = pingPongKernelWakes,
    satbActive' = satbActive,
    evacTracked' = evacTracked,
    allocBaseZero' = allocBaseZero,
    wbFastBaseGtOne' = wbFastBaseGtOne,
    satbOrEvacEdgeLost' = satbOrEvacEdgeLost,
    nurseryEscaped' = nurseryEscaped,
    peerObservedTornYoung' = peerObservedTornYoung,
    dormantMatureSecs' = dormantMatureSecs,
    minorWorkSecs' = minorWorkSecs,
    enlistedIdleWorkers' = enlistedIdleWorkers,
    ffiOrZeroGcDisturbed' = ffiOrZeroGcDisturbed,
    minHeapExplicit' = minHeapExplicit,
    youngRunwaySecs' = youngRunwaySecs,
  }

  action enqueueSecondWaiterFanout = all {
    runqDepth == 1,
    notifiedPeers < 2,
    runqDepth' = 2,
    unnotifiedLocalWork' = unnotifiedLocalWork,
    notifiedPeers' = notifiedPeers + 1,
    pingPongKernelWakes' = pingPongKernelWakes,
    satbActive' = satbActive,
    evacTracked' = evacTracked,
    allocBaseZero' = allocBaseZero,
    wbFastBaseGtOne' = wbFastBaseGtOne,
    satbOrEvacEdgeLost' = satbOrEvacEdgeLost,
    nurseryEscaped' = nurseryEscaped,
    peerObservedTornYoung' = peerObservedTornYoung,
    dormantMatureSecs' = dormantMatureSecs,
    minorWorkSecs' = minorWorkSecs,
    enlistedIdleWorkers' = enlistedIdleWorkers,
    ffiOrZeroGcDisturbed' = ffiOrZeroGcDisturbed,
    minHeapExplicit' = minHeapExplicit,
    youngRunwaySecs' = youngRunwaySecs,
  }

  action safepointFlushUnnotified = all {
    runqDepth >= 1,
    unnotifiedLocalWork,
    notifiedPeers < 2,
    runqDepth' = runqDepth,
    unnotifiedLocalWork' = false,
    notifiedPeers' = notifiedPeers + 1,
    pingPongKernelWakes' = pingPongKernelWakes,
    satbActive' = satbActive,
    evacTracked' = evacTracked,
    allocBaseZero' = allocBaseZero,
    wbFastBaseGtOne' = wbFastBaseGtOne,
    satbOrEvacEdgeLost' = satbOrEvacEdgeLost,
    nurseryEscaped' = nurseryEscaped,
    peerObservedTornYoung' = peerObservedTornYoung,
    dormantMatureSecs' = dormantMatureSecs,
    minorWorkSecs' = minorWorkSecs,
    enlistedIdleWorkers' = enlistedIdleWorkers,
    ffiOrZeroGcDisturbed' = ffiOrZeroGcDisturbed,
    minHeapExplicit' = minHeapExplicit,
    youngRunwaySecs' = youngRunwaySecs,
  }

  action peerStealNotified = all {
    runqDepth >= 1,
    notifiedPeers >= 1,
    val remDepth = runqDepth - 1
    all {
      runqDepth' = remDepth,
      unnotifiedLocalWork' = if (remDepth == 0) false else unnotifiedLocalWork,
      notifiedPeers' = if (remDepth == 0) 0 else notifiedPeers - 1,
    },
    pingPongKernelWakes' = pingPongKernelWakes,
    satbActive' = satbActive,
    evacTracked' = evacTracked,
    allocBaseZero' = allocBaseZero,
    wbFastBaseGtOne' = wbFastBaseGtOne,
    satbOrEvacEdgeLost' = satbOrEvacEdgeLost,
    nurseryEscaped' = nurseryEscaped,
    peerObservedTornYoung' = peerObservedTornYoung,
    dormantMatureSecs' = dormantMatureSecs,
    minorWorkSecs' = minorWorkSecs,
    enlistedIdleWorkers' = enlistedIdleWorkers,
    ffiOrZeroGcDisturbed' = ffiOrZeroGcDisturbed,
    minHeapExplicit' = minHeapExplicit,
    youngRunwaySecs' = youngRunwaySecs,
  }

  action buggyElideMatureRhsWhileArmed = all {
    satbActive or evacTracked,
    satbOrEvacEdgeLost' = true,
    satbActive' = satbActive,
    evacTracked' = evacTracked,
    allocBaseZero' = allocBaseZero,
    wbFastBaseGtOne' = wbFastBaseGtOne,
    nurseryEscaped' = nurseryEscaped,
    peerObservedTornYoung' = peerObservedTornYoung,
    dormantMatureSecs' = dormantMatureSecs,
    minorWorkSecs' = minorWorkSecs,
    enlistedIdleWorkers' = enlistedIdleWorkers,
    ffiOrZeroGcDisturbed' = ffiOrZeroGcDisturbed,
    minHeapExplicit' = minHeapExplicit,
    youngRunwaySecs' = youngRunwaySecs,
    runqDepth' = runqDepth,
    unnotifiedLocalWork' = unnotifiedLocalWork,
    notifiedPeers' = notifiedPeers,
    pingPongKernelWakes' = pingPongKernelWakes,
  }

  action buggyRelaxedStoreAfterEscape = all {
    nurseryEscaped,
    peerObservedTornYoung' = true,
    satbActive' = satbActive,
    evacTracked' = evacTracked,
    allocBaseZero' = allocBaseZero,
    wbFastBaseGtOne' = wbFastBaseGtOne,
    satbOrEvacEdgeLost' = satbOrEvacEdgeLost,
    nurseryEscaped' = nurseryEscaped,
    dormantMatureSecs' = dormantMatureSecs,
    minorWorkSecs' = minorWorkSecs,
    enlistedIdleWorkers' = enlistedIdleWorkers,
    ffiOrZeroGcDisturbed' = ffiOrZeroGcDisturbed,
    minHeapExplicit' = minHeapExplicit,
    youngRunwaySecs' = youngRunwaySecs,
    runqDepth' = runqDepth,
    unnotifiedLocalWork' = unnotifiedLocalWork,
    notifiedPeers' = notifiedPeers,
    pingPongKernelWakes' = pingPongKernelWakes,
  }

  action buggyClearUnnotifiedOnFanout = all {
    runqDepth == 1,
    unnotifiedLocalWork,
    notifiedPeers == 0,
    runqDepth' = 2,
    unnotifiedLocalWork' = false,
    notifiedPeers' = 1,
    pingPongKernelWakes' = pingPongKernelWakes,
    satbActive' = satbActive,
    evacTracked' = evacTracked,
    allocBaseZero' = allocBaseZero,
    wbFastBaseGtOne' = wbFastBaseGtOne,
    satbOrEvacEdgeLost' = satbOrEvacEdgeLost,
    nurseryEscaped' = nurseryEscaped,
    peerObservedTornYoung' = peerObservedTornYoung,
    dormantMatureSecs' = dormantMatureSecs,
    minorWorkSecs' = minorWorkSecs,
    enlistedIdleWorkers' = enlistedIdleWorkers,
    ffiOrZeroGcDisturbed' = ffiOrZeroGcDisturbed,
    minHeapExplicit' = minHeapExplicit,
    youngRunwaySecs' = youngRunwaySecs,
  }

  action step = any {
    clearAllocBaseTopSentinel,
    armSatbOrEvac,
    disarmSatbAndEvac,
    storeMatureToMatureGuarded,
    publishNurseryEscapeAndMutateRelease,
    runSmallMinorWorkProportional,
    enqueueSingleWaiterLocalHandoff,
    consumeSingleWaiterLocally,
    enqueueSecondWaiterFanout,
    safepointFlushUnnotified,
    peerStealNotified,
  }

  // Negative red-team mutant actions (excluded from clean step)
  action stepNegElideMatureRhsWhileArmed = any { step, buggyElideMatureRhsWhileArmed }
  action stepNegRelaxedStoreAfterEscape = any { step, buggyRelaxedStoreAfterEscape }
  action stepNegClearUnnotifiedOnFanout = any { step, buggyClearUnnotifiedOnFanout }

  val invWbBijectionAndNoEdgeLoss: bool =
    (wbFastBaseGtOne == not(satbActive or evacTracked)) and
    not(satbOrEvacEdgeLost) and
    not(peerObservedTornYoung)

  val invWorkProportionalAndRunway: bool =
    (minorWorkSecs < 8 implies enlistedIdleWorkers == 0) and
    not(ffiOrZeroGcDisturbed) and
    (youngRunwaySecs > 0)

  val invHandoffNoStarvationAndZeroPingPongWake: bool =
    (pingPongKernelWakes == 0) and
    (runqDepth > 0 implies (unnotifiedLocalWork or notifiedPeers > 0))

  val invAll: bool =
    invWbBijectionAndNoEdgeLoss and
    invWorkProportionalAndRunway and
    invHandoffNoStarvationAndZeroPingPongWake

  run matureRhsAndTopSentinelTest =
    init
      .then(clearAllocBaseTopSentinel)
      .then(storeMatureToMatureGuarded)
      .then(armSatbOrEvac)
      .then(storeMatureToMatureGuarded)
      .then(disarmSatbAndEvac)
      .expect(invAll)

  run smallMinorAndDecoupledNurseryTest =
    init
      .then(runSmallMinorWorkProportional)
      .then(publishNurseryEscapeAndMutateRelease)
      .expect(invAll)

  run pingPongHandoffAndMultiFanoutTest =
    init
      .then(enqueueSingleWaiterLocalHandoff)
      .then(consumeSingleWaiterLocally)
      .then(enqueueSingleWaiterLocalHandoff)
      .then(enqueueSecondWaiterFanout)
      .then(peerStealNotified)
      .expect(invAll)
}
