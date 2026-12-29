// -*- mode: Bluespec; -*-
// Multi-actor Quint specification for:
//   1. Parallel Beltway Survivor chunk publication & stealing `gc_role`
//      release/acquire discipline (`lib/_mem/object-scanning.inc.c`,
//      `lib/_mem/generational-survivor.inc.c`).
//   2. Zero-STW Concurrent Mature-Still Sweep unlink-before-free,
//      `gc_still_hints_.overflow` invalidation, `RM_SYNC2` `wb_hot_still_obj_`
//      reset, and idle/teardown `satb_buf_` discard (`lib/_mem/concurrent-immix-sweep.inc.c`,
//      `lib/_mem/generational-card-scan.inc.c`, `lib/_mem/concurrent-satb-handshake.inc.c`,
//      `lib/_mem/mem-setup-cleanup.inc.c`, `lib/_setup/vm-resize-tx.inc`).

module concurrent_still_sweep_and_surv_role_smp {
  var survRolePublished: bool
  var survChunkPublished: bool
  var survChunkStolen: bool
  var survRoleRaceBug: bool
  var survMissedDirtyCardBug: bool

  var stillLive: bool
  var stillInList: bool
  var stillInHintLog: bool
  var stillHintsOverflow: bool
  var wbHotStillCached: bool
  var satbPendingOnRetiringCore: bool
  var majorPhaseActive: bool

  var uafDerefBug: bool
  var danglingListLinkBug: bool
  var missedRecycledWbBug: bool

  action init = all {
    survRolePublished' = false,
    survChunkPublished' = false,
    survChunkStolen' = false,
    survRoleRaceBug' = false,
    survMissedDirtyCardBug' = false,
    stillLive' = true,
    stillInList' = true,
    stillInHintLog' = false,
    stillHintsOverflow' = false,
    wbHotStillCached' = false,
    satbPendingOnRetiringCore' = false,
    majorPhaseActive' = false,
    uafDerefBug' = false,
    danglingListLinkBug' = false,
    missedRecycledWbBug' = false,
  }

  // --- Survivor chunk publication & stealing actions ---

  action claimSurvSectionRelease = all {
    not(survRolePublished),
    survRolePublished' = true,
    survChunkPublished' = survChunkPublished,
    survChunkStolen' = survChunkStolen,
    survRoleRaceBug' = survRoleRaceBug,
    survMissedDirtyCardBug' = survMissedDirtyCardBug,
    stillLive' = stillLive,
    stillInList' = stillInList,
    stillInHintLog' = stillInHintLog,
    stillHintsOverflow' = stillHintsOverflow,
    wbHotStillCached' = wbHotStillCached,
    satbPendingOnRetiringCore' = satbPendingOnRetiringCore,
    majorPhaseActive' = majorPhaseActive,
    uafDerefBug' = uafDerefBug,
    danglingListLinkBug' = danglingListLinkBug,
    missedRecycledWbBug' = missedRecycledWbBug,
  }

  action publishSurvChunk = all {
    survRolePublished,
    not(survChunkPublished),
    survChunkPublished' = true,
    survRolePublished' = survRolePublished,
    survChunkStolen' = survChunkStolen,
    survRoleRaceBug' = survRoleRaceBug,
    survMissedDirtyCardBug' = survMissedDirtyCardBug,
    stillLive' = stillLive,
    stillInList' = stillInList,
    stillInHintLog' = stillInHintLog,
    stillHintsOverflow' = stillHintsOverflow,
    wbHotStillCached' = wbHotStillCached,
    satbPendingOnRetiringCore' = satbPendingOnRetiringCore,
    majorPhaseActive' = majorPhaseActive,
    uafDerefBug' = uafDerefBug,
    danglingListLinkBug' = danglingListLinkBug,
    missedRecycledWbBug' = missedRecycledWbBug,
  }

  action stealSurvChunkAcquire = all {
    survChunkPublished,
    not(survChunkStolen),
    survChunkStolen' = true,
    survMissedDirtyCardBug' = (survMissedDirtyCardBug or not(survRolePublished)),
    survRolePublished' = survRolePublished,
    survChunkPublished' = survChunkPublished,
    survRoleRaceBug' = survRoleRaceBug,
    stillLive' = stillLive,
    stillInList' = stillInList,
    stillInHintLog' = stillInHintLog,
    stillHintsOverflow' = stillHintsOverflow,
    wbHotStillCached' = wbHotStillCached,
    satbPendingOnRetiringCore' = satbPendingOnRetiringCore,
    majorPhaseActive' = majorPhaseActive,
    uafDerefBug' = uafDerefBug,
    danglingListLinkBug' = danglingListLinkBug,
    missedRecycledWbBug' = missedRecycledWbBug,
  }

  action sealFullSurvSectionReleaseSafe = all {
    survRolePublished,
    survChunkPublished,
    survRolePublished' = true,
    survChunkPublished' = survChunkPublished,
    survChunkStolen' = survChunkStolen,
    survRoleRaceBug' = survRoleRaceBug,
    survMissedDirtyCardBug' = survMissedDirtyCardBug,
    stillLive' = stillLive,
    stillInList' = stillInList,
    stillInHintLog' = stillInHintLog,
    stillHintsOverflow' = stillHintsOverflow,
    wbHotStillCached' = wbHotStillCached,
    satbPendingOnRetiringCore' = satbPendingOnRetiringCore,
    majorPhaseActive' = majorPhaseActive,
    uafDerefBug' = uafDerefBug,
    danglingListLinkBug' = danglingListLinkBug,
    missedRecycledWbBug' = missedRecycledWbBug,
  }

  // --- Mature still dirty-hint, RM_SYNC2, Zero-STW concurrent sweep, Minor GC, & Teardown ---

  action mutatorDirtyAndDropMatureStill = all {
    stillLive,
    stillInList,
    stillInHintLog' = true,
    wbHotStillCached' = true,
    satbPendingOnRetiringCore' = true,
    majorPhaseActive' = true,
    stillLive' = stillLive,
    stillInList' = stillInList,
    stillHintsOverflow' = stillHintsOverflow,
    survRolePublished' = survRolePublished,
    survChunkPublished' = survChunkPublished,
    survChunkStolen' = survChunkStolen,
    survRoleRaceBug' = survRoleRaceBug,
    survMissedDirtyCardBug' = survMissedDirtyCardBug,
    uafDerefBug' = uafDerefBug,
    danglingListLinkBug' = danglingListLinkBug,
    missedRecycledWbBug' = missedRecycledWbBug,
  }

  action rmSync2AndConcurrentSweepFreeSafe = all {
    stillInList,
    stillInHintLog,
    // Unlink BEFORE freeing, clear wb_hot_still_obj_ at RM_SYNC2, and set
    // gc_still_hints_.overflow = 1u when freeing any unmarked mature still!
    stillInList' = false,
    stillLive' = false,
    wbHotStillCached' = false,
    stillHintsOverflow' = true,
    majorPhaseActive' = false,
    stillInHintLog' = stillInHintLog,
    satbPendingOnRetiringCore' = satbPendingOnRetiringCore,
    survRolePublished' = survRolePublished,
    survChunkPublished' = survChunkPublished,
    survChunkStolen' = survChunkStolen,
    survRoleRaceBug' = survRoleRaceBug,
    survMissedDirtyCardBug' = survMissedDirtyCardBug,
    uafDerefBug' = uafDerefBug,
    danglingListLinkBug' = danglingListLinkBug,
    missedRecycledWbBug' = missedRecycledWbBug,
  }

  action minorGcScanDirtyStills = all {
    // If hints were NOT overflow-invalidated while a hinted still is dead,
    // scan_dirty_mature_stills dereferences freed/unmapped C memory!
    uafDerefBug' = (uafDerefBug or (stillInHintLog and not(stillHintsOverflow) and not(stillLive))),
    // End of Minor GC resets wb caches and allocates fresh mature cohort.
    stillInHintLog' = false,
    stillHintsOverflow' = false,
    wbHotStillCached' = false,
    stillLive' = true,
    stillInList' = true,
    survRolePublished' = false,
    survChunkPublished' = false,
    survChunkStolen' = false,
    survRoleRaceBug' = survRoleRaceBug,
    survMissedDirtyCardBug' = survMissedDirtyCardBug,
    satbPendingOnRetiringCore' = satbPendingOnRetiringCore,
    majorPhaseActive' = majorPhaseActive,
    danglingListLinkBug' = danglingListLinkBug,
    missedRecycledWbBug' = missedRecycledWbBug,
  }

  action recycleStillAddressAndMutate = all {
    not(stillLive),
    // New still object allocated at recycled address B': if wb_hot_still_obj_
    // was not cleared at RM_SYNC2, exact pointer identity skips write barrier!
    missedRecycledWbBug' = (missedRecycledWbBug or wbHotStillCached),
    stillLive' = true,
    stillInList' = true,
    stillInHintLog' = stillInHintLog,
    stillHintsOverflow' = stillHintsOverflow,
    wbHotStillCached' = wbHotStillCached,
    satbPendingOnRetiringCore' = satbPendingOnRetiringCore,
    majorPhaseActive' = majorPhaseActive,
    survRolePublished' = survRolePublished,
    survChunkPublished' = survChunkPublished,
    survChunkStolen' = survChunkStolen,
    survRoleRaceBug' = survRoleRaceBug,
    survMissedDirtyCardBug' = survMissedDirtyCardBug,
    uafDerefBug' = uafDerefBug,
    danglingListLinkBug' = danglingListLinkBug,
  }

  action vmTeardownShrinkSafe = all {
    not(majorPhaseActive),
    satbPendingOnRetiringCore,
    // Teardown / IDLE shrink zeroes satb_idx_ directly without dereferencing headers.
    satbPendingOnRetiringCore' = false,
    stillLive' = stillLive,
    stillInList' = stillInList,
    stillInHintLog' = stillInHintLog,
    stillHintsOverflow' = stillHintsOverflow,
    wbHotStillCached' = wbHotStillCached,
    majorPhaseActive' = majorPhaseActive,
    survRolePublished' = survRolePublished,
    survChunkPublished' = survChunkPublished,
    survChunkStolen' = survChunkStolen,
    survRoleRaceBug' = survRoleRaceBug,
    survMissedDirtyCardBug' = survMissedDirtyCardBug,
    uafDerefBug' = uafDerefBug,
    danglingListLinkBug' = danglingListLinkBug,
    missedRecycledWbBug' = missedRecycledWbBug,
  }

  action step = any {
    claimSurvSectionRelease,
    publishSurvChunk,
    stealSurvChunkAcquire,
    sealFullSurvSectionReleaseSafe,
    mutatorDirtyAndDropMatureStill,
    rmSync2AndConcurrentSweepFreeSafe,
    minorGcScanDirtyStills,
    recycleStillAddressAndMutate,
    vmTeardownShrinkSafe,
  }

  // --- Safety Invariants ---

  val invNoSurvRoleRace = not(survRoleRaceBug)
  val invNoSurvMissedCard = not(survMissedDirtyCardBug)
  val invNoStillHintUaf = not(uafDerefBug)
  val invNoDanglingStillLink = not(danglingListLinkBug)
  val invNoRecycledWbMiss = not(missedRecycledWbBug)
  val invFreedStillInvalidatesHints =
    (stillInHintLog and not(stillLive)) implies stillHintsOverflow

  val invAll =
    invNoSurvRoleRace and
    invNoSurvMissedCard and
    invNoStillHintUaf and
    invNoDanglingStillLink and
    invNoRecycledWbMiss and
    invFreedStillInvalidatesHints

  // --- Adversarial Mutants ---

  action mutantNonAtomicSurvRoleSeal = all {
    survRolePublished,
    survChunkPublished,
    survRoleRaceBug' = true,
    survRolePublished' = survRolePublished,
    survChunkPublished' = survChunkPublished,
    survChunkStolen' = survChunkStolen,
    survMissedDirtyCardBug' = survMissedDirtyCardBug,
    stillLive' = stillLive,
    stillInList' = stillInList,
    stillInHintLog' = stillInHintLog,
    stillHintsOverflow' = stillHintsOverflow,
    wbHotStillCached' = wbHotStillCached,
    satbPendingOnRetiringCore' = satbPendingOnRetiringCore,
    majorPhaseActive' = majorPhaseActive,
    uafDerefBug' = uafDerefBug,
    danglingListLinkBug' = danglingListLinkBug,
    missedRecycledWbBug' = missedRecycledWbBug,
  }

  action mutantSweepFreeSkipStillHintsOverflow = all {
    stillInList,
    stillInHintLog,
    stillInList' = false,
    stillLive' = false,
    wbHotStillCached' = false,
    // BUG: forgets `stillHintsOverflow' = true`!
    stillHintsOverflow' = false,
    majorPhaseActive' = false,
    stillInHintLog' = stillInHintLog,
    satbPendingOnRetiringCore' = satbPendingOnRetiringCore,
    survRolePublished' = survRolePublished,
    survChunkPublished' = survChunkPublished,
    survChunkStolen' = survChunkStolen,
    survRoleRaceBug' = survRoleRaceBug,
    survMissedDirtyCardBug' = survMissedDirtyCardBug,
    uafDerefBug' = uafDerefBug,
    danglingListLinkBug' = danglingListLinkBug,
    missedRecycledWbBug' = missedRecycledWbBug,
  }

  action mutantSweepFreeBeforeUnlink = all {
    stillInList,
    stillInHintLog,
    // BUG: frees C block while stillInList remains true!
    stillLive' = false,
    stillInList' = true,
    danglingListLinkBug' = true,
    wbHotStillCached' = false,
    stillHintsOverflow' = true,
    majorPhaseActive' = false,
    stillInHintLog' = stillInHintLog,
    satbPendingOnRetiringCore' = satbPendingOnRetiringCore,
    survRolePublished' = survRolePublished,
    survChunkPublished' = survChunkPublished,
    survChunkStolen' = survChunkStolen,
    survRoleRaceBug' = survRoleRaceBug,
    survMissedDirtyCardBug' = survMissedDirtyCardBug,
    uafDerefBug' = uafDerefBug,
    missedRecycledWbBug' = missedRecycledWbBug,
  }

  action mutantKeepWbHotStillAcrossRmSync2 = all {
    stillInList,
    stillInHintLog,
    stillInList' = false,
    stillLive' = false,
    // BUG: leaves wbHotStillCached == true across RM_SYNC2 -> CONCURRENT_SWEEP!
    wbHotStillCached' = true,
    stillHintsOverflow' = true,
    majorPhaseActive' = false,
    stillInHintLog' = stillInHintLog,
    satbPendingOnRetiringCore' = satbPendingOnRetiringCore,
    survRolePublished' = survRolePublished,
    survChunkPublished' = survChunkPublished,
    survChunkStolen' = survChunkStolen,
    survRoleRaceBug' = survRoleRaceBug,
    survMissedDirtyCardBug' = survMissedDirtyCardBug,
    uafDerefBug' = uafDerefBug,
    danglingListLinkBug' = danglingListLinkBug,
    missedRecycledWbBug' = missedRecycledWbBug,
  }

  action mutantFlushSatbDuringIdleTeardown = all {
    not(majorPhaseActive),
    not(stillLive),
    satbPendingOnRetiringCore,
    // BUG: flushes stale satb_buf_ header during IDLE / setup_state == 2 teardown!
    satbPendingOnRetiringCore' = false,
    uafDerefBug' = true,
    stillLive' = stillLive,
    stillInList' = stillInList,
    stillInHintLog' = stillInHintLog,
    stillHintsOverflow' = stillHintsOverflow,
    wbHotStillCached' = wbHotStillCached,
    majorPhaseActive' = majorPhaseActive,
    survRolePublished' = survRolePublished,
    survChunkPublished' = survChunkPublished,
    survChunkStolen' = survChunkStolen,
    survRoleRaceBug' = survRoleRaceBug,
    survMissedDirtyCardBug' = survMissedDirtyCardBug,
    danglingListLinkBug' = danglingListLinkBug,
    missedRecycledWbBug' = missedRecycledWbBug,
  }

  run killedMutantNonAtomicSurvRoleSealTest =
    init.then(claimSurvSectionRelease)
        .then(publishSurvChunk)
        .then(mutantNonAtomicSurvRoleSeal)
        .expect(not(invAll))

  run killedMutantSweepSkipHintsOverflowTest =
    init.then(mutatorDirtyAndDropMatureStill)
        .then(mutantSweepFreeSkipStillHintsOverflow)
        .then(minorGcScanDirtyStills)
        .expect(not(invNoStillHintUaf))

  run killedMutantSweepFreeBeforeUnlinkTest =
    init.then(mutatorDirtyAndDropMatureStill)
        .then(mutantSweepFreeBeforeUnlink)
        .expect(not(invAll))

  run killedMutantKeepWbHotStillTest =
    init.then(mutatorDirtyAndDropMatureStill)
        .then(mutantKeepWbHotStillAcrossRmSync2)
        .then(recycleStillAddressAndMutate)
        .expect(not(invNoRecycledWbMiss))

  run killedMutantFlushSatbDuringIdleTeardownTest =
    init.then(mutatorDirtyAndDropMatureStill)
        .then(rmSync2AndConcurrentSweepFreeSafe)
        .then(mutantFlushSatbDuringIdleTeardown)
        .expect(not(invNoStillHintUaf))
}
