// -*- mode: Bluespec; -*-
// Multi-actor Quint specification for:
//   1. Lock-free tail-embedded 64-word dirty-card bitmaps on large ___STILL
//      vectors (`lib/_mem/still-card-bitmap.inc.c`, `lib/_mem/generational-card-scan.inc.c`,
//      `include/_gambit/runtime_mem_setup_exports.h.in`) & in-place Beltway
//      survivor-retained still-hint compaction (`still_retained_count_`).
//   2. C/FFI post-allocation write-barrier closure (`___FIELD_SET*`,
//      `lib/os_setup.c`, `lib/_mem/hash-table-ops.inc.c`) & non-deferred
//      `words_still_objs` occupancy accounting (`lib/_mem/still-and-object-allocation.inc.c`).
//   3. Bounded-heap (`-:h`) physical-section free-space accounting & catchable
//      `heap-overflow-exception` recovery (`lib/_mem/heap-parameters.inc.c`,
//      `lib/_mem/continuation-and-resize.inc.c`).

module still_vector_card_bitmap_and_overflow_smp {
  var vecDirtyCardsMode: bool
  var card0HasYoung: bool
  var card1HasYoung: bool
  var card0BitSet: bool
  var card1BitSet: bool
  var card0HasSurv: bool
  var wbHotStillCached: bool
  var tailBitmapCleanOnClean: bool
  var stillHintCompactedOk: bool

  var cStructHasYoung: bool
  var cStructDirtyRecorded: bool
  var largeStillWordsCredited: bool

  var boundedAtCap: bool
  var boundedOverflowRaised: bool

  var missedYoungCardUafBug: bool
  var survGlobalOverflowRegressionBug: bool
  var staleTailBitmapOnCleanBug: bool
  var cffiMissedBarrierBug: bool
  var lostLargeStillOccupancyBug: bool
  var boundedThrashOrUnderflowBug: bool

  action init = all {
    vecDirtyCardsMode' = false,
    card0HasYoung' = false,
    card1HasYoung' = false,
    card0BitSet' = false,
    card1BitSet' = false,
    card0HasSurv' = false,
    wbHotStillCached' = false,
    tailBitmapCleanOnClean' = true,
    stillHintCompactedOk' = true,
    cStructHasYoung' = false,
    cStructDirtyRecorded' = false,
    largeStillWordsCredited' = true,
    boundedAtCap' = false,
    boundedOverflowRaised' = false,
    missedYoungCardUafBug' = false,
    survGlobalOverflowRegressionBug' = false,
    staleTailBitmapOnCleanBug' = false,
    cffiMissedBarrierBug' = false,
    lostLargeStillOccupancyBug' = false,
    boundedThrashOrUnderflowBug' = false,
  }

  // Core 0 writes a young reference into card 0 of a large mature still vector.
  // Because `___STILL_DIRTY_CARDS` is set, `wb_hot_still_obj_` MUST remain false.
  action core0WriteCard0Sparse = all {
    not(card0HasYoung),
    vecDirtyCardsMode' = true,
    card0HasYoung' = true,
    card0BitSet' = true,
    wbHotStillCached' = false,
    tailBitmapCleanOnClean' = true,
    card1HasYoung' = card1HasYoung,
    card1BitSet' = card1BitSet,
    card0HasSurv' = card0HasSurv,
    stillHintCompactedOk' = stillHintCompactedOk,
    cStructHasYoung' = cStructHasYoung,
    cStructDirtyRecorded' = cStructDirtyRecorded,
    largeStillWordsCredited' = largeStillWordsCredited,
    boundedAtCap' = boundedAtCap,
    boundedOverflowRaised' = boundedOverflowRaised,
    missedYoungCardUafBug' = missedYoungCardUafBug,
    survGlobalOverflowRegressionBug' = survGlobalOverflowRegressionBug,
    staleTailBitmapOnCleanBug' = staleTailBitmapOnCleanBug,
    cffiMissedBarrierBug' = cffiMissedBarrierBug,
    lostLargeStillOccupancyBug' = lostLargeStillOccupancyBug,
    boundedThrashOrUnderflowBug' = boundedThrashOrUnderflowBug,
  }

  // Core 1 concurrently writes a young reference into card 1 via atomic fetch_or
  // without any mutator-side memset and without being bypassed by wb_hot_still_obj_.
  action core1WriteCard1Sparse = all {
    not(card1HasYoung),
    vecDirtyCardsMode' = true,
    card1HasYoung' = true,
    card1BitSet' = not(wbHotStillCached),
    wbHotStillCached' = wbHotStillCached,
    tailBitmapCleanOnClean' = tailBitmapCleanOnClean,
    card0HasYoung' = card0HasYoung,
    card0BitSet' = card0BitSet,
    card0HasSurv' = card0HasSurv,
    stillHintCompactedOk' = stillHintCompactedOk,
    cStructHasYoung' = cStructHasYoung,
    cStructDirtyRecorded' = cStructDirtyRecorded,
    largeStillWordsCredited' = largeStillWordsCredited,
    boundedAtCap' = boundedAtCap,
    boundedOverflowRaised' = boundedOverflowRaised,
    missedYoungCardUafBug' = missedYoungCardUafBug,
    survGlobalOverflowRegressionBug' = survGlobalOverflowRegressionBug,
    staleTailBitmapOnCleanBug' = staleTailBitmapOnCleanBug,
    cffiMissedBarrierBug' = cffiMissedBarrierBug,
    lostLargeStillOccupancyBug' = lostLargeStillOccupancyBug,
    boundedThrashOrUnderflowBug' = boundedThrashOrUnderflowBug,
  }

  // `##vector-shrink!` clips the vector tail while keeping backward-indexed
  // surviving card bits [card0, card1] intact in place.
  action shrinkStillVectorBackwardIndexed = all {
    vecDirtyCardsMode,
    vecDirtyCardsMode' = vecDirtyCardsMode,
    card0HasYoung' = card0HasYoung,
    card1HasYoung' = card1HasYoung,
    card0BitSet' = card0BitSet,
    card1BitSet' = card1BitSet,
    card0HasSurv' = card0HasSurv,
    wbHotStillCached' = wbHotStillCached,
    tailBitmapCleanOnClean' = tailBitmapCleanOnClean,
    stillHintCompactedOk' = stillHintCompactedOk,
    cStructHasYoung' = cStructHasYoung,
    cStructDirtyRecorded' = cStructDirtyRecorded,
    largeStillWordsCredited' = largeStillWordsCredited,
    boundedAtCap' = boundedAtCap,
    boundedOverflowRaised' = boundedOverflowRaised,
    missedYoungCardUafBug' = missedYoungCardUafBug,
    survGlobalOverflowRegressionBug' = survGlobalOverflowRegressionBug,
    staleTailBitmapOnCleanBug' = staleTailBitmapOnCleanBug,
    cffiMissedBarrierBug' = cffiMissedBarrierBug,
    lostLargeStillOccupancyBug' = lostLargeStillOccupancyBug,
    boundedThrashOrUnderflowBug' = boundedThrashOrUnderflowBug,
  }

  // C/FFI post-allocation setter (`___FIELD_SET` / `___NAMED_FIELD_SET` /
  // `___gc_hash_table_set` forwarding `___PSTATE`) and non-deferred large still charge.
  action cffiStoreAndLargeStillAllocSafe = all {
    not(cStructHasYoung),
    cStructHasYoung' = true,
    cStructDirtyRecorded' = true,
    largeStillWordsCredited' = true,
    vecDirtyCardsMode' = vecDirtyCardsMode,
    card0HasYoung' = card0HasYoung,
    card1HasYoung' = card1HasYoung,
    card0BitSet' = card0BitSet,
    card1BitSet' = card1BitSet,
    card0HasSurv' = card0HasSurv,
    wbHotStillCached' = wbHotStillCached,
    tailBitmapCleanOnClean' = tailBitmapCleanOnClean,
    stillHintCompactedOk' = stillHintCompactedOk,
    boundedAtCap' = boundedAtCap,
    boundedOverflowRaised' = boundedOverflowRaised,
    missedYoungCardUafBug' = missedYoungCardUafBug,
    survGlobalOverflowRegressionBug' = survGlobalOverflowRegressionBug,
    staleTailBitmapOnCleanBug' = staleTailBitmapOnCleanBug,
    cffiMissedBarrierBug' = cffiMissedBarrierBug,
    lostLargeStillOccupancyBug' = lostLargeStillOccupancyBug,
    boundedThrashOrUnderflowBug' = boundedThrashOrUnderflowBug,
  }

  // STW Minor GC scans recorded dirty cards, promotes card0 to Beltway Survivor,
  // and compacts the retained still hint in place (`stillHintCompactedOk = true`).
  action runMinorGcWithSurvivorRetention = all {
    val miss0 = (card0HasYoung and not(card0BitSet))
    val miss1 = (card1HasYoung and not(card1BitSet))
    val missSurv = (card0HasSurv and not(card0BitSet))
    val missCffi = (cStructHasYoung and not(cStructDirtyRecorded))
    val retainSurv = card0HasYoung
    all {
      missedYoungCardUafBug' = (missedYoungCardUafBug or miss0 or miss1 or missSurv),
      cffiMissedBarrierBug' = (cffiMissedBarrierBug or missCffi),
      lostLargeStillOccupancyBug' = (lostLargeStillOccupancyBug or not(largeStillWordsCredited)),
      card0HasYoung' = false,
      card1HasYoung' = false,
      card0HasSurv' = retainSurv,
      card0BitSet' = retainSurv,
      card1BitSet' = false,
      vecDirtyCardsMode' = retainSurv,
      wbHotStillCached' = false,
      tailBitmapCleanOnClean' = true,
      stillHintCompactedOk' = stillHintCompactedOk,
      cStructHasYoung' = false,
      cStructDirtyRecorded' = false,
      largeStillWordsCredited' = largeStillWordsCredited,
      boundedAtCap' = boundedAtCap,
      boundedOverflowRaised' = boundedOverflowRaised,
      survGlobalOverflowRegressionBug' = survGlobalOverflowRegressionBug,
      staleTailBitmapOnCleanBug' = staleTailBitmapOnCleanBug,
      boundedThrashOrUnderflowBug' = boundedThrashOrUnderflowBug,
    }
  }

  // Full GC promotes all survivors to Mature, clears tail bitmap words, and resets CLEAN.
  action runFullGcClearTailBitmap = all {
    vecDirtyCardsMode' = false,
    card0HasYoung' = false,
    card1HasYoung' = false,
    card0BitSet' = false,
    card1BitSet' = false,
    card0HasSurv' = false,
    wbHotStillCached' = false,
    tailBitmapCleanOnClean' = true,
    stillHintCompactedOk' = true,
    cStructHasYoung' = false,
    cStructDirtyRecorded' = false,
    largeStillWordsCredited' = true,
    boundedAtCap' = boundedAtCap,
    boundedOverflowRaised' = boundedOverflowRaised,
    missedYoungCardUafBug' = missedYoungCardUafBug,
    survGlobalOverflowRegressionBug' = survGlobalOverflowRegressionBug,
    staleTailBitmapOnCleanBug' = staleTailBitmapOnCleanBug,
    cffiMissedBarrierBug' = cffiMissedBarrierBug,
    lostLargeStillOccupancyBug' = lostLargeStillOccupancyBug,
    boundedThrashOrUnderflowBug' = boundedThrashOrUnderflowBug,
  }

  // Bounded-heap (`-:h`) physical assigned + fresh-Eden section accounting raises
  // catchable `heap-overflow-exception` and recovers cleanly once roots drop.
  action hitBoundedCapAndRecoverSafe = all {
    boundedAtCap' = false,
    boundedOverflowRaised' = true,
    vecDirtyCardsMode' = vecDirtyCardsMode,
    card0HasYoung' = card0HasYoung,
    card1HasYoung' = card1HasYoung,
    card0BitSet' = card0BitSet,
    card1BitSet' = card1BitSet,
    card0HasSurv' = card0HasSurv,
    wbHotStillCached' = wbHotStillCached,
    tailBitmapCleanOnClean' = tailBitmapCleanOnClean,
    stillHintCompactedOk' = stillHintCompactedOk,
    cStructHasYoung' = cStructHasYoung,
    cStructDirtyRecorded' = cStructDirtyRecorded,
    largeStillWordsCredited' = largeStillWordsCredited,
    missedYoungCardUafBug' = missedYoungCardUafBug,
    survGlobalOverflowRegressionBug' = survGlobalOverflowRegressionBug,
    staleTailBitmapOnCleanBug' = staleTailBitmapOnCleanBug,
    cffiMissedBarrierBug' = cffiMissedBarrierBug,
    lostLargeStillOccupancyBug' = lostLargeStillOccupancyBug,
    boundedThrashOrUnderflowBug' = boundedThrashOrUnderflowBug,
  }

  action step = any {
    core0WriteCard0Sparse,
    core1WriteCard1Sparse,
    shrinkStillVectorBackwardIndexed,
    cffiStoreAndLargeStillAllocSafe,
    runMinorGcWithSurvivorRetention,
    runFullGcClearTailBitmap,
    hitBoundedCapAndRecoverSafe,
  }

  // --- Negative Adversarial Mutants (each must fail invAll) ---

  action mutantCacheHotStillUnderDirtyCards = all {
    not(card0HasYoung),
    vecDirtyCardsMode' = true,
    card0HasYoung' = true,
    card0BitSet' = true,
    wbHotStillCached' = true,
    tailBitmapCleanOnClean' = tailBitmapCleanOnClean,
    card1HasYoung' = card1HasYoung,
    card1BitSet' = card1BitSet,
    card0HasSurv' = card0HasSurv,
    stillHintCompactedOk' = stillHintCompactedOk,
    cStructHasYoung' = cStructHasYoung,
    cStructDirtyRecorded' = cStructDirtyRecorded,
    largeStillWordsCredited' = largeStillWordsCredited,
    boundedAtCap' = boundedAtCap,
    boundedOverflowRaised' = boundedOverflowRaised,
    missedYoungCardUafBug' = missedYoungCardUafBug,
    survGlobalOverflowRegressionBug' = survGlobalOverflowRegressionBug,
    staleTailBitmapOnCleanBug' = staleTailBitmapOnCleanBug,
    cffiMissedBarrierBug' = cffiMissedBarrierBug,
    lostLargeStillOccupancyBug' = lostLargeStillOccupancyBug,
    boundedThrashOrUnderflowBug' = boundedThrashOrUnderflowBug,
  }

  action mutantMutatorMemsetClobberPeerCard = all {
    card0HasYoung,
    card0BitSet' = false,
    missedYoungCardUafBug' = true,
    vecDirtyCardsMode' = vecDirtyCardsMode,
    card0HasYoung' = card0HasYoung,
    card1HasYoung' = card1HasYoung,
    card1BitSet' = card1BitSet,
    card0HasSurv' = card0HasSurv,
    wbHotStillCached' = wbHotStillCached,
    tailBitmapCleanOnClean' = tailBitmapCleanOnClean,
    stillHintCompactedOk' = stillHintCompactedOk,
    cStructHasYoung' = cStructHasYoung,
    cStructDirtyRecorded' = cStructDirtyRecorded,
    largeStillWordsCredited' = largeStillWordsCredited,
    boundedAtCap' = boundedAtCap,
    boundedOverflowRaised' = boundedOverflowRaised,
    survGlobalOverflowRegressionBug' = survGlobalOverflowRegressionBug,
    staleTailBitmapOnCleanBug' = staleTailBitmapOnCleanBug,
    cffiMissedBarrierBug' = cffiMissedBarrierBug,
    lostLargeStillOccupancyBug' = lostLargeStillOccupancyBug,
    boundedThrashOrUnderflowBug' = boundedThrashOrUnderflowBug,
  }

  action mutantSurvRetainForceOverflow = all {
    stillHintCompactedOk' = false,
    survGlobalOverflowRegressionBug' = true,
    vecDirtyCardsMode' = vecDirtyCardsMode,
    card0HasYoung' = card0HasYoung,
    card1HasYoung' = card1HasYoung,
    card0BitSet' = card0BitSet,
    card1BitSet' = card1BitSet,
    card0HasSurv' = card0HasSurv,
    wbHotStillCached' = wbHotStillCached,
    tailBitmapCleanOnClean' = tailBitmapCleanOnClean,
    cStructHasYoung' = cStructHasYoung,
    cStructDirtyRecorded' = cStructDirtyRecorded,
    largeStillWordsCredited' = largeStillWordsCredited,
    boundedAtCap' = boundedAtCap,
    boundedOverflowRaised' = boundedOverflowRaised,
    missedYoungCardUafBug' = missedYoungCardUafBug,
    staleTailBitmapOnCleanBug' = staleTailBitmapOnCleanBug,
    cffiMissedBarrierBug' = cffiMissedBarrierBug,
    lostLargeStillOccupancyBug' = lostLargeStillOccupancyBug,
    boundedThrashOrUnderflowBug' = boundedThrashOrUnderflowBug,
  }

  action mutantFullGcSkipClearTailBitmap = all {
    vecDirtyCardsMode' = false,
    tailBitmapCleanOnClean' = false,
    staleTailBitmapOnCleanBug' = true,
    card0HasYoung' = false,
    card1HasYoung' = false,
    card0BitSet' = true,
    card1BitSet' = card1BitSet,
    card0HasSurv' = false,
    wbHotStillCached' = false,
    stillHintCompactedOk' = stillHintCompactedOk,
    cStructHasYoung' = cStructHasYoung,
    cStructDirtyRecorded' = cStructDirtyRecorded,
    largeStillWordsCredited' = largeStillWordsCredited,
    boundedAtCap' = boundedAtCap,
    boundedOverflowRaised' = boundedOverflowRaised,
    missedYoungCardUafBug' = missedYoungCardUafBug,
    survGlobalOverflowRegressionBug' = survGlobalOverflowRegressionBug,
    cffiMissedBarrierBug' = cffiMissedBarrierBug,
    lostLargeStillOccupancyBug' = lostLargeStillOccupancyBug,
    boundedThrashOrUnderflowBug' = boundedThrashOrUnderflowBug,
  }

  action mutantRawCffiPostAllocStore = all {
    cStructHasYoung' = true,
    cStructDirtyRecorded' = false,
    cffiMissedBarrierBug' = true,
    vecDirtyCardsMode' = vecDirtyCardsMode,
    card0HasYoung' = card0HasYoung,
    card1HasYoung' = card1HasYoung,
    card0BitSet' = card0BitSet,
    card1BitSet' = card1BitSet,
    card0HasSurv' = card0HasSurv,
    wbHotStillCached' = wbHotStillCached,
    tailBitmapCleanOnClean' = tailBitmapCleanOnClean,
    stillHintCompactedOk' = stillHintCompactedOk,
    largeStillWordsCredited' = largeStillWordsCredited,
    boundedAtCap' = boundedAtCap,
    boundedOverflowRaised' = boundedOverflowRaised,
    missedYoungCardUafBug' = missedYoungCardUafBug,
    survGlobalOverflowRegressionBug' = survGlobalOverflowRegressionBug,
    staleTailBitmapOnCleanBug' = staleTailBitmapOnCleanBug,
    lostLargeStillOccupancyBug' = lostLargeStillOccupancyBug,
    boundedThrashOrUnderflowBug' = boundedThrashOrUnderflowBug,
  }

  action mutantBoundedCreditUnsealedOrUnderflow = all {
    boundedAtCap' = true,
    boundedOverflowRaised' = false,
    boundedThrashOrUnderflowBug' = true,
    vecDirtyCardsMode' = vecDirtyCardsMode,
    card0HasYoung' = card0HasYoung,
    card1HasYoung' = card1HasYoung,
    card0BitSet' = card0BitSet,
    card1BitSet' = card1BitSet,
    card0HasSurv' = card0HasSurv,
    wbHotStillCached' = wbHotStillCached,
    tailBitmapCleanOnClean' = tailBitmapCleanOnClean,
    stillHintCompactedOk' = stillHintCompactedOk,
    cStructHasYoung' = cStructHasYoung,
    cStructDirtyRecorded' = cStructDirtyRecorded,
    largeStillWordsCredited' = largeStillWordsCredited,
    missedYoungCardUafBug' = missedYoungCardUafBug,
    survGlobalOverflowRegressionBug' = survGlobalOverflowRegressionBug,
    staleTailBitmapOnCleanBug' = staleTailBitmapOnCleanBug,
    cffiMissedBarrierBug' = cffiMissedBarrierBug,
    lostLargeStillOccupancyBug' = lostLargeStillOccupancyBug,
  }

  // --- Safety Invariants ---

  val invNoMissedStillCardUaf =
    not(missedYoungCardUafBug) and
    (not(card0HasYoung) or card0BitSet) and
    (not(card1HasYoung) or card1BitSet) and
    (not(card0HasSurv) or card0BitSet) and
    not(vecDirtyCardsMode and wbHotStillCached)

  val invSurvHintCompactedNoGlobalOverflow =
    not(survGlobalOverflowRegressionBug) and stillHintCompactedOk

  val invTailBitmapPreZeroedOnClean =
    not(staleTailBitmapOnCleanBug) and
    (vecDirtyCardsMode or (tailBitmapCleanOnClean and not(card0BitSet) and not(card1BitSet)))

  val invCffiAndStillWordsClosed =
    not(cffiMissedBarrierBug) and
    not(lostLargeStillOccupancyBug) and
    (not(cStructHasYoung) or cStructDirtyRecorded) and
    largeStillWordsCredited

  val invBoundedOverflowRecoverable =
    not(boundedThrashOrUnderflowBug)

  val invAll = all {
    invNoMissedStillCardUaf,
    invSurvHintCompactedNoGlobalOverflow,
    invTailBitmapPreZeroedOnClean,
    invCffiAndStillWordsClosed,
    invBoundedOverflowRecoverable,
  }

  run safeStillBitmapSurvCffiAndOverflowTest =
    init
      .then(core0WriteCard0Sparse)
      .then(core1WriteCard1Sparse)
      .then(shrinkStillVectorBackwardIndexed)
      .then(cffiStoreAndLargeStillAllocSafe)
      .then(runMinorGcWithSurvivorRetention)
      .then(core1WriteCard1Sparse)
      .then(runFullGcClearTailBitmap)
      .then(hitBoundedCapAndRecoverSafe)
      .expect(invAll)

  run redTeamHotStillCacheDirtyCardsKilledTest =
    init
      .then(mutantCacheHotStillUnderDirtyCards)
      .then(core1WriteCard1Sparse)
      .then(runMinorGcWithSurvivorRetention)
      .expect(not(invAll))

  run redTeamMutatorMemsetRaceKilledTest =
    init
      .then(core0WriteCard0Sparse)
      .then(mutantMutatorMemsetClobberPeerCard)
      .expect(not(invAll))

  run redTeamSurvGlobalOverflowKilledTest =
    init
      .then(core0WriteCard0Sparse)
      .then(mutantSurvRetainForceOverflow)
      .expect(not(invAll))

  run redTeamFullGcSkipClearBitmapKilledTest =
    init
      .then(core0WriteCard0Sparse)
      .then(mutantFullGcSkipClearTailBitmap)
      .expect(not(invAll))

  run redTeamRawCffiStoreKilledTest =
    init
      .then(mutantRawCffiPostAllocStore)
      .expect(not(invAll))

  run redTeamBoundedThrashOrUnderflowKilledTest =
    init
      .then(mutantBoundedCreditUnsealedOrUnderflow)
      .expect(not(invAll))
}
