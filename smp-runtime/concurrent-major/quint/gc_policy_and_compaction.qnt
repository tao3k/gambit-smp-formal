// -*- mode: quint -*-
// Unified GC Policy Controller, Full-Span-Safe Cheney Compaction (FULL_COMPACT),
// Zero-Waste Single-Core SATB Contract, and Beltway FIFO Survivor Age-Ring.
// Code-bound to `lib/_mem/gc-policy-controller.inc.c`, `lib/_mem/heap-sections.inc.c`,
// `lib/_mem/generational-minor.inc.c`, `lib/_mem/generational-survivor.inc.c`, and
// `lib/_mem/immix-pacing.inc.c`.

module gc_policy_and_compaction {
  var multiCore: bool
  var mode: str
  var satbArmed: bool
  var fullSpanQuar: bool
  var tospaceFullSpan: bool
  var survInPlace: bool
  var survCardDirty: bool
  var p1SatbBug: bool
  var quarClobberBug: bool
  var recopyTospaceBug: bool
  var beltwayLostPtrBug: bool

  action init = all {
    multiCore' = false,
    mode' = "IDLE",
    satbArmed' = false,
    fullSpanQuar' = false,
    tospaceFullSpan' = false,
    survInPlace' = false,
    survCardDirty' = false,
    p1SatbBug' = false,
    quarClobberBug' = false,
    recopyTospaceBug' = false,
    beltwayLostPtrBug' = false,
  }

  action switchToMultiCore = all {
    mode == "IDLE",
    not(multiCore),
    not(satbArmed),
    multiCore' = true,
    mode' = mode,
    satbArmed' = satbArmed,
    fullSpanQuar' = fullSpanQuar,
    tospaceFullSpan' = tospaceFullSpan,
    survInPlace' = survInPlace,
    survCardDirty' = survCardDirty,
    p1SatbBug' = p1SatbBug,
    quarClobberBug' = quarClobberBug,
    recopyTospaceBug' = recopyTospaceBug,
    beltwayLostPtrBug' = beltwayLostPtrBug,
  }

  action armSatbMultiCore = all {
    mode == "IDLE",
    multiCore,
    not(satbArmed),
    satbArmed' = true,
    multiCore' = multiCore,
    mode' = mode,
    fullSpanQuar' = fullSpanQuar,
    tospaceFullSpan' = tospaceFullSpan,
    survInPlace' = survInPlace,
    survCardDirty' = survCardDirty,
    p1SatbBug' = p1SatbBug,
    quarClobberBug' = quarClobberBug,
    recopyTospaceBug' = recopyTospaceBug,
    beltwayLostPtrBug' = beltwayLostPtrBug,
  }

  action disarmSatb = all {
    mode == "IDLE",
    satbArmed,
    satbArmed' = false,
    multiCore' = multiCore,
    mode' = mode,
    fullSpanQuar' = fullSpanQuar,
    tospaceFullSpan' = tospaceFullSpan,
    survInPlace' = survInPlace,
    survCardDirty' = survCardDirty,
    p1SatbBug' = p1SatbBug,
    quarClobberBug' = quarClobberBug,
    recopyTospaceBug' = recopyTospaceBug,
    beltwayLostPtrBug' = beltwayLostPtrBug,
  }

  action enterFullCompactSafe = all {
    mode == "IDLE",
    mode' = "FULL_COMPACT",
    satbArmed' = false,
    fullSpanQuar' = true,
    tospaceFullSpan' = false,
    survInPlace' = false,
    survCardDirty' = false,
    multiCore' = multiCore,
    p1SatbBug' = p1SatbBug,
    quarClobberBug' = quarClobberBug,
    recopyTospaceBug' = recopyTospaceBug,
    beltwayLostPtrBug' = beltwayLostPtrBug,
  }

  action copyIntoFullSpanTospace = all {
    mode == "FULL_COMPACT",
    fullSpanQuar,
    not(tospaceFullSpan),
    tospaceFullSpan' = true,
    multiCore' = multiCore,
    mode' = mode,
    satbArmed' = satbArmed,
    fullSpanQuar' = fullSpanQuar,
    survInPlace' = survInPlace,
    survCardDirty' = survCardDirty,
    p1SatbBug' = p1SatbBug,
    quarClobberBug' = quarClobberBug,
    recopyTospaceBug' = recopyTospaceBug,
    beltwayLostPtrBug' = beltwayLostPtrBug,
  }

  action finishFullCompact = all {
    mode == "FULL_COMPACT",
    fullSpanQuar,
    mode' = "IDLE",
    fullSpanQuar' = false,
    tospaceFullSpan' = false,
    multiCore' = multiCore,
    satbArmed' = satbArmed,
    survInPlace' = survInPlace,
    survCardDirty' = survCardDirty,
    p1SatbBug' = p1SatbBug,
    quarClobberBug' = quarClobberBug,
    recopyTospaceBug' = recopyTospaceBug,
    beltwayLostPtrBug' = beltwayLostPtrBug,
  }

  action enterMinorBeltwayInPlace = all {
    mode == "IDLE",
    not(survInPlace),
    mode' = "MINOR_BELTWAY",
    survInPlace' = true,
    survCardDirty' = false,
    multiCore' = multiCore,
    satbArmed' = satbArmed,
    fullSpanQuar' = fullSpanQuar,
    tospaceFullSpan' = tospaceFullSpan,
    p1SatbBug' = p1SatbBug,
    quarClobberBug' = quarClobberBug,
    recopyTospaceBug' = recopyTospaceBug,
    beltwayLostPtrBug' = beltwayLostPtrBug,
  }

  action dirtyInPlaceSurvCard = all {
    mode == "MINOR_BELTWAY",
    survInPlace,
    not(survCardDirty),
    survCardDirty' = true,
    multiCore' = multiCore,
    mode' = mode,
    satbArmed' = satbArmed,
    fullSpanQuar' = fullSpanQuar,
    tospaceFullSpan' = tospaceFullSpan,
    survInPlace' = survInPlace,
    p1SatbBug' = p1SatbBug,
    quarClobberBug' = quarClobberBug,
    recopyTospaceBug' = recopyTospaceBug,
    beltwayLostPtrBug' = beltwayLostPtrBug,
  }

  action minorScanSurvCardsAndPromoteOldest = all {
    mode == "MINOR_BELTWAY",
    survInPlace,
    mode' = "IDLE",
    survInPlace' = false,
    survCardDirty' = false,
    multiCore' = multiCore,
    satbArmed' = satbArmed,
    fullSpanQuar' = fullSpanQuar,
    tospaceFullSpan' = tospaceFullSpan,
    p1SatbBug' = p1SatbBug,
    quarClobberBug' = quarClobberBug,
    recopyTospaceBug' = recopyTospaceBug,
    beltwayLostPtrBug' = beltwayLostPtrBug,
  }

  action step = any {
    switchToMultiCore,
    armSatbMultiCore,
    disarmSatb,
    enterFullCompactSafe,
    copyIntoFullSpanTospace,
    finishFullCompact,
    enterMinorBeltwayInPlace,
    dirtyInPlaceSurvCard,
    minorScanSurvCardsAndPromoteOldest,
  }

  val invGcPolicyAndCompactionSafe = and {
    not(p1SatbBug),
    not(quarClobberBug),
    not(recopyTospaceBug),
    not(beltwayLostPtrBug),
    satbArmed implies multiCore,
    (mode == "FULL_COMPACT") implies (fullSpanQuar and not(satbArmed)),
    tospaceFullSpan implies (mode == "FULL_COMPACT" and fullSpanQuar),
  }
}
