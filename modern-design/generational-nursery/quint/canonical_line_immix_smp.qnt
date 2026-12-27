// -*- mode: Bluespec; -*-
// Multi-actor Quint specification for Canonical Line-Bitmap Immix:
//   1. Exact 2,048-line occupancy bitmap (`immix_line_bits[32]`), `1`-bit run
//      entry firewall (`starts[cidx_base + M0] < 64`), and zero-touch immortal
//      section sweep (`major_marked_words == mature_obj_words && !immix_has_shrunk`).
//   2. 3-bit epoch-parity `card_bytes` (`1u` mutator, `2u` even-promo, `4u` odd-promo)
//      unlocking parallel dirty-card scanning + lock-free intra-section multi-hole
//      cursor bump promotion on the same dirty mature section, plus sticky-card
//      eviction on recyclable hole lines.
//   3. Blackburn-McKinley stranded-waste defragmentation criterion, 16-bin
//      yield-ordered evacuation batching, and zero-STW `ms->tail` virgin PLAB
//      acquisition + committed PLAB tail-hole exposure.

module canonical_line_immix_smp {
  // Section line-bitmap & object-word state (modeled as 8 lines x 64 words = 512w slice)
  var matureObjWords: int
  var majorMarkedWords: int
  var hasShrunk: bool
  var holeLines: int
  var lineCursor: int
  var startsEntryValid: bool

  // 3-bit epoch-parity card state (`1` = mutator, `2` = even promo, `4` = odd promo)
  var minorCardParity: bool
  var liveTailCardByte: int
  var interiorHoleCardByte: int
  var stickyPinnedOnHole: bool
  var holePromotedHasSurv: bool
  var liveTailHasYoung: bool

  // Stranded waste & zero-STW `ms->tail` PLAB state
  var strandedLines: int
  var evacQueued: bool
  var tailVirginSecs: int
  var activePlabInYoungTail: bool

  pure def promoBit(p: bool): int = if (p) 4 else 2
  pure def prevPromoBit(p: bool): int = if (p) 2 else 4

  pure def hasPreDirty(cardByte: int, p: bool): bool =
    val mutBit = (cardByte % 2) == 1
    val prevBit = if (p) ((cardByte / 2) % 2 == 1) else ((cardByte / 4) % 2 == 1)
    mutBit or prevBit

  action init = all {
    matureObjWords' = 512,
    majorMarkedWords' = 0,
    hasShrunk' = false,
    holeLines' = 0,
    lineCursor' = 0,
    startsEntryValid' = true,
    minorCardParity' = false,
    liveTailCardByte' = 0,
    interiorHoleCardByte' = 0,
    stickyPinnedOnHole' = false,
    holePromotedHasSurv' = false,
    liveTailHasYoung' = false,
    strandedLines' = 0,
    evacQueued' = false,
    tailVirginSecs' = 0,
    activePlabInYoungTail' = false,
  }

  // 100%-live immortal mark + O(1) zero-touch sweep (`mperm` regime)
  action markAndZeroTouchImmortalSweep = all {
    not(hasShrunk),
    matureObjWords > 0,
    majorMarkedWords' = 0,
    matureObjWords' = matureObjWords,
    hasShrunk' = false,
    holeLines' = holeLines,
    lineCursor' = 0,
    startsEntryValid' = true,
    minorCardParity' = minorCardParity,
    liveTailCardByte' = liveTailCardByte,
    interiorHoleCardByte' = interiorHoleCardByte,
    stickyPinnedOnHole' = false,
    holePromotedHasSurv' = holePromotedHasSurv,
    liveTailHasYoung' = liveTailHasYoung,
    strandedLines' = strandedLines,
    evacQueued' = false,
    tailVirginSecs' = tailVirginSecs,
    activePlabInYoungTail' = activePlabInYoungTail,
  }

  // In-place `##vector-shrink!` invalidates zero-touch shortcut until next sweep
  action shrinkMatureVectorInplace = all {
    matureObjWords >= 128,
    not(hasShrunk),
    hasShrunk' = true,
    matureObjWords' = matureObjWords,
    majorMarkedWords' = majorMarkedWords,
    holeLines' = holeLines,
    lineCursor' = lineCursor,
    startsEntryValid' = true,
    minorCardParity' = minorCardParity,
    liveTailCardByte' = liveTailCardByte,
    interiorHoleCardByte' = interiorHoleCardByte,
    stickyPinnedOnHole' = stickyPinnedOnHole,
    holePromotedHasSurv' = holePromotedHasSurv,
    liveTailHasYoung' = liveTailHasYoung,
    strandedLines' = strandedLines,
    evacQueued' = evacQueued,
    tailVirginSecs' = tailVirginSecs,
    activePlabInYoungTail' = activePlabInYoungTail,
  }

  // Partial survival Major mark + line-bitmap jump sweep creates clean interior multi-holes,
  // clears stale hole card_bytes, and evicts any sticky lease on hole lines.
  action sweepPartialCreateInteriorMultiHoles = all {
    matureObjWords >= 256,
    matureObjWords' = 256,
    majorMarkedWords' = 0,
    hasShrunk' = false,
    holeLines' = 4,
    lineCursor' = 0,
    startsEntryValid' = true,
    minorCardParity' = minorCardParity,
    liveTailCardByte' = liveTailCardByte,
    interiorHoleCardByte' = 0,
    stickyPinnedOnHole' = false,
    holePromotedHasSurv' = false,
    liveTailHasYoung' = liveTailHasYoung,
    strandedLines' = 0,
    evacQueued' = false,
    tailVirginSecs' = tailVirginSecs,
    activePlabInYoungTail' = activePlabInYoungTail,
  }

  // Mutator dirties live tail card (`1u`) while interior holes remain clean (`0u`)
  action mutatorDirtyLiveTail = all {
    matureObjWords > 0,
    liveTailCardByte' = 1,
    liveTailHasYoung' = true,
    matureObjWords' = matureObjWords,
    majorMarkedWords' = majorMarkedWords,
    hasShrunk' = hasShrunk,
    holeLines' = holeLines,
    lineCursor' = lineCursor,
    startsEntryValid' = startsEntryValid,
    minorCardParity' = minorCardParity,
    interiorHoleCardByte' = interiorHoleCardByte,
    stickyPinnedOnHole' = stickyPinnedOnHole,
    holePromotedHasSurv' = holePromotedHasSurv,
    strandedLines' = strandedLines,
    evacQueued' = evacQueued,
    tailVirginSecs' = tailVirginSecs,
    activePlabInYoungTail' = activePlabInYoungTail,
  }

  // STW Minor GC flips parity: Thread A scans pre-dirty live tail card (`1u` or `prevPromoBit`),
  // while Thread B concurrently bumps across interior holes via `lineCursor` and marks
  // Survivor-retaining promoted card with `promoBit(nextParity)` (`!= preScanMask`).
  action minorParallelScanAndInteriorMultiHoleBump = all {
    val nextP = not(minorCardParity)
    val pBit = promoBit(nextP)
    val bumpLines = if (holeLines >= 2 and not(evacQueued)) 2 else 0
    all {
      minorCardParity' = nextP,
      liveTailCardByte' = 0,
      liveTailHasYoung' = false,
      interiorHoleCardByte' = if (bumpLines > 0) pBit else 0,
      holePromotedHasSurv' = (bumpLines > 0),
      holeLines' = holeLines - bumpLines,
      lineCursor' = if (bumpLines > 0) lineCursor + bumpLines else lineCursor,
      matureObjWords' = matureObjWords + bumpLines * 60,
      majorMarkedWords' = majorMarkedWords,
      hasShrunk' = hasShrunk,
      startsEntryValid' = true,
      stickyPinnedOnHole' = false,
      strandedLines' = strandedLines,
      evacQueued' = false,
      tailVirginSecs' = tailVirginSecs,
      activePlabInYoungTail' = false,
    }
  }

  // Sub-line pinned fragmentation (`holeLines == 0`, `strandedLines >= 4` out of 8 lines)
  // triggers Blackburn-McKinley stranded-waste evacuation (`evacQueued = true`).
  action sweepSubLineFragmentedQueueEvac = all {
    not(activePlabInYoungTail),
    matureObjWords' = 192,
    majorMarkedWords' = 0,
    hasShrunk' = false,
    holeLines' = 0,
    lineCursor' = 0,
    startsEntryValid' = true,
    strandedLines' = 5,
    evacQueued' = true,
    minorCardParity' = minorCardParity,
    liveTailCardByte' = 0,
    interiorHoleCardByte' = 0,
    stickyPinnedOnHole' = false,
    holePromotedHasSurv' = false,
    liveTailHasYoung' = false,
    tailVirginSecs' = tailVirginSecs + 1,
    activePlabInYoungTail' = false,
  }

  // Core-private Zero-STW PLAB claims a freshly unlinked `ms->tail` virgin section
  // strictly outside `[0..nb_msections_mature_)`, then STW commit exposes its unused tail hole.
  action acquireVirginTailPlab = all {
    tailVirginSecs > 0,
    not(activePlabInYoungTail),
    tailVirginSecs' = tailVirginSecs - 1,
    activePlabInYoungTail' = true,
    matureObjWords' = matureObjWords,
    majorMarkedWords' = majorMarkedWords,
    hasShrunk' = hasShrunk,
    holeLines' = holeLines,
    lineCursor' = lineCursor,
    startsEntryValid' = startsEntryValid,
    minorCardParity' = minorCardParity,
    liveTailCardByte' = liveTailCardByte,
    interiorHoleCardByte' = interiorHoleCardByte,
    stickyPinnedOnHole' = stickyPinnedOnHole,
    holePromotedHasSurv' = holePromotedHasSurv,
    liveTailHasYoung' = liveTailHasYoung,
    strandedLines' = strandedLines,
    evacQueued' = evacQueued,
  }

  action step = any {
    markAndZeroTouchImmortalSweep,
    shrinkMatureVectorInplace,
    sweepPartialCreateInteriorMultiHoles,
    mutatorDirtyLiveTail,
    minorParallelScanAndInteriorMultiHoleBump,
    sweepSubLineFragmentedQueueEvac,
    acquireVirginTailPlab,
  }

  // Safety Invariants
  val invHoleCardsNeverStickyOrStalePreDirty: bool =
    not(stickyPinnedOnHole) and
    ((holeLines > 0 and not(holePromotedHasSurv)) implies (interiorHoleCardByte == 0))

  // Any promoted Survivor-retaining interior hole card MUST carry the current parity's
  // promoBit, which becomes `hasPreDirty(..., not(minorCardParity))` on the VERY NEXT Minor GC!
  val invPromoSurvTrackedForNextMinor: bool =
    holePromotedHasSurv implies (
      not(hasPreDirty(interiorHoleCardByte, minorCardParity)) and
      hasPreDirty(interiorHoleCardByte, not(minorCardParity))
    )

  val invLiveTailYoungTracked: bool =
    liveTailHasYoung implies hasPreDirty(liveTailCardByte, not(minorCardParity))

  val invCleanHolesNeverFalseEvacuated: bool =
    (strandedLines == 0 and holeLines >= 2) implies not(evacQueued)

  val invStartsEntryFirewall: bool = startsEntryValid

  val invAll: bool =
    invHoleCardsNeverStickyOrStalePreDirty and
    invPromoSurvTrackedForNextMinor and
    invLiveTailYoungTracked and
    invCleanHolesNeverFalseEvacuated and
    invStartsEntryFirewall

  run dirtySectionInteriorMultiHoleReuseTest =
    init
      .then(sweepPartialCreateInteriorMultiHoles)
      .then(mutatorDirtyLiveTail)
      .then(minorParallelScanAndInteriorMultiHoleBump)
      .expect(invAll and holeLines == 2 and holePromotedHasSurv)
      .then(minorParallelScanAndInteriorMultiHoleBump)
      .expect(invAll and holeLines == 0)

  run shrinkDisablesZeroTouchUntilSweepTest =
    init
      .then(shrinkMatureVectorInplace)
      .expect(invAll and hasShrunk)
      .then(sweepPartialCreateInteriorMultiHoles)
      .expect(invAll and not(hasShrunk) and holeLines == 4)

  run strandedEvacAndVirginTailPlabTest =
    init
      .then(sweepSubLineFragmentedQueueEvac)
      .expect(invAll and evacQueued and tailVirginSecs == 1)
      .then(acquireVirginTailPlab)
      .expect(invAll and activePlabInYoungTail and tailVirginSecs == 0)
      .then(minorParallelScanAndInteriorMultiHoleBump)
      .expect(invAll and not(activePlabInYoungTail) and not(evacQueued))
}
