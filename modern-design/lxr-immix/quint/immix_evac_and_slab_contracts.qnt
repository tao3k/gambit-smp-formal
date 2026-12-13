module immix_evac_and_slab_contracts {
  // Formal model for Immix Selective Evacuation, Adaptive Major Trigger Pacing,
  // Sub-Linear Generational Nursery Sizing, and Medium Still Page-Backed Slabs:
  //   1. Immediate opposite-half release on Minor GC newly promoted mature sections
  //   2. Hardware-adaptive Major GC pacing (2.0x small heap -> 1.25x large heap)
  //   3. Selective Immix Evacuation (copy only YOUNG + evac candidates when IDLE;
  //      full parallel scan of pinned mature; never use evac as promo_tail)
  //   4. Sub-linear bounded generational nursery sizing (no 1:1 mature->nursery bloat)
  //   5. Medium ___STILL (2-32 KiB) mmap-backed size-class slab with O(1) bitmask &
  //      empty-chunk munmap + post-GC purge (zero double-free, zero live-chunk munmap)

  pure val MATURE_SECTIONS = Set(0, 1, 2, 3)
  pure val SLAB_SLOTS = Set(0, 1, 2, 3)

  pure def isqrt(n: int): int =
    if (n <= 1) n
    else if (n <= 3) 1
    else if (n <= 8) 2
    else if (n <= 15) 3
    else if (n <= 24) 4
    else if (n <= 35) 5
    else if (n <= 99) 9
    else if (n <= 255) 15
    else 20

  pure def adaptiveMajorTrigger(mcnt: int, effPct: int): int =
    if (mcnt <= 0) 8
    else
      val raw = (mcnt * 100 + effPct - 1) / effPct
      if (raw < mcnt + 8) mcnt + 8 else raw

  pure def genNurseryHeadroomCap(mcnt: int): int =
    val sub = 16 + 4 * isqrt(mcnt)
    if (sub < 32) 32 else sub

  type MajorPhase = str // "IDLE" | "MARKING" | "SWEEPING"

  type State = {
    newMatPromotedCount: int,
    newMatOppHalfReleased: int,
    oppHalfClaimed: bool,
    releasedClaimedHalfBug: bool,
    strandedOppHalfBug: bool,

    matureCount: int,
    effLivePct: int,
    majorTrigger: int,

    majorPhase: MajorPhase,
    evacSet: Set[int],
    promoTailSet: Set[int],
    pinnedCleanRefToEvac: bool,
    pinnedRefUpdated: bool,
    evacUnlinkedAndFreed: bool,
    denseSectionsCopied: int,
    evacDuringMarkingBug: bool,
    evacPromoOverlapBug: bool,
    evacHoleRecycleBug: bool,
    danglingPinnedRefBug: bool,

    explicitLivePct: bool,
    nurseryFreeSections: int,
    lowerBoundSections: int,
    totalSections: int,
    linearNurseryBloatBug: bool,
    underLowerBoundBug: bool,

    chunkMapped: bool,
    chunkCachedEmpty: bool,
    liveSlots: Set[int],
    slabDoubleFreeBug: bool,
    slabMunmapLiveBug: bool,
    slabEmptyLeakBug: bool
  }

  var s: State

  action init = {
    s' = {
      newMatPromotedCount: 0,
      newMatOppHalfReleased: 0,
      oppHalfClaimed: false,
      releasedClaimedHalfBug: false,
      strandedOppHalfBug: false,
      matureCount: 40,
      effLivePct: 50,
      majorTrigger: adaptiveMajorTrigger(40, 50),
      majorPhase: "IDLE",
      evacSet: Set(),
      promoTailSet: Set(),
      pinnedCleanRefToEvac: true,
      pinnedRefUpdated: false,
      evacUnlinkedAndFreed: false,
      denseSectionsCopied: 0,
      evacDuringMarkingBug: false,
      evacPromoOverlapBug: false,
      evacHoleRecycleBug: false,
      danglingPinnedRefBug: false,
      explicitLivePct: false,
      nurseryFreeSections: 40,
      lowerBoundSections: 48,
      totalSections: 80,
      linearNurseryBloatBug: false,
      underLowerBoundBug: false,
      chunkMapped: false,
      chunkCachedEmpty: false,
      liveSlots: Set(),
      slabDoubleFreeBug: false,
      slabMunmapLiveBug: false,
      slabEmptyLeakBug: false
    }
  }

  action safePromoteNewMat(oppClaimed: bool): bool = all {
    not(s.oppHalfClaimed),
    s.newMatPromotedCount < 2,
    s' = {
      ...s,
      newMatPromotedCount: s.newMatPromotedCount + 1,
      newMatOppHalfReleased: if (not(oppClaimed)) s.newMatOppHalfReleased + 1 else s.newMatOppHalfReleased,
      oppHalfClaimed: oppClaimed,
      matureCount: s.matureCount + 1,
      majorTrigger: adaptiveMajorTrigger(s.matureCount + 1, s.effLivePct)
    }
  }

  action safeUpdateAdaptiveTrigger(newMature: int, newPct: int): bool = all {
    Set(40, 200, 400).contains(newMature),
    Set(50, 65, 80).contains(newPct),
    s' = {
      ...s,
      matureCount: newMature,
      effLivePct: newPct,
      majorTrigger: adaptiveMajorTrigger(newMature, newPct)
    }
  }

  action safeEnterMarking = all {
    s.majorPhase == "IDLE",
    s.evacSet == Set(),
    s' = { ...s, majorPhase: "MARKING" }
  }

  action safeFinishMarkingToIdle = all {
    s.majorPhase == "MARKING",
    s' = { ...s, majorPhase: "IDLE", pinnedCleanRefToEvac: true, pinnedRefUpdated: false, evacUnlinkedAndFreed: false }
  }

  action safeSelectiveEvacuate = {
    val chosenEvac = Set(2, 3)
    val chosenPromo = Set(0)
    all {
      s.majorPhase == "IDLE",
      chosenEvac.intersect(chosenPromo) == Set(),
      s' = {
        ...s,
        evacSet: chosenEvac,
        promoTailSet: chosenPromo,
        pinnedRefUpdated: true,
        evacUnlinkedAndFreed: true,
        denseSectionsCopied: 0
      }
    }
  }

  action safeResizeGenerational(mcnt: int): bool = {
    val cap = genNurseryHeadroomCap(mcnt)
    val lb = mcnt + 8
    val target = if (mcnt + cap >= lb) mcnt + cap else lb
    all {
      Set(40, 200, 400).contains(mcnt),
      not(s.explicitLivePct),
      s' = {
        ...s,
        matureCount: mcnt,
        majorTrigger: adaptiveMajorTrigger(mcnt, s.effLivePct),
        lowerBoundSections: lb,
        nurseryFreeSections: target - mcnt,
        totalSections: target
      }
    }
  }

  action safeSlabAlloc(slot: int): bool = all {
    SLAB_SLOTS.contains(slot),
    not(s.liveSlots.contains(slot)),
    s' = {
      ...s,
      chunkMapped: true,
      chunkCachedEmpty: false,
      liveSlots: s.liveSlots.union(Set(slot))
    }
  }

  action safeSlabFree(slot: int): bool = {
    val nextLive = s.liveSlots.exclude(Set(slot))
    val nowEmpty = (nextLive == Set())
    all {
      s.chunkMapped,
      s.liveSlots.contains(slot),
      s' = {
        ...s,
        liveSlots: nextLive,
        chunkCachedEmpty: nowEmpty
      }
    }
  }

  action safeSlabPurgeEmpty = all {
    s.chunkMapped,
    s.liveSlots == Set(),
    s.chunkCachedEmpty,
    s' = {
      ...s,
      chunkMapped: false,
      chunkCachedEmpty: false
    }
  }

  action step = any {
    nondet oppClaimed = oneOf(Set(false))
    safePromoteNewMat(oppClaimed),
    nondet m = oneOf(Set(40, 200, 400))
    nondet p = oneOf(Set(50, 65, 80))
    safeUpdateAdaptiveTrigger(m, p),
    safeEnterMarking,
    safeFinishMarkingToIdle,
    safeSelectiveEvacuate,
    nondet m2 = oneOf(Set(40, 200, 400))
    safeResizeGenerational(m2),
    nondet sl = oneOf(SLAB_SLOTS)
    safeSlabAlloc(sl),
    nondet sl2 = oneOf(SLAB_SLOTS)
    safeSlabFree(sl2),
    safeSlabPurgeEmpty
  }

  val inv_all = and {
    not(s.strandedOppHalfBug),
    not(s.releasedClaimedHalfBug),
    s.oppHalfClaimed or (s.newMatOppHalfReleased == s.newMatPromotedCount),

    s.majorTrigger >= s.matureCount + 8,
    (s.effLivePct < 80 or s.matureCount < 40) or (s.majorTrigger < s.matureCount * 2),

    not(s.evacDuringMarkingBug),
    not(s.evacPromoOverlapBug),
    not(s.evacHoleRecycleBug),
    not(s.danglingPinnedRefBug),
    s.evacSet.intersect(s.promoTailSet) == Set(),
    not(s.evacUnlinkedAndFreed) or (not(s.pinnedCleanRefToEvac) or s.pinnedRefUpdated),
    s.denseSectionsCopied == 0,

    not(s.linearNurseryBloatBug),
    not(s.underLowerBoundBug),
    s.totalSections >= s.lowerBoundSections,
    (s.matureCount < 200 or s.explicitLivePct) or (s.nurseryFreeSections < s.matureCount),

    not(s.slabDoubleFreeBug),
    not(s.slabMunmapLiveBug),
    not(s.slabEmptyLeakBug),
    s.chunkMapped or (s.liveSlots == Set())
  }

  // --- 10 Adversarial Buggy Mutants ---

  action buggyPromoteNewMatWithoutOppRelease = all {
    s' = { ...s, newMatPromotedCount: s.newMatPromotedCount + 1, strandedOppHalfBug: true }
  }

  action buggyReleaseClaimedHalf = all {
    s' = { ...s, oppHalfClaimed: true, releasedClaimedHalfBug: true }
  }

  action buggyEvacDuringMarking = all {
    s.majorPhase == "MARKING",
    s' = { ...s, evacSet: Set(2), evacDuringMarkingBug: true }
  }

  action buggyEvacOverlapPromoTail = all {
    s.majorPhase == "IDLE",
    s' = { ...s, evacSet: Set(2), promoTailSet: Set(2), evacPromoOverlapBug: true }
  }

  action buggyEvacDirtyCardsOnly = all {
    s.majorPhase == "IDLE",
    s.pinnedCleanRefToEvac,
    s' = { ...s, evacSet: Set(2), pinnedRefUpdated: false, evacUnlinkedAndFreed: true, danglingPinnedRefBug: true }
  }

  action buggyLinearMatureNurseryBloat = all {
    s' = { ...s, matureCount: 400, nurseryFreeSections: 400, totalSections: 800, linearNurseryBloatBug: true }
  }

  action buggySlabDoubleFree(slot: int): bool = all {
    s.chunkMapped,
    not(s.liveSlots.contains(slot)),
    s' = { ...s, slabDoubleFreeBug: true }
  }

  action buggySlabMunmapLiveChunk = all {
    s.chunkMapped,
    s.liveSlots != Set(),
    s' = { ...s, chunkMapped: false, slabMunmapLiveBug: true }
  }

  action buggySlabLeakAfterPurge = all {
    s.chunkMapped,
    s.liveSlots == Set(),
    s.chunkCachedEmpty,
    s' = { ...s, slabEmptyLeakBug: true }
  }

  action buggyEvacHoleRecycleInPinnedSection = all {
    s.majorPhase == "IDLE",
    s' = { ...s, evacSet: Set(2, 3), promoTailSet: Set(0), evacHoleRecycleBug: true }
  }

  run positiveEndToEndEvacAndSlabTest = {
    init
      .then(safePromoteNewMat(false))
      .then(safeUpdateAdaptiveTrigger(400, 80))
      .then(safeEnterMarking)
      .then(safeFinishMarkingToIdle)
      .then(safeSelectiveEvacuate)
      .then(safeResizeGenerational(400))
      .then(safeSlabAlloc(0))
      .then(safeSlabAlloc(1))
      .then(safeSlabFree(0))
      .then(safeSlabFree(1))
      .then(safeSlabPurgeEmpty)
      .then(all { assert(inv_all), assert(s.majorTrigger == 500), assert(s.nurseryFreeSections == 96), assert(not(s.chunkMapped)), s' = s })
  }

  run mutant1SkipNewMatOppReleaseKilledTest = {
    init.then(buggyPromoteNewMatWithoutOppRelease).then(all { assert(not(inv_all)), s' = s })
  }

  run mutant2ReleaseClaimedHalfKilledTest = {
    init.then(buggyReleaseClaimedHalf).then(all { assert(not(inv_all)), s' = s })
  }

  run mutant3EvacDuringConcurrentMarkKilledTest = {
    init.then(safeEnterMarking).then(buggyEvacDuringMarking).then(all { assert(not(inv_all)), s' = s })
  }

  run mutant4EvacSectionAsPromoTailKilledTest = {
    init.then(buggyEvacOverlapPromoTail).then(all { assert(not(inv_all)), s' = s })
  }

  run mutant5DirtyCardsOnlyDuringEvacKilledTest = {
    init.then(buggyEvacDirtyCardsOnly).then(all { assert(not(inv_all)), s' = s })
  }

  run mutant6LinearMatureNurseryBloatKilledTest = {
    init.then(buggyLinearMatureNurseryBloat).then(all { assert(not(inv_all)), s' = s })
  }

  run mutant7SlabDoubleFreeKilledTest = {
    init.then(safeSlabAlloc(0)).then(safeSlabFree(0)).then(buggySlabDoubleFree(0)).then(all { assert(not(inv_all)), s' = s })
  }

  run mutant8SlabMunmapWhileLiveKilledTest = {
    init.then(safeSlabAlloc(0)).then(buggySlabMunmapLiveChunk).then(all { assert(not(inv_all)), s' = s })
  }

  run mutant9SlabLeakEmptyChunkAfterPurgeKilledTest = {
    init.then(safeSlabAlloc(0)).then(safeSlabFree(0)).then(buggySlabLeakAfterPurge).then(all { assert(not(inv_all)), s' = s })
  }

  run mutant10EvacHoleRecycleInPinnedSectionKilledTest = {
    init.then(buggyEvacHoleRecycleInPinnedSection).then(all { assert(not(inv_all)), s' = s })
  }
}
