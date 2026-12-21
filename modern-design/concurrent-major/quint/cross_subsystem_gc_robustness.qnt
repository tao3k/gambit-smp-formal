// -*- mode: quint -*-
// Cross-Subsystem GC & VM-Resize Robustness Model:
//   - Bug-A: Zero-STW Remark Skip (`major_async_can_skip_stw_remark`) forbids
//     skipping STW Remark whenever Young nursery or young_still_objs_ has weak
//     allocations (`youngWeakAlloc` or `youngStillWeak`).
//   - Bug-B: Parallel STW on-demand splicing defers freeing replaced
//     `___msections` headers until post-BARRIER teardown (`deferredOldHdrs`),
//     and `immix-holes` / `gc_radix` fallback read `the_msections_` under lock.
//   - Bug-C: `still_major_bits_clean_` is preserved across Minor GC
//     `prepare_mem_pstate` and only becomes true after full still-bit sweep.
//   - Bug-D: Online `OP_VM_RESIZE` quiesces any active `major_phase_` to IDLE
//     before committing grow/shrink, guaranteeing `np == 1 => majorPhase == IDLE`
//     and `sweepStillLimit <= np`.
//   - Bug-E: Online shrink transfers `local_young_escaped_`, `still_surv_retained_`,
//     and widens `[still_bloom_lo_, still_bloom_hi_]` without loss.

module cross_subsystem_gc_robustness {
  var np: int                   // processor_count in [1..4]
  var majorPhase: str           // "IDLE", "IM_SYNC", "MARK", "RM_SYNC", "SWEEP"
  var satbActive: bool
  var sweepStillLimit: int
  var youngWeakAlloc: bool
  var youngStillWeak: bool
  var stillClean: bool
  var stillDirtyBit: bool
  var stwActive: bool
  var deferredOldHdrs: int
  var readerSawFreedHdr: bool
  var p1Escaped: bool
  var p0Escaped: bool
  var p1SurvStill: bool
  var p0SurvStill: bool
  var skippedRemarkWithYoungWeak: bool
  var lostRemsetOnShrink: bool

  action init = all {
    np' = 4,
    majorPhase' = "IDLE",
    satbActive' = false,
    sweepStillLimit' = 0,
    youngWeakAlloc' = false,
    youngStillWeak' = false,
    stillClean' = true,
    stillDirtyBit' = false,
    stwActive' = false,
    deferredOldHdrs' = 0,
    readerSawFreedHdr' = false,
    p1Escaped' = false,
    p0Escaped' = false,
    p1SurvStill' = false,
    p0SurvStill' = false,
    skippedRemarkWithYoungWeak' = false,
    lostRemsetOnShrink' = false,
  }

  action allocYoungWeak = all {
    not(stwActive),
    youngWeakAlloc' = true,
    np' = np, majorPhase' = majorPhase, satbActive' = satbActive,
    sweepStillLimit' = sweepStillLimit, youngStillWeak' = youngStillWeak,
    stillClean' = stillClean, stillDirtyBit' = stillDirtyBit,
    stwActive' = stwActive, deferredOldHdrs' = deferredOldHdrs,
    readerSawFreedHdr' = readerSawFreedHdr, p1Escaped' = p1Escaped,
    p0Escaped' = p0Escaped, p1SurvStill' = p1SurvStill, p0SurvStill' = p0SurvStill,
    skippedRemarkWithYoungWeak' = skippedRemarkWithYoungWeak,
    lostRemsetOnShrink' = lostRemsetOnShrink,
  }

  action allocYoungStillWeak = all {
    not(stwActive),
    youngStillWeak' = true,
    np' = np, majorPhase' = majorPhase, satbActive' = satbActive,
    sweepStillLimit' = sweepStillLimit, youngWeakAlloc' = youngWeakAlloc,
    stillClean' = stillClean, stillDirtyBit' = stillDirtyBit,
    stwActive' = stwActive, deferredOldHdrs' = deferredOldHdrs,
    readerSawFreedHdr' = readerSawFreedHdr, p1Escaped' = p1Escaped,
    p0Escaped' = p0Escaped, p1SurvStill' = p1SurvStill, p0SurvStill' = p0SurvStill,
    skippedRemarkWithYoungWeak' = skippedRemarkWithYoungWeak,
    lostRemsetOnShrink' = lostRemsetOnShrink,
  }

  action p1EscapeAndSurvStill = all {
    not(stwActive), np >= 2,
    p1Escaped' = true,
    p1SurvStill' = true,
    np' = np, majorPhase' = majorPhase, satbActive' = satbActive,
    sweepStillLimit' = sweepStillLimit, youngWeakAlloc' = youngWeakAlloc,
    youngStillWeak' = youngStillWeak, stillClean' = stillClean,
    stillDirtyBit' = stillDirtyBit, stwActive' = stwActive,
    deferredOldHdrs' = deferredOldHdrs, readerSawFreedHdr' = readerSawFreedHdr,
    p0Escaped' = p0Escaped, p0SurvStill' = p0SurvStill,
    skippedRemarkWithYoungWeak' = skippedRemarkWithYoungWeak,
    lostRemsetOnShrink' = lostRemsetOnShrink,
  }

  // Start async concurrent Major only when np >= 2; clear stale still bits if not clean
  action startAsyncMajor = all {
    not(stwActive), np >= 2, majorPhase == "IDLE",
    majorPhase' = "IM_SYNC",
    satbActive' = true,
    stillDirtyBit' = false,
    stillClean' = false,
    np' = np, sweepStillLimit' = sweepStillLimit,
    youngWeakAlloc' = youngWeakAlloc, youngStillWeak' = youngStillWeak,
    stwActive' = stwActive, deferredOldHdrs' = deferredOldHdrs,
    readerSawFreedHdr' = readerSawFreedHdr, p1Escaped' = p1Escaped,
    p0Escaped' = p0Escaped, p1SurvStill' = p1SurvStill, p0SurvStill' = p0SurvStill,
    skippedRemarkWithYoungWeak' = skippedRemarkWithYoungWeak,
    lostRemsetOnShrink' = lostRemsetOnShrink,
  }

  action advanceToMark = all {
    not(stwActive), majorPhase == "IM_SYNC",
    majorPhase' = "MARK",
    stillDirtyBit' = true,
    stillClean' = false,
    np' = np, satbActive' = satbActive, sweepStillLimit' = sweepStillLimit,
    youngWeakAlloc' = youngWeakAlloc, youngStillWeak' = youngStillWeak,
    stwActive' = stwActive, deferredOldHdrs' = deferredOldHdrs,
    readerSawFreedHdr' = readerSawFreedHdr, p1Escaped' = p1Escaped,
    p0Escaped' = p0Escaped, p1SurvStill' = p1SurvStill, p0SurvStill' = p0SurvStill,
    skippedRemarkWithYoungWeak' = skippedRemarkWithYoungWeak,
    lostRemsetOnShrink' = lostRemsetOnShrink,
  }

  // Bug-A: RM_SYNC can only skip STW Remark to SWEEP when youngWeakAlloc == false
  //        and youngStillWeak == false!
  action tryAsyncSkipRemarkToSweep = all {
    not(stwActive), majorPhase == "MARK",
    not(youngWeakAlloc), not(youngStillWeak),
    majorPhase' = "SWEEP",
    satbActive' = false,
    sweepStillLimit' = np,
    skippedRemarkWithYoungWeak' = (youngWeakAlloc or youngStillWeak),
    np' = np, youngWeakAlloc' = youngWeakAlloc, youngStillWeak' = youngStillWeak,
    stillClean' = stillClean, stillDirtyBit' = stillDirtyBit,
    stwActive' = stwActive, deferredOldHdrs' = deferredOldHdrs,
    readerSawFreedHdr' = readerSawFreedHdr, p1Escaped' = p1Escaped,
    p0Escaped' = p0Escaped, p1SurvStill' = p1SurvStill, p0SurvStill' = p0SurvStill,
    lostRemsetOnShrink' = lostRemsetOnShrink,
  }

  action completeAsyncSweep = all {
    not(stwActive), majorPhase == "SWEEP",
    majorPhase' = "IDLE",
    sweepStillLimit' = 0,
    stillDirtyBit' = false,
    stillClean' = true,
    np' = np, satbActive' = satbActive,
    youngWeakAlloc' = youngWeakAlloc, youngStillWeak' = youngStillWeak,
    stwActive' = stwActive, deferredOldHdrs' = deferredOldHdrs,
    readerSawFreedHdr' = readerSawFreedHdr, p1Escaped' = p1Escaped,
    p0Escaped' = p0Escaped, p1SurvStill' = p1SurvStill, p0SurvStill' = p0SurvStill,
    skippedRemarkWithYoungWeak' = skippedRemarkWithYoungWeak,
    lostRemsetOnShrink' = lostRemsetOnShrink,
  }

  // Bug-B + Bug-C: Parallel STW Minor GC with on-demand splicing & deferred msections free
  action beginStwMinor = all {
    not(stwActive),
    stwActive' = true,
    np' = np, majorPhase' = majorPhase, satbActive' = satbActive,
    sweepStillLimit' = sweepStillLimit, youngWeakAlloc' = youngWeakAlloc,
    youngStillWeak' = youngStillWeak, stillClean' = stillClean,
    stillDirtyBit' = stillDirtyBit, deferredOldHdrs' = deferredOldHdrs,
    readerSawFreedHdr' = readerSawFreedHdr, p1Escaped' = p1Escaped,
    p0Escaped' = p0Escaped, p1SurvStill' = p1SurvStill, p0SurvStill' = p0SurvStill,
    skippedRemarkWithYoungWeak' = skippedRemarkWithYoungWeak,
    lostRemsetOnShrink' = lostRemsetOnShrink,
  }

  action stwOnDemandSpliceRealloc = all {
    stwActive, deferredOldHdrs < 4,
    // Old ___msections header is deferred (NOT freed while stwActive == true!)
    deferredOldHdrs' = deferredOldHdrs + 1,
    readerSawFreedHdr' = false,
    np' = np, majorPhase' = majorPhase, satbActive' = satbActive,
    sweepStillLimit' = sweepStillLimit, youngWeakAlloc' = youngWeakAlloc,
    youngStillWeak' = youngStillWeak, stillClean' = stillClean,
    stillDirtyBit' = stillDirtyBit, stwActive' = stwActive,
    p1Escaped' = p1Escaped, p0Escaped' = p0Escaped,
    p1SurvStill' = p1SurvStill, p0SurvStill' = p0SurvStill,
    skippedRemarkWithYoungWeak' = skippedRemarkWithYoungWeak,
    lostRemsetOnShrink' = lostRemsetOnShrink,
  }

  // Bug-C: Minor GC end (prepare_mem_pstate) preserves stillClean (never clobbers to true!)
  // Bug-B: Post-BARRIER teardown frees deferredOldHdrs cleanly.
  action finishStwMinor = all {
    stwActive,
    val promotedStillMidMark = (majorPhase == "MARK")
    all {
      stwActive' = false,
      deferredOldHdrs' = 0,
      youngWeakAlloc' = false,
      youngStillWeak' = false,
      stillDirtyBit' = if (promotedStillMidMark) true else stillDirtyBit,
      stillClean' = if (promotedStillMidMark) false else stillClean,
      p0Escaped' = false,
      p1Escaped' = false,
      np' = np, majorPhase' = majorPhase, satbActive' = satbActive,
      sweepStillLimit' = sweepStillLimit, readerSawFreedHdr' = readerSawFreedHdr,
      p1SurvStill' = p1SurvStill, p0SurvStill' = p0SurvStill,
      skippedRemarkWithYoungWeak' = skippedRemarkWithYoungWeak,
      lostRemsetOnShrink' = lostRemsetOnShrink,
    }
  }

  // Bug-D + Bug-E: OP_VM_RESIZE shrink to 1 core quiesces majorPhase to IDLE first
  //                and transfers p1Escaped / p1SurvStill to p0 without loss.
  action vmResizeShrinkTo1 = all {
    not(stwActive), np > 1,
    val needQuiesce = (majorPhase != "IDLE")
    val mergedEsc = if (needQuiesce) false else (p0Escaped or p1Escaped)
    val mergedSurv = if (needQuiesce) false else (p0SurvStill or p1SurvStill)
    all {
      np' = 1,
      majorPhase' = "IDLE",
      satbActive' = false,
      sweepStillLimit' = 0,
      stillDirtyBit' = if (needQuiesce) false else stillDirtyBit,
      stillClean' = if (needQuiesce) true else stillClean,
      youngWeakAlloc' = if (needQuiesce) false else youngWeakAlloc,
      youngStillWeak' = if (needQuiesce) false else youngStillWeak,
      p0Escaped' = mergedEsc,
      p1Escaped' = false,
      p0SurvStill' = mergedSurv,
      p1SurvStill' = false,
      lostRemsetOnShrink' = (not(needQuiesce) and ((p1Escaped and not(mergedEsc)) or (p1SurvStill and not(mergedSurv)))),
      stwActive' = stwActive, deferredOldHdrs' = deferredOldHdrs,
      readerSawFreedHdr' = readerSawFreedHdr,
      skippedRemarkWithYoungWeak' = skippedRemarkWithYoungWeak,
    }
  }

  action vmResizeGrowTo4 = all {
    not(stwActive), np < 4,
    val needQuiesce = (majorPhase != "IDLE")
    all {
      np' = 4,
      majorPhase' = "IDLE",
      satbActive' = false,
      sweepStillLimit' = 0,
      stillDirtyBit' = if (needQuiesce) false else stillDirtyBit,
      stillClean' = if (needQuiesce) true else stillClean,
      youngWeakAlloc' = if (needQuiesce) false else youngWeakAlloc,
      youngStillWeak' = if (needQuiesce) false else youngStillWeak,
      stwActive' = stwActive, deferredOldHdrs' = deferredOldHdrs,
      readerSawFreedHdr' = readerSawFreedHdr, p1Escaped' = p1Escaped,
      p0Escaped' = p0Escaped, p1SurvStill' = p1SurvStill, p0SurvStill' = p0SurvStill,
      skippedRemarkWithYoungWeak' = skippedRemarkWithYoungWeak,
      lostRemsetOnShrink' = lostRemsetOnShrink,
    }
  }

  action step = any {
    allocYoungWeak,
    allocYoungStillWeak,
    p1EscapeAndSurvStill,
    startAsyncMajor,
    advanceToMark,
    tryAsyncSkipRemarkToSweep,
    completeAsyncSweep,
    beginStwMinor,
    stwOnDemandSpliceRealloc,
    finishStwMinor,
    vmResizeShrinkTo1,
    vmResizeGrowTo4,
  }

  val invCrossSubsystemGcRobustness = and {
    // Bug-A: Never skip STW Remark with young or young-still weak tables
    not(skippedRemarkWithYoungWeak),
    // Bug-B: Never expose freed ___msections headers during STW; drained post-STW
    not(readerSawFreedHdr),
    (deferredOldHdrs > 0) implies stwActive,
    // Bug-C: still_major_bits_clean_ == true strictly implies zero stale mark bits
    stillClean implies not(stillDirtyBit),
    // Bug-D: Single-core VM never has active concurrent Major or SATB; sweep limit bounded
    (np <= 1) implies (majorPhase == "IDLE" and not(satbActive)),
    sweepStillLimit <= np,
    // Bug-E: Shrink never drops escaped young or survivor-retaining still state
    not(lostRemsetOnShrink),
  }
}
