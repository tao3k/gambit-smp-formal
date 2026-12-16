module stack_watermark_promotion {
  // Formal model of ZGC JEP 376 / Chez Lazy Stack Watermark Promotion on Gambit GVM
  // (Hazard H11):
  //   - Active stack holds `activeFrames` frames (`>= 0`); cold promoted frames live in
  //     mature `___MOVABLE1` `___sFRAME` objects (`coldMatureFrames`).
  //   - Two-phase Minor GC promotion:
  //       Phase 1 (`mark_continuation`): when `activeFrames >= MIN_WATERMARK_FRAMES`,
  //       scans ONLY the top `HOT_WINDOW` frames, records `wmCutPending = true`, and
  //       calls `mark_captured_continuation` to copy the cold tail into mature `___sFRAME`s
  //       WITHOUT overwriting old stack forwarding slots so any aliased multi-shot `call/cc`
  //       continuation reading those frames during the same GC resolves cleanly!
  //       Phase 2 (`move_continuation`, strictly AFTER all marking): copies ONLY the
  //       `HOT_WINDOW` frames into the fresh stack section and writes the break frame
  //       pointing to the mature `___sFRAME` chain.
  //   - Concurrent SATB Marking + `handler_break` unwinding:
  //       When a mutator returns across the watermark break frame during `satbActive`,
  //       `___GC_SATB_STACK_BREAK_BARRIER` shades both the popped mature `___sFRAME` and its
  //       next link before overwriting `___BREAK_FRAME_NEXT`.

  pure val MIN_WATERMARK_FRAMES = 8
  pure val HOT_WINDOW = 2
  pure val MAX_DEPTH = 16

  type GcPhase = str // "MUTATOR" | "MARK_STRONG" | "MOVE_CONT"

  type State = {
    activeFrames: int,
    coldMatureFrames: int,
    stackWatermarkedOnce: bool,
    aliasedCallccInCold: bool,
    oldColdForwardingIntact: bool,
    wmCutPending: bool,
    coldYoungRefsPending: bool,
    satbActive: bool,
    coldHeadMarked: bool,
    coldNextMarked: bool,
    lastScannedFrames: int,
    corruptedAliasBug: bool,
    lostSatbFrameBug: bool,
    danglingYoungInColdBug: bool,
    unboundedDeepScanBug: bool,
    incompleteChunkPublishRaceBug: bool,
    satbMissedFrameLinkBug: bool,
    phase: GcPhase
  }

  var s: State

  action init = {
    s' = {
      activeFrames: 12,
      coldMatureFrames: 0,
      stackWatermarkedOnce: false,
      aliasedCallccInCold: true,
      oldColdForwardingIntact: true,
      wmCutPending: false,
      coldYoungRefsPending: false,
      satbActive: false,
      coldHeadMarked: false,
      coldNextMarked: false,
      lastScannedFrames: 0,
      corruptedAliasBug: false,
      lostSatbFrameBug: false,
      danglingYoungInColdBug: false,
      unboundedDeepScanBug: false,
      incompleteChunkPublishRaceBug: false,
      satbMissedFrameLinkBug: false,
      phase: "MUTATOR"
    }
  }

  // Mutator pushes/pops frames within the hot leaf region or captures a multi-shot call/cc.
  action safeMutatorPush = all {
    s.phase == "MUTATOR",
    s.activeFrames < MAX_DEPTH,
    s' = {
      ...s,
      activeFrames: s.activeFrames + 1,
      aliasedCallccInCold: if (s.activeFrames >= MIN_WATERMARK_FRAMES) true else s.aliasedCallccInCold
    }
  }

  // Concurrent SATB Initial Mark starts: marks active hot stack + shades head cold frame.
  action safeStartSatb = all {
    s.phase == "MUTATOR",
    not(s.satbActive),
    s.coldMatureFrames > 0,
    s' = {
      ...s,
      satbActive: true,
      coldHeadMarked: true,
      coldNextMarked: false
    }
  }

  // Mutator unwinds across the watermark break frame (`handler_break`) during or outside SATB.
  // Safe: when `satbActive`, `___GC_SATB_STACK_BREAK_BARRIER` shades both `cf` and `next`!
  action safeHandlerBreakUnwind = all {
    s.phase == "MUTATOR",
    s.coldMatureFrames > 0,
    s.activeFrames < MAX_DEPTH,
    s' = {
      ...s,
      activeFrames: s.activeFrames + 1,
      coldMatureFrames: s.coldMatureFrames - 1,
      coldHeadMarked: if (s.satbActive) true else s.coldHeadMarked,
      coldNextMarked: if (s.satbActive) true else s.coldNextMarked
    }
  }

  // Minor GC Phase 1 (`mark_continuation`):
  //   If deep stack (`activeFrames >= MIN_WATERMARK_FRAMES`), scan hot window, copy cold tail
  //   to mature `___sFRAME`s with forwarding pointers kept intact, and defer break-frame install
  //   to `move_continuation`. Otherwise scan only `activeFrames`.
  action safeMinorMarkContinuation = {
    val doCut = s.activeFrames >= MIN_WATERMARK_FRAMES
    val scanned = if (doCut) HOT_WINDOW else s.activeFrames
    all {
      s.phase == "MUTATOR",
      s' = {
        ...s,
        phase: "MARK_STRONG",
        wmCutPending: doCut,
        oldColdForwardingIntact: true,
        coldYoungRefsPending: doCut,
        lastScannedFrames: scanned
      }
    }
  }

  // Still inside `mark_strong_phase`: aliased multi-shot `call/cc` resolves via intact
  // forwarding pointers in old stack, and `mark_reachable_from_marked` drains young refs
  // inside newly promoted mature `___sFRAME`s!
  action safeMinorDrainAndResolveAliases = all {
    s.phase == "MARK_STRONG",
    s' = {
      ...s,
      phase: "MOVE_CONT",
      corruptedAliasBug: s.corruptedAliasBug or (s.aliasedCallccInCold and not(s.oldColdForwardingIntact)),
      coldYoungRefsPending: false
    }
  }

  // Minor GC Phase 2 (`move_continuation`, strictly AFTER all marking):
  //   Copies ONLY the hot window into the fresh stack section and installs the break frame!
  action safeMinorMoveContinuation = {
    val promoted = if (s.wmCutPending) (s.activeFrames - HOT_WINDOW) else 0
    val nextActive = if (s.wmCutPending) HOT_WINDOW else s.activeFrames
    all {
      s.phase == "MOVE_CONT",
      s' = {
        ...s,
        phase: "MUTATOR",
        activeFrames: nextActive,
        coldMatureFrames: s.coldMatureFrames + promoted,
        stackWatermarkedOnce: s.stackWatermarkedOnce or s.wmCutPending,
        wmCutPending: false,
        aliasedCallccInCold: false,
        danglingYoungInColdBug: s.danglingYoungInColdBug or s.coldYoungRefsPending,
        unboundedDeepScanBug: s.unboundedDeepScanBug or
          (s.stackWatermarkedOnce and s.lastScannedFrames > HOT_WINDOW + 2 and s.activeFrames >= MIN_WATERMARK_FRAMES)
      }
    }
  }

  action safeFinishSatb = all {
    s.phase == "MUTATOR",
    s.satbActive,
    s' = {
      ...s,
      satbActive: false,
      coldHeadMarked: false,
      coldNextMarked: false
    }
  }

  action stepSafe = any {
    safeMutatorPush,
    safeStartSatb,
    safeHandlerBreakUnwind,
    safeMinorMarkContinuation,
    safeMinorDrainAndResolveAliases,
    safeMinorMoveContinuation,
    safeFinishSatb
  }

  // === MUTANT 1: Overwrite break frame in old stack during mark_continuation (clobbers call/cc alias!) ===
  action mutOverwriteColdBeforeMarkDone = all {
    s.phase == "MUTATOR",
    s.activeFrames >= MIN_WATERMARK_FRAMES,
    s.aliasedCallccInCold,
    s' = {
      ...s,
      phase: "MARK_STRONG",
      wmCutPending: true,
      oldColdForwardingIntact: false, // BUG: overwrites old stack slot before mark_strong finishes!
      lastScannedFrames: HOT_WINDOW
    }
  }

  action stepMutOverwriteColdBeforeMarkDone = any {
    mutOverwriteColdBeforeMarkDone,
    stepSafe
  }

  // === MUTANT 2: handler_break unwinds mature ___sFRAME during SATB without shading next link ===
  action mutSkipReturnBreakSatbShade = all {
    s.phase == "MUTATOR",
    s.satbActive,
    s.coldMatureFrames >= 2,
    not(s.coldNextMarked),
    s' = {
      ...s,
      coldMatureFrames: s.coldMatureFrames - 1,
      lostSatbFrameBug: true // BUG: popped unmarked mature frame dropped from SATB snapshot!
    }
  }

  action stepMutSkipReturnBreakSatbShade = any {
    mutSkipReturnBreakSatbShade,
    stepSafe
  }

  // === MUTANT 3: Skip watermark promotion on deep stack (O(depth) scan every Minor GC) ===
  action mutSkipColdWatermarkPromotion = all {
    s.phase == "MUTATOR",
    s.activeFrames >= MIN_WATERMARK_FRAMES,
    s' = {
      ...s,
      lastScannedFrames: s.activeFrames,
      unboundedDeepScanBug: true // BUG: scans entire O(depth) stack on repeated Minor GCs!
    }
  }

  action stepMutSkipColdWatermarkPromotion = any {
    mutSkipColdWatermarkPromotion,
    stepSafe
  }

  // === MUTANT 4: Skip scanning young refs inside newly promoted mature ___sFRAMEs ===
  action mutDropYoungSlotOnWatermarkCut = all {
    s.phase == "MARK_STRONG",
    s.wmCutPending,
    s.coldYoungRefsPending,
    s' = {
      ...s,
      phase: "MOVE_CONT",
      // BUG: leaves coldYoungRefsPending = true into move_continuation!
      coldYoungRefsPending: true
    }
  }

  action stepMutDropYoungSlotOnWatermarkCut = any {
    mutDropYoungSlotOnWatermarkCut,
    stepSafe
  }

  // === MUTANT 5 (Upstream Gambit SMP Race): Publish chunk in mark_captured_continuation
  //     before finalizing *ptr = forw_sub (sibling core scans & tears incomplete link+1!) ===
  action mutPublishIncompleteFrameChunkRace = all {
    s.phase == "MARK_STRONG",
    s.wmCutPending,
    s' = {
      ...s,
      incompleteChunkPublishRaceBug: true
    }
  }

  action stepMutPublishIncompleteFrameChunkRace = any {
    mutPublishIncompleteFrameChunkRace,
    stepSafe
  }

  // === MUTANT 6 (SATB ___sFRAME Chain Drop): Scan gcmap only without tracing link+1 ===
  action mutSatbSkipFrameLinkSlot = all {
    s.phase == "MUTATOR",
    s.satbActive,
    s.coldMatureFrames >= 2,
    s' = {
      ...s,
      satbMissedFrameLinkBug: true
    }
  }

  action stepMutSatbSkipFrameLinkSlot = any {
    mutSatbSkipFrameLinkSlot,
    stepSafe
  }

  // === INVARIANTS ===
  val invCallccAliasNeverCorrupted: bool = not(s.corruptedAliasBug)
  val invSatbReturnBarrierSound: bool = not(s.lostSatbFrameBug)
  val invNoDanglingYoungInPromotedFrames: bool = not(s.danglingYoungInColdBug)
  val invBoundedHotStackScan: bool = not(s.unboundedDeepScanBug)
  val invNoIncompleteFrameChunkPublishRace: bool = not(s.incompleteChunkPublishRaceBug)
  val invSatbTracesFrameChainLink: bool = not(s.satbMissedFrameLinkBug)

  val invAll: bool = and {
    invCallccAliasNeverCorrupted,
    invSatbReturnBarrierSound,
    invNoDanglingYoungInPromotedFrames,
    invBoundedHotStackScan,
    invNoIncompleteFrameChunkPublishRace,
    invSatbTracesFrameChainLink
  }

  action step = stepSafe
}
