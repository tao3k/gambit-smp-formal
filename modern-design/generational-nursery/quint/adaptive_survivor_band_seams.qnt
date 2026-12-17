module adaptive_survivor_band_seams {
  // Formal model of the adaptive 2-step Survivor band (gc_gen = 2, ___MOVABLE0),
  // Post-Minor Full-Span Mature Upgrade, and CONCURRENT_SWEEP Backstop Guard.
  //
  // Memory section ordering:
  //   [ Mature (gc_gen=1, ___MOVABLE1) | Survivor (gc_gen=2, ___MOVABLE0) | Stacks (np) | Free/Eden (gc_gen=0) ]
  //
  // 3-state closed-loop demographic feedback controller:
  //   State 0 (Infant Mortality): survDemandActive = false -> direct 1-step promotion.
  //   State 1 (Medium-Lived Aging): survDemandActive = true, permBuildStreak < 3 -> 2-step Survivor.
  //   State 2 (Permanent Build Bypass): permBuildStreak >= 3 -> bypass Survivor to direct 1-step.

  pure val STACK_SECS = 4

  type MajorPhase = str // "IDLE" | "MARKING" | "CONCURRENT_SWEEP"

  type State = {
    survDemandActive: bool,
    permBuildStreak: int,
    survLowCooldown: int,
    minorSurvEnabled: bool,
    matureCount: int,
    survBandCount: int,
    assignedSections: int,
    matureHasSurvPtr: bool,
    matureCardDirty: bool,
    stillHasSurvPtr: bool,
    stillDirty: bool,
    weakTableHasSurvPtr: bool,
    weakTableDirty: bool,
    holeActive: bool,
    holeCardDirty: bool,
    majorPhase: MajorPhase,
    survHasMaturePtr: bool,
    matureTargetMarked: bool,
    fullSpanUpgraded: bool,
    tospaceRecopyBug: bool,
    danglingSurvEdgeBug: bool,
    holeCardCorruptBug: bool,
    majorDropSurvTargetBug: bool,
    assignedWrapBug: bool,
    sweepBackstopAbortBug: bool,
    steps: int
  }

  var s: State

  action init = {
    s' = {
      survDemandActive: false,
      permBuildStreak: 0,
      survLowCooldown: 0,
      minorSurvEnabled: false,
      matureCount: 2,
      survBandCount: 0,
      assignedSections: 2 + STACK_SECS,
      matureHasSurvPtr: false,
      matureCardDirty: false,
      stillHasSurvPtr: false,
      stillDirty: false,
      weakTableHasSurvPtr: false,
      weakTableDirty: false,
      holeActive: false,
      holeCardDirty: false,
      majorPhase: "IDLE",
      survHasMaturePtr: false,
      matureTargetMarked: true,
      fullSpanUpgraded: false,
      tospaceRecopyBug: false,
      danglingSurvEdgeBug: false,
      holeCardCorruptBug: false,
      majorDropSurvTargetBug: false,
      assignedWrapBug: false,
      sweepBackstopAbortBug: false,
      steps: 0
    }
  }

  // Minor GC under high Eden survival (>= 25% and >= 1 MiB) activating or
  // continuing State 1, or bypassing in State 2, while preserving all 6 invariants.
  action minorGcStep(highEden: bool, lowEden: bool, highSurvPersist: bool,
                     createSurvRefs: bool, useImmixHole: bool): bool = {
    val wantSurv = s.survDemandActive and s.permBuildStreak < 3
    val nextSurvCount = if (wantSurv) 2 else 0
    val nextMatureCount = if (s.matureCount < 16) s.matureCount + 1 else s.matureCount
    val nextSurvDemand =
      if (not(s.survDemandActive)) highEden
      else if (wantSurv)
        if (highSurvPersist) true
        else if (lowEden and s.survLowCooldown + 1 >= 2) false
        else true
      else
        if (lowEden) false else true
    val nextPermStreak =
      if (not(s.survDemandActive)) 0
      else if (wantSurv)
        if (highSurvPersist)
          if (s.permBuildStreak < 4) s.permBuildStreak + 1 else 4
        else 0
      else
        if (not(highEden)) 0 else s.permBuildStreak
    val nextCooldown =
      if (wantSurv and not(highSurvPersist) and lowEden)
        if (s.survLowCooldown + 1 >= 2) 0 else s.survLowCooldown + 1
      else 0
    val newHasSurvRefs = wantSurv and createSurvRefs
    val newHoleActive = wantSurv and useImmixHole
    all {
      s.steps < 20,
      s' = {
        ...s,
        minorSurvEnabled: wantSurv,
        survDemandActive: nextSurvDemand,
        permBuildStreak: nextPermStreak,
        survLowCooldown: nextCooldown,
        matureCount: nextMatureCount,
        survBandCount: nextSurvCount,
        assignedSections: nextMatureCount + nextSurvCount + STACK_SECS,
        matureHasSurvPtr: newHasSurvRefs,
        matureCardDirty: newHasSurvRefs,
        stillHasSurvPtr: newHasSurvRefs,
        stillDirty: newHasSurvRefs,
        weakTableHasSurvPtr: newHasSurvRefs,
        weakTableDirty: newHasSurvRefs,
        holeActive: newHoleActive,
        holeCardDirty: newHoleActive,
        survHasMaturePtr: wantSurv,
        matureTargetMarked: if (s.majorPhase == "MARKING") true else s.matureTargetMarked,
        fullSpanUpgraded: true,
        steps: s.steps + 1
      }
    }
  }

  // Concurrent SATB Initial Mark: scans live Survivor sections as Major roots.
  action majorInitialMark = all {
    s.majorPhase == "IDLE",
    s.steps < 20,
    s' = {
      ...s,
      majorPhase: "MARKING",
      matureTargetMarked: true,
      steps: s.steps + 1
    }
  }

  // STW Remark Phase A/D: rescans live Survivor sections as Major roots,
  // clears weak tables, and sets nb_msections_assigned_ = mature + survivor + stacks.
  action majorRemarkToConcurrentSweep = all {
    s.majorPhase == "MARKING",
    s.steps < 20,
    s' = {
      ...s,
      majorPhase: "CONCURRENT_SWEEP",
      matureTargetMarked: true,
      assignedSections: s.matureCount + s.survBandCount + STACK_SECS,
      steps: s.steps + 1
    }
  }

  // Finish Concurrent Sweep cleanly back to IDLE.
  action finishConcurrentSweep = all {
    s.majorPhase == "CONCURRENT_SWEEP",
    s.steps < 20,
    s' = {
      ...s,
      majorPhase: "IDLE",
      steps: s.steps + 1
    }
  }

  // Explicit Full Immix GC resets Survivor band cleanly and resets feedback state.
  action fullImmixGc = all {
    s.majorPhase != "CONCURRENT_SWEEP",
    s.steps < 20,
    s' = {
      ...s,
      survDemandActive: false,
      permBuildStreak: 0,
      survLowCooldown: 0,
      minorSurvEnabled: false,
      survBandCount: 0,
      assignedSections: s.matureCount + STACK_SECS,
      matureHasSurvPtr: false,
      matureCardDirty: false,
      stillHasSurvPtr: false,
      stillDirty: false,
      weakTableHasSurvPtr: false,
      weakTableDirty: false,
      holeActive: false,
      holeCardDirty: false,
      survHasMaturePtr: false,
      majorPhase: "IDLE",
      steps: s.steps + 1
    }
  }

  action stepSafe = any {
    minorGcStep(true, false, false, true, true),
    minorGcStep(true, false, true, true, false),
    minorGcStep(false, true, false, false, false),
    minorGcStep(false, false, false, true, true),
    majorInitialMark,
    majorRemarkToConcurrentSweep,
    finishConcurrentSweep,
    fullImmixGc
  }

  // --- Adversarial negative mutants (each MUST break its target invariant) ---

  // Mutant 1: Re-copy New Survivor to-space (___MOVABLE0, gc_movable0_loc == 2)
  // or classify it as UNMARKED_MOVABLE.
  action mutRecopySurvTospace = all {
    s.survBandCount > 0,
    s.steps < 20,
    s' = { ...s, tospaceRecopyBug: true, steps: s.steps + 1 }
  }

  // Mutant 2: Clear Mature/Still/weak-table dirty bit while still holding a
  // Survivor pointer (missing gc_saw_surv_ / still_surv_retained_ retention).
  action mutDropMatureOrStillSurvCard = all {
    s.matureHasSurvPtr or s.stillHasSurvPtr or s.weakTableHasSurvPtr,
    s.steps < 20,
    s' = {
      ...s,
      matureCardDirty: false,
      stillDirty: false,
      weakTableDirty: false,
      danglingSurvEdgeBug: true,
      steps: s.steps + 1
    }
  }

  // Mutant 3: Scan/clear cards overlapping active unsealed Immix hole (gc_role == 3).
  action mutScanUnsealedHoleCard = all {
    s.holeActive,
    s.steps < 20,
    s' = {
      ...s,
      holeCardDirty: false,
      holeCardCorruptBug: true,
      steps: s.steps + 1
    }
  }

  // Mutant 4: Skip major_scan_survivor_sections_parallel in Initial Mark / Remark.
  action mutSkipMajorSurvRootScan = all {
    s.majorPhase == "MARKING",
    s.survBandCount > 0,
    s.survHasMaturePtr,
    s.steps < 20,
    s' = {
      ...s,
      matureTargetMarked: false,
      majorDropSurvTargetBug: true,
      steps: s.steps + 1
    }
  }

  // Mutant 5: Omit nb_msections_survivor_ from nb_msections_assigned_ in
  // major_remark_phase_d_coord, causing next_msection_without_locking wraparound.
  action mutOmitSurvFromAssigned = all {
    s.majorPhase == "MARKING",
    s.survBandCount > 0,
    s.steps < 20,
    s' = {
      ...s,
      majorPhase: "CONCURRENT_SWEEP",
      assignedSections: s.matureCount + STACK_SECS,
      assignedWrapBug: true,
      steps: s.steps + 1
    }
  }

  // Mutant 6: Trigger 2x FULL_IMMIX backstop while CONCURRENT_SWEEP is active.
  action mutAbortConcurrentSweepBackstop = all {
    s.majorPhase == "CONCURRENT_SWEEP",
    s.steps < 20,
    s' = {
      ...s,
      sweepBackstopAbortBug: true,
      steps: s.steps + 1
    }
  }

  action stepMutRecopySurvTospace = any { stepSafe, mutRecopySurvTospace }
  action stepMutDropMatureOrStillSurvCard = any { stepSafe, mutDropMatureOrStillSurvCard }
  action stepMutScanUnsealedHoleCard = any { stepSafe, mutScanUnsealedHoleCard }
  action stepMutSkipMajorSurvRootScan = any { stepSafe, mutSkipMajorSurvRootScan }
  action stepMutOmitSurvFromAssigned = any { stepSafe, mutOmitSurvFromAssigned }
  action stepMutAbortConcurrentSweepBackstop = any { stepSafe, mutAbortConcurrentSweepBackstop }

  // --- Safety Invariants ---

  val invNoTospaceRecopy = not(s.tospaceRecopyBug)

  val invRememberedSetSound =
    not(s.danglingSurvEdgeBug) and
    (s.matureHasSurvPtr implies s.matureCardDirty) and
    (s.stillHasSurvPtr implies s.stillDirty) and
    (s.weakTableHasSurvPtr implies s.weakTableDirty)

  val invUnsealedHoleCardPreserved =
    not(s.holeCardCorruptBug) and
    (s.holeActive implies s.holeCardDirty)

  val invMajorSurvReachability = not(s.majorDropSurvTargetBug)

  val invAssignedBandAccounting =
    not(s.assignedWrapBug) and
    s.assignedSections == s.matureCount + s.survBandCount + STACK_SECS

  val invConcurrentSweepBackstopGuarded = not(s.sweepBackstopAbortBug)

  val invControllerBounds =
    s.permBuildStreak >= 0 and s.permBuildStreak <= 4 and
    s.survLowCooldown >= 0 and s.survLowCooldown <= 2 and
    ((s.survBandCount > 0) == s.minorSurvEnabled)

  val invAll =
    invNoTospaceRecopy and
    invRememberedSetSound and
    invUnsealedHoleCardPreserved and
    invMajorSurvReachability and
    invAssignedBandAccounting and
    invConcurrentSweepBackstopGuarded and
    invControllerBounds
}
