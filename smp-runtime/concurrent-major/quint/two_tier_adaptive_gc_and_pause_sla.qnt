// Adversarial Deep-Search & Overlay Quint Model:
// Two-Tier Adaptive Managed GC (Flat-Copy <-> Generational-Concurrent),
// Closed-Loop Pause-SLA Control (Path P3), and Two-Phase Request Arena Export.
//
// Compares candidate design paths across 5 adversarial workloads:
//   - tiny_churn (live <= L2/2, unbounded allocation churn)
//   - burst_and_contract (Tier 1 -> Tier 2 -> quiescent hysteresis Tier 1)
//   - boundary_jitter (live oscillating inside (T_down, T_up) deadband)
//   - medium_soft_rt (Pause-SLA active with survival spikes & incremental evac)
//   - scoped_request_arena (parked bump-reset arena + two-phase export)
//
// Red-Team Mutants (all 6 must be killed under deep & overlay search):
//   1. neg_escalate_forget_wb_mask      (Tier 2 mature with wb_mask == silent)
//   2. neg_escalate_skip_card_starts    (Path T-A: flip young->mature w/o card_starts)
//   3. neg_deescalate_during_major      (collapse Tier 2->1 while SATB active)
//   4. neg_no_hysteresis_thrash         (oscillates in deadband without 2x hysteresis)
//   5. neg_pause_sla_monolithic_compact (monolithic FULL_COMPACT violating Pause-SLA)
//   6. neg_arena_raw_ptr_escape         (Path R1: returns raw arena ptr -> UAF)

module two_tier_base {

  // Hardware-parameterized geometry (dimensionless / L2-anchored, 0 magic constants)
  pure val L2_SECS : int = 2
  pure val HALF_SEC_WORDS : int = 64
  pure val FUDGE_WORDS : int = 4
  pure val T_UP_WORDS : int = L2_SECS * HALF_SEC_WORDS        // 128
  pure val T_DOWN_WORDS : int = T_UP_WORDS / 2                // 64 (2x hysteresis)

  // State variables
  var tier : str                // "flat_copy" | "gen_concurrent"
  var wbMask : str              // "silent" | "gen_align" | "satb_trap"
  var hasMature : bool
  var cardStartsValid : bool
  var mixedSection : bool
  var majorActive : bool
  var liveWords : int
  var stackWords : int
  var matureWords : int
  var activeSections : int
  var wbTrapsInTier1 : int
  var transitions : int
  var deadbandTransitions : int
  var hysteresisStreak : int

  // Pause-SLA closed-loop telemetry
  var pauseBudgetUs : int       // 0 = auto throughput, >0 = soft-RT SLA
  var rootOverheadUs : int
  var copyRateWpus : int        // words copied per us (>= 1)
  var survPermille : int        // 100..900
  var lastPauseUs : int
  var monolithicCompactDuringSla : bool

  // Orthogonal Request Arena state
  var enclaveParked : bool
  var arenaEpoch : int
  var stagedExport : bool
  var rawArenaPtrEscaped : bool
  var managedAllocWhileParked : bool

  // Workload mode
  var workload : str
  var stepCount : int

  pure def maxInt(a: int, b: int): int = if (a >= b) a else b

  pure def pauseMaxCopy(budget: int, rootUs: int, rate: int): int =
    if (budget <= rootUs) 0 else (budget - rootUs) * rate

  action init = all {
    tier' = "flat_copy",
    wbMask' = "silent",
    hasMature' = false,
    cardStartsValid' = false,
    mixedSection' = true,
    majorActive' = false,
    liveWords' = 16,
    stackWords' = 8,
    matureWords' = 0,
    activeSections' = 1,
    wbTrapsInTier1' = 0,
    transitions' = 0,
    deadbandTransitions' = 0,
    hysteresisStreak' = 0,
    pauseBudgetUs' = 0,
    rootOverheadUs' = 4,
    copyRateWpus' = 8,
    survPermille' = 200,
    lastPauseUs' = 0,
    monolithicCompactDuringSla' = false,
    enclaveParked' = false,
    arenaEpoch' = 0,
    stagedExport' = false,
    rawArenaPtrEscaped' = false,
    managedAllocWhileParked' = false,
    workload' = "tiny_churn",
    stepCount' = 0,
  }

  // Tier 1 mutator store (wb_fast_mask_ == 0 -> 0 traps!)
  action tier1MutatorStore = all {
    tier == "flat_copy",
    not(enclaveParked),
    wbTrapsInTier1' = wbTrapsInTier1,
    stepCount' = stepCount + 1,
    tier' = tier, wbMask' = wbMask, hasMature' = hasMature,
    cardStartsValid' = cardStartsValid, mixedSection' = mixedSection,
    majorActive' = majorActive, liveWords' = liveWords, stackWords' = stackWords,
    matureWords' = matureWords, activeSections' = activeSections,
    transitions' = transitions, deadbandTransitions' = deadbandTransitions,
    hysteresisStreak' = hysteresisStreak, pauseBudgetUs' = pauseBudgetUs,
    rootOverheadUs' = rootOverheadUs, copyRateWpus' = copyRateWpus,
    survPermille' = survPermille, lastPauseUs' = lastPauseUs,
    monolithicCompactDuringSla' = monolithicCompactDuringSla,
    enclaveParked' = enclaveParked, arenaEpoch' = arenaEpoch,
    stagedExport' = stagedExport, rawArenaPtrEscaped' = rawArenaPtrEscaped,
    managedAllocWhileParked' = managedAllocWhileParked, workload' = workload,
  }

  // Tier 1 Flat-Copy GC (stays in Tier 1 while live < T_UP_WORDS)
  action tier1FlatCopyGc = {
    nondet nextLive = oneOf(Set(12, 24, 40, 72, 96, 112))
    nondet nextStack = oneOf(Set(4, 8, 12))
    val fitsSingle =
      (nextLive + nextStack + 2 * FUDGE_WORDS <= HALF_SEC_WORDS) and
      (nextStack + 2 * FUDGE_WORDS <= ((HALF_SEC_WORDS - 2 * FUDGE_WORDS) / 4) + FUDGE_WORDS)
    val secs = if (fitsSingle) 1 else 2
    val pauseUs = rootOverheadUs + (nextLive / copyRateWpus)
    all {
      tier == "flat_copy",
      not(enclaveParked),
      nextLive < T_UP_WORDS,
      liveWords' = nextLive,
      stackWords' = nextStack,
      activeSections' = secs,
      mixedSection' = fitsSingle,
      lastPauseUs' = pauseUs,
      stepCount' = stepCount + 1,
      tier' = "flat_copy",
      wbMask' = "silent",
      hasMature' = false,
      cardStartsValid' = false,
      majorActive' = false,
      matureWords' = 0,
      wbTrapsInTier1' = wbTrapsInTier1,
      transitions' = transitions,
      deadbandTransitions' = deadbandTransitions,
      hysteresisStreak' = 0,
      pauseBudgetUs' = pauseBudgetUs,
      rootOverheadUs' = rootOverheadUs,
      copyRateWpus' = copyRateWpus,
      survPermille' = survPermille,
      monolithicCompactDuringSla' = monolithicCompactDuringSla,
      enclaveParked' = enclaveParked, arenaEpoch' = arenaEpoch,
      stagedExport' = stagedExport, rawArenaPtrEscaped' = rawArenaPtrEscaped,
      managedAllocWhileParked' = managedAllocWhileParked,
      workload' = if (nextLive > T_DOWN_WORDS) "boundary_jitter" else "tiny_churn",
    }
  }

  // Path T-B: Clean STW escalation Tier 1 -> Tier 2 via FULL promotion
  action escalateTier1ToTier2 = {
    nondet spikeLive = oneOf(Set(128, 160, 256))
    all {
      tier == "flat_copy",
      not(enclaveParked),
      spikeLive >= T_UP_WORDS,
      tier' = "gen_concurrent",
      wbMask' = "gen_align",
      hasMature' = true,
      cardStartsValid' = true,
      mixedSection' = false,
      majorActive' = false,
      liveWords' = spikeLive,
      matureWords' = spikeLive,
      activeSections' = 3 + (spikeLive / HALF_SEC_WORDS),
      transitions' = transitions + 1,
      hysteresisStreak' = 0,
      stepCount' = stepCount + 1,
      stackWords' = stackWords, wbTrapsInTier1' = wbTrapsInTier1,
      deadbandTransitions' = deadbandTransitions,
      pauseBudgetUs' = pauseBudgetUs, rootOverheadUs' = rootOverheadUs,
      copyRateWpus' = copyRateWpus, survPermille' = survPermille,
      lastPauseUs' = rootOverheadUs + (spikeLive / copyRateWpus),
      monolithicCompactDuringSla' = monolithicCompactDuringSla,
      enclaveParked' = enclaveParked, arenaEpoch' = arenaEpoch,
      stagedExport' = stagedExport, rawArenaPtrEscaped' = rawArenaPtrEscaped,
      managedAllocWhileParked' = managedAllocWhileParked,
      workload' = "burst_and_contract",
    }
  }

  // Enable / disable Pause-SLA soft-RT profile
  action configurePauseSla = {
    nondet budget = oneOf(Set(0, 12, 20, 32))
    all {
      not(enclaveParked),
      pauseBudgetUs' = budget,
      workload' = if (budget > 0) "medium_soft_rt" else workload,
      stepCount' = stepCount + 1,
      tier' = tier, wbMask' = wbMask, hasMature' = hasMature,
      cardStartsValid' = cardStartsValid, mixedSection' = mixedSection,
      majorActive' = majorActive, liveWords' = liveWords, stackWords' = stackWords,
      matureWords' = matureWords, activeSections' = activeSections,
      wbTrapsInTier1' = wbTrapsInTier1, transitions' = transitions,
      deadbandTransitions' = deadbandTransitions, hysteresisStreak' = hysteresisStreak,
      rootOverheadUs' = rootOverheadUs, copyRateWpus' = copyRateWpus,
      survPermille' = survPermille, lastPauseUs' = lastPauseUs,
      monolithicCompactDuringSla' = monolithicCompactDuringSla,
      enclaveParked' = enclaveParked, arenaEpoch' = arenaEpoch,
      stagedExport' = stagedExport, rawArenaPtrEscaped' = rawArenaPtrEscaped,
      managedAllocWhileParked' = managedAllocWhileParked,
    }
  }

  // Tier 2 Minor GC + Pause-SLA closed-loop nursery & incremental evac (Path P3)
  action tier2MinorGc = {
    nondet nextSurv = oneOf(Set(100, 300, 600, 800))
    nondet nextLive = oneOf(Set(32, 48, 80, 112, 160, 224))
    val maxCopy = pauseMaxCopy(pauseBudgetUs, rootOverheadUs, copyRateWpus)
    val copied = if (pauseBudgetUs > 0) {
      val capped = if (nextLive / 4 <= maxCopy) nextLive / 4 else maxCopy
      capped
    } else {
      nextLive / 4
    }
    val pauseUs = rootOverheadUs + (copied / copyRateWpus)
    val nextStreak = if (nextLive <= T_DOWN_WORDS and not(majorActive)) hysteresisStreak + 1 else 0
    all {
      tier == "gen_concurrent",
      hasMature,
      cardStartsValid,
      not(enclaveParked),
      survPermille' = nextSurv,
      liveWords' = nextLive,
      matureWords' = nextLive,
      lastPauseUs' = pauseUs,
      hysteresisStreak' = nextStreak,
      stepCount' = stepCount + 1,
      tier' = tier, wbMask' = wbMask, hasMature' = hasMature,
      cardStartsValid' = cardStartsValid, mixedSection' = false,
      majorActive' = majorActive, stackWords' = stackWords,
      activeSections' = maxInt(3, 2 + (nextLive / HALF_SEC_WORDS)),
      wbTrapsInTier1' = wbTrapsInTier1, transitions' = transitions,
      deadbandTransitions' = deadbandTransitions,
      pauseBudgetUs' = pauseBudgetUs, rootOverheadUs' = rootOverheadUs,
      copyRateWpus' = copyRateWpus,
      monolithicCompactDuringSla' = monolithicCompactDuringSla,
      enclaveParked' = enclaveParked, arenaEpoch' = arenaEpoch,
      stagedExport' = stagedExport, rawArenaPtrEscaped' = rawArenaPtrEscaped,
      managedAllocWhileParked' = managedAllocWhileParked, workload' = workload,
    }
  }

  // Start / Finish Concurrent SATB Major GC in Tier 2
  action startMajorSatb = all {
    tier == "gen_concurrent",
    hasMature,
    not(majorActive),
    not(enclaveParked),
    majorActive' = true,
    wbMask' = "satb_trap",
    hysteresisStreak' = 0,
    stepCount' = stepCount + 1,
    tier' = tier, hasMature' = hasMature, cardStartsValid' = cardStartsValid,
    mixedSection' = false, liveWords' = liveWords, stackWords' = stackWords,
    matureWords' = matureWords, activeSections' = activeSections,
    wbTrapsInTier1' = wbTrapsInTier1, transitions' = transitions,
    deadbandTransitions' = deadbandTransitions, pauseBudgetUs' = pauseBudgetUs,
    rootOverheadUs' = rootOverheadUs, copyRateWpus' = copyRateWpus,
    survPermille' = survPermille, lastPauseUs' = lastPauseUs,
    monolithicCompactDuringSla' = monolithicCompactDuringSla,
    enclaveParked' = enclaveParked, arenaEpoch' = arenaEpoch,
    stagedExport' = stagedExport, rawArenaPtrEscaped' = rawArenaPtrEscaped,
    managedAllocWhileParked' = managedAllocWhileParked, workload' = workload,
  }

  action finishMajorSatb = all {
    tier == "gen_concurrent",
    majorActive,
    not(enclaveParked),
    majorActive' = false,
    wbMask' = "gen_align",
    stepCount' = stepCount + 1,
    tier' = tier, hasMature' = hasMature, cardStartsValid' = cardStartsValid,
    mixedSection' = false, liveWords' = liveWords, stackWords' = stackWords,
    matureWords' = matureWords, activeSections' = activeSections,
    wbTrapsInTier1' = wbTrapsInTier1, transitions' = transitions,
    deadbandTransitions' = deadbandTransitions, hysteresisStreak' = hysteresisStreak,
    pauseBudgetUs' = pauseBudgetUs, rootOverheadUs' = rootOverheadUs,
    copyRateWpus' = copyRateWpus, survPermille' = survPermille,
    lastPauseUs' = lastPauseUs, monolithicCompactDuringSla' = monolithicCompactDuringSla,
    enclaveParked' = enclaveParked, arenaEpoch' = arenaEpoch,
    stagedExport' = stagedExport, rawArenaPtrEscaped' = rawArenaPtrEscaped,
    managedAllocWhileParked' = managedAllocWhileParked, workload' = workload,
  }

  // Tier 2 Compaction (strictly respects Pause-SLA: incremental evac if mature > maxCopy)
  action tier2Compact = {
    val maxCopy = pauseMaxCopy(pauseBudgetUs, rootOverheadUs, copyRateWpus)
    val canMonolithic = (pauseBudgetUs == 0) or (matureWords <= maxCopy)
    val copied = if (canMonolithic) matureWords else maxCopy
    all {
      tier == "gen_concurrent",
      hasMature,
      not(majorActive),
      not(enclaveParked),
      lastPauseUs' = rootOverheadUs + (copied / copyRateWpus),
      stepCount' = stepCount + 1,
      tier' = tier, wbMask' = wbMask, hasMature' = hasMature,
      cardStartsValid' = cardStartsValid, mixedSection' = false,
      majorActive' = majorActive, liveWords' = liveWords, stackWords' = stackWords,
      matureWords' = matureWords, activeSections' = activeSections,
      wbTrapsInTier1' = wbTrapsInTier1, transitions' = transitions,
      deadbandTransitions' = deadbandTransitions, hysteresisStreak' = hysteresisStreak,
      pauseBudgetUs' = pauseBudgetUs, rootOverheadUs' = rootOverheadUs,
      copyRateWpus' = copyRateWpus, survPermille' = survPermille,
      monolithicCompactDuringSla' = monolithicCompactDuringSla,
      enclaveParked' = enclaveParked, arenaEpoch' = arenaEpoch,
      stagedExport' = stagedExport, rawArenaPtrEscaped' = rawArenaPtrEscaped,
      managedAllocWhileParked' = managedAllocWhileParked, workload' = workload,
    }
  }

  // Quiescent Hysteresis De-escalation: Tier 2 -> Tier 1
  action deescalateTier2ToTier1 = {
    val fitsSingle =
      (liveWords + stackWords + 2 * FUDGE_WORDS <= HALF_SEC_WORDS) and
      (stackWords + 2 * FUDGE_WORDS <= ((HALF_SEC_WORDS - 2 * FUDGE_WORDS) / 4) + FUDGE_WORDS)
    all {
      tier == "gen_concurrent",
      not(majorActive),
      not(enclaveParked),
      liveWords <= T_DOWN_WORDS,
      hysteresisStreak >= 2,
      tier' = "flat_copy",
      wbMask' = "silent",
      hasMature' = false,
      cardStartsValid' = false,
      mixedSection' = fitsSingle,
      matureWords' = 0,
      activeSections' = if (fitsSingle) 1 else 2,
      transitions' = transitions + 1,
      hysteresisStreak' = 0,
      stepCount' = stepCount + 1,
      majorActive' = false, liveWords' = liveWords, stackWords' = stackWords,
      wbTrapsInTier1' = wbTrapsInTier1, deadbandTransitions' = deadbandTransitions,
      pauseBudgetUs' = pauseBudgetUs, rootOverheadUs' = rootOverheadUs,
      copyRateWpus' = copyRateWpus, survPermille' = survPermille,
      lastPauseUs' = rootOverheadUs + (liveWords / copyRateWpus),
      monolithicCompactDuringSla' = monolithicCompactDuringSla,
      enclaveParked' = enclaveParked, arenaEpoch' = arenaEpoch,
      stagedExport' = stagedExport, rawArenaPtrEscaped' = rawArenaPtrEscaped,
      managedAllocWhileParked' = managedAllocWhileParked, workload' = workload,
    }
  }

  // Orthogonal Two-Phase Scoped Request Arena (Path R3)
  action enclaveEnter = all {
    not(enclaveParked),
    not(stagedExport),
    enclaveParked' = true,
    arenaEpoch' = arenaEpoch + 1,
    workload' = "scoped_request_arena",
    stepCount' = stepCount + 1,
    tier' = tier, wbMask' = wbMask, hasMature' = hasMature,
    cardStartsValid' = cardStartsValid, mixedSection' = mixedSection,
    majorActive' = majorActive, liveWords' = liveWords, stackWords' = stackWords,
    matureWords' = matureWords, activeSections' = activeSections,
    wbTrapsInTier1' = wbTrapsInTier1, transitions' = transitions,
    deadbandTransitions' = deadbandTransitions, hysteresisStreak' = hysteresisStreak,
    pauseBudgetUs' = pauseBudgetUs, rootOverheadUs' = rootOverheadUs,
    copyRateWpus' = copyRateWpus, survPermille' = survPermille,
    lastPauseUs' = lastPauseUs, monolithicCompactDuringSla' = monolithicCompactDuringSla,
    stagedExport' = stagedExport, rawArenaPtrEscaped' = rawArenaPtrEscaped,
    managedAllocWhileParked' = managedAllocWhileParked,
  }

  action enclaveStageAndUnpark = all {
    enclaveParked,
    enclaveParked' = false,
    stagedExport' = true,
    stepCount' = stepCount + 1,
    tier' = tier, wbMask' = wbMask, hasMature' = hasMature,
    cardStartsValid' = cardStartsValid, mixedSection' = mixedSection,
    majorActive' = majorActive, liveWords' = liveWords, stackWords' = stackWords,
    matureWords' = matureWords, activeSections' = activeSections,
    wbTrapsInTier1' = wbTrapsInTier1, transitions' = transitions,
    deadbandTransitions' = deadbandTransitions, hysteresisStreak' = hysteresisStreak,
    pauseBudgetUs' = pauseBudgetUs, rootOverheadUs' = rootOverheadUs,
    copyRateWpus' = copyRateWpus, survPermille' = survPermille,
    lastPauseUs' = lastPauseUs, monolithicCompactDuringSla' = monolithicCompactDuringSla,
    arenaEpoch' = arenaEpoch, rawArenaPtrEscaped' = rawArenaPtrEscaped,
    managedAllocWhileParked' = managedAllocWhileParked, workload' = workload,
  }

  action enclaveMaterializeAfterUnpark = all {
    not(enclaveParked),
    stagedExport,
    stagedExport' = false,
    stepCount' = stepCount + 1,
    tier' = tier, wbMask' = wbMask, hasMature' = hasMature,
    cardStartsValid' = cardStartsValid, mixedSection' = mixedSection,
    majorActive' = majorActive, liveWords' = liveWords, stackWords' = stackWords,
    matureWords' = matureWords, activeSections' = activeSections,
    wbTrapsInTier1' = wbTrapsInTier1, transitions' = transitions,
    deadbandTransitions' = deadbandTransitions, hysteresisStreak' = hysteresisStreak,
    pauseBudgetUs' = pauseBudgetUs, rootOverheadUs' = rootOverheadUs,
    copyRateWpus' = copyRateWpus, survPermille' = survPermille,
    lastPauseUs' = lastPauseUs, monolithicCompactDuringSla' = monolithicCompactDuringSla,
    enclaveParked' = enclaveParked, arenaEpoch' = arenaEpoch,
    rawArenaPtrEscaped' = rawArenaPtrEscaped,
    managedAllocWhileParked' = managedAllocWhileParked, workload' = workload,
  }

  action base_step = any {
    tier1MutatorStore,
    tier1FlatCopyGc,
    escalateTier1ToTier2,
    configurePauseSla,
    tier2MinorGc,
    startMajorSatb,
    finishMajorSatb,
    tier2Compact,
    deescalateTier2ToTier1,
    enclaveEnter,
    enclaveStageAndUnpark,
    enclaveMaterializeAfterUnpark,
  }

  // ===== Safety, Dominance & Control-Theoretic Invariants =====

  val inv_tier1_barrier_free =
    (tier == "flat_copy") implies
      (not(hasMature) and not(majorActive) and wbMask == "silent" and wbTrapsInTier1 == 0)

  val inv_tier2_barrier_and_cards =
    hasMature implies
      (tier == "gen_concurrent" and wbMask != "silent" and cardStartsValid)

  val inv_major_satb_trap_armed =
    majorActive implies (tier == "gen_concurrent" and hasMature and wbMask == "satb_trap")

  val inv_mixed_section_only_flat_and_safe =
    mixedSection implies
      (tier == "flat_copy" and not(hasMature) and
       (liveWords + stackWords + 2 * FUDGE_WORDS <= HALF_SEC_WORDS) and
       (stackWords + 2 * FUDGE_WORDS <= ((HALF_SEC_WORDS - 2 * FUDGE_WORDS) / 4) + FUDGE_WORDS))

  val inv_zero_deadband_thrash =
    deadbandTransitions == 0

  val inv_pause_sla_no_monolithic_spike =
    not(monolithicCompactDuringSla)

  val inv_request_arena_memory_safe =
    not(rawArenaPtrEscaped) and not(managedAllocWhileParked)

  val safety_all =
    inv_tier1_barrier_free and
    inv_tier2_barrier_and_cards and
    inv_major_satb_trap_armed and
    inv_mixed_section_only_flat_and_safe and
    inv_zero_deadband_thrash and
    inv_pause_sla_no_monolithic_spike and
    inv_request_arena_memory_safe

  val inv_all = safety_all
}

module two_tier_adaptive_gc_and_pause_sla {
  import two_tier_base.*
  action step = base_step
}

// ===== 6 Red-Team Negative Mutant Modules =====

module neg_escalate_forget_wb_mask {
  import two_tier_base.*

  action bad_escalate = all {
    tier == "flat_copy",
    not(enclaveParked),
    tier' = "gen_concurrent",
    wbMask' = "silent", // BUG: forgot to arm wb_fast_mask_
    hasMature' = true,
    cardStartsValid' = true,
    mixedSection' = false,
    majorActive' = false,
    liveWords' = T_UP_WORDS,
    matureWords' = T_UP_WORDS,
    activeSections' = 4,
    transitions' = transitions + 1,
    hysteresisStreak' = 0,
    stepCount' = stepCount + 1,
    stackWords' = stackWords, wbTrapsInTier1' = wbTrapsInTier1,
    deadbandTransitions' = deadbandTransitions, pauseBudgetUs' = pauseBudgetUs,
    rootOverheadUs' = rootOverheadUs, copyRateWpus' = copyRateWpus,
    survPermille' = survPermille, lastPauseUs' = lastPauseUs,
    monolithicCompactDuringSla' = monolithicCompactDuringSla,
    enclaveParked' = enclaveParked, arenaEpoch' = arenaEpoch,
    stagedExport' = stagedExport, rawArenaPtrEscaped' = rawArenaPtrEscaped,
    managedAllocWhileParked' = managedAllocWhileParked, workload' = workload,
  }

  action step = any { base_step, bad_escalate }
}

module neg_escalate_skip_card_starts {
  import two_tier_base.*

  action bad_path_ta = all {
    tier == "flat_copy",
    not(enclaveParked),
    tier' = "gen_concurrent",
    wbMask' = "gen_align",
    hasMature' = true,
    cardStartsValid' = false, // BUG (Path T-A): flipped young->mature w/o card_starts
    mixedSection' = false,
    majorActive' = false,
    liveWords' = T_UP_WORDS,
    matureWords' = T_UP_WORDS,
    activeSections' = 4,
    transitions' = transitions + 1,
    hysteresisStreak' = 0,
    stepCount' = stepCount + 1,
    stackWords' = stackWords, wbTrapsInTier1' = wbTrapsInTier1,
    deadbandTransitions' = deadbandTransitions, pauseBudgetUs' = pauseBudgetUs,
    rootOverheadUs' = rootOverheadUs, copyRateWpus' = copyRateWpus,
    survPermille' = survPermille, lastPauseUs' = lastPauseUs,
    monolithicCompactDuringSla' = monolithicCompactDuringSla,
    enclaveParked' = enclaveParked, arenaEpoch' = arenaEpoch,
    stagedExport' = stagedExport, rawArenaPtrEscaped' = rawArenaPtrEscaped,
    managedAllocWhileParked' = managedAllocWhileParked, workload' = workload,
  }

  action step = any { base_step, bad_path_ta }
}

module neg_deescalate_during_major {
  import two_tier_base.*

  action bad_deescalate = all {
    tier == "gen_concurrent",
    majorActive, // BUG: collapsing while SATB Major active
    tier' = "flat_copy",
    wbMask' = "silent",
    hasMature' = false,
    cardStartsValid' = false,
    mixedSection' = true,
    matureWords' = 0,
    activeSections' = 1,
    transitions' = transitions + 1,
    stepCount' = stepCount + 1,
    majorActive' = majorActive, liveWords' = liveWords, stackWords' = stackWords,
    wbTrapsInTier1' = wbTrapsInTier1, deadbandTransitions' = deadbandTransitions,
    hysteresisStreak' = 0, pauseBudgetUs' = pauseBudgetUs,
    rootOverheadUs' = rootOverheadUs, copyRateWpus' = copyRateWpus,
    survPermille' = survPermille, lastPauseUs' = lastPauseUs,
    monolithicCompactDuringSla' = monolithicCompactDuringSla,
    enclaveParked' = enclaveParked, arenaEpoch' = arenaEpoch,
    stagedExport' = stagedExport, rawArenaPtrEscaped' = rawArenaPtrEscaped,
    managedAllocWhileParked' = managedAllocWhileParked, workload' = workload,
  }

  action step = any { base_step, bad_deescalate }
}

module neg_no_hysteresis_thrash {
  import two_tier_base.*

  action bad_thrash = all {
    tier == "gen_concurrent",
    not(majorActive),
    liveWords > T_DOWN_WORDS,
    liveWords < T_UP_WORDS,
    deadbandTransitions' = deadbandTransitions + 1, // BUG: thrashing inside deadband
    tier' = "flat_copy",
    wbMask' = "silent",
    hasMature' = false,
    cardStartsValid' = false,
    mixedSection' = false,
    matureWords' = 0,
    activeSections' = 2,
    transitions' = transitions + 1,
    stepCount' = stepCount + 1,
    majorActive' = false, liveWords' = liveWords, stackWords' = stackWords,
    wbTrapsInTier1' = wbTrapsInTier1, hysteresisStreak' = 0,
    pauseBudgetUs' = pauseBudgetUs, rootOverheadUs' = rootOverheadUs,
    copyRateWpus' = copyRateWpus, survPermille' = survPermille,
    lastPauseUs' = lastPauseUs, monolithicCompactDuringSla' = monolithicCompactDuringSla,
    enclaveParked' = enclaveParked, arenaEpoch' = arenaEpoch,
    stagedExport' = stagedExport, rawArenaPtrEscaped' = rawArenaPtrEscaped,
    managedAllocWhileParked' = managedAllocWhileParked, workload' = workload,
  }

  action step = any { base_step, bad_thrash }
}

module neg_pause_sla_monolithic_compact {
  import two_tier_base.*

  action bad_sla_compact = all {
    tier == "gen_concurrent",
    hasMature,
    pauseBudgetUs > 0,
    matureWords > pauseMaxCopy(pauseBudgetUs, rootOverheadUs, copyRateWpus),
    monolithicCompactDuringSla' = true, // BUG: monolithic FULL_COMPACT spikes pause SLA
    lastPauseUs' = rootOverheadUs + (matureWords / copyRateWpus),
    stepCount' = stepCount + 1,
    tier' = tier, wbMask' = wbMask, hasMature' = hasMature,
    cardStartsValid' = cardStartsValid, mixedSection' = mixedSection,
    majorActive' = majorActive, liveWords' = liveWords, stackWords' = stackWords,
    matureWords' = matureWords, activeSections' = activeSections,
    wbTrapsInTier1' = wbTrapsInTier1, transitions' = transitions,
    deadbandTransitions' = deadbandTransitions, hysteresisStreak' = hysteresisStreak,
    pauseBudgetUs' = pauseBudgetUs, rootOverheadUs' = rootOverheadUs,
    copyRateWpus' = copyRateWpus, survPermille' = survPermille,
    enclaveParked' = enclaveParked, arenaEpoch' = arenaEpoch,
    stagedExport' = stagedExport, rawArenaPtrEscaped' = rawArenaPtrEscaped,
    managedAllocWhileParked' = managedAllocWhileParked, workload' = workload,
  }

  action step = any { base_step, bad_sla_compact }
}

module neg_arena_raw_ptr_escape {
  import two_tier_base.*

  action bad_raw_escape = all {
    enclaveParked,
    enclaveParked' = false,
    rawArenaPtrEscaped' = true, // BUG (Path R1): raw arena ptr escaped before reset
    stepCount' = stepCount + 1,
    tier' = tier, wbMask' = wbMask, hasMature' = hasMature,
    cardStartsValid' = cardStartsValid, mixedSection' = mixedSection,
    majorActive' = majorActive, liveWords' = liveWords, stackWords' = stackWords,
    matureWords' = matureWords, activeSections' = activeSections,
    wbTrapsInTier1' = wbTrapsInTier1, transitions' = transitions,
    deadbandTransitions' = deadbandTransitions, hysteresisStreak' = hysteresisStreak,
    pauseBudgetUs' = pauseBudgetUs, rootOverheadUs' = rootOverheadUs,
    copyRateWpus' = copyRateWpus, survPermille' = survPermille,
    lastPauseUs' = lastPauseUs, monolithicCompactDuringSla' = monolithicCompactDuringSla,
    arenaEpoch' = arenaEpoch, stagedExport' = stagedExport,
    managedAllocWhileParked' = managedAllocWhileParked, workload' = workload,
  }

  action step = any { base_step, bad_raw_escape }
}

// CI Counterexample #1: sharing dual-end msection when active stack exceeds 1/4 partition
module neg_shared_move_cont_overflow {
  import two_tier_base.*

  action bad_shared_overflow = all {
    tier == "flat_copy",
    not(enclaveParked),
    mixedSection' = true,
    stackWords' = 64, // BUG: exceeds shared 1/4 stack partition ((128 - 8)/4 + 4 = 34)
    stepCount' = stepCount + 1,
    tier' = tier, wbMask' = wbMask, hasMature' = hasMature,
    cardStartsValid' = cardStartsValid, majorActive' = majorActive,
    liveWords' = liveWords, matureWords' = matureWords,
    activeSections' = activeSections, wbTrapsInTier1' = wbTrapsInTier1,
    transitions' = transitions, deadbandTransitions' = deadbandTransitions,
    hysteresisStreak' = hysteresisStreak, pauseBudgetUs' = pauseBudgetUs,
    rootOverheadUs' = rootOverheadUs, copyRateWpus' = copyRateWpus,
    survPermille' = survPermille, lastPauseUs' = lastPauseUs,
    monolithicCompactDuringSla' = monolithicCompactDuringSla,
    enclaveParked' = enclaveParked, arenaEpoch' = arenaEpoch,
    stagedExport' = stagedExport, rawArenaPtrEscaped' = rawArenaPtrEscaped,
    managedAllocWhileParked' = managedAllocWhileParked, workload' = workload,
  }

  action step = any { base_step, bad_shared_overflow }
}
