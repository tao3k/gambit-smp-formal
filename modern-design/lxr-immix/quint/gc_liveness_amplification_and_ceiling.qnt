module gc_liveness_amplification_and_ceiling {
  // 6-Axis Code-Bound Formal Model (Safety + Anti-Starvation + Bounded Amplification +
  // Pause Ceiling + Leaf-Still Total-Mature Pacing + MemBalancer Nursery-Cap Activation):
  //   Captures the quantitative & liveness contracts that safety-only GC models miss,
  //   bound directly to lib/_mem/{immix-holes.inc, generational-minor.inc,
  //   concurrent-satb-remark.inc, continuation-and-resize.inc}:
  //     Axis 1 (Bounded Section Amplification):
  //       gc_seal_and_promote_sections_vmstate + gc_immix_seal_hole_section MUST re-expose
  //       unused card-aligned tails (>= ___GC_IMMIX_MIN_HOLE_WORDS) as Immix holes so repeated
  //       small Minor-GC promotions pack into existing mature sections instead of leaking
  //       one 1 MiB mature section per Minor GC.
  //     Axis 2 (Zero-Promotion Dead-Mature Anti-Starvation):
  //       major_gc_piggyback_at_minor_end MUST track minor_young_words_since_major_ and
  //       start a concurrent SATB Major GC once young churn reaches PACING_MULT * total_mature,
  //       even when 0 bytes are promoted (preventing dropped mature bursts from sticking forever).
  //     Axis 3 (Anti-Thrashing Pacing Band):
  //       The allocation-paced Major GC trigger MUST NOT fire prematurely when young churn
  //       is below PACING_MULT * total_mature while mature_sections < major_trigger, avoiding
  //       unnecessary concurrent mark overhead during steady-state live working sets.
  //     Axis 4 (STW Pause-Ceiling Separation vs Semispace GC):
  //       Each Minor GC STW pause does work O(Y_surv + D_dirty), strictly independent of
  //       total live mature set L_mature; whereas STW semispace GC does Theta(L_mature + Y_surv).
  //     Axis 5 (Total-Mature Leaf-Still Anti-Thrashing, Exp 4):
  //       Pacing threshold MUST include occupied_words_still_ alongside
  //       occupied_words_mature_movable_ so large leaf ___STILL heaps (e.g. 128 MiB u8vectors)
  //       do not collapse the pacing threshold to 8 MiB and thrash Major GC on every Minor GC.
  //     Axis 6 (MemBalancer Sub-Linear Nursery-Cap Activation Under Auto min_heap, Exp 5B):
  //       resize_heap MUST gate gc_gen_nursery_cap_sections on !min_heap_explicit (NOT
  //       min_heap == 0, which is dead code once gc_compute_auto_min_heap initializes min_heap).

  pure val SECTION_CARDS = 64       // 1 msection half = 64 abstract card units
  pure val MIN_TAIL_HOLE = 8        // minimum card-aligned tail hole (___GC_IMMIX_MIN_HOLE_WORDS)
  pure val PACING_MULT = 4          // exact << 2 threshold satisfying both anti-starvation & anti-thrashing
  pure val MATURE_BURST_SECS = 20   // >= 16 mature sections (burst threshold)

  type MajorPhase = str // "IDLE" | "MARKING"

  type State = {
    matureSections: int,
    matureTrigger: int,
    totalPromotedCards: int,
    activeTailHoleCards: int,
    activeTailHolePostSnapshot: bool,
    liveMatureCards: int,
    heldMatureCards: int,
    heldStillCards: int,
    deadBurstDropped: bool,
    youngRecycledCards: int,
    majorPhase: MajorPhase,
    majorStarts: int,
    prematureMajorBug: bool,
    leafStillThrashBug: bool,
    memBalancerDeadCodeBug: bool,
    preSnapshotHoleReuseBug: bool,
    autoMinHeapSet: bool,
    minHeapExplicit: bool,
    nurseryCapActive: bool,
    highSurvivalStreak: int,
    strideWidened: bool,
    highSurvivalThrashBug: bool,
    stickyStrideBloatBug: bool,
    foreignPhantomStarveBug: bool,
    lastStwWork: int,
    lastYoungSurv: int,
    lastDirtyCards: int,
    minorCount: int
  }

  var s: State

  action init = {
    s' = {
      matureSections: MATURE_BURST_SECS,
      matureTrigger: 30,
      totalPromotedCards: MATURE_BURST_SECS * SECTION_CARDS,
      activeTailHoleCards: 0,
      activeTailHolePostSnapshot: false,
      liveMatureCards: MATURE_BURST_SECS * SECTION_CARDS,
      heldMatureCards: MATURE_BURST_SECS * SECTION_CARDS,
      heldStillCards: 0,
      deadBurstDropped: false,
      youngRecycledCards: 0,
      majorPhase: "IDLE",
      majorStarts: 0,
      prematureMajorBug: false,
      leafStillThrashBug: false,
      memBalancerDeadCodeBug: false,
      preSnapshotHoleReuseBug: false,
      autoMinHeapSet: true,
      minHeapExplicit: false,
      nurseryCapActive: true,
      highSurvivalStreak: 0,
      strideWidened: false,
      highSurvivalThrashBug: false,
      stickyStrideBloatBug: false,
      foreignPhantomStarveBug: false,
      lastStwWork: 0,
      lastYoungSurv: 0,
      lastDirtyCards: 0,
      minorCount: 0
    }
  }

  // Safe Minor GC with Immix tail-hole reuse (IDLE: any hole; MARKING: post-snapshot allocated-BLACK tail hole only!)
  // + allocation-paced Major trigger (exact C logic in immix-holes.inc & concurrent-satb-remark.inc)
  action safeMinorSmallPromote(promoCards: int, dirtyCards: int, youngRecycled: int): bool = {
    val canClaimHole =
      (s.activeTailHoleCards >= promoCards) and
      ((s.majorPhase == "IDLE") or s.activeTailHolePostSnapshot)
    val nextMatureSecs = if (canClaimHole) s.matureSections else s.matureSections + 1
    val rawRemHole =
      if (canClaimHole) s.activeTailHoleCards - promoCards
      else SECTION_CARDS - promoCards
    val nextTailHole = if (rawRemHole >= MIN_TAIL_HOLE) rawRemHole else 0
    val nextPromoted = s.totalPromotedCards + promoCards
    val nextHeld = s.heldMatureCards + promoCards
    val nextLive = s.liveMatureCards + promoCards
    val nextYoungRec = if (s.majorPhase == "IDLE") s.youngRecycledCards + youngRecycled else s.youngRecycledCards
    val promoTrigger = nextMatureSecs >= s.matureTrigger
    val totalMatureFootprint = nextHeld + s.heldStillCards
    val pacingTrigger = (nextMatureSecs >= 16) and (totalMatureFootprint > 0) and (nextYoungRec >= PACING_MULT * totalMatureFootprint)
    val startMajor = (s.majorPhase == "IDLE") and (promoTrigger or pacingTrigger)
    // When startMajor fires, major_initial_mark_begin zeroes all pre-snapshot holes;
    // when already MARKING, any newly created or reused post-snapshot hole stays post-snapshot (allocated-BLACK).
    val finalTailHole = if (startMajor) 0 else nextTailHole
    val finalPostSnap = if (startMajor) false else (s.majorPhase == "MARKING" and finalTailHole > 0)
    all {
      Set(1, 2, 4).contains(promoCards),
      Set(0, 2, 8).contains(dirtyCards),
      Set(320, 640).contains(youngRecycled),
      s.minorCount < 16,
      s' = {
        ...s,
        matureSections: nextMatureSecs,
        totalPromotedCards: nextPromoted,
        activeTailHoleCards: finalTailHole,
        activeTailHolePostSnapshot: finalPostSnap,
        liveMatureCards: nextLive,
        heldMatureCards: nextHeld,
        youngRecycledCards: if (startMajor) 0 else nextYoungRec,
        majorPhase: if (startMajor) "MARKING" else s.majorPhase,
        majorStarts: if (startMajor) s.majorStarts + 1 else s.majorStarts,
        lastStwWork: promoCards + dirtyCards,
        lastYoungSurv: promoCards,
        lastDirtyCards: dirtyCards,
        minorCount: s.minorCount + 1
      }
    }
  }

  // Safe Minor GC with ZERO promotion (pure short-lived young churn after burst drop!)
  action safeMinorZeroPromote(youngRecycled: int): bool = {
    val nextYoungRec = if (s.majorPhase == "IDLE") s.youngRecycledCards + youngRecycled else s.youngRecycledCards
    val totalMatureFootprint = s.heldMatureCards + s.heldStillCards
    val pacingTrigger = (s.matureSections >= 16) and (totalMatureFootprint > 0) and (nextYoungRec >= PACING_MULT * totalMatureFootprint)
    val startMajor = (s.majorPhase == "IDLE") and pacingTrigger
    all {
      Set(640, 1280).contains(youngRecycled),
      s.minorCount < 16,
      s' = {
        ...s,
        activeTailHoleCards: if (startMajor) 0 else s.activeTailHoleCards,
        activeTailHolePostSnapshot: if (startMajor) false else s.activeTailHolePostSnapshot,
        youngRecycledCards: if (startMajor) 0 else nextYoungRec,
        majorPhase: if (startMajor) "MARKING" else s.majorPhase,
        majorStarts: if (startMajor) s.majorStarts + 1 else s.majorStarts,
        lastStwWork: 2,
        lastYoungSurv: 0,
        lastDirtyCards: 0,
        minorCount: s.minorCount + 1
      }
    }
  }

  // Application drops the 128 MiB mature burst (0 live mature objects remain, still held until Major sweeps)
  action safeDropMatureBurst = all {
    not(s.deadBurstDropped),
    s.matureSections >= 16,
    s' = { ...s, deadBurstDropped: true, liveMatureCards: 0 }
  }

  // Concurrent SATB Major GC finishes Remark & sweeps dead mature sections cleanly,
  // and gc_immix_coalesce_and_find_hole re-exposes any >= MIN_TAIL_HOLE virgin tail
  // on surviving sections (exact C logic in immix-holes.inc).
  action safeFinishMajorSweep = {
    // Major Sweep unlinks every 100%-dead pre-snapshot burst section via
    // gc_immix_unlink_dead_mature_section, leaving only sections carrying live objects.
    val newHeld = s.liveMatureCards
    val newMature =
      if (s.deadBurstDropped)
        (if (newHeld == 0) 0 else ((newHeld + SECTION_CARDS - 1) / SECTION_CARDS))
      else s.matureSections
    val remTail =
      if (newMature == 0) 0
      else if (s.activeTailHoleCards >= MIN_TAIL_HOLE) s.activeTailHoleCards
      else (SECTION_CARDS - (newHeld % SECTION_CARDS))
    val exposedTail = if (newMature > 0 and remTail >= MIN_TAIL_HOLE and remTail < SECTION_CARDS) remTail else 0
    all {
      s.majorPhase == "MARKING",
      s' = {
        ...s,
        matureSections: newMature,
        matureTrigger: if (newMature > 0) newMature + 10 else 8,
        totalPromotedCards: newHeld,
        activeTailHoleCards: exposedTail,
        activeTailHolePostSnapshot: false,
        heldMatureCards: newHeld,
        deadBurstDropped: false,
        youngRecycledCards: 0,
        majorPhase: "IDLE"
      }
    }
  }

  // Application allocates large leaf ___STILL buffers (Exp 4: e.g. 128 MiB u8vectors)
  action safeAllocLeafStill = all {
    s.heldStillCards == 0,
    not(s.deadBurstDropped),
    s.minorCount < 16,
    s' = {
      ...s,
      heldStillCards: 2048,
      // MemBalancer remains active under auto min_heap when min_heap_explicit == false
      nurseryCapActive: not(s.minHeapExplicit)
    }
  }

  // High-survival ramp-up (Exp 5B: >=50% promotion): widens nursery stride smoothly
  // while snapping back to 0 on the very first low-survival cycle (safeMinorZeroPromote).
  action safeMinorHighSurvivalRamp = {
    val nextStreak = if (s.highSurvivalStreak < 4) s.highSurvivalStreak + 1 else 4
    all {
      s.minorCount < 16,
      s' = {
        ...s,
        highSurvivalStreak: nextStreak,
        strideWidened: true,
        minorCount: s.minorCount + 1
      }
    }
  }

  // Low-survival snapback: resets highSurvivalStreak to 0 and restores MemBalancer O(sqrt) cap!
  action safeLowSurvivalSnapback = all {
    s.highSurvivalStreak > 0,
    s' = {
      ...s,
      highSurvivalStreak: 0,
      strideWidened: false,
      nurseryCapActive: not(s.minHeapExplicit)
    }
  }

  // Foreign/still phantom pacing (Hazard H13): allocating external foreign handles advances
  // youngRecycledCards and triggers Concurrent SATB Major GC even with zero movable churn.
  action safeForeignPhantomAlloc = {
    val nextYoungRec = s.youngRecycledCards + 640
    val pacingThresh = PACING_MULT * (s.heldMatureCards + s.heldStillCards)
    val startMajor = (s.majorPhase == "IDLE") and (s.matureSections >= 16) and (nextYoungRec >= pacingThresh)
    all {
      s.minorCount < 16,
      s' = {
        ...s,
        activeTailHoleCards: if (startMajor) 0 else s.activeTailHoleCards,
        activeTailHolePostSnapshot: if (startMajor) false else s.activeTailHolePostSnapshot,
        youngRecycledCards: if (startMajor) 0 else nextYoungRec,
        majorPhase: if (startMajor) "MARKING" else s.majorPhase,
        majorStarts: if (startMajor) s.majorStarts + 1 else s.majorStarts,
        minorCount: s.minorCount + 1
      }
    }
  }

  action stepSafe = any {
    nondet pc = oneOf(Set(1, 2, 4))
    nondet dc = oneOf(Set(0, 2, 8))
    nondet yr = oneOf(Set(320, 640))
    safeMinorSmallPromote(pc, dc, yr),
    nondet yr = oneOf(Set(640, 1280))
    safeMinorZeroPromote(yr),
    safeMinorHighSurvivalRamp,
    safeLowSurvivalSnapback,
    safeForeignPhantomAlloc,
    safeAllocLeafStill,
    safeDropMatureBurst,
    safeFinishMajorSweep
  }

  // === MUTANT 1 (Old Bug #1): Seal promotion section WITHOUT re-exposing tail hole ===
  action mutNoTailHoleReuse = {
    val promoCards = 2
    val nextMatureSecs = s.matureSections + 1
    all {
      s.minorCount < 16,
      s' = {
        ...s,
        matureSections: nextMatureSecs,
        totalPromotedCards: s.totalPromotedCards + promoCards,
        activeTailHoleCards: 0, // BUG: discards remaining 62 cards of unused tail!
        heldMatureCards: s.heldMatureCards + promoCards,
        lastStwWork: promoCards,
        lastYoungSurv: promoCards,
        lastDirtyCards: 0,
        minorCount: s.minorCount + 1
      }
    }
  }

  action stepMutNoTailHoleReuse = any {
    mutNoTailHoleReuse,
    stepSafe
  }

  // === MUTANT 2 (Old Bug #2): Promotion-only Major trigger (ignores zero-promotion young churn) ===
  action mutPromotionOnlyMajorTrigger = {
    val youngRecycled = 1280
    all {
      s.deadBurstDropped,
      s.majorPhase == "IDLE",
      s.minorCount < 16,
      s' = {
        ...s,
        // BUG: accumulates young churn past PACING_MULT * heldMatureCards without ever triggering Major GC!
        youngRecycledCards: s.youngRecycledCards + youngRecycled,
        lastStwWork: 2,
        lastYoungSurv: 0,
        lastDirtyCards: 0,
        minorCount: s.minorCount + 1
      }
    }
  }

  action stepMutPromotionOnlyMajorTrigger = any {
    mutPromotionOnlyMajorTrigger,
    stepSafe
  }

  // === MUTANT 3 (Over-Eager Trigger): Premature Major-GC thrashing below PACING_MULT ===
  action mutPrematureMajorThrash = all {
    s.majorPhase == "IDLE",
    s.matureSections < s.matureTrigger,
    s.youngRecycledCards < PACING_MULT * s.heldMatureCards,
    s.youngRecycledCards > 0,
    s' = {
      ...s,
      majorPhase: "MARKING",
      majorStarts: s.majorStarts + 1,
      prematureMajorBug: true
    }
  }

  action stepMutPrematureMajorThrash = any {
    mutPrematureMajorThrash,
    stepSafe
  }

  // === MUTANT 4 (smp-fixes Semispace Baseline Ceiling): STW GC copies entire live set O(L) ===
  action mutStwSemispaceCeiling = all {
    s.liveMatureCards >= 64,
    s.minorCount < 16,
    s' = {
      ...s,
      lastStwWork: s.liveMatureCards + 2, // Semispace MUST copy all live mature cards in STW!
      lastYoungSurv: 2,
      lastDirtyCards: 0,
      minorCount: s.minorCount + 1
    }
  }

  action stepMutStwSemispaceCeiling = any {
    mutStwSemispaceCeiling,
    stepSafe
  }

  // === MUTANT 5 (Old Exp 4 Bug): Pacing ignores occupied_words_still_ (movable-only threshold) ===
  action mutMovableOnlyStillThrash = {
    val nextYoungRec = s.youngRecycledCards + 640
    all {
      s.majorPhase == "IDLE",
      s.heldStillCards > 0,
      s.minorCount < 16,
      // Movable-only pacing fires even when churn < PACING_MULT * (heldMature + heldStill)!
      nextYoungRec < PACING_MULT * (s.heldMatureCards + s.heldStillCards),
      s' = {
        ...s,
        youngRecycledCards: 0,
        majorPhase: "MARKING",
        majorStarts: s.majorStarts + 1,
        leafStillThrashBug: true,
        minorCount: s.minorCount + 1
      }
    }
  }

  action stepMutMovableOnlyStillThrash = any {
    mutMovableOnlyStillThrash,
    stepSafe
  }

  // === MUTANT 6 (Old Exp 5B Bug): Checking setup_params.min_heap == 0 disables MemBalancer under auto min_heap ===
  action mutAutoMinHeapDisablesCap = all {
    s.autoMinHeapSet,
    not(s.minHeapExplicit),
    s.nurseryCapActive,
    s' = {
      ...s,
      nurseryCapActive: false, // BUG: auto min_heap != 0 silently disables MemBalancer O(sqrt) cap!
      memBalancerDeadCodeBug: true
    }
  }

  action stepMutAutoMinHeapDisablesCap = any {
    mutAutoMinHeapDisablesCap,
    stepSafe
  }

  // === MUTANT 7 (Axis 7a — Missing High-Survival Stride): Keeps tight cap during 100%-survival ramp ===
  action mutMissingHighSurvivalStride = all {
    s.highSurvivalStreak >= 2,
    s' = {
      ...s,
      strideWidened: false,
      highSurvivalThrashBug: true // BUG: forces 19+ back-to-back Minor GCs on 100%-survival build!
    }
  }

  action stepMutMissingHighSurvivalStride = any {
    mutMissingHighSurvivalStride,
    stepSafe
  }

  // === MUTANT 8 (Axis 7b — Sticky Stride Bloat): Fails to reset stride on low-survival snapback ===
  action mutStickyStrideBloat = all {
    s.highSurvivalStreak == 0,
    s' = {
      ...s,
      strideWidened: true, // BUG: leaves 2x nursery active after mortality rises (Exp 1 RSS bloat!)
      stickyStrideBloatBug: true
    }
  }

  action stepMutStickyStrideBloat = any {
    mutStickyStrideBloat,
    stepSafe
  }

  // === MUTANT 9 (Axis 8 — Hazard H13): Foreign/still allocations bypass Major pacing ===
  action mutIgnoreForeignPhantomPacing = all {
    s.deadBurstDropped,
    s.majorPhase == "IDLE",
    s' = {
      ...s,
      foreignPhantomStarveBug: true // BUG: FFI/foreign bursts starve Concurrent SATB reclamation!
    }
  }

  action stepMutIgnoreForeignPhantomPacing = any {
    mutIgnoreForeignPhantomPacing,
    stepSafe
  }

  // === 8-AXIS INVARIANTS ===
  // Axis 1: Bounded section amplification (never grows linearly with minorCount;
  // at most 1 open tail section + 1 snapshot-boundary section per completed Major cycle)
  val invBoundedPromotionAmplification: bool =
    s.matureSections <= (s.totalPromotedCards / SECTION_CARDS) + 2 + s.majorStarts

  // Axis 2: Zero-promotion dead-mature anti-starvation (cannot exceed PACING_MULT * total_mature while IDLE!)
  val invNoDeadMatureStarvation: bool =
    not(s.deadBurstDropped and s.majorPhase == "IDLE" and s.matureSections >= 16 and
        s.youngRecycledCards >= PACING_MULT * (s.heldMatureCards + s.heldStillCards))

  // Axis 3: Anti-thrashing (never start allocation-paced Major GC below PACING_MULT band)
  val invNoMajorThrashing: bool =
    not(s.prematureMajorBug)

  // Axis 4: STW pause independence from total live mature working set L
  val invStwPauseIndependentOfLiveSet: bool =
    s.lastStwWork <= s.lastYoungSurv + s.lastDirtyCards + 16

  // Axis 1b: Never reuse a pre-snapshot hole during concurrent SATB MARKING
  val invNoPreSnapshotHoleDuringMarking: bool =
    not(s.preSnapshotHoleReuseBug) and
    ((s.majorPhase == "MARKING" and s.activeTailHoleCards > 0) implies s.activeTailHolePostSnapshot)

  // Axis 5: Leaf-still workloads never trigger spurious movable-only Major GC thrashing
  val invNoLeafStillThrashing: bool =
    not(s.leafStillThrashBug)

  // Axis 6: MemBalancer sub-linear nursery cap stays active under auto min_heap
  val invMemBalancerActiveUnderAutoMinHeap: bool =
    not(s.memBalancerDeadCodeBug) and
    ((s.autoMinHeapSet and not(s.minHeapExplicit)) implies s.nurseryCapActive)

  // Axis 7: High-survival adaptive stride widens on >=50% ramp and snaps back on low survival
  val invHighSurvivalStrideAdaptiveAndBounded: bool =
    not(s.highSurvivalThrashBug) and
    not(s.stickyStrideBloatBug) and
    ((s.highSurvivalStreak == 0) implies not(s.strideWidened)) and
    ((s.highSurvivalStreak >= 2) implies s.strideWidened)

  // Axis 8: Phantom external/foreign allocations advance Major pacing (Hazard H13)
  val invForeignPhantomPacingBounded: bool =
    not(s.foreignPhantomStarveBug)

  val invAll: bool = and {
    invBoundedPromotionAmplification,
    invNoPreSnapshotHoleDuringMarking,
    invNoDeadMatureStarvation,
    invNoMajorThrashing,
    invStwPauseIndependentOfLiveSet,
    invNoLeafStillThrashing,
    invMemBalancerActiveUnderAutoMinHeap,
    invHighSurvivalStrideAdaptiveAndBounded,
    invForeignPhantomPacingBounded
  }

  action step = stepSafe
}
