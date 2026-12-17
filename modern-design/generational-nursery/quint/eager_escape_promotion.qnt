module eager_escape_promotion {
  // Paper-Backed Formal Model for Core-Private Zero-Global-STW Eager Escape Promotion
  // & the `NoSharedToLocal` Invariant:
  //   Grounded in Doligez & Leroy (POPL '93), Domani-Kolodner-Petrank (ISMM '00),
  //   Marlow & Peyton Jones (ISMM '11), and Westrick et al. (MaPLe, PLDI '20).
  //
  // Core Invariant (`NoSharedToLocal`):
  //   No shared, mature, or peer-core slot ever holds a pointer into core P's
  //   private local nursery while `localYoungEscaped == false`.
  //
  // Key Protocol Guarantees:
  //   1. Atomic Core-Private Promotion Before Publish: Before publishing a young
  //      local pointer `y` into a shared/mature slot `S`, core P scans ONLY its own
  //      private roots/stack/local-nursery (ZERO global STW!), transitively copies
  //      live local objects (including cyclic graphs via forwarding table) into P's
  //      private Mature PLAB, updates ALL local aliases so `eq?` and mutable sharing
  //      never split-brain, issues a release fence, and publishes the mature address.
  //   2. Active-SATB Tri-Color Safety: If concurrent SATB marking is active during
  //      escape promotion, every newly promoted mature object holding a white mature
  //      child is published GREY (mark bit set + enqueued into P's SATB mark buffer)
  //      before release publication, preventing black-to-white lost objects.
  //   3. Adaptive Direct-to-Mature PLAB Hysteresis: High-frequency escape bursts
  //      switch core P into zero-STW direct-to-mature PLAB allocation (avoiding
  //      repeated mini-promote thrashing) while preserving `NoSharedToLocal`.
  //   4. Fail-Closed Budget Fallback: When PLAB space is exhausted, raw stack frames
  //      exist below `stack_break`, or FFI pins are held, core P latches
  //      `localYoungEscaped = true` and defers to global STW Minor GC.

  pure val NURSERY_CAP = 64
  pure val PLAB_CAP = 128
  pure val ESCAPE_THRASH_LIMIT = 2

  // Locations of the tracked logical object pair (y1, y2) with a possible cycle y1 <-> y2
  //   0 = UNALLOCATED
  //   1 = LOCAL_NURSERY (core P private)
  //   2 = MATURE_PLAB   (core P private mature buffer, safe to publish after release)
  //   3 = MATURE_GLOBAL (promoted via global STW GC)
  pure val LOC_NONE   = 0
  pure val LOC_LOCAL  = 1
  pure val LOC_PLAB   = 2
  pure val LOC_MATURE = 3

  type State = {
    // Object graph & identity state
    objLoc: int,               // canonical location of tracked mutable subgraph (y1 <-> y2)
    hasCycle: bool,            // whether y1 and y2 form a 2-cycle in local nursery
    cycleForwardingOk: bool,   // forwarding table preserved single identity for cycle
    localAliasLoc: int,        // location observed by core P's own register/stack alias
    sharedSlotLoc: int,        // location published in shared/mature slot S (0 = none)
    fieldsPublished: bool,     // release fence completed before sharedSlotLoc became visible
    peerObservedLoc: int,      // location read by peer core Q from shared slot S

    // Nursery / PLAB / Escape control
    localUsed: int,
    plabRemaining: int,
    directToMatureMode: bool,
    consecutiveEscapes: int,
    localYoungEscaped: bool,
    hasUncopiedStackBreak: bool,
    ffiPinned: bool,
    localGcCount: int,
    eagerPromoteCount: int,
    globalStwCount: int,

    // Concurrent SATB interaction (white mature child m2 referenced by y1)
    satbActive: bool,
    hasWhiteMatureChild: bool,
    promotedMarkedBlack: bool,
    whiteChildShadedGrey: bool,

    // Cross-generation PLAB card closure (external Survivor/Young child held by promoted object)
    hasExternalYoungChild: bool,
    plabCardDirty: bool,

    // Explicit fault latches (must remain false in safe protocol)
    splitBrainAliasBug: bool,
    sharedToLocalBug: bool,
    uninitPublishBug: bool,
    cycleDuplicateBug: bool,
    satbBlackToWhiteBug: bool,
    danglingLocalGcBug: bool,
    plabMissingCardBug: bool,

    steps: int
  }

  var s: State

  action init = {
    s' = {
      objLoc: LOC_NONE,
      hasCycle: false,
      cycleForwardingOk: true,
      localAliasLoc: LOC_NONE,
      sharedSlotLoc: LOC_NONE,
      fieldsPublished: false,
      peerObservedLoc: LOC_NONE,
      localUsed: 0,
      plabRemaining: PLAB_CAP,
      directToMatureMode: false,
      consecutiveEscapes: 0,
      localYoungEscaped: false,
      hasUncopiedStackBreak: false,
      ffiPinned: false,
      localGcCount: 0,
      eagerPromoteCount: 0,
      globalStwCount: 0,
      satbActive: false,
      hasWhiteMatureChild: false,
      promotedMarkedBlack: false,
      whiteChildShadedGrey: false,
      hasExternalYoungChild: false,
      plabCardDirty: false,
      splitBrainAliasBug: false,
      sharedToLocalBug: false,
      uninitPublishBug: false,
      cycleDuplicateBug: false,
      satbBlackToWhiteBug: false,
      danglingLocalGcBug: false,
      plabMissingCardBug: false,
      steps: 0
    }
  }

  // Toggle Concurrent SATB Major Mark active (models background major cycle starting)
  action toggleSatbActive = all {
    not(s.satbActive),
    s.steps < 24,
    s' = {
      ...s,
      satbActive: true,
      steps: s.steps + 1
    }
  }

  // Allocate mutable object (or 2-node cyclic graph) in core P's local nursery or direct PLAB
  action allocObject(cyclic: bool, refsWhiteMature: bool, refsExtYoung: bool, words: int): bool = all {
    s.objLoc == LOC_NONE,
    Set(8, 24).contains(words),
    s.steps < 24,
    if (s.directToMatureMode and s.plabRemaining >= words) {
      // Direct-to-mature PLAB allocation: already mature, zero local copying needed!
      s' = {
        ...s,
        objLoc: LOC_PLAB,
        hasCycle: cyclic,
        cycleForwardingOk: true,
        localAliasLoc: LOC_PLAB,
        fieldsPublished: false,
        plabRemaining: s.plabRemaining - words,
        hasWhiteMatureChild: refsWhiteMature,
        hasExternalYoungChild: refsExtYoung,
        plabCardDirty: refsExtYoung,
        promotedMarkedBlack: s.satbActive,
        whiteChildShadedGrey: if (s.satbActive and refsWhiteMature) true else false,
        steps: s.steps + 1
      }
    } else {
      all {
        s.localUsed + words <= NURSERY_CAP,
        s' = {
          ...s,
          objLoc: LOC_LOCAL,
          hasCycle: cyclic,
          cycleForwardingOk: true,
          localAliasLoc: LOC_LOCAL,
          localUsed: s.localUsed + words,
          hasWhiteMatureChild: refsWhiteMature,
          hasExternalYoungChild: refsExtYoung,
          plabCardDirty: false,
          steps: s.steps + 1
        }
      }
    }
  }

  // Push raw stack break or FFI pin (forces fail-closed fallback on escape)
  action setBlockers(stackBreak: bool, pinFfi: bool): bool = all {
    not(s.hasUncopiedStackBreak and s.ffiPinned),
    stackBreak or pinFfi,
    s.steps < 24,
    s' = {
      ...s,
      hasUncopiedStackBreak: s.hasUncopiedStackBreak or stackBreak,
      ffiPinned: s.ffiPinned or pinFfi,
      steps: s.steps + 1
    }
  }

  // Safe Core-Private Zero-STW Eager Escape Promotion (inside write-barrier slow path)
  // Conditions: object is in LOCAL_NURSERY, no blockers, enough PLAB budget, no prior escape latch.
  action safeEagerEscapePromote = {
    val needed = if (s.localUsed > 0) s.localUsed else 8
    val nextEsc = s.consecutiveEscapes + 1
    all {
      s.objLoc == LOC_LOCAL,
      s.sharedSlotLoc == LOC_NONE,
      not(s.localYoungEscaped),
      not(s.hasUncopiedStackBreak),
      not(s.ffiPinned),
      s.plabRemaining >= needed,
      s.steps < 24,
      s' = {
        ...s,
        // Promote entire core-private live set to PLAB with forwarding table (cycle-safe),
        // update core P's local alias to LOC_PLAB, shade mature children GREY if SATB active,
        // execute release fence, then publish LOC_PLAB to sharedSlotLoc!
        objLoc: LOC_PLAB,
        cycleForwardingOk: true,
        localAliasLoc: LOC_PLAB,
        sharedSlotLoc: LOC_PLAB,
        fieldsPublished: true,
        localUsed: 0,
        plabRemaining: s.plabRemaining - needed,
        consecutiveEscapes: nextEsc,
        directToMatureMode: nextEsc >= ESCAPE_THRASH_LIMIT,
        eagerPromoteCount: s.eagerPromoteCount + 1,
        promotedMarkedBlack: s.satbActive,
        whiteChildShadedGrey: if (s.satbActive and s.hasWhiteMatureChild) true else s.whiteChildShadedGrey,
        // Cross-generation card closure: promoting a local object holding an external
        // Survivor/Young pointer into a Mature PLAB MUST dirty the PLAB card!
        plabCardDirty: if (s.hasExternalYoungChild) true else s.plabCardDirty,
        steps: s.steps + 1
      }
    }
  }

  // Safe publish of an object already allocated in direct-to-mature PLAB
  action safePublishPlabObject = all {
    s.objLoc == LOC_PLAB,
    s.sharedSlotLoc == LOC_NONE,
    s.steps < 24,
    s' = {
      ...s,
      fieldsPublished: true,
      sharedSlotLoc: LOC_PLAB,
      whiteChildShadedGrey: if (s.satbActive and s.hasWhiteMatureChild) true else s.whiteChildShadedGrey,
      steps: s.steps + 1
    }
  }

  // Fail-closed fallback when blockers or PLAB exhaustion prevent eager promote:
  // latches localYoungEscaped = true so local GC will NOT run before global STW!
  action safeEscapeFallbackToGlobalStw = {
    val needed = if (s.localUsed > 0) s.localUsed else 8
    all {
      s.objLoc == LOC_LOCAL,
      s.sharedSlotLoc == LOC_NONE,
      s.hasUncopiedStackBreak or s.ffiPinned or s.plabRemaining < needed or s.localYoungEscaped,
      s.steps < 24,
      s' = {
        ...s,
        localYoungEscaped: true,
        sharedSlotLoc: LOC_LOCAL,
        fieldsPublished: true,
        steps: s.steps + 1
      }
    }
  }

  // Peer core Q reads the shared slot S (with acquire / address dependency)
  action peerReadSharedSlot = all {
    s.sharedSlotLoc != LOC_NONE,
    s.steps < 24,
    s' = {
      ...s,
      peerObservedLoc: s.sharedSlotLoc,
      uninitPublishBug: s.uninitPublishBug or not(s.fieldsPublished),
      sharedToLocalBug: s.sharedToLocalBug or (not(s.localYoungEscaped) and s.sharedSlotLoc == LOC_LOCAL),
      steps: s.steps + 1
    }
  }

  // Core-private Zero-Global-STW Local Nursery Collection (runs ONLY when NoSharedToLocal holds!)
  action safeLocalNurseryGc = all {
    s.localUsed > 0,
    not(s.localYoungEscaped),
    not(s.hasUncopiedStackBreak),
    not(s.ffiPinned),
    s.steps < 24,
    s' = {
      ...s,
      localUsed: 0,
      // If tracked object was still local (and unshared), it either dies or stays local
      objLoc: if (s.objLoc == LOC_LOCAL) LOC_NONE else s.objLoc,
      localAliasLoc: if (s.localAliasLoc == LOC_LOCAL) LOC_NONE else s.localAliasLoc,
      consecutiveEscapes: 0,
      localGcCount: s.localGcCount + 1,
      danglingLocalGcBug: s.danglingLocalGcBug or (s.sharedSlotLoc == LOC_LOCAL),
      steps: s.steps + 1
    }
  }

  // Global STW Minor GC (clears fallback latches, refills PLAB, promotes remaining locals)
  action safeGlobalStwMinorGc = all {
    s.localYoungEscaped or s.plabRemaining < 24 or s.hasUncopiedStackBreak,
    s.steps < 24,
    s' = {
      ...s,
      objLoc: if (s.objLoc == LOC_LOCAL) LOC_MATURE else s.objLoc,
      localAliasLoc: if (s.localAliasLoc == LOC_LOCAL) LOC_MATURE else s.localAliasLoc,
      sharedSlotLoc: if (s.sharedSlotLoc == LOC_LOCAL) LOC_MATURE else s.sharedSlotLoc,
      peerObservedLoc: if (s.peerObservedLoc == LOC_LOCAL) LOC_MATURE else s.peerObservedLoc,
      localUsed: 0,
      plabRemaining: PLAB_CAP,
      directToMatureMode: false,
      consecutiveEscapes: 0,
      localYoungEscaped: false,
      hasUncopiedStackBreak: false,
      ffiPinned: false,
      globalStwCount: s.globalStwCount + 1,
      whiteChildShadedGrey: if (s.satbActive and s.hasWhiteMatureChild) true else s.whiteChildShadedGrey,
      steps: s.steps + 1
    }
  }

  // Reset tracked object slot to allow multiple allocation/escape rounds in one trace
  action dropTrackedObject = all {
    s.objLoc != LOC_NONE,
    s.sharedSlotLoc != LOC_LOCAL,
    s.steps < 24,
    s' = {
      ...s,
      objLoc: LOC_NONE,
      hasCycle: false,
      localAliasLoc: LOC_NONE,
      sharedSlotLoc: LOC_NONE,
      peerObservedLoc: LOC_NONE,
      fieldsPublished: false,
      hasWhiteMatureChild: false,
      promotedMarkedBlack: false,
      whiteChildShadedGrey: false,
      hasExternalYoungChild: false,
      plabCardDirty: false,
      steps: s.steps + 1
    }
  }

  action stepSafe = any {
    toggleSatbActive,
    nondet cyc = oneOf(Set(false, true))
    nondet wm = oneOf(Set(false, true))
    nondet ey = oneOf(Set(false, true))
    nondet w = oneOf(Set(8, 24))
    allocObject(cyc, wm, ey, w),
    nondet sb = oneOf(Set(false, true))
    nondet fp = oneOf(Set(false, true))
    setBlockers(sb, fp),
    safeEagerEscapePromote,
    safePublishPlabObject,
    safeEscapeFallbackToGlobalStw,
    peerReadSharedSlot,
    safeLocalNurseryGc,
    safeGlobalStwMinorGc,
    dropTrackedObject
  }

  // =========================================================================
  // ADVERSARIAL NEGATIVE MUTANTS (each MUST violate `inv` / `invAll`!)
  // =========================================================================

  // MUTANT 1: Partial single-object copy on escape without updating core P's local alias
  // -> split-brain mutable identity (peer mutates PLAB copy while core P reads stale local copy!)
  action mutPartialCopySplitBrain = all {
    s.objLoc == LOC_LOCAL,
    s.sharedSlotLoc == LOC_NONE,
    not(s.localYoungEscaped),
    s.steps < 24,
    s' = {
      ...s,
      objLoc: LOC_PLAB,
      // BUG: localAliasLoc remains LOC_LOCAL while sharedSlotLoc publishes LOC_PLAB!
      sharedSlotLoc: LOC_PLAB,
      fieldsPublished: true,
      splitBrainAliasBug: true,
      steps: s.steps + 1
    }
  }
  action stepMutPartialCopySplitBrain = any { mutPartialCopySplitBrain, stepSafe }

  // MUTANT 2: Escape-promotes object as BLACK during active SATB without shading white mature child
  // -> violates Strong Tri-Color Invariant (black promoted object points to unmarked white mature child!)
  action mutBlackToWhiteSatb = all {
    s.objLoc == LOC_LOCAL,
    s.sharedSlotLoc == LOC_NONE,
    s.satbActive,
    s.hasWhiteMatureChild,
    not(s.localYoungEscaped),
    s.steps < 24,
    s' = {
      ...s,
      objLoc: LOC_PLAB,
      localAliasLoc: LOC_PLAB,
      sharedSlotLoc: LOC_PLAB,
      fieldsPublished: true,
      promotedMarkedBlack: true,
      whiteChildShadedGrey: false,
      satbBlackToWhiteBug: true,
      steps: s.steps + 1
    }
  }
  action stepMutBlackToWhiteSatb = any { mutBlackToWhiteSatb, stepSafe }

  // MUTANT 3: Publishes promoted PLAB pointer to shared slot BEFORE release fence / field init
  action mutPublishBeforeRelease = all {
    s.objLoc == LOC_LOCAL,
    s.sharedSlotLoc == LOC_NONE,
    not(s.localYoungEscaped),
    s.steps < 24,
    s' = {
      ...s,
      objLoc: LOC_PLAB,
      localAliasLoc: LOC_PLAB,
      sharedSlotLoc: LOC_PLAB,
      fieldsPublished: false, // BUG: missing release fence before publishing!
      steps: s.steps + 1
    }
  }
  action stepMutPublishBeforeRelease = any { mutPublishBeforeRelease, stepSafe }

  // MUTANT 4: Transitive escape copy omits forwarding table on cyclic graph -> duplicates cycle node
  action mutSkipCycleForwarding = all {
    s.objLoc == LOC_LOCAL,
    s.hasCycle,
    s.sharedSlotLoc == LOC_NONE,
    not(s.localYoungEscaped),
    s.steps < 24,
    s' = {
      ...s,
      objLoc: LOC_PLAB,
      cycleForwardingOk: false,
      localAliasLoc: LOC_PLAB,
      sharedSlotLoc: LOC_PLAB,
      fieldsPublished: true,
      cycleDuplicateBug: true,
      steps: s.steps + 1
    }
  }
  action stepMutSkipCycleForwarding = any { mutSkipCycleForwarding, stepSafe }

  // MUTANT 5: Runs local nursery GC after fallback latched a shared pointer into LOC_LOCAL
  action mutLocalGcAfterFallback = all {
    s.localYoungEscaped,
    s.sharedSlotLoc == LOC_LOCAL,
    s.steps < 24,
    s' = {
      ...s,
      localUsed: 0,
      objLoc: LOC_NONE,
      localAliasLoc: LOC_NONE,
      danglingLocalGcBug: true,
      steps: s.steps + 1
    }
  }
  action stepMutLocalGcAfterFallback = any { mutLocalGcAfterFallback, stepSafe }

  // MUTANT 6: Promotes local object holding external Survivor/Young edge into Mature PLAB
  // WITHOUT dirtying the PLAB card -> next Minor GC misses cross-gen edge (dangling young ptr)!
  action mutPlabSkipYoungEdgeCard = all {
    s.objLoc == LOC_LOCAL,
    s.sharedSlotLoc == LOC_NONE,
    s.hasExternalYoungChild,
    not(s.localYoungEscaped),
    s.steps < 24,
    s' = {
      ...s,
      objLoc: LOC_PLAB,
      localAliasLoc: LOC_PLAB,
      sharedSlotLoc: LOC_PLAB,
      fieldsPublished: true,
      plabCardDirty: false, // BUG: omitted gc_card_mark_in_section for external young edge!
      plabMissingCardBug: true,
      steps: s.steps + 1
    }
  }
  action stepMutPlabSkipYoungEdgeCard = any { mutPlabSkipYoungEdgeCard, stepSafe }

  // =========================================================================
  // SAFETY INVARIANTS
  // =========================================================================

  // 1. NoSharedToLocal: when not in global-STW fallback, no shared/peer pointer targets LOC_LOCAL
  val invNoSharedToLocal: bool =
    not(s.sharedToLocalBug) and
    (not(s.localYoungEscaped) implies (s.sharedSlotLoc != LOC_LOCAL and s.peerObservedLoc != LOC_LOCAL))

  // 2. Single Canonical Identity (eq? & mutable coherence): local alias always agrees with published object
  val invNoSplitBrainIdentity: bool =
    not(s.splitBrainAliasBug) and
    ((s.sharedSlotLoc != LOC_NONE and s.localAliasLoc != LOC_NONE) implies s.localAliasLoc == s.sharedSlotLoc)

  // 3. Release Publication Integrity: peer never observes unpublished/uninitialized fields
  val invReleaseBeforePublish: bool =
    not(s.uninitPublishBug) and
    (s.peerObservedLoc != LOC_NONE implies s.fieldsPublished)

  // 4. Cyclic Graph Forwarding Integrity: cycles never duplicate identity during transitive copy
  val invCycleForwardingPreserved: bool =
    not(s.cycleDuplicateBug) and s.cycleForwardingOk

  // 5. SATB Tri-Color Integrity: promoted black object never hides an unshaded white mature child
  val invSatbTriColorPreserved: bool =
    not(s.satbBlackToWhiteBug) and
    ((s.satbActive and s.promotedMarkedBlack and s.hasWhiteMatureChild) implies s.whiteChildShadedGrey)

  // 6. Zero Dangling References on Local Nursery GC
  val invNoDanglingLocalGc: bool =
    not(s.danglingLocalGcBug)

  // 7. Cross-Generation PLAB Card Closure: any PLAB-promoted object holding an external
  //    young/survivor pointer MUST have its Mature PLAB card dirtied before Minor GC!
  val invPlabCrossGenCardClosure: bool =
    not(s.plabMissingCardBug) and
    ((s.objLoc == LOC_PLAB and s.hasExternalYoungChild) implies s.plabCardDirty)

  val invAll: bool = and {
    invNoSharedToLocal,
    invNoSplitBrainIdentity,
    invReleaseBeforePublish,
    invCycleForwardingPreserved,
    invSatbTriColorPreserved,
    invNoDanglingLocalGc,
    invPlabCrossGenCardClosure
  }

  // LeanPoo.Quint.Loader master invariant alias
  val inv: bool = invAll

  action step = stepSafe

  // =========================================================================
  // DETERMINISTIC LIFECYCLE & RED-TEAM TESTS
  // =========================================================================

  run safeZeroStwEagerEscapeCycleSatbTest = {
    init
      .then(toggleSatbActive)
      .then(allocObject(true, true, true, 24))
      .then(safeEagerEscapePromote)
      .then(peerReadSharedSlot)
      .then(dropTrackedObject)
      .then(allocObject(false, false, false, 8))
      .then(safeLocalNurseryGc)
      .expect(invAll and s.globalStwCount == 0 and s.eagerPromoteCount == 1 and s.localGcCount == 1)
  }

  run safeDirectToMatureHysteresisTest = {
    init
      .then(allocObject(false, false, false, 8))
      .then(safeEagerEscapePromote)
      .then(dropTrackedObject)
      .then(allocObject(true, false, true, 8))
      .then(safeEagerEscapePromote)
      .then(dropTrackedObject)
      .then(allocObject(false, true, true, 8))
      .then(safePublishPlabObject)
      .then(peerReadSharedSlot)
      .expect(invAll and s.directToMatureMode and s.globalStwCount == 0 and s.plabCardDirty)
  }

  run redTeamSplitBrainKilledTest = {
    init
      .then(allocObject(false, false, false, 8))
      .then(mutPartialCopySplitBrain)
      .expect(not(invAll))
  }

  run redTeamSatbBlackToWhiteKilledTest = {
    init
      .then(toggleSatbActive)
      .then(allocObject(false, true, false, 8))
      .then(mutBlackToWhiteSatb)
      .expect(not(invAll))
  }

  run redTeamUninitPublishKilledTest = {
    init
      .then(allocObject(false, false, false, 8))
      .then(mutPublishBeforeRelease)
      .then(peerReadSharedSlot)
      .expect(not(invAll))
  }

  run redTeamPlabSkipYoungEdgeCardKilledTest = {
    init
      .then(allocObject(false, false, true, 8))
      .then(mutPlabSkipYoungEdgeCard)
      .expect(not(invAll))
  }
}
