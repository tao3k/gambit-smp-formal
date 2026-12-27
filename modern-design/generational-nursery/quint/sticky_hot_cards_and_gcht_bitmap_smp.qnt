// -*- mode: Bluespec; -*-
// Multi-actor Quint specification for:
//   1. Per-processor Sticky Hot-Card Controller (`lib/_mem/sticky-hot-cards.inc`,
//      `lib/_mem/write-barrier.inc`, `lib/_mem/hint-tables.inc`):
//      intra-interval mature->mature storm breaker (`hits >= 4`), 3-streak ->
//      8-interval lease pinning, post-Minor re-dirtying, SMP `local_young_escaped_`
//      coherence, and `evac_tracked_state_` / `FULL_COMPACT` cache invalidation.
//   2. Tail-embedded 64-word dirty-card bitmaps on large `___STILL` `___sWEAK`
//      strong & weak GC hash tables (`lib/_mem/still-card-bitmap.inc`,
//      `lib/_mem/generational-card-scan.inc`, `lib/_mem/weak-table-sweep.inc`).
//   3. Large dense mature graph in-place Major Immix selection (`mperm` regime) &
//      post-spike quiet Minor liveness probe (`earley` vs `mperm` separation)
//      (`lib/_mem/gc-policy-controller.inc`, `lib/_mem/generational-minor.inc`,
//      `lib/_mem/concurrent-immix-piggyback.inc`, `lib/_mem/major-immix-trigger.inc`).

module sticky_hot_cards_and_gcht_bitmap_smp {
  var stickyHits: int
  var stickyStreak: int
  var stickyLease: int
  var wbHotCached: bool
  var cardByteDirty: bool
  var localYoungEscaped: bool
  var evacTrackedActive: bool
  var cardHasYoungPtr: bool

  var gchtIsWeak: bool
  var gchtCardBitSet: bool
  var gchtPhase2Pending: bool
  var gchtHasYoungEntry: bool
  var gchtKeyMovedFlag: bool

  var largeDenseMature: bool
  var majorConfirmedBackoff: int
  var quietMinorStreak: int

  var stickyMissedYoungUafBug: bool
  var stickyLocalNurseryUafBug: bool
  var stickyEvacBypassBug: bool
  var gchtMissedKeyMovedOrWeakBug: bool
  var policyDenseCopyOrSpikeLeakBug: bool

  action init = all {
    stickyHits' = 0,
    stickyStreak' = 0,
    stickyLease' = 0,
    wbHotCached' = false,
    cardByteDirty' = false,
    localYoungEscaped' = false,
    evacTrackedActive' = false,
    cardHasYoungPtr' = false,
    gchtIsWeak' = false,
    gchtCardBitSet' = false,
    gchtPhase2Pending' = false,
    gchtHasYoungEntry' = false,
    gchtKeyMovedFlag' = false,
    largeDenseMature' = false,
    majorConfirmedBackoff' = 0,
    quietMinorStreak' = 0,
    stickyMissedYoungUafBug' = false,
    stickyLocalNurseryUafBug' = false,
    stickyEvacBypassBug' = false,
    gchtMissedKeyMovedOrWeakBug' = false,
    policyDenseCopyOrSpikeLeakBug' = false,
  }

  // Mature->mature scheduler BTQ write hits a clean mature card; on reaching
  // threshold 4 (when evacTrackedActive is false), promotes to dirty + cached
  // and sets localYoungEscaped = true on SMP before populating wbHotCached.
  action btqMatureToMatureHit = all {
    not(wbHotCached),
    not(evacTrackedActive),
    val nextHits = if (stickyHits < 4) stickyHits + 1 else 4
    val promote = (nextHits >= 4)
    all {
      stickyHits' = nextHits,
      wbHotCached' = promote,
      cardByteDirty' = (cardByteDirty or promote),
      localYoungEscaped' = (localYoungEscaped or promote),
      stickyStreak' = stickyStreak,
      stickyLease' = stickyLease,
      evacTrackedActive' = evacTrackedActive,
      cardHasYoungPtr' = cardHasYoungPtr,
      gchtIsWeak' = gchtIsWeak,
      gchtCardBitSet' = gchtCardBitSet,
      gchtPhase2Pending' = gchtPhase2Pending,
      gchtHasYoungEntry' = gchtHasYoungEntry,
      gchtKeyMovedFlag' = gchtKeyMovedFlag,
      largeDenseMature' = largeDenseMature,
      majorConfirmedBackoff' = majorConfirmedBackoff,
      quietMinorStreak' = quietMinorStreak,
      stickyMissedYoungUafBug' = stickyMissedYoungUafBug,
      stickyLocalNurseryUafBug' = stickyLocalNurseryUafBug,
      stickyEvacBypassBug' = stickyEvacBypassBug,
      gchtMissedKeyMovedOrWeakBug' = gchtMissedKeyMovedOrWeakBug,
      policyDenseCopyOrSpikeLeakBug' = policyDenseCopyOrSpikeLeakBug,
    }
  }

  // Mutator subsequently stores a young pointer into the sticky-cached mature card:
  // elides the slow trap via wbHotCached, relying on cardByteDirty && localYoungEscaped!
  action storeYoungIntoMatureCard = all {
    not(cardHasYoungPtr),
    cardHasYoungPtr' = true,
    cardByteDirty' = if (wbHotCached) cardByteDirty else true,
    localYoungEscaped' = if (wbHotCached) localYoungEscaped else true,
    stickyLocalNurseryUafBug' = (stickyLocalNurseryUafBug or (wbHotCached and not(localYoungEscaped))),
    stickyHits' = if (wbHotCached) stickyHits else 4,
    stickyStreak' = stickyStreak,
    stickyLease' = stickyLease,
    wbHotCached' = wbHotCached,
    evacTrackedActive' = evacTrackedActive,
    gchtIsWeak' = gchtIsWeak,
    gchtCardBitSet' = gchtCardBitSet,
    gchtPhase2Pending' = gchtPhase2Pending,
    gchtHasYoungEntry' = gchtHasYoungEntry,
    gchtKeyMovedFlag' = gchtKeyMovedFlag,
    largeDenseMature' = largeDenseMature,
    majorConfirmedBackoff' = majorConfirmedBackoff,
    quietMinorStreak' = quietMinorStreak,
    stickyMissedYoungUafBug' = stickyMissedYoungUafBug,
    stickyEvacBypassBug' = stickyEvacBypassBug,
    gchtMissedKeyMovedOrWeakBug' = gchtMissedKeyMovedOrWeakBug,
    policyDenseCopyOrSpikeLeakBug' = policyDenseCopyOrSpikeLeakBug,
  }

  // Arming EVAC_TRACKED cohort flushes wb_card_cache_ and wb_hot_cards_ across all cores.
  action armEvacTrackedCohort = all {
    not(evacTrackedActive),
    evacTrackedActive' = true,
    wbHotCached' = false,
    stickyHits' = stickyHits,
    stickyStreak' = stickyStreak,
    stickyLease' = stickyLease,
    cardByteDirty' = cardByteDirty,
    localYoungEscaped' = localYoungEscaped,
    cardHasYoungPtr' = cardHasYoungPtr,
    gchtIsWeak' = gchtIsWeak,
    gchtCardBitSet' = gchtCardBitSet,
    gchtPhase2Pending' = gchtPhase2Pending,
    gchtHasYoungEntry' = gchtHasYoungEntry,
    gchtKeyMovedFlag' = gchtKeyMovedFlag,
    largeDenseMature' = largeDenseMature,
    majorConfirmedBackoff' = majorConfirmedBackoff,
    quietMinorStreak' = quietMinorStreak,
    stickyMissedYoungUafBug' = stickyMissedYoungUafBug,
    stickyLocalNurseryUafBug' = stickyLocalNurseryUafBug,
    stickyEvacBypassBug' = stickyEvacBypassBug,
    gchtMissedKeyMovedOrWeakBug' = gchtMissedKeyMovedOrWeakBug,
    policyDenseCopyOrSpikeLeakBug' = policyDenseCopyOrSpikeLeakBug,
  }

  // Insert young key/val into a large mature ___STILL ___sWEAK GC hash table (strong or weak).
  action gchtInsertYoungEntry(weakMode: bool): bool = all {
    not(gchtHasYoungEntry),
    not(gchtPhase2Pending),
    gchtIsWeak' = weakMode,
    gchtHasYoungEntry' = true,
    gchtCardBitSet' = true,
    gchtPhase2Pending' = false,
    gchtKeyMovedFlag' = false,
    stickyHits' = stickyHits,
    stickyStreak' = stickyStreak,
    stickyLease' = stickyLease,
    wbHotCached' = wbHotCached,
    cardByteDirty' = cardByteDirty,
    localYoungEscaped' = localYoungEscaped,
    evacTrackedActive' = evacTrackedActive,
    cardHasYoungPtr' = cardHasYoungPtr,
    largeDenseMature' = largeDenseMature,
    majorConfirmedBackoff' = majorConfirmedBackoff,
    quietMinorStreak' = quietMinorStreak,
    stickyMissedYoungUafBug' = stickyMissedYoungUafBug,
    stickyLocalNurseryUafBug' = stickyLocalNurseryUafBug,
    stickyEvacBypassBug' = stickyEvacBypassBug,
    gchtMissedKeyMovedOrWeakBug' = gchtMissedKeyMovedOrWeakBug,
    policyDenseCopyOrSpikeLeakBug' = policyDenseCopyOrSpikeLeakBug,
  }

  // Minor GC scans dirty cards, runs 1-pass strong or 2-phase weak GCHT card sweep,
  // and advances the Sticky Hot-Card streak/lease state machine.
  action runMinorGcCycle = all {
    val missedYoung = (cardHasYoungPtr and not(cardByteDirty))
    val gchtMissed = (gchtHasYoungEntry and not(gchtCardBitSet))
    val nextLease =
      if (stickyLease > 0) stickyLease - 1
      else if (stickyHits >= 4 and stickyStreak + 1 >= 3) 8
      else 0
    val nextStreak =
      if (stickyLease > 0) 0
      else if (stickyHits >= 4 and stickyStreak + 1 < 3) stickyStreak + 1
      else 0
    val pinned = (nextLease > 0)
    val nextQuiet = if (quietMinorStreak < 4) quietMinorStreak + 1 else 4
    all {
      stickyMissedYoungUafBug' = (stickyMissedYoungUafBug or missedYoung),
      gchtMissedKeyMovedOrWeakBug' = (gchtMissedKeyMovedOrWeakBug or gchtMissed),
      cardHasYoungPtr' = false,
      stickyHits' = 0,
      stickyStreak' = nextStreak,
      stickyLease' = nextLease,
      cardByteDirty' = pinned,
      wbHotCached' = (pinned and not(evacTrackedActive)),
      localYoungEscaped' = (pinned and not(evacTrackedActive)),
      evacTrackedActive' = false,
      gchtHasYoungEntry' = false,
      gchtCardBitSet' = false,
      gchtPhase2Pending' = false,
      gchtKeyMovedFlag' = gchtHasYoungEntry,
      gchtIsWeak' = gchtIsWeak,
      largeDenseMature' = largeDenseMature,
      majorConfirmedBackoff' = majorConfirmedBackoff,
      quietMinorStreak' = nextQuiet,
      stickyLocalNurseryUafBug' = stickyLocalNurseryUafBug,
      stickyEvacBypassBug' = stickyEvacBypassBug,
      policyDenseCopyOrSpikeLeakBug' = policyDenseCopyOrSpikeLeakBug,
    }
  }

  // Build large >= soft_cap mature heap (either immortal mperm graph or transient earley spike).
  action buildLargeMatureHeap = all {
    not(largeDenseMature),
    largeDenseMature' = true,
    majorConfirmedBackoff' = 0,
    quietMinorStreak' = 0,
    stickyHits' = stickyHits,
    stickyStreak' = stickyStreak,
    stickyLease' = stickyLease,
    wbHotCached' = wbHotCached,
    cardByteDirty' = cardByteDirty,
    localYoungEscaped' = localYoungEscaped,
    evacTrackedActive' = evacTrackedActive,
    cardHasYoungPtr' = cardHasYoungPtr,
    gchtIsWeak' = gchtIsWeak,
    gchtCardBitSet' = gchtCardBitSet,
    gchtPhase2Pending' = gchtPhase2Pending,
    gchtHasYoungEntry' = gchtHasYoungEntry,
    gchtKeyMovedFlag' = gchtKeyMovedFlag,
    stickyMissedYoungUafBug' = stickyMissedYoungUafBug,
    stickyLocalNurseryUafBug' = stickyLocalNurseryUafBug,
    stickyEvacBypassBug' = stickyEvacBypassBug,
    gchtMissedKeyMovedOrWeakBug' = gchtMissedKeyMovedOrWeakBug,
    policyDenseCopyOrSpikeLeakBug' = policyDenseCopyOrSpikeLeakBug,
  }

  // In-place Major Immix run: either reclaims dead spike (`spikeAlive == false`)
  // or confirms live dense graph (`spikeAlive == true`), incrementing majorConfirmedBackoff
  // so future quiet Minor cycles do not repeatedly re-probe mperm.
  action runInplaceMajorImmix(spikeAlive: bool): bool = all {
    largeDenseMature,
    (majorConfirmedBackoff == 0 or quietMinorStreak < 4 or not(spikeAlive)),
    largeDenseMature' = spikeAlive,
    majorConfirmedBackoff' = if (spikeAlive) 1 else 0,
    quietMinorStreak' = 0,
    stickyHits' = stickyHits,
    stickyStreak' = stickyStreak,
    stickyLease' = stickyLease,
    wbHotCached' = wbHotCached,
    cardByteDirty' = cardByteDirty,
    localYoungEscaped' = localYoungEscaped,
    evacTrackedActive' = evacTrackedActive,
    cardHasYoungPtr' = cardHasYoungPtr,
    gchtIsWeak' = gchtIsWeak,
    gchtCardBitSet' = gchtCardBitSet,
    gchtPhase2Pending' = gchtPhase2Pending,
    gchtHasYoungEntry' = gchtHasYoungEntry,
    gchtKeyMovedFlag' = gchtKeyMovedFlag,
    stickyMissedYoungUafBug' = stickyMissedYoungUafBug,
    stickyLocalNurseryUafBug' = stickyLocalNurseryUafBug,
    stickyEvacBypassBug' = stickyEvacBypassBug,
    gchtMissedKeyMovedOrWeakBug' = gchtMissedKeyMovedOrWeakBug,
    policyDenseCopyOrSpikeLeakBug' = policyDenseCopyOrSpikeLeakBug,
  }

  action step = any {
    btqMatureToMatureHit,
    storeYoungIntoMatureCard,
    armEvacTrackedCohort,
    gchtInsertYoungEntry(false),
    gchtInsertYoungEntry(true),
    runMinorGcCycle,
    buildLargeMatureHeap,
    runInplaceMajorImmix(true),
    runInplaceMajorImmix(false),
  }

  val invStickyCacheCoherent =
    wbHotCached implies (cardByteDirty and localYoungEscaped and not(evacTrackedActive))

  val invStickyLeaseDirty =
    (stickyLease > 0) implies cardByteDirty

  val invAll = and {
    invStickyCacheCoherent,
    invStickyLeaseDirty,
    not(stickyMissedYoungUafBug),
    not(stickyLocalNurseryUafBug),
    not(stickyEvacBypassBug),
    not(gchtMissedKeyMovedOrWeakBug),
    not(policyDenseCopyOrSpikeLeakBug),
  }

  run stickyPinAndUnpinLeaseTest =
    init
      .then(btqMatureToMatureHit)
      .then(btqMatureToMatureHit)
      .then(btqMatureToMatureHit)
      .then(btqMatureToMatureHit)
      .then(storeYoungIntoMatureCard)
      .then(runMinorGcCycle)
      .then(btqMatureToMatureHit)
      .then(btqMatureToMatureHit)
      .then(btqMatureToMatureHit)
      .then(btqMatureToMatureHit)
      .then(runMinorGcCycle)
      .then(btqMatureToMatureHit)
      .then(btqMatureToMatureHit)
      .then(btqMatureToMatureHit)
      .then(btqMatureToMatureHit)
      .then(runMinorGcCycle)
      .expect(stickyLease == 8 and wbHotCached and cardByteDirty and localYoungEscaped and invAll)
      .then(storeYoungIntoMatureCard)
      .then(runMinorGcCycle)
      .expect(stickyLease == 7 and wbHotCached and invAll)

  run stickyEvacTrackedInvalidatesCacheTest =
    init
      .then(btqMatureToMatureHit)
      .then(btqMatureToMatureHit)
      .then(btqMatureToMatureHit)
      .then(btqMatureToMatureHit)
      .expect(wbHotCached)
      .then(armEvacTrackedCohort)
      .expect(not(wbHotCached) and evacTrackedActive and invAll)

  run gchtStrongAndWeakCardSweepTest =
    init
      .then(gchtInsertYoungEntry(false))
      .then(runMinorGcCycle)
      .expect(gchtKeyMovedFlag and not(gchtCardBitSet) and invAll)
      .then(gchtInsertYoungEntry(true))
      .then(runMinorGcCycle)
      .expect(gchtKeyMovedFlag and not(gchtCardBitSet) and invAll)

  run earleyVsMpermSeparationTest =
    init
      .then(buildLargeMatureHeap)
      .then(runMinorGcCycle)
      .then(runMinorGcCycle)
      .then(runMinorGcCycle)
      .then(runMinorGcCycle)
      .expect(quietMinorStreak == 4 and majorConfirmedBackoff == 0)
      .then(runInplaceMajorImmix(false))
      .expect(not(largeDenseMature) and invAll)
      .then(buildLargeMatureHeap)
      .then(runInplaceMajorImmix(true))
      .expect(largeDenseMature and majorConfirmedBackoff == 1 and invAll)
}
