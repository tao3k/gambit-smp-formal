// -*- mode: Bluespec; -*-
// Adversarial Red-Team Quint Specification for SMP Zero-STW Local Nursery,
// PLAB Tail Claim Exclusivity, card_bytes_clean Coherence, Mature Wills,
// Local Continuation/Frame Preservation, and Executable-Will SATB Safety.

module plab_tail_and_zero_stw_unlock_smp {
  // === 1. 2-Core PLAB Tail Claim State ===
  // Section 0 starts as VIRGIN_EMPTY (gen=0, role=0, virgin=true) at the_msections->tail.
  var secGen: int
  var secRole: int
  var secVirgin: bool
  var secMetaInit: bool
  var core0OwnsSec: bool
  var core1OwnsSec: bool
  var lockHeldBy: int   // -1 = free, 0 = core0, 1 = core1
  var core0Pc: int      // 0=idle, 1=selected_under_lock, 2=unlocked_pending_init, 3=active_plab
  var core1Pc: int

  // === 2. card_bytes_clean Invariant State ===
  var cardByteDirty: bool
  var cardDirtyAny: bool
  var cardBytesClean: bool
  var fullSpanConverted: bool

  // === 3. Zero-STW Local Nursery (Mature Wills + Local Cont/Frame + SMP Sticky) ===
  var hasMatureWill: bool
  var hasYoungWillInLocal: bool
  var localYoungEscaped: bool
  var breakNextInLocal: bool
  var breakNextUpdated: bool
  var localHasContOrFrame: bool
  var stickyMatureHits: int
  var wbHotCached: bool
  var localFlipCount: int

  // === 4. Executable-Will SATB Read Barrier State ===
  var satbActive: bool
  var execWillInQueue: bool
  var execWillShaded: bool
  var execWillPopped: bool

  // === Safety & Liveness Bug Latches ===
  var plabDoubleClaimBug: bool
  var plabUninitMetaBug: bool
  var staleDirtyCardBug: bool
  var danglingWillBug: bool
  var danglingContFrameBug: bool
  var stickyPoisonBug: bool
  var lostExecWillBug: bool
  var steps: int

  action init = all {
    secGen' = 0,
    secRole' = 0,
    secVirgin' = true,
    secMetaInit' = false,
    core0OwnsSec' = false,
    core1OwnsSec' = false,
    lockHeldBy' = -1,
    core0Pc' = 0,
    core1Pc' = 0,
    cardByteDirty' = false,
    cardDirtyAny' = false,
    cardBytesClean' = true,
    fullSpanConverted' = false,
    hasMatureWill' = true,
    hasYoungWillInLocal' = false,
    localYoungEscaped' = false,
    breakNextInLocal' = false,
    breakNextUpdated' = true,
    localHasContOrFrame' = false,
    stickyMatureHits' = 0,
    wbHotCached' = false,
    localFlipCount' = 0,
    satbActive' = true,
    execWillInQueue' = true,
    execWillShaded' = false,
    execWillPopped' = false,
    plabDoubleClaimBug' = false,
    plabUninitMetaBug' = false,
    staleDirtyCardBug' = false,
    danglingWillBug' = false,
    danglingContFrameBug' = false,
    stickyPoisonBug' = false,
    lostExecWillBug' = false,
    steps' = 0,
  }

  // SAFE: Core claims tail section and initializes metadata + clears VIRGIN_EMPTY + sets role=9
  // strictly INSIDE ALLOC_MEM_LOCK before unlocking.
  action safePlabClaim(cid: int): bool = all {
    steps < 16,
    lockHeldBy == -1,
    if (cid == 0) core0Pc == 0 else core1Pc == 0,
    secGen == 0,
    secRole == 0,
    secVirgin,
    secGen' = 1,
    secMetaInit' = true,
    secVirgin' = false,
    secRole' = 9,
    core0OwnsSec' = if (cid == 0) true else core0OwnsSec,
    core1OwnsSec' = if (cid == 1) true else core1OwnsSec,
    core0Pc' = if (cid == 0) 3 else core0Pc,
    core1Pc' = if (cid == 1) 3 else core1Pc,
    plabDoubleClaimBug' = (plabDoubleClaimBug or (core0OwnsSec and cid == 1) or (core1OwnsSec and cid == 0)),
    plabUninitMetaBug' = plabUninitMetaBug,
    lockHeldBy' = -1,
    cardByteDirty' = cardByteDirty,
    cardDirtyAny' = cardDirtyAny,
    cardBytesClean' = cardBytesClean,
    fullSpanConverted' = fullSpanConverted,
    hasMatureWill' = hasMatureWill,
    hasYoungWillInLocal' = hasYoungWillInLocal,
    localYoungEscaped' = localYoungEscaped,
    breakNextInLocal' = breakNextInLocal,
    breakNextUpdated' = breakNextUpdated,
    localHasContOrFrame' = localHasContOrFrame,
    stickyMatureHits' = stickyMatureHits,
    wbHotCached' = wbHotCached,
    localFlipCount' = localFlipCount,
    satbActive' = satbActive,
    execWillInQueue' = execWillInQueue,
    execWillShaded' = execWillShaded,
    execWillPopped' = execWillPopped,
    staleDirtyCardBug' = staleDirtyCardBug,
    danglingWillBug' = danglingWillBug,
    danglingContFrameBug' = danglingContFrameBug,
    stickyPoisonBug' = stickyPoisonBug,
    lostExecWillBug' = lostExecWillBug,
    steps' = steps + 1,
  }

  // SAFE: Cold write barrier marks card dirty AND clears cardBytesClean = false.
  action safeColdBarrierDirtyCard = all {
    steps < 16,
    not(cardByteDirty),
    cardByteDirty' = true,
    cardDirtyAny' = true,
    cardBytesClean' = false,
    secGen' = secGen, secRole' = secRole, secVirgin' = secVirgin, secMetaInit' = secMetaInit,
    core0OwnsSec' = core0OwnsSec, core1OwnsSec' = core1OwnsSec, lockHeldBy' = lockHeldBy,
    core0Pc' = core0Pc, core1Pc' = core1Pc, fullSpanConverted' = fullSpanConverted,
    hasMatureWill' = hasMatureWill, hasYoungWillInLocal' = hasYoungWillInLocal,
    localYoungEscaped' = localYoungEscaped, breakNextInLocal' = breakNextInLocal,
    breakNextUpdated' = breakNextUpdated, localHasContOrFrame' = localHasContOrFrame,
    stickyMatureHits' = stickyMatureHits, wbHotCached' = wbHotCached, localFlipCount' = localFlipCount,
    satbActive' = satbActive, execWillInQueue' = execWillInQueue, execWillShaded' = execWillShaded,
    execWillPopped' = execWillPopped,
    plabDoubleClaimBug' = plabDoubleClaimBug, plabUninitMetaBug' = plabUninitMetaBug,
    staleDirtyCardBug' = staleDirtyCardBug, danglingWillBug' = danglingWillBug,
    danglingContFrameBug' = danglingContFrameBug, stickyPoisonBug' = stickyPoisonBug,
    lostExecWillBug' = lostExecWillBug, steps' = steps + 1,
  }

  // SAFE: Immix half->full conversion zeros card_bytes iff not(cardBytesClean).
  action safeImmixHalfToFullConvert = all {
    steps < 16,
    not(fullSpanConverted),
    val cleared = not(cardBytesClean)
    val leftoverDirty = cardByteDirty and not(cleared)
    all {
      fullSpanConverted' = true,
      cardByteDirty' = leftoverDirty,
      cardBytesClean' = true,
      staleDirtyCardBug' = (staleDirtyCardBug or leftoverDirty),
      cardDirtyAny' = cardDirtyAny,
      secGen' = secGen, secRole' = secRole, secVirgin' = secVirgin, secMetaInit' = secMetaInit,
      core0OwnsSec' = core0OwnsSec, core1OwnsSec' = core1OwnsSec, lockHeldBy' = lockHeldBy,
      core0Pc' = core0Pc, core1Pc' = core1Pc,
      hasMatureWill' = hasMatureWill, hasYoungWillInLocal' = hasYoungWillInLocal,
      localYoungEscaped' = localYoungEscaped, breakNextInLocal' = breakNextInLocal,
      breakNextUpdated' = breakNextUpdated, localHasContOrFrame' = localHasContOrFrame,
      stickyMatureHits' = stickyMatureHits, wbHotCached' = wbHotCached, localFlipCount' = localFlipCount,
      satbActive' = satbActive, execWillInQueue' = execWillInQueue, execWillShaded' = execWillShaded,
      execWillPopped' = execWillPopped,
      plabDoubleClaimBug' = plabDoubleClaimBug, plabUninitMetaBug' = plabUninitMetaBug,
      danglingWillBug' = danglingWillBug, danglingContFrameBug' = danglingContFrameBug,
      stickyPoisonBug' = stickyPoisonBug, lostExecWillBug' = lostExecWillBug, steps' = steps + 1,
    }
  }

  // SAFE: ___MAKEWILL allocates young will in local nursery -> sets localYoungEscaped = true.
  action safeMakeYoungWill = all {
    steps < 16,
    not(hasYoungWillInLocal),
    hasYoungWillInLocal' = true,
    localYoungEscaped' = true,
    hasMatureWill' = hasMatureWill,
    secGen' = secGen, secRole' = secRole, secVirgin' = secVirgin, secMetaInit' = secMetaInit,
    core0OwnsSec' = core0OwnsSec, core1OwnsSec' = core1OwnsSec, lockHeldBy' = lockHeldBy,
    core0Pc' = core0Pc, core1Pc' = core1Pc, cardByteDirty' = cardByteDirty, cardDirtyAny' = cardDirtyAny,
    cardBytesClean' = cardBytesClean, fullSpanConverted' = fullSpanConverted,
    breakNextInLocal' = breakNextInLocal, breakNextUpdated' = breakNextUpdated,
    localHasContOrFrame' = localHasContOrFrame, stickyMatureHits' = stickyMatureHits,
    wbHotCached' = wbHotCached, localFlipCount' = localFlipCount,
    satbActive' = satbActive, execWillInQueue' = execWillInQueue, execWillShaded' = execWillShaded,
    execWillPopped' = execWillPopped,
    plabDoubleClaimBug' = plabDoubleClaimBug, plabUninitMetaBug' = plabUninitMetaBug,
    staleDirtyCardBug' = staleDirtyCardBug, danglingWillBug' = danglingWillBug,
    danglingContFrameBug' = danglingContFrameBug, stickyPoisonBug' = stickyPoisonBug,
    lostExecWillBug' = lostExecWillBug, steps' = steps + 1,
  }

  // SAFE: Capture pure-local SRFI-226 continuation/frame into local nursery.
  action captureLocalContFrame = all {
    steps < 16,
    not(localHasContOrFrame),
    localHasContOrFrame' = true,
    breakNextInLocal' = true,
    breakNextUpdated' = false,
    secGen' = secGen, secRole' = secRole, secVirgin' = secVirgin, secMetaInit' = secMetaInit,
    core0OwnsSec' = core0OwnsSec, core1OwnsSec' = core1OwnsSec, lockHeldBy' = lockHeldBy,
    core0Pc' = core0Pc, core1Pc' = core1Pc, cardByteDirty' = cardByteDirty, cardDirtyAny' = cardDirtyAny,
    cardBytesClean' = cardBytesClean, fullSpanConverted' = fullSpanConverted,
    hasMatureWill' = hasMatureWill, hasYoungWillInLocal' = hasYoungWillInLocal,
    localYoungEscaped' = localYoungEscaped, stickyMatureHits' = stickyMatureHits,
    wbHotCached' = wbHotCached, localFlipCount' = localFlipCount,
    satbActive' = satbActive, execWillInQueue' = execWillInQueue, execWillShaded' = execWillShaded,
    execWillPopped' = execWillPopped,
    plabDoubleClaimBug' = plabDoubleClaimBug, plabUninitMetaBug' = plabUninitMetaBug,
    staleDirtyCardBug' = staleDirtyCardBug, danglingWillBug' = danglingWillBug,
    danglingContFrameBug' = danglingContFrameBug, stickyPoisonBug' = stickyPoisonBug,
    lostExecWillBug' = lostExecWillBug, steps' = steps + 1,
  }

  // SAFE: SMP mature->mature sticky hit NEVER poisons localYoungEscaped 0 -> 1.
  action safeSmpStickyMatureHit = all {
    steps < 16,
    stickyMatureHits < 4,
    val nextHits = stickyMatureHits + 1
    val canCache = (nextHits >= 4) and localYoungEscaped
    all {
      stickyMatureHits' = nextHits,
      wbHotCached' = (wbHotCached or canCache),
      localYoungEscaped' = localYoungEscaped,
      stickyPoisonBug' = stickyPoisonBug,
      secGen' = secGen, secRole' = secRole, secVirgin' = secVirgin, secMetaInit' = secMetaInit,
      core0OwnsSec' = core0OwnsSec, core1OwnsSec' = core1OwnsSec, lockHeldBy' = lockHeldBy,
      core0Pc' = core0Pc, core1Pc' = core1Pc, cardByteDirty' = cardByteDirty, cardDirtyAny' = cardDirtyAny,
      cardBytesClean' = cardBytesClean, fullSpanConverted' = fullSpanConverted,
      hasMatureWill' = hasMatureWill, hasYoungWillInLocal' = hasYoungWillInLocal,
      breakNextInLocal' = breakNextInLocal, breakNextUpdated' = breakNextUpdated,
      localHasContOrFrame' = localHasContOrFrame, localFlipCount' = localFlipCount,
      satbActive' = satbActive, execWillInQueue' = execWillInQueue, execWillShaded' = execWillShaded,
      execWillPopped' = execWillPopped,
      plabDoubleClaimBug' = plabDoubleClaimBug, plabUninitMetaBug' = plabUninitMetaBug,
      staleDirtyCardBug' = staleDirtyCardBug, danglingWillBug' = danglingWillBug,
      danglingContFrameBug' = danglingContFrameBug, lostExecWillBug' = lostExecWillBug, steps' = steps + 1,
    }
  }

  // SAFE: Zero-STW Local Nursery flip succeeds even with hasMatureWill == true and
  // localHasContOrFrame == true (updates breakNextInLocal via local_nursery_copy_slot!).
  action safeLocalNurseryFlip = all {
    steps < 16,
    not(localYoungEscaped),
    not(hasYoungWillInLocal),
    localFlipCount' = localFlipCount + 1,
    breakNextUpdated' = true,
    localYoungEscaped' = false, // stays eligible!
    danglingWillBug' = (danglingWillBug or hasYoungWillInLocal),
    danglingContFrameBug' = danglingContFrameBug,
    secGen' = secGen, secRole' = secRole, secVirgin' = secVirgin, secMetaInit' = secMetaInit,
    core0OwnsSec' = core0OwnsSec, core1OwnsSec' = core1OwnsSec, lockHeldBy' = lockHeldBy,
    core0Pc' = core0Pc, core1Pc' = core1Pc, cardByteDirty' = cardByteDirty, cardDirtyAny' = cardDirtyAny,
    cardBytesClean' = cardBytesClean, fullSpanConverted' = fullSpanConverted,
    hasMatureWill' = hasMatureWill, hasYoungWillInLocal' = hasYoungWillInLocal,
    breakNextInLocal' = breakNextInLocal, localHasContOrFrame' = localHasContOrFrame,
    stickyMatureHits' = stickyMatureHits, wbHotCached' = wbHotCached,
    satbActive' = satbActive, execWillInQueue' = execWillInQueue, execWillShaded' = execWillShaded,
    execWillPopped' = execWillPopped,
    plabDoubleClaimBug' = plabDoubleClaimBug, plabUninitMetaBug' = plabUninitMetaBug,
    staleDirtyCardBug' = staleDirtyCardBug, stickyPoisonBug' = stickyPoisonBug,
    lostExecWillBug' = lostExecWillBug, steps' = steps + 1,
  }

  // SAFE: ##gc-get-executable-will! pops will and calls SATB barrier when satbActive.
  action safePopExecWill = all {
    steps < 16,
    execWillInQueue,
    execWillInQueue' = false,
    execWillPopped' = true,
    execWillShaded' = if (satbActive) true else execWillShaded,
    lostExecWillBug' = lostExecWillBug,
    satbActive' = satbActive,
    secGen' = secGen, secRole' = secRole, secVirgin' = secVirgin, secMetaInit' = secMetaInit,
    core0OwnsSec' = core0OwnsSec, core1OwnsSec' = core1OwnsSec, lockHeldBy' = lockHeldBy,
    core0Pc' = core0Pc, core1Pc' = core1Pc, cardByteDirty' = cardByteDirty, cardDirtyAny' = cardDirtyAny,
    cardBytesClean' = cardBytesClean, fullSpanConverted' = fullSpanConverted,
    hasMatureWill' = hasMatureWill, hasYoungWillInLocal' = hasYoungWillInLocal,
    localYoungEscaped' = localYoungEscaped, breakNextInLocal' = breakNextInLocal,
    breakNextUpdated' = breakNextUpdated, localHasContOrFrame' = localHasContOrFrame,
    stickyMatureHits' = stickyMatureHits, wbHotCached' = wbHotCached, localFlipCount' = localFlipCount,
    plabDoubleClaimBug' = plabDoubleClaimBug, plabUninitMetaBug' = plabUninitMetaBug,
    staleDirtyCardBug' = staleDirtyCardBug, danglingWillBug' = danglingWillBug,
    danglingContFrameBug' = danglingContFrameBug, stickyPoisonBug' = stickyPoisonBug, steps' = steps + 1,
  }

  action stepSafe = any {
    nondet cid = oneOf(Set(0, 1))
    safePlabClaim(cid),
    safeColdBarrierDirtyCard,
    safeImmixHalfToFullConvert,
    safeMakeYoungWill,
    captureLocalContFrame,
    safeSmpStickyMatureHit,
    safeLocalNurseryFlip,
    safePopExecWill,
  }

  // === ADVERSARIAL MUTANTS (each reproduces one exact production bug!) ===

  // MUTANT 1: Bug #1 — unlocks ALLOC_MEM_LOCK before marking secRole=9 / clearing secVirgin.
  action mutPlabSelectThenUnlock(cid: int): bool = all {
    steps < 16,
    if (cid == 0) core0Pc == 0 else core1Pc == 0,
    secGen == 0, secRole == 0, secVirgin,
    core0Pc' = if (cid == 0) 2 else core0Pc,
    core1Pc' = if (cid == 1) 2 else core1Pc,
    core0OwnsSec' = if (cid == 0) true else core0OwnsSec,
    core1OwnsSec' = if (cid == 1) true else core1OwnsSec,
    plabDoubleClaimBug' = (plabDoubleClaimBug or (core0OwnsSec and cid == 1) or (core1OwnsSec and cid == 0)),
    // secGen/secRole/secVirgin NOT updated under lock!
    secGen' = secGen, secRole' = secRole, secVirgin' = secVirgin, secMetaInit' = secMetaInit,
    lockHeldBy' = -1,
    cardByteDirty' = cardByteDirty, cardDirtyAny' = cardDirtyAny, cardBytesClean' = cardBytesClean,
    fullSpanConverted' = fullSpanConverted, hasMatureWill' = hasMatureWill,
    hasYoungWillInLocal' = hasYoungWillInLocal, localYoungEscaped' = localYoungEscaped,
    breakNextInLocal' = breakNextInLocal, breakNextUpdated' = breakNextUpdated,
    localHasContOrFrame' = localHasContOrFrame, stickyMatureHits' = stickyMatureHits,
    wbHotCached' = wbHotCached, localFlipCount' = localFlipCount,
    satbActive' = satbActive, execWillInQueue' = execWillInQueue, execWillShaded' = execWillShaded,
    execWillPopped' = execWillPopped,
    plabUninitMetaBug' = plabUninitMetaBug, staleDirtyCardBug' = staleDirtyCardBug,
    danglingWillBug' = danglingWillBug, danglingContFrameBug' = danglingContFrameBug,
    stickyPoisonBug' = stickyPoisonBug, lostExecWillBug' = lostExecWillBug, steps' = steps + 1,
  }

  // MUTANT 2: Bug #2 — cold barrier sets cardByteDirty without clearing cardBytesClean.
  action mutColdBarrierKeepClean = all {
    steps < 16,
    not(cardByteDirty),
    cardByteDirty' = true,
    cardDirtyAny' = true,
    cardBytesClean' = cardBytesClean, // BUG: stays true!
    secGen' = secGen, secRole' = secRole, secVirgin' = secVirgin, secMetaInit' = secMetaInit,
    core0OwnsSec' = core0OwnsSec, core1OwnsSec' = core1OwnsSec, lockHeldBy' = lockHeldBy,
    core0Pc' = core0Pc, core1Pc' = core1Pc, fullSpanConverted' = fullSpanConverted,
    hasMatureWill' = hasMatureWill, hasYoungWillInLocal' = hasYoungWillInLocal,
    localYoungEscaped' = localYoungEscaped, breakNextInLocal' = breakNextInLocal,
    breakNextUpdated' = breakNextUpdated, localHasContOrFrame' = localHasContOrFrame,
    stickyMatureHits' = stickyMatureHits, wbHotCached' = wbHotCached, localFlipCount' = localFlipCount,
    satbActive' = satbActive, execWillInQueue' = execWillInQueue, execWillShaded' = execWillShaded,
    execWillPopped' = execWillPopped,
    plabDoubleClaimBug' = plabDoubleClaimBug, plabUninitMetaBug' = plabUninitMetaBug,
    staleDirtyCardBug' = staleDirtyCardBug, danglingWillBug' = danglingWillBug,
    danglingContFrameBug' = danglingContFrameBug, stickyPoisonBug' = stickyPoisonBug,
    lostExecWillBug' = lostExecWillBug, steps' = steps + 1,
  }

  // MUTANT 3: Bug #4 — ##gc-get-executable-will! skips SATB barrier under active SATB.
  action mutPopExecWillSkipSatb = all {
    steps < 16,
    execWillInQueue,
    execWillInQueue' = false,
    execWillPopped' = true,
    execWillShaded' = execWillShaded, // BUG: not shaded!
    lostExecWillBug' = (lostExecWillBug or (satbActive and not(execWillShaded))),
    satbActive' = satbActive,
    secGen' = secGen, secRole' = secRole, secVirgin' = secVirgin, secMetaInit' = secMetaInit,
    core0OwnsSec' = core0OwnsSec, core1OwnsSec' = core1OwnsSec, lockHeldBy' = lockHeldBy,
    core0Pc' = core0Pc, core1Pc' = core1Pc, cardByteDirty' = cardByteDirty, cardDirtyAny' = cardDirtyAny,
    cardBytesClean' = cardBytesClean, fullSpanConverted' = fullSpanConverted,
    hasMatureWill' = hasMatureWill, hasYoungWillInLocal' = hasYoungWillInLocal,
    localYoungEscaped' = localYoungEscaped, breakNextInLocal' = breakNextInLocal,
    breakNextUpdated' = breakNextUpdated, localHasContOrFrame' = localHasContOrFrame,
    stickyMatureHits' = stickyMatureHits, wbHotCached' = wbHotCached, localFlipCount' = localFlipCount,
    plabDoubleClaimBug' = plabDoubleClaimBug, plabUninitMetaBug' = plabUninitMetaBug,
    staleDirtyCardBug' = staleDirtyCardBug, danglingWillBug' = danglingWillBug,
    danglingContFrameBug' = danglingContFrameBug, stickyPoisonBug' = stickyPoisonBug, steps' = steps + 1,
  }

  // MUTANT 4: Local flip allows breakNextInLocal without copying/updating break-frame slot.
  action mutLocalFlipSkipBreakNext = all {
    steps < 16,
    not(localYoungEscaped),
    not(hasYoungWillInLocal),
    breakNextInLocal,
    danglingContFrameBug' = true,
    localFlipCount' = localFlipCount + 1,
    secGen' = secGen, secRole' = secRole, secVirgin' = secVirgin, secMetaInit' = secMetaInit,
    core0OwnsSec' = core0OwnsSec, core1OwnsSec' = core1OwnsSec, lockHeldBy' = lockHeldBy,
    core0Pc' = core0Pc, core1Pc' = core1Pc, cardByteDirty' = cardByteDirty, cardDirtyAny' = cardDirtyAny,
    cardBytesClean' = cardBytesClean, fullSpanConverted' = fullSpanConverted,
    hasMatureWill' = hasMatureWill, hasYoungWillInLocal' = hasYoungWillInLocal,
    localYoungEscaped' = localYoungEscaped, breakNextInLocal' = breakNextInLocal,
    breakNextUpdated' = breakNextUpdated, localHasContOrFrame' = localHasContOrFrame,
    stickyMatureHits' = stickyMatureHits, wbHotCached' = wbHotCached,
    satbActive' = satbActive, execWillInQueue' = execWillInQueue, execWillShaded' = execWillShaded,
    execWillPopped' = execWillPopped,
    plabDoubleClaimBug' = plabDoubleClaimBug, plabUninitMetaBug' = plabUninitMetaBug,
    staleDirtyCardBug' = staleDirtyCardBug, danglingWillBug' = danglingWillBug,
    stickyPoisonBug' = stickyPoisonBug, lostExecWillBug' = lostExecWillBug, steps' = steps + 1,
  }

  // MUTANT 5: SMP sticky hot-card poisons localYoungEscaped 0 -> 1 on mature->mature hits.
  action mutSmpStickyPoison = all {
    steps < 16,
    stickyMatureHits < 4,
    not(localYoungEscaped),
    val nextHits = stickyMatureHits + 1
    val poison = (nextHits >= 4)
    all {
      stickyMatureHits' = nextHits,
      localYoungEscaped' = (localYoungEscaped or poison),
      wbHotCached' = (wbHotCached or poison),
      stickyPoisonBug' = (stickyPoisonBug or poison),
      secGen' = secGen, secRole' = secRole, secVirgin' = secVirgin, secMetaInit' = secMetaInit,
      core0OwnsSec' = core0OwnsSec, core1OwnsSec' = core1OwnsSec, lockHeldBy' = lockHeldBy,
      core0Pc' = core0Pc, core1Pc' = core1Pc, cardByteDirty' = cardByteDirty, cardDirtyAny' = cardDirtyAny,
      cardBytesClean' = cardBytesClean, fullSpanConverted' = fullSpanConverted,
      hasMatureWill' = hasMatureWill, hasYoungWillInLocal' = hasYoungWillInLocal,
      breakNextInLocal' = breakNextInLocal, breakNextUpdated' = breakNextUpdated,
      localHasContOrFrame' = localHasContOrFrame, localFlipCount' = localFlipCount,
      satbActive' = satbActive, execWillInQueue' = execWillInQueue, execWillShaded' = execWillShaded,
      execWillPopped' = execWillPopped,
      plabDoubleClaimBug' = plabDoubleClaimBug, plabUninitMetaBug' = plabUninitMetaBug,
      staleDirtyCardBug' = staleDirtyCardBug, danglingWillBug' = danglingWillBug,
      danglingContFrameBug' = danglingContFrameBug, lostExecWillBug' = lostExecWillBug, steps' = steps + 1,
    }
  }

  action stepMutPlab = any {
    nondet cid = oneOf(Set(0, 1))
    mutPlabSelectThenUnlock(cid),
    stepSafe,
  }
  action stepMutCardClean = any { mutColdBarrierKeepClean, stepSafe }
  action stepMutExecWillSatb = any { mutPopExecWillSkipSatb, stepSafe }
  action stepMutBreakNext = any { mutLocalFlipSkipBreakNext, stepSafe }
  action stepMutStickyPoison = any { mutSmpStickyPoison, stepSafe }

  // === Core Safety Invariants ===
  val invPlabExclusive = not(plabDoubleClaimBug) and not(core0OwnsSec and core1OwnsSec)
  val invPlabMetaBeforeRole = (secRole == 9) implies (secGen == 1 and not(secVirgin) and secMetaInit)
  val invCardBytesCleanExact = cardBytesClean implies not(cardByteDirty)
  val invNoStaleDirtyCard = not(staleDirtyCardBug)
  val invNoDanglingWill = not(danglingWillBug)
  val invNoDanglingContFrame = not(danglingContFrameBug)
  val invStickyNoSmpPoison = not(stickyPoisonBug) and (wbHotCached implies localYoungEscaped)
  val invNoLostExecWill = not(lostExecWillBug) and ((execWillPopped and satbActive) implies execWillShaded)

  val invAllSafe = and {
    invPlabExclusive,
    invPlabMetaBeforeRole,
    invCardBytesCleanExact,
    invNoStaleDirtyCard,
    invNoDanglingWill,
    invNoDanglingContFrame,
    invStickyNoSmpPoison,
    invNoLostExecWill,
  }
}
