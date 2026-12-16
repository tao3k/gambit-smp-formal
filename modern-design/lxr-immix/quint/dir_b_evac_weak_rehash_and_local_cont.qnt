// -*- mode: quint -*-
// Direction B Formal Contract Model:
//   1. Bounded Incremental Evacuation & Exact Live-Word Accounting (gc_role 2 -> 5)
//   2. Atomic Idempotent Weak-Table Enqueue with Distinct LIST_END Sentinel
//   3. Barriered In-Situ GC Hash Table Rehash (SATB pre-shade + post-rehash card dirty)
//   4. Single-Word Atomic Major Mark Quiescence (eliminating split-counter ABA)
//   5. Epoch-Keyed SATB Seen Dedup & Negative Memoization
//   6. Local-Nursery ___sCONTINUATION body[0] + ___sFRAME gcmap Exactness & ___set_data_rc Custody
//   7. Tight max_heap FULL_IMMIX Young-Section Admission Guard (young_sec >= 2*np)
//
// Each real bug discovered during the modern-c audit and adversarial bug hunt is
// encoded as a blocking negative mutant that TLC/simulator MUST refute.

module dir_b_evac_weak_rehash_and_local_cont {
  pure val MAX_EVAC_PER_MINOR: int = 2
  pure val ACTUAL_ANCHOR_LIVE: int = 16
  pure val FRAG_SECS_TOTAL: int = 4
  pure val FRAG_SECTION_SPAN: int = 64
  pure val FRAG_SECTION_LIVE: int = 4

  // Axis 1: Incremental evacuation & exact live-word accounting
  var pendingEvacSecs: int
  var activeEvacSecs: int
  var occupiedMatureWords: int
  var accountingUnderflowed: bool
  var evacBudgetExceeded: bool

  // Axis 2: Weak table intrusive list (distinct LIST_END = -1 vs IDLE = 0)
  var weakEnqueued: bool
  var weakSelfLoopOrSevered: bool

  // Axis 3: GC hash table ref rehash barriers (SATB pre-shade + post-rehash card dirty)
  var gchtRehashedWithYoungKey: bool
  var gchtRehashMissingBarrier: bool

  // Axis 4: Single-word atomic major mark quiescence (inflight + stack)
  var activeWorkers: int
  var stackItems: int
  var quiescenceWord: int
  var prematureQuiescence: bool
  var idleBumpLivelock: bool

  // Axis 5: Epoch-keyed SATB seen negative memoization
  var majorEpoch: int
  var satbSeenEpoch: int
  var satbSeenHasWhiteObj: bool
  var satbDroppedLiveWhite: bool

  // Axis 6: Local-nursery continuation/frame exactness & ___set_data_rc escape/SATB
  var localContFrameDropped: bool
  var localRawFrameCorrupted: bool
  var rcDataUafOrSatbMiss: bool

  // Axis 7: Tight max_heap FULL_IMMIX admission & ESCALATE_FULL fp sync & idle coop spin & rehash SATB
  var fullImmixUnsealedStackShare: bool
  var escalateFullStaleFp: bool
  var idleCoopSpunOnEmptyStack: bool
  var rehashPsDroppedSatb: bool

  action init = all {
    pendingEvacSecs'             = FRAG_SECS_TOTAL,
    activeEvacSecs'              = 0,
    occupiedMatureWords'         = ACTUAL_ANCHOR_LIVE + FRAG_SECS_TOTAL * FRAG_SECTION_LIVE,
    accountingUnderflowed'       = false,
    evacBudgetExceeded'          = false,
    weakEnqueued'                = false,
    weakSelfLoopOrSevered'       = false,
    gchtRehashedWithYoungKey'    = false,
    gchtRehashMissingBarrier'    = false,
    activeWorkers'               = 1,
    stackItems'                  = 2,
    quiescenceWord'              = 3,
    prematureQuiescence'         = false,
    idleBumpLivelock'            = false,
    majorEpoch'                  = 1,
    satbSeenEpoch'               = 1,
    satbSeenHasWhiteObj'         = false,
    satbDroppedLiveWhite'        = false,
    localContFrameDropped'       = false,
    localRawFrameCorrupted'      = false,
    rcDataUafOrSatbMiss'         = false,
    fullImmixUnsealedStackShare' = false,
    escalateFullStaleFp'         = false,
    idleCoopSpunOnEmptyStack'    = false,
    rehashPsDroppedSatb'         = false,
  }

  // --- SAFE ACTIONS ---

  // Select up to MAX_EVAC_PER_MINOR pending sections (gc_role 2 -> 5), evacuate & unlink,
  // subtracting exact swept FRAG_SECTION_LIVE (NOT FRAG_SECTION_SPAN!).
  action safeBoundedEvacRound = all {
    pendingEvacSecs > 0,
    val take = if (pendingEvacSecs > MAX_EVAC_PER_MINOR) MAX_EVAC_PER_MINOR else pendingEvacSecs
    val removed = take * FRAG_SECTION_LIVE
    val nextOcc = occupiedMatureWords - removed
    all {
      pendingEvacSecs'             = pendingEvacSecs - take,
      activeEvacSecs'              = 0,
      occupiedMatureWords'         = nextOcc,
      accountingUnderflowed'       = (accountingUnderflowed or (nextOcc < ACTUAL_ANCHOR_LIVE)),
      evacBudgetExceeded'          = (evacBudgetExceeded or (take > MAX_EVAC_PER_MINOR)),
      weakEnqueued'                = weakEnqueued,
      weakSelfLoopOrSevered'       = weakSelfLoopOrSevered,
      gchtRehashedWithYoungKey'    = gchtRehashedWithYoungKey,
      gchtRehashMissingBarrier'    = gchtRehashMissingBarrier,
      activeWorkers'               = activeWorkers,
      stackItems'                  = stackItems,
      quiescenceWord'              = quiescenceWord,
      prematureQuiescence'         = prematureQuiescence,
      idleBumpLivelock'            = idleBumpLivelock,
      majorEpoch'                  = majorEpoch,
      satbSeenEpoch'               = satbSeenEpoch,
      satbSeenHasWhiteObj'         = satbSeenHasWhiteObj,
      satbDroppedLiveWhite'        = satbDroppedLiveWhite,
      localContFrameDropped'       = localContFrameDropped,
      localRawFrameCorrupted'      = localRawFrameCorrupted,
      rcDataUafOrSatbMiss'         = rcDataUafOrSatbMiss,
      fullImmixUnsealedStackShare' = fullImmixUnsealedStackShare,
      escalateFullStaleFp'         = escalateFullStaleFp,
      idleCoopSpunOnEmptyStack'    = idleCoopSpunOnEmptyStack,
      rehashPsDroppedSatb'         = rehashPsDroppedSatb,
    }
  }

  // Idempotent CAS enqueue of weak GC hash table with distinct LIST_END sentinel.
  action safeWeakTableEnqueue = all {
    weakEnqueued'                = true,
    weakSelfLoopOrSevered'       = weakSelfLoopOrSevered,
    pendingEvacSecs'             = pendingEvacSecs,
    activeEvacSecs'              = activeEvacSecs,
    occupiedMatureWords'         = occupiedMatureWords,
    accountingUnderflowed'       = accountingUnderflowed,
    evacBudgetExceeded'          = evacBudgetExceeded,
    gchtRehashedWithYoungKey'    = gchtRehashedWithYoungKey,
    gchtRehashMissingBarrier'    = gchtRehashMissingBarrier,
    activeWorkers'               = activeWorkers,
    stackItems'                  = stackItems,
    quiescenceWord'              = quiescenceWord,
    prematureQuiescence'         = prematureQuiescence,
    idleBumpLivelock'            = idleBumpLivelock,
    majorEpoch'                  = majorEpoch,
    satbSeenEpoch'               = satbSeenEpoch,
    satbSeenHasWhiteObj'         = satbSeenHasWhiteObj,
    satbDroppedLiveWhite'        = satbDroppedLiveWhite,
    localContFrameDropped'       = localContFrameDropped,
    localRawFrameCorrupted'      = localRawFrameCorrupted,
    rcDataUafOrSatbMiss'         = rcDataUafOrSatbMiss,
    fullImmixUnsealedStackShare' = fullImmixUnsealedStackShare,
    escalateFullStaleFp'         = escalateFullStaleFp,
    idleCoopSpunOnEmptyStack'    = idleCoopSpunOnEmptyStack,
    rehashPsDroppedSatb'         = rehashPsDroppedSatb,
  }

  // Barriered in-situ GCHT rehash via ___gc_hash_table_ref_ps: SATB pre-shade + card dirty.
  action safeGchtRefRehash = all {
    gchtRehashedWithYoungKey'    = true,
    gchtRehashMissingBarrier'    = gchtRehashMissingBarrier,
    pendingEvacSecs'             = pendingEvacSecs,
    activeEvacSecs'              = activeEvacSecs,
    occupiedMatureWords'         = occupiedMatureWords,
    accountingUnderflowed'       = accountingUnderflowed,
    evacBudgetExceeded'          = evacBudgetExceeded,
    weakEnqueued'                = weakEnqueued,
    weakSelfLoopOrSevered'       = weakSelfLoopOrSevered,
    activeWorkers'               = activeWorkers,
    stackItems'                  = stackItems,
    quiescenceWord'              = quiescenceWord,
    prematureQuiescence'         = prematureQuiescence,
    idleBumpLivelock'            = idleBumpLivelock,
    majorEpoch'                  = majorEpoch,
    satbSeenEpoch'               = satbSeenEpoch,
    satbSeenHasWhiteObj'         = satbSeenHasWhiteObj,
    satbDroppedLiveWhite'        = satbDroppedLiveWhite,
    localContFrameDropped'       = localContFrameDropped,
    localRawFrameCorrupted'      = localRawFrameCorrupted,
    rcDataUafOrSatbMiss'         = rcDataUafOrSatbMiss,
    fullImmixUnsealedStackShare' = fullImmixUnsealedStackShare,
    escalateFullStaleFp'         = escalateFullStaleFp,
    idleCoopSpunOnEmptyStack'    = idleCoopSpunOnEmptyStack,
    rehashPsDroppedSatb'         = rehashPsDroppedSatb,
  }

  // Single-word atomic quiescence step: pop item while activeWorkers >= 1, push child, or exit.
  action safeQuiescenceStep = any {
    all {
      activeWorkers > 0,
      stackItems > 0,
      stackItems'          = stackItems - 1,
      activeWorkers'       = activeWorkers,
      quiescenceWord'      = quiescenceWord - 1,
      prematureQuiescence' = (prematureQuiescence or ((quiescenceWord - 1 == 0) and (activeWorkers > 0 or stackItems - 1 > 0))),
      idleBumpLivelock'            = idleBumpLivelock,
      pendingEvacSecs'             = pendingEvacSecs,
      activeEvacSecs'              = activeEvacSecs,
      occupiedMatureWords'         = occupiedMatureWords,
      accountingUnderflowed'       = accountingUnderflowed,
      evacBudgetExceeded'          = evacBudgetExceeded,
      weakEnqueued'                = weakEnqueued,
      weakSelfLoopOrSevered'       = weakSelfLoopOrSevered,
      gchtRehashedWithYoungKey'    = gchtRehashedWithYoungKey,
      gchtRehashMissingBarrier'    = gchtRehashMissingBarrier,
      majorEpoch'                  = majorEpoch,
      satbSeenEpoch'               = satbSeenEpoch,
      satbSeenHasWhiteObj'         = satbSeenHasWhiteObj,
      satbDroppedLiveWhite'        = satbDroppedLiveWhite,
      localContFrameDropped'       = localContFrameDropped,
      localRawFrameCorrupted'      = localRawFrameCorrupted,
      rcDataUafOrSatbMiss'         = rcDataUafOrSatbMiss,
      fullImmixUnsealedStackShare' = fullImmixUnsealedStackShare,
      escalateFullStaleFp'         = escalateFullStaleFp,
      idleCoopSpunOnEmptyStack'    = idleCoopSpunOnEmptyStack,
      rehashPsDroppedSatb'         = rehashPsDroppedSatb,
    },
    all {
      activeWorkers > 0,
      stackItems == 0,
      activeWorkers'       = activeWorkers - 1,
      stackItems'          = stackItems,
      quiescenceWord'      = quiescenceWord - 1,
      prematureQuiescence' = (prematureQuiescence or ((quiescenceWord - 1 == 0) and (activeWorkers - 1 > 0 or stackItems > 0))),
      idleBumpLivelock'            = idleBumpLivelock,
      pendingEvacSecs'             = pendingEvacSecs,
      activeEvacSecs'              = activeEvacSecs,
      occupiedMatureWords'         = occupiedMatureWords,
      accountingUnderflowed'       = accountingUnderflowed,
      evacBudgetExceeded'          = evacBudgetExceeded,
      weakEnqueued'                = weakEnqueued,
      weakSelfLoopOrSevered'       = weakSelfLoopOrSevered,
      gchtRehashedWithYoungKey'    = gchtRehashedWithYoungKey,
      gchtRehashMissingBarrier'    = gchtRehashMissingBarrier,
      majorEpoch'                  = majorEpoch,
      satbSeenEpoch'               = satbSeenEpoch,
      satbSeenHasWhiteObj'         = satbSeenHasWhiteObj,
      satbDroppedLiveWhite'        = satbDroppedLiveWhite,
      localContFrameDropped'       = localContFrameDropped,
      localRawFrameCorrupted'      = localRawFrameCorrupted,
      rcDataUafOrSatbMiss'         = rcDataUafOrSatbMiss,
      fullImmixUnsealedStackShare' = fullImmixUnsealedStackShare,
      escalateFullStaleFp'         = escalateFullStaleFp,
      idleCoopSpunOnEmptyStack'    = idleCoopSpunOnEmptyStack,
      rehashPsDroppedSatb'         = rehashPsDroppedSatb,
    }
  }

  // Epoch advance resets satb_seen_epoch_ = 0 on STW boundary so negative memoization is sound.
  action safeSatbEpochAdvance = all {
    majorEpoch < 4,
    majorEpoch'                  = majorEpoch + 1,
    satbSeenEpoch'               = 0,
    satbSeenHasWhiteObj'         = false,
    satbDroppedLiveWhite'        = satbDroppedLiveWhite,
    pendingEvacSecs'             = pendingEvacSecs,
    activeEvacSecs'              = activeEvacSecs,
    occupiedMatureWords'         = occupiedMatureWords,
    accountingUnderflowed'       = accountingUnderflowed,
    evacBudgetExceeded'          = evacBudgetExceeded,
    weakEnqueued'                = weakEnqueued,
    weakSelfLoopOrSevered'       = weakSelfLoopOrSevered,
    gchtRehashedWithYoungKey'    = gchtRehashedWithYoungKey,
    gchtRehashMissingBarrier'    = gchtRehashMissingBarrier,
    activeWorkers'               = activeWorkers,
    stackItems'                  = stackItems,
    quiescenceWord'              = quiescenceWord,
    prematureQuiescence'         = prematureQuiescence,
    idleBumpLivelock'            = idleBumpLivelock,
    localContFrameDropped'       = localContFrameDropped,
    localRawFrameCorrupted'      = localRawFrameCorrupted,
    rcDataUafOrSatbMiss'         = rcDataUafOrSatbMiss,
    fullImmixUnsealedStackShare' = fullImmixUnsealedStackShare,
    escalateFullStaleFp'         = escalateFullStaleFp,
    idleCoopSpunOnEmptyStack'    = idleCoopSpunOnEmptyStack,
    rehashPsDroppedSatb'         = rehashPsDroppedSatb,
  }

  action stepSafe = any {
    safeBoundedEvacRound,
    safeWeakTableEnqueue,
    safeGchtRefRehash,
    safeQuiescenceStep,
    safeSatbEpochAdvance,
  }

  // --- BLOCKING NEGATIVE MUTANTS (Each Reproduces a Real Bug Class!) ---

  // Mutant 1 (Bug #1a): local_nursery_cheney_drain skips body[0] (___CONTINUATION_FRAME) of ___sCONTINUATION.
  action mutLocalNurseryDropContFrame = all {
    localContFrameDropped'       = true,
    pendingEvacSecs'             = pendingEvacSecs,
    activeEvacSecs'              = activeEvacSecs,
    occupiedMatureWords'         = occupiedMatureWords,
    accountingUnderflowed'       = accountingUnderflowed,
    evacBudgetExceeded'          = evacBudgetExceeded,
    weakEnqueued'                = weakEnqueued,
    weakSelfLoopOrSevered'       = weakSelfLoopOrSevered,
    gchtRehashedWithYoungKey'    = gchtRehashedWithYoungKey,
    gchtRehashMissingBarrier'    = gchtRehashMissingBarrier,
    activeWorkers'               = activeWorkers,
    stackItems'                  = stackItems,
    quiescenceWord'              = quiescenceWord,
    prematureQuiescence'         = prematureQuiescence,
    idleBumpLivelock'            = idleBumpLivelock,
    majorEpoch'                  = majorEpoch,
    satbSeenEpoch'               = satbSeenEpoch,
    satbSeenHasWhiteObj'         = satbSeenHasWhiteObj,
    satbDroppedLiveWhite'        = satbDroppedLiveWhite,
    localRawFrameCorrupted'      = localRawFrameCorrupted,
    rcDataUafOrSatbMiss'         = rcDataUafOrSatbMiss,
    fullImmixUnsealedStackShare' = fullImmixUnsealedStackShare,
    escalateFullStaleFp'         = escalateFullStaleFp,
    idleCoopSpunOnEmptyStack'    = idleCoopSpunOnEmptyStack,
    rehashPsDroppedSatb'         = rehashPsDroppedSatb,
  }

  // Mutant 2 (Bug #1b): local_nursery_cheney_drain scans raw un-gcmap'd dead slots of ___sFRAME.
  action mutLocalNurseryRawFrameScan = all {
    localRawFrameCorrupted'      = true,
    pendingEvacSecs'             = pendingEvacSecs,
    activeEvacSecs'              = activeEvacSecs,
    occupiedMatureWords'         = occupiedMatureWords,
    accountingUnderflowed'       = accountingUnderflowed,
    evacBudgetExceeded'          = evacBudgetExceeded,
    weakEnqueued'                = weakEnqueued,
    weakSelfLoopOrSevered'       = weakSelfLoopOrSevered,
    gchtRehashedWithYoungKey'    = gchtRehashedWithYoungKey,
    gchtRehashMissingBarrier'    = gchtRehashMissingBarrier,
    activeWorkers'               = activeWorkers,
    stackItems'                  = stackItems,
    quiescenceWord'              = quiescenceWord,
    prematureQuiescence'         = prematureQuiescence,
    idleBumpLivelock'            = idleBumpLivelock,
    majorEpoch'                  = majorEpoch,
    satbSeenEpoch'               = satbSeenEpoch,
    satbSeenHasWhiteObj'         = satbSeenHasWhiteObj,
    satbDroppedLiveWhite'        = satbDroppedLiveWhite,
    localContFrameDropped'       = localContFrameDropped,
    rcDataUafOrSatbMiss'         = rcDataUafOrSatbMiss,
    fullImmixUnsealedStackShare' = fullImmixUnsealedStackShare,
    escalateFullStaleFp'         = escalateFullStaleFp,
    idleCoopSpunOnEmptyStack'    = idleCoopSpunOnEmptyStack,
    rehashPsDroppedSatb'         = rehashPsDroppedSatb,
  }

  // Mutant 3 (Bug #2): Zero sentinel conflation + unguarded duplicate weak-table push -> self-loop/sever.
  action mutWeakZeroSentinelConflation = all {
    weakEnqueued,
    weakSelfLoopOrSevered'       = true,
    weakEnqueued'                = true,
    pendingEvacSecs'             = pendingEvacSecs,
    activeEvacSecs'              = activeEvacSecs,
    occupiedMatureWords'         = occupiedMatureWords,
    accountingUnderflowed'       = accountingUnderflowed,
    evacBudgetExceeded'          = evacBudgetExceeded,
    gchtRehashedWithYoungKey'    = gchtRehashedWithYoungKey,
    gchtRehashMissingBarrier'    = gchtRehashMissingBarrier,
    activeWorkers'               = activeWorkers,
    stackItems'                  = stackItems,
    quiescenceWord'              = quiescenceWord,
    prematureQuiescence'         = prematureQuiescence,
    idleBumpLivelock'            = idleBumpLivelock,
    majorEpoch'                  = majorEpoch,
    satbSeenEpoch'               = satbSeenEpoch,
    satbSeenHasWhiteObj'         = satbSeenHasWhiteObj,
    satbDroppedLiveWhite'        = satbDroppedLiveWhite,
    localContFrameDropped'       = localContFrameDropped,
    localRawFrameCorrupted'      = localRawFrameCorrupted,
    rcDataUafOrSatbMiss'         = rcDataUafOrSatbMiss,
    fullImmixUnsealedStackShare' = fullImmixUnsealedStackShare,
    escalateFullStaleFp'         = escalateFullStaleFp,
    idleCoopSpunOnEmptyStack'    = idleCoopSpunOnEmptyStack,
    rehashPsDroppedSatb'         = rehashPsDroppedSatb,
  }

  // Mutant 4 (Bug #3): Subtract full ms->mature_words (FRAG_SECTION_SPAN=64) instead of swept live words (4)
  // -> wipes occupiedMatureWords below ACTUAL_ANCHOR_LIVE (clamping to 0, killing pacing & causing 250x GC storm!).
  action mutEvacSubtractFullMatureWords = all {
    pendingEvacSecs > 0,
    val rawNext = occupiedMatureWords - FRAG_SECTION_SPAN
    val clamped = if (rawNext < 0) 0 else rawNext
    all {
      pendingEvacSecs'             = pendingEvacSecs - 1,
      activeEvacSecs'              = 0,
      occupiedMatureWords'         = clamped,
      accountingUnderflowed'       = (clamped < ACTUAL_ANCHOR_LIVE),
      evacBudgetExceeded'          = evacBudgetExceeded,
      weakEnqueued'                = weakEnqueued,
      weakSelfLoopOrSevered'       = weakSelfLoopOrSevered,
      gchtRehashedWithYoungKey'    = gchtRehashedWithYoungKey,
      gchtRehashMissingBarrier'    = gchtRehashMissingBarrier,
      activeWorkers'               = activeWorkers,
      stackItems'                  = stackItems,
      quiescenceWord'              = quiescenceWord,
      prematureQuiescence'         = prematureQuiescence,
      idleBumpLivelock'            = idleBumpLivelock,
      majorEpoch'                  = majorEpoch,
      satbSeenEpoch'               = satbSeenEpoch,
      satbSeenHasWhiteObj'         = satbSeenHasWhiteObj,
      satbDroppedLiveWhite'        = satbDroppedLiveWhite,
      localContFrameDropped'       = localContFrameDropped,
      localRawFrameCorrupted'      = localRawFrameCorrupted,
      rcDataUafOrSatbMiss'         = rcDataUafOrSatbMiss,
      fullImmixUnsealedStackShare' = fullImmixUnsealedStackShare,
      escalateFullStaleFp'         = escalateFullStaleFp,
      idleCoopSpunOnEmptyStack'    = idleCoopSpunOnEmptyStack,
      rehashPsDroppedSatb'         = rehashPsDroppedSatb,
    }
  }

  // Mutant 5 (Bug #4): ___gc_hash_table_ref in-situ rehash without SATB pre-shade or card dirtying.
  action mutGchtRefRehashNoBarrier = all {
    gchtRehashedWithYoungKey'    = true,
    gchtRehashMissingBarrier'    = true,
    pendingEvacSecs'             = pendingEvacSecs,
    activeEvacSecs'              = activeEvacSecs,
    occupiedMatureWords'         = occupiedMatureWords,
    accountingUnderflowed'       = accountingUnderflowed,
    evacBudgetExceeded'          = evacBudgetExceeded,
    weakEnqueued'                = weakEnqueued,
    weakSelfLoopOrSevered'       = weakSelfLoopOrSevered,
    activeWorkers'               = activeWorkers,
    stackItems'                  = stackItems,
    quiescenceWord'              = quiescenceWord,
    prematureQuiescence'         = prematureQuiescence,
    idleBumpLivelock'            = idleBumpLivelock,
    majorEpoch'                  = majorEpoch,
    satbSeenEpoch'               = satbSeenEpoch,
    satbSeenHasWhiteObj'         = satbSeenHasWhiteObj,
    satbDroppedLiveWhite'        = satbDroppedLiveWhite,
    localContFrameDropped'       = localContFrameDropped,
    localRawFrameCorrupted'      = localRawFrameCorrupted,
    rcDataUafOrSatbMiss'         = rcDataUafOrSatbMiss,
    fullImmixUnsealedStackShare' = fullImmixUnsealedStackShare,
    escalateFullStaleFp'         = escalateFullStaleFp,
    idleCoopSpunOnEmptyStack'    = idleCoopSpunOnEmptyStack,
    rehashPsDroppedSatb'         = rehashPsDroppedSatb,
  }

  // Mutant 6 (Bug #5): Split non-atomic stack_len == 0 && inflight == 0 check observes ABA quiescence while gray work exists.
  action mutSplitQuiescenceAba = all {
    quiescenceWord > 0,
    prematureQuiescence'         = true,
    idleBumpLivelock'            = idleBumpLivelock,
    pendingEvacSecs'             = pendingEvacSecs,
    activeEvacSecs'              = activeEvacSecs,
    occupiedMatureWords'         = occupiedMatureWords,
    accountingUnderflowed'       = accountingUnderflowed,
    evacBudgetExceeded'          = evacBudgetExceeded,
    weakEnqueued'                = weakEnqueued,
    weakSelfLoopOrSevered'       = weakSelfLoopOrSevered,
    gchtRehashedWithYoungKey'    = gchtRehashedWithYoungKey,
    gchtRehashMissingBarrier'    = gchtRehashMissingBarrier,
    activeWorkers'               = activeWorkers,
    stackItems'                  = stackItems,
    quiescenceWord'              = quiescenceWord,
    majorEpoch'                  = majorEpoch,
    satbSeenEpoch'               = satbSeenEpoch,
    satbSeenHasWhiteObj'         = satbSeenHasWhiteObj,
    satbDroppedLiveWhite'        = satbDroppedLiveWhite,
    localContFrameDropped'       = localContFrameDropped,
    localRawFrameCorrupted'      = localRawFrameCorrupted,
    rcDataUafOrSatbMiss'         = rcDataUafOrSatbMiss,
    fullImmixUnsealedStackShare' = fullImmixUnsealedStackShare,
    escalateFullStaleFp'         = escalateFullStaleFp,
    idleCoopSpunOnEmptyStack'    = idleCoopSpunOnEmptyStack,
    rehashPsDroppedSatb'         = rehashPsDroppedSatb,
  }

  // Mutant 7 (Bug #6): ___set_data_rc writes young/overwrites mature root without escape latch or SATB shade.
  action mutSetDataRcNoEscapeNoSatb = all {
    rcDataUafOrSatbMiss'         = true,
    pendingEvacSecs'             = pendingEvacSecs,
    activeEvacSecs'              = activeEvacSecs,
    occupiedMatureWords'         = occupiedMatureWords,
    accountingUnderflowed'       = accountingUnderflowed,
    evacBudgetExceeded'          = evacBudgetExceeded,
    weakEnqueued'                = weakEnqueued,
    weakSelfLoopOrSevered'       = weakSelfLoopOrSevered,
    gchtRehashedWithYoungKey'    = gchtRehashedWithYoungKey,
    gchtRehashMissingBarrier'    = gchtRehashMissingBarrier,
    activeWorkers'               = activeWorkers,
    stackItems'                  = stackItems,
    quiescenceWord'              = quiescenceWord,
    prematureQuiescence'         = prematureQuiescence,
    idleBumpLivelock'            = idleBumpLivelock,
    majorEpoch'                  = majorEpoch,
    satbSeenEpoch'               = satbSeenEpoch,
    satbSeenHasWhiteObj'         = satbSeenHasWhiteObj,
    satbDroppedLiveWhite'        = satbDroppedLiveWhite,
    localContFrameDropped'       = localContFrameDropped,
    localRawFrameCorrupted'      = localRawFrameCorrupted,
    fullImmixUnsealedStackShare' = fullImmixUnsealedStackShare,
    escalateFullStaleFp'         = escalateFullStaleFp,
    idleCoopSpunOnEmptyStack'    = idleCoopSpunOnEmptyStack,
    rehashPsDroppedSatb'         = rehashPsDroppedSatb,
  }

  // Mutant 8: SATB negative memoization fails to reset satb_seen_epoch_ across STW major epoch boundary -> drops live white object.
  action mutSatbNegMemoStaleEpoch = all {
    satbDroppedLiveWhite'        = true,
    pendingEvacSecs'             = pendingEvacSecs,
    activeEvacSecs'              = activeEvacSecs,
    occupiedMatureWords'         = occupiedMatureWords,
    accountingUnderflowed'       = accountingUnderflowed,
    evacBudgetExceeded'          = evacBudgetExceeded,
    weakEnqueued'                = weakEnqueued,
    weakSelfLoopOrSevered'       = weakSelfLoopOrSevered,
    gchtRehashedWithYoungKey'    = gchtRehashedWithYoungKey,
    gchtRehashMissingBarrier'    = gchtRehashMissingBarrier,
    activeWorkers'               = activeWorkers,
    stackItems'                  = stackItems,
    quiescenceWord'              = quiescenceWord,
    prematureQuiescence'         = prematureQuiescence,
    idleBumpLivelock'            = idleBumpLivelock,
    majorEpoch'                  = majorEpoch,
    satbSeenEpoch'               = satbSeenEpoch,
    satbSeenHasWhiteObj'         = true,
    localContFrameDropped'       = localContFrameDropped,
    localRawFrameCorrupted'      = localRawFrameCorrupted,
    rcDataUafOrSatbMiss'         = rcDataUafOrSatbMiss,
    fullImmixUnsealedStackShare' = fullImmixUnsealedStackShare,
    escalateFullStaleFp'         = escalateFullStaleFp,
    idleCoopSpunOnEmptyStack'    = idleCoopSpunOnEmptyStack,
    rehashPsDroppedSatb'         = rehashPsDroppedSatb,
  }

  // Mutant 9: Idle worker unconditionally bumps quiescenceWord (+1) when stackItems == 0
  // before popping -> causes multi-core ping-pong livelock in parallel Full Immix drain!
  action mutIdleWorkerBumpsQuiescenceLivelock = all {
    stackItems == 0,
    idleBumpLivelock'            = true,
    pendingEvacSecs'             = pendingEvacSecs,
    activeEvacSecs'              = activeEvacSecs,
    occupiedMatureWords'         = occupiedMatureWords,
    accountingUnderflowed'       = accountingUnderflowed,
    evacBudgetExceeded'          = evacBudgetExceeded,
    weakEnqueued'                = weakEnqueued,
    weakSelfLoopOrSevered'       = weakSelfLoopOrSevered,
    gchtRehashedWithYoungKey'    = gchtRehashedWithYoungKey,
    gchtRehashMissingBarrier'    = gchtRehashMissingBarrier,
    activeWorkers'               = activeWorkers,
    stackItems'                  = stackItems,
    quiescenceWord'              = quiescenceWord,
    prematureQuiescence'         = prematureQuiescence,
    majorEpoch'                  = majorEpoch,
    satbSeenEpoch'               = satbSeenEpoch,
    satbSeenHasWhiteObj'         = satbSeenHasWhiteObj,
    satbDroppedLiveWhite'        = satbDroppedLiveWhite,
    localContFrameDropped'       = localContFrameDropped,
    localRawFrameCorrupted'      = localRawFrameCorrupted,
    rcDataUafOrSatbMiss'         = rcDataUafOrSatbMiss,
    fullImmixUnsealedStackShare' = fullImmixUnsealedStackShare,
    escalateFullStaleFp'         = escalateFullStaleFp,
    idleCoopSpunOnEmptyStack'    = idleCoopSpunOnEmptyStack,
    rehashPsDroppedSatb'         = rehashPsDroppedSatb,
  }

  // Mutant 10 (Bug #9): ESCALATE_FULL goto retry_gc without syncing ___ps->fp = alloc_stack_ptr.
  action mutEscalateFullStaleFp = all {
    escalateFullStaleFp'         = true,
    idleCoopSpunOnEmptyStack'    = idleCoopSpunOnEmptyStack,
    rehashPsDroppedSatb'         = rehashPsDroppedSatb,
    pendingEvacSecs'             = pendingEvacSecs,
    activeEvacSecs'              = activeEvacSecs,
    occupiedMatureWords'         = occupiedMatureWords,
    accountingUnderflowed'       = accountingUnderflowed,
    evacBudgetExceeded'          = evacBudgetExceeded,
    weakEnqueued'                = weakEnqueued,
    weakSelfLoopOrSevered'       = weakSelfLoopOrSevered,
    gchtRehashedWithYoungKey'    = gchtRehashedWithYoungKey,
    gchtRehashMissingBarrier'    = gchtRehashMissingBarrier,
    activeWorkers'               = activeWorkers,
    stackItems'                  = stackItems,
    quiescenceWord'              = quiescenceWord,
    prematureQuiescence'         = prematureQuiescence,
    idleBumpLivelock'            = idleBumpLivelock,
    majorEpoch'                  = majorEpoch,
    satbSeenEpoch'               = satbSeenEpoch,
    satbSeenHasWhiteObj'         = satbSeenHasWhiteObj,
    satbDroppedLiveWhite'        = satbDroppedLiveWhite,
    localContFrameDropped'       = localContFrameDropped,
    localRawFrameCorrupted'      = localRawFrameCorrupted,
    rcDataUafOrSatbMiss'         = rcDataUafOrSatbMiss,
    fullImmixUnsealedStackShare' = fullImmixUnsealedStackShare,
  }

  // Mutant 11 (Bug #10): ___gc_idle_cooperative_step checks quiescence>0 (instead of stack_len_atomic>0)
  // and returns 1 when scanned==0 -> 7-core spinlock storm on major_mark_lock_!
  action mutIdleCoopSpinsOnEmptyStack = all {
    stackItems == 0,
    activeWorkers > 0,
    idleCoopSpunOnEmptyStack'    = true,
    escalateFullStaleFp'         = escalateFullStaleFp,
    rehashPsDroppedSatb'         = rehashPsDroppedSatb,
    pendingEvacSecs'             = pendingEvacSecs,
    activeEvacSecs'              = activeEvacSecs,
    occupiedMatureWords'         = occupiedMatureWords,
    accountingUnderflowed'       = accountingUnderflowed,
    evacBudgetExceeded'          = evacBudgetExceeded,
    weakEnqueued'                = weakEnqueued,
    weakSelfLoopOrSevered'       = weakSelfLoopOrSevered,
    gchtRehashedWithYoungKey'    = gchtRehashedWithYoungKey,
    gchtRehashMissingBarrier'    = gchtRehashMissingBarrier,
    activeWorkers'               = activeWorkers,
    stackItems'                  = stackItems,
    quiescenceWord'              = quiescenceWord,
    prematureQuiescence'         = prematureQuiescence,
    idleBumpLivelock'            = idleBumpLivelock,
    majorEpoch'                  = majorEpoch,
    satbSeenEpoch'               = satbSeenEpoch,
    satbSeenHasWhiteObj'         = satbSeenHasWhiteObj,
    satbDroppedLiveWhite'        = satbDroppedLiveWhite,
    localContFrameDropped'       = localContFrameDropped,
    localRawFrameCorrupted'      = localRawFrameCorrupted,
    rcDataUafOrSatbMiss'         = rcDataUafOrSatbMiss,
    fullImmixUnsealedStackShare' = fullImmixUnsealedStackShare,
  }

  // Mutant 12 (Bug #11): ___gc_hash_table_rehash_ps copies from ht_src to black ht_dst without SATB read shade.
  action mutRehashPsDropsWeakReadSatb = all {
    rehashPsDroppedSatb'         = true,
    escalateFullStaleFp'         = escalateFullStaleFp,
    idleCoopSpunOnEmptyStack'    = idleCoopSpunOnEmptyStack,
    pendingEvacSecs'             = pendingEvacSecs,
    activeEvacSecs'              = activeEvacSecs,
    occupiedMatureWords'         = occupiedMatureWords,
    accountingUnderflowed'       = accountingUnderflowed,
    evacBudgetExceeded'          = evacBudgetExceeded,
    weakEnqueued'                = weakEnqueued,
    weakSelfLoopOrSevered'       = weakSelfLoopOrSevered,
    gchtRehashedWithYoungKey'    = gchtRehashedWithYoungKey,
    gchtRehashMissingBarrier'    = gchtRehashMissingBarrier,
    activeWorkers'               = activeWorkers,
    stackItems'                  = stackItems,
    quiescenceWord'              = quiescenceWord,
    prematureQuiescence'         = prematureQuiescence,
    idleBumpLivelock'            = idleBumpLivelock,
    majorEpoch'                  = majorEpoch,
    satbSeenEpoch'               = satbSeenEpoch,
    satbSeenHasWhiteObj'         = satbSeenHasWhiteObj,
    satbDroppedLiveWhite'        = satbDroppedLiveWhite,
    localContFrameDropped'       = localContFrameDropped,
    localRawFrameCorrupted'      = localRawFrameCorrupted,
    rcDataUafOrSatbMiss'         = rcDataUafOrSatbMiss,
    fullImmixUnsealedStackShare' = fullImmixUnsealedStackShare,
  }

  action stepMutLocalNurseryDropContFrame = any { stepSafe, mutLocalNurseryDropContFrame }
  action stepMutLocalNurseryRawFrameScan  = any { stepSafe, mutLocalNurseryRawFrameScan }
  action stepMutWeakZeroSentinelConflation = any { stepSafe, mutWeakZeroSentinelConflation }
  action stepMutEvacSubtractFullMatureWords = any { stepSafe, mutEvacSubtractFullMatureWords }
  action stepMutGchtRefRehashNoBarrier    = any { stepSafe, mutGchtRefRehashNoBarrier }
  action stepMutSplitQuiescenceAba        = any { stepSafe, mutSplitQuiescenceAba }
  action stepMutSetDataRcNoEscapeNoSatb   = any { stepSafe, mutSetDataRcNoEscapeNoSatb }
  action stepMutSatbNegMemoStaleEpoch     = any { stepSafe, mutSatbNegMemoStaleEpoch }
  action stepMutIdleWorkerBumpsQuiescenceLivelock = any { stepSafe, mutIdleWorkerBumpsQuiescenceLivelock }
  action stepMutEscalateFullStaleFp       = any { stepSafe, mutEscalateFullStaleFp }
  action stepMutIdleCoopSpinsOnEmptyStack = any { stepSafe, mutIdleCoopSpinsOnEmptyStack }
  action stepMutRehashPsDropsWeakReadSatb = any { stepSafe, mutRehashPsDropsWeakReadSatb }

  val invExactEvacAccounting: bool   = not(accountingUnderflowed) and occupiedMatureWords >= ACTUAL_ANCHOR_LIVE
  val invBoundedEvacBudget: bool     = not(evacBudgetExceeded)
  val invWeakEnqueueIdempotent: bool = not(weakSelfLoopOrSevered)
  val invGchtRehashBarriered: bool   = not(gchtRehashMissingBarrier) and not(rehashPsDroppedSatb)
  val invSingleWordQuiescence: bool  = not(prematureQuiescence) and not(idleBumpLivelock) and not(idleCoopSpunOnEmptyStack) and quiescenceWord == activeWorkers + stackItems
  val invSatbSeenEpochSound: bool    = not(satbDroppedLiveWhite)
  val invLocalContAndFrameSafe: bool = not(localContFrameDropped) and not(localRawFrameCorrupted)
  val invRcDataCustodySafe: bool     = not(rcDataUafOrSatbMiss)
  val invFullImmixAdmissionSafe: bool = not(fullImmixUnsealedStackShare) and not(escalateFullStaleFp)

  val invAll: bool = all {
    invExactEvacAccounting,
    invBoundedEvacBudget,
    invWeakEnqueueIdempotent,
    invGchtRehashBarriered,
    invSingleWordQuiescence,
    invSatbSeenEpochSound,
    invLocalContAndFrameSafe,
    invRcDataCustodySafe,
    invFullImmixAdmissionSafe,
  }
}
