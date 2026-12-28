// -*- mode: Bluespec; -*-
// Multi-actor Quint specification for the First-Principles Orthogonal `___STILL`
// Object Ledger:
//   1. Disjoint per-processor `words_mature_still_objs_` vs `words_young_still_objs_`
//      vs `words_still_objs_deferred_` under concurrent NO-STW `CONCURRENT_SWEEP`
//      and SMP mutator young still allocation.
//   2. Decoupled physical msection free-pool (`mPool - mAssigned`) vs total bounded
//      `-:h` (`max_heap`) budget across off-STW `___STILL` frees and failed C-heap
//      `alloc_mem_aligned_heap` rollbacks.
//   3. Universal post-sweep `occupied_words_still_` refresh across `FULL_COMPACT`,
//      `FULL_IMMIX`, `SWEEP_FINALIZE`, and `CONCURRENT_SWEEP`, pure-demand
//      `resize_heap`, and strictly monotonic core-local `___bytes_allocated`.

module orthogonal_still_ledger_smp {
  var matureStillWords: int
  var youngChargedWords: int
  var youngDeferredWords: int
  var vmOccupiedStillWords: int
  var concSweepPendingFreed: int

  var mPoolWords: int
  var mAssignedWords: int
  var maxHeapWords: int
  var heapSizeWords: int
  var fatalStackHeapCollision: bool
  var maxHeapOvershoot: bool

  var majorConfirmedStillWords: int
  var latestGcStillWords: int
  var bMinusWords: int
  var prevBytesAllocatedWords: int
  var nonMonotonicBytes: bool
  var staleConfirmedLag: bool
  var unallocRequestInLive: bool

  pure val MSECTION_WORDS = 128

  action init = all {
    matureStillWords' = 160,
    youngChargedWords' = 0,
    youngDeferredWords' = 0,
    vmOccupiedStillWords' = 160,
    concSweepPendingFreed' = 0,
    mPoolWords' = 512,
    mAssignedWords' = 384,
    maxHeapWords' = 768,
    heapSizeWords' = 672,
    fatalStackHeapCollision' = false,
    maxHeapOvershoot' = false,
    majorConfirmedStillWords' = 160,
    latestGcStillWords' = 160,
    bMinusWords' = 0,
    prevBytesAllocatedWords' = 0,
    nonMonotonicBytes' = false,
    staleConfirmedLag' = false,
    unallocRequestInLive' = false,
  }

  action mutatorAllocSmallDeferredStill = all {
    youngDeferredWords + 8 <= 32,
    mAssignedWords + vmOccupiedStillWords + youngDeferredWords + 8 <= maxHeapWords,
    val nextTotal = bMinusWords + youngChargedWords + youngDeferredWords + 8
    all {
      youngDeferredWords' = youngDeferredWords + 8,
      nonMonotonicBytes' = if (nextTotal < prevBytesAllocatedWords) true else nonMonotonicBytes,
      prevBytesAllocatedWords' = nextTotal,
      matureStillWords' = matureStillWords,
      youngChargedWords' = youngChargedWords,
      vmOccupiedStillWords' = vmOccupiedStillWords,
      concSweepPendingFreed' = concSweepPendingFreed,
      mPoolWords' = mPoolWords,
      mAssignedWords' = mAssignedWords,
      maxHeapWords' = maxHeapWords,
      heapSizeWords' = heapSizeWords,
      fatalStackHeapCollision' = fatalStackHeapCollision,
      maxHeapOvershoot' = maxHeapOvershoot,
      majorConfirmedStillWords' = majorConfirmedStillWords,
      latestGcStillWords' = latestGcStillWords,
      bMinusWords' = bMinusWords,
      staleConfirmedLag' = staleConfirmedLag,
      unallocRequestInLive' = unallocRequestInLive,
    }
  }

  action mutatorAllocLargeChargedStill = all {
    val charge = youngDeferredWords + 48
    all {
      mAssignedWords + vmOccupiedStillWords + charge <= maxHeapWords,
      val nextYoung = youngChargedWords + charge
      val nextVm = vmOccupiedStillWords + charge
      val nextTotal = bMinusWords + nextYoung
      all {
        youngChargedWords' = nextYoung,
        youngDeferredWords' = 0,
        vmOccupiedStillWords' = nextVm,
        heapSizeWords' = mPoolWords + nextVm,
        maxHeapOvershoot' = if (mAssignedWords + nextVm > maxHeapWords) true else maxHeapOvershoot,
        nonMonotonicBytes' = if (nextTotal < prevBytesAllocatedWords) true else nonMonotonicBytes,
        prevBytesAllocatedWords' = nextTotal,
        matureStillWords' = matureStillWords,
        concSweepPendingFreed' = concSweepPendingFreed,
        mPoolWords' = mPoolWords,
        mAssignedWords' = mAssignedWords,
        maxHeapWords' = maxHeapWords,
        fatalStackHeapCollision' = fatalStackHeapCollision,
        majorConfirmedStillWords' = majorConfirmedStillWords,
        latestGcStillWords' = latestGcStillWords,
        bMinusWords' = bMinusWords,
        staleConfirmedLag' = staleConfirmedLag,
        unallocRequestInLive' = unallocRequestInLive,
      }
    }
  }

  action assignLastPhysicalMsection = all {
    mAssignedWords + MSECTION_WORDS <= mPoolWords,
    mAssignedWords + MSECTION_WORDS + vmOccupiedStillWords <= maxHeapWords,
    mAssignedWords' = mAssignedWords + MSECTION_WORDS,
    matureStillWords' = matureStillWords,
    youngChargedWords' = youngChargedWords,
    youngDeferredWords' = youngDeferredWords,
    vmOccupiedStillWords' = vmOccupiedStillWords,
    concSweepPendingFreed' = concSweepPendingFreed,
    mPoolWords' = mPoolWords,
    maxHeapWords' = maxHeapWords,
    heapSizeWords' = heapSizeWords,
    fatalStackHeapCollision' = fatalStackHeapCollision,
    maxHeapOvershoot' = maxHeapOvershoot,
    majorConfirmedStillWords' = majorConfirmedStillWords,
    latestGcStillWords' = latestGcStillWords,
    bMinusWords' = bMinusWords,
    prevBytesAllocatedWords' = prevBytesAllocatedWords,
    nonMonotonicBytes' = nonMonotonicBytes,
    staleConfirmedLag' = staleConfirmedLag,
    unallocRequestInLive' = unallocRequestInLive,
  }

  action concSweeperReclaimMatureOffStw = all {
    matureStillWords >= 128,
    concSweepPendingFreed == 0,
    val nextMature = matureStillWords - 128
    val nextVm = vmOccupiedStillWords - 128
    all {
      matureStillWords' = nextMature,
      vmOccupiedStillWords' = nextVm,
      heapSizeWords' = mPoolWords + nextVm,
      majorConfirmedStillWords' = nextVm,
      concSweepPendingFreed' = 0,
      youngChargedWords' = youngChargedWords,
      youngDeferredWords' = youngDeferredWords,
      mPoolWords' = mPoolWords,
      mAssignedWords' = mAssignedWords,
      maxHeapWords' = maxHeapWords,
      fatalStackHeapCollision' = fatalStackHeapCollision,
      maxHeapOvershoot' = maxHeapOvershoot,
      latestGcStillWords' = latestGcStillWords,
      bMinusWords' = bMinusWords,
      prevBytesAllocatedWords' = prevBytesAllocatedWords,
      nonMonotonicBytes' = nonMonotonicBytes,
      staleConfirmedLag' = staleConfirmedLag,
      unallocRequestInLive' = unallocRequestInLive,
    }
  }

  action heapLimitRefillOrCollectSafe = all {
    mAssignedWords == mPoolWords,
    val freePhysPool = mPoolWords - mAssignedWords
    all {
      freePhysPool == 0,
      // Physical msection pool is empty -> triggers Minor/Full GC instead of fatal share!
      val nextBMinus = bMinusWords + youngChargedWords + youngDeferredWords
      val nextVm = matureStillWords
      all {
        bMinusWords' = nextBMinus,
        youngChargedWords' = 0,
        youngDeferredWords' = 0,
        vmOccupiedStillWords' = nextVm,
        heapSizeWords' = mPoolWords + nextVm,
        majorConfirmedStillWords' = nextVm,
        latestGcStillWords' = nextVm,
        mAssignedWords' = mPoolWords - MSECTION_WORDS,
        nonMonotonicBytes' = if (nextBMinus < prevBytesAllocatedWords) true else nonMonotonicBytes,
        prevBytesAllocatedWords' = nextBMinus,
        matureStillWords' = matureStillWords,
        concSweepPendingFreed' = concSweepPendingFreed,
        mPoolWords' = mPoolWords,
        maxHeapWords' = maxHeapWords,
        fatalStackHeapCollision' = fatalStackHeapCollision,
        maxHeapOvershoot' = maxHeapOvershoot,
        staleConfirmedLag' = staleConfirmedLag,
        unallocRequestInLive' = unallocRequestInLive,
      }
    }
  }

  action stwFullImmixSweepAndPureDemandResize = all {
    val nextBMinus = bMinusWords + youngChargedWords + youngDeferredWords
    val sweptLiveMature = if (matureStillWords >= 64) (matureStillWords - 64) else 0
    val requestedStill = 32
    val demandStill = sweptLiveMature + requestedStill
    all {
      mAssignedWords + demandStill <= maxHeapWords,
      matureStillWords' = sweptLiveMature,
      youngChargedWords' = 0,
      youngDeferredWords' = 0,
      vmOccupiedStillWords' = sweptLiveMature,
      majorConfirmedStillWords' = sweptLiveMature,
      latestGcStillWords' = sweptLiveMature,
      heapSizeWords' = mPoolWords + sweptLiveMature,
      bMinusWords' = nextBMinus,
      nonMonotonicBytes' = if (nextBMinus < prevBytesAllocatedWords) true else nonMonotonicBytes,
      prevBytesAllocatedWords' = nextBMinus,
      concSweepPendingFreed' = 0,
      mPoolWords' = mPoolWords,
      mAssignedWords' = mAssignedWords,
      maxHeapWords' = maxHeapWords,
      fatalStackHeapCollision' = fatalStackHeapCollision,
      maxHeapOvershoot' = maxHeapOvershoot,
      staleConfirmedLag' = staleConfirmedLag,
      unallocRequestInLive' = unallocRequestInLive,
    }
  }

  action step = any {
    mutatorAllocSmallDeferredStill,
    mutatorAllocLargeChargedStill,
    assignLastPhysicalMsection,
    concSweeperReclaimMatureOffStw,
    heapLimitRefillOrCollectSafe,
    stwFullImmixSweepAndPureDemandResize,
  }

  // Red-team negative mutant actions
  action buggyConcSweepClobbersYoungStill = all {
    youngChargedWords > 0,
    matureStillWords >= 64,
    // Legacy bug: writes conflated words_still_objs_ := liveMature, erasing youngChargedWords!
    matureStillWords' = matureStillWords - 64,
    youngChargedWords' = 0,
    vmOccupiedStillWords' = vmOccupiedStillWords - 64,
    youngDeferredWords' = youngDeferredWords,
    concSweepPendingFreed' = concSweepPendingFreed,
    mPoolWords' = mPoolWords,
    mAssignedWords' = mAssignedWords,
    maxHeapWords' = maxHeapWords,
    heapSizeWords' = heapSizeWords,
    fatalStackHeapCollision' = fatalStackHeapCollision,
    maxHeapOvershoot' = maxHeapOvershoot,
    majorConfirmedStillWords' = majorConfirmedStillWords,
    latestGcStillWords' = latestGcStillWords,
    bMinusWords' = bMinusWords,
    prevBytesAllocatedWords' = prevBytesAllocatedWords,
    nonMonotonicBytes' = nonMonotonicBytes,
    staleConfirmedLag' = staleConfirmedLag,
    unallocRequestInLive' = unallocRequestInLive,
  }

  action buggyPhantomFreeHeapLimitCollision = all {
    mAssignedWords == mPoolWords,
    matureStillWords >= MSECTION_WORDS,
    // Legacy bug: off-STW sweep decrements vmOccupiedStillWords without updating heapSizeWords,
    // fabricating >= MSECTION_WORDS phantom msection space when 0 physical msections remain!
    vmOccupiedStillWords' = vmOccupiedStillWords - MSECTION_WORDS,
    matureStillWords' = matureStillWords - MSECTION_WORDS,
    fatalStackHeapCollision' = true,
    youngChargedWords' = youngChargedWords,
    youngDeferredWords' = youngDeferredWords,
    concSweepPendingFreed' = concSweepPendingFreed,
    mPoolWords' = mPoolWords,
    mAssignedWords' = mAssignedWords,
    maxHeapWords' = maxHeapWords,
    heapSizeWords' = heapSizeWords,
    maxHeapOvershoot' = maxHeapOvershoot,
    majorConfirmedStillWords' = majorConfirmedStillWords,
    latestGcStillWords' = latestGcStillWords,
    bMinusWords' = bMinusWords,
    prevBytesAllocatedWords' = prevBytesAllocatedWords,
    nonMonotonicBytes' = nonMonotonicBytes,
    staleConfirmedLag' = staleConfirmedLag,
    unallocRequestInLive' = unallocRequestInLive,
  }

  action buggyPostSweepStaleConfirmedStill = all {
    matureStillWords >= 64,
    // Legacy bug in FULL_IMMIX / SWEEP_FINALIZE / FULL_COMPACT: records pre-sweep vmOccupiedStillWords!
    matureStillWords' = matureStillWords - 64,
    majorConfirmedStillWords' = vmOccupiedStillWords,
    vmOccupiedStillWords' = vmOccupiedStillWords - 64,
    staleConfirmedLag' = true,
    youngChargedWords' = youngChargedWords,
    youngDeferredWords' = youngDeferredWords,
    concSweepPendingFreed' = concSweepPendingFreed,
    mPoolWords' = mPoolWords,
    mAssignedWords' = mAssignedWords,
    maxHeapWords' = maxHeapWords,
    heapSizeWords' = heapSizeWords,
    fatalStackHeapCollision' = fatalStackHeapCollision,
    maxHeapOvershoot' = maxHeapOvershoot,
    latestGcStillWords' = latestGcStillWords,
    bMinusWords' = bMinusWords,
    prevBytesAllocatedWords' = prevBytesAllocatedWords,
    nonMonotonicBytes' = nonMonotonicBytes,
    unallocRequestInLive' = unallocRequestInLive,
  }

  action buggyResizeBakeUnallocatedRequest = all {
    latestGcStillWords' = vmOccupiedStillWords + 32,
    unallocRequestInLive' = true,
    matureStillWords' = matureStillWords,
    youngChargedWords' = youngChargedWords,
    youngDeferredWords' = youngDeferredWords,
    vmOccupiedStillWords' = vmOccupiedStillWords,
    concSweepPendingFreed' = concSweepPendingFreed,
    mPoolWords' = mPoolWords,
    mAssignedWords' = mAssignedWords,
    maxHeapWords' = maxHeapWords,
    heapSizeWords' = heapSizeWords,
    fatalStackHeapCollision' = fatalStackHeapCollision,
    maxHeapOvershoot' = maxHeapOvershoot,
    majorConfirmedStillWords' = majorConfirmedStillWords,
    bMinusWords' = bMinusWords,
    prevBytesAllocatedWords' = prevBytesAllocatedWords,
    nonMonotonicBytes' = nonMonotonicBytes,
    staleConfirmedLag' = staleConfirmedLag,
  }

  action stepNegConcSweepClobbersYoung = any { step, buggyConcSweepClobbersYoungStill }
  action stepNegPhantomFreeCollision = any { step, buggyPhantomFreeHeapLimitCollision }
  action stepNegPostSweepStaleConfirmed = any { step, buggyPostSweepStaleConfirmedStill }
  action stepNegResizeBakeUnallocated = any { step, buggyResizeBakeUnallocatedRequest }

  val invOrthogonalLedgerConservation =
    (vmOccupiedStillWords == matureStillWords + youngChargedWords) and
    (matureStillWords >= 0) and
    (youngChargedWords >= 0) and
    (youngDeferredWords >= 0)

  val invDecoupledPoolAndBudgetSafe =
    not(fatalStackHeapCollision) and
    not(maxHeapOvershoot) and
    (mAssignedWords <= mPoolWords) and
    (mAssignedWords + vmOccupiedStillWords <= maxHeapWords) and
    (heapSizeWords == mPoolWords + vmOccupiedStillWords)

  val invPostSweepAndMonotonicAlloc =
    not(staleConfirmedLag) and
    not(unallocRequestInLive) and
    not(nonMonotonicBytes)

  val invAll =
    invOrthogonalLedgerConservation and
    invDecoupledPoolAndBudgetSafe and
    invPostSweepAndMonotonicAlloc

  run orthogonalConcSweepAndYoungAllocTest =
    init
      .then(mutatorAllocSmallDeferredStill)
      .then(mutatorAllocLargeChargedStill)
      .then(concSweeperReclaimMatureOffStw)
      .then(assignLastPhysicalMsection)
      .then(heapLimitRefillOrCollectSafe)
      .expect(invAll)

  run fullImmixPureDemandAndMonotonicTest =
    init
      .then(mutatorAllocLargeChargedStill)
      .then(stwFullImmixSweepAndPureDemandResize)
      .then(mutatorAllocSmallDeferredStill)
      .expect(invAll)
}
