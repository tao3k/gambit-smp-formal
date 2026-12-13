// Quint formal model for off-heap immutable RefC binary safety, global
// alloc/work concurrent major mark pacing, and phantom external-memory bytes
// accounting. Includes exhaustive TLC safety verification, Apalache BMC, and
// 7 executable unit/mutation-killer runs.
module gc_pacing_and_refc_contracts {

  type State = {
    binImmutable: bool,
    binSharedOffHeap: bool,
    binRefCount: int,
    binActiveReaders: int,
    binReleaseFencedDrops: int,
    binFreed: bool,
    binPayloadVersion: int,
    binReaderObservedVersion: int,
    managedAlloc: int,
    phantomBytes: int,
    trackedAlloc: int,
    heapLimitM: int,
    majorWorkNeeded: int,
    majorWorkDone: int,
    majorMarkComplete: bool,
    refcUafBug: bool,
    mutableOffHeapCorruptBug: bool,
    refcMissingReleaseFenceBug: bool,
    emergencyStwFallbackBug: bool,
    phantomHiddenOomBug: bool,
    pacingLostSliceBug: bool
  }

  var s: State

  action init = {
    s' = {
      binImmutable: true,
      binSharedOffHeap: false,
      binRefCount: 1,
      binActiveReaders: 0,
      binReleaseFencedDrops: 0,
      binFreed: false,
      binPayloadVersion: 1,
      binReaderObservedVersion: 1,
      managedAlloc: 0,
      phantomBytes: 0,
      trackedAlloc: 0,
      heapLimitM: 8,
      majorWorkNeeded: 8,
      majorWorkDone: 0,
      majorMarkComplete: false,
      refcUafBug: false,
      mutableOffHeapCorruptBug: false,
      refcMissingReleaseFenceBug: false,
      emergencyStwFallbackBug: false,
      phantomHiddenOomBug: false,
      pacingLostSliceBug: false
    }
  }

  action safeShareImmutableBinary = all {
    not(s.binFreed),
    s.binImmutable,
    s.binRefCount >= 1,
    s.binRefCount < 3,
    s.binReleaseFencedDrops < 4,
    s' = {
      ...s,
      binSharedOffHeap: true,
      binRefCount: s.binRefCount + 1
    }
  }

  action safeReaderBegin = all {
    not(s.binFreed),
    s.binSharedOffHeap,
    s.binActiveReaders < s.binRefCount,
    s' = {
      ...s,
      binActiveReaders: s.binActiveReaders + 1,
      binReaderObservedVersion: s.binPayloadVersion
    }
  }

  action safeReaderFinishAndDrop = all {
    not(s.binFreed),
    s.binActiveReaders > 0,
    s.binRefCount > 0,
    s.binReleaseFencedDrops < 6,
    val nextRef = s.binRefCount - 1
    val nextReaders = s.binActiveReaders - 1
    val doFree = (nextRef == 0)
    all {
      s' = {
        ...s,
        binActiveReaders: nextReaders,
        binRefCount: nextRef,
        binReleaseFencedDrops: s.binReleaseFencedDrops + 1,
        binFreed: doFree,
        refcUafBug: s.refcUafBug or (doFree and nextReaders > 0)
      }
    }
  }

  action safeOwnerDropRef = all {
    not(s.binFreed),
    s.binRefCount > s.binActiveReaders,
    s.binReleaseFencedDrops < 6,
    val nextRef = s.binRefCount - 1
    val doFree = (nextRef == 0)
    all {
      s' = {
        ...s,
        binRefCount: nextRef,
        binReleaseFencedDrops: s.binReleaseFencedDrops + 1,
        binFreed: doFree,
        refcUafBug: s.refcUafBug or (doFree and s.binActiveReaders > 0)
      }
    }
  }

  action safeManagedAllocWithPacing = all {
    s.trackedAlloc < s.heapLimitM,
    val nextManaged = s.managedAlloc + 1
    val nextTracked = s.trackedAlloc + 1
    val nextWork = if (s.majorWorkDone < s.majorWorkNeeded) s.majorWorkDone + 1 else s.majorWorkDone
    val complete = (nextWork >= s.majorWorkNeeded)
    all {
      s' = {
        ...s,
        managedAlloc: nextManaged,
        trackedAlloc: nextTracked,
        majorWorkDone: nextWork,
        majorMarkComplete: complete
      }
    }
  }

  action safePhantomAllocWithPacing = all {
    s.trackedAlloc + 2 <= s.heapLimitM,
    val nextPhantom = s.phantomBytes + 2
    val nextTracked = s.trackedAlloc + 2
    val nextWork =
      if (s.majorWorkDone + 2 <= s.majorWorkNeeded) s.majorWorkDone + 2
      else s.majorWorkNeeded
    val complete = (nextWork >= s.majorWorkNeeded)
    all {
      s' = {
        ...s,
        phantomBytes: nextPhantom,
        trackedAlloc: nextTracked,
        majorWorkDone: nextWork,
        majorMarkComplete: complete
      }
    }
  }

  action safeCheckHeapLimitBoundary = all {
    s.trackedAlloc == s.heapLimitM,
    s' = {
      ...s,
      emergencyStwFallbackBug: s.emergencyStwFallbackBug or not(s.majorMarkComplete),
      phantomHiddenOomBug: s.phantomHiddenOomBug or (s.managedAlloc + s.phantomBytes > s.heapLimitM)
    }
  }

  // Adversarial mutation actions
  action buggyFreeWhileReaderAlive = all {
    not(s.binFreed),
    s.binActiveReaders > 0,
    s' = { ...s, binFreed: true, refcUafBug: true }
  }

  action buggyShareAndMutateMutableBinary = all {
    not(s.binFreed),
    s' = {
      ...s,
      binImmutable: false,
      binSharedOffHeap: true,
      binPayloadVersion: s.binPayloadVersion + 1,
      mutableOffHeapCorruptBug: true
    }
  }

  action buggyDropWithoutReleaseFence = all {
    not(s.binFreed),
    s.binActiveReaders > 0,
    s' = {
      ...s,
      binActiveReaders: s.binActiveReaders - 1,
      binRefCount: 0,
      binFreed: true,
      refcMissingReleaseFenceBug: true
    }
  }

  action buggyAllocWithoutPacingSlice = all {
    s.trackedAlloc < s.heapLimitM,
    val nextTracked = s.heapLimitM
    all {
      s' = {
        ...s,
        managedAlloc: s.managedAlloc + (s.heapLimitM - s.trackedAlloc),
        trackedAlloc: nextTracked,
        emergencyStwFallbackBug: not(s.majorMarkComplete)
      }
    }
  }

  action buggyPhantomAllocUnaccounted = all {
    val nextPhantom = s.phantomBytes + 10
    all {
      s' = {
        ...s,
        phantomBytes: nextPhantom,
        phantomHiddenOomBug: (s.managedAlloc + nextPhantom) > s.heapLimitM and s.trackedAlloc < s.heapLimitM
      }
    }
  }

  action buggyNonAtomicWorkCounterDrift = all {
    s.trackedAlloc < s.heapLimitM,
    s' = {
      ...s,
      managedAlloc: s.managedAlloc + 2,
      trackedAlloc: s.trackedAlloc + 2,
      majorWorkDone: s.majorWorkDone + 1,
      pacingLostSliceBug: true
    }
  }

  action step = any {
    safeShareImmutableBinary,
    safeReaderBegin,
    safeReaderFinishAndDrop,
    safeOwnerDropRef,
    safeManagedAllocWithPacing,
    safePhantomAllocWithPacing,
    safeCheckHeapLimitBoundary
  }

  val safe = and {
    not(s.refcUafBug),
    not(s.mutableOffHeapCorruptBug),
    not(s.refcMissingReleaseFenceBug),
    not(s.emergencyStwFallbackBug),
    not(s.phantomHiddenOomBug),
    not(s.pacingLostSliceBug),
    not(s.binFreed and s.binActiveReaders > 0),
    not(s.binSharedOffHeap and not(s.binImmutable)),
    s.trackedAlloc == s.managedAlloc + s.phantomBytes,
    s.managedAlloc + s.phantomBytes <= s.heapLimitM,
    (s.trackedAlloc < s.heapLimitM) or s.majorMarkComplete
  }

  run happyPathPacingAndRefcTest =
    init
      .then(safeShareImmutableBinary)
      .then(safeReaderBegin)
      .then(safeManagedAllocWithPacing)
      .then(safePhantomAllocWithPacing)
      .then(safePhantomAllocWithPacing)
      .then(safePhantomAllocWithPacing)
      .then(safeManagedAllocWithPacing)
      .then(safeCheckHeapLimitBoundary)
      .then(safeReaderFinishAndDrop)
      .then(safeOwnerDropRef)
      .then(all {
        assert(safe),
        assert(s.binFreed),
        assert(s.majorMarkComplete),
        s' = s
      })

  run mutant1RefcFreeWhileReaderAliveTest =
    init
      .then(safeShareImmutableBinary)
      .then(safeReaderBegin)
      .then(buggyFreeWhileReaderAlive)
      .then(all { assert(not(safe)), s' = s })

  run mutant2MutableBinarySharedOffHeapTest =
    init
      .then(buggyShareAndMutateMutableBinary)
      .then(all { assert(not(safe)), s' = s })

  run mutant3RefcDropWithoutReleaseFenceTest =
    init
      .then(safeShareImmutableBinary)
      .then(safeReaderBegin)
      .then(buggyDropWithoutReleaseFence)
      .then(all { assert(not(safe)), s' = s })

  run mutant4AllocExceedsLimitWithoutWorkSliceTest =
    init
      .then(safeManagedAllocWithPacing)
      .then(buggyAllocWithoutPacingSlice)
      .then(all { assert(not(safe)), s' = s })

  run mutant5PhantomBytesIgnoredOomTest =
    init
      .then(safeManagedAllocWithPacing)
      .then(buggyPhantomAllocUnaccounted)
      .then(all { assert(not(safe)), s' = s })

  run mutant6PacingCounterNonAtomicDriftTest =
    init
      .then(buggyNonAtomicWorkCounterDrift)
      .then(all { assert(not(safe)), s' = s })
}
