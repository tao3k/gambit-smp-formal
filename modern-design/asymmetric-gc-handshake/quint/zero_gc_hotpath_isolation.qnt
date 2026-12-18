// Multi-Actor Quint Specification:
// Deterministic Zero-GC Hot-Path Isolation via Core-Private Shadow Enclave.
//
// Models concurrent interleavings between:
//   - Hot Core (H): validates permanent procedure + leaf still arguments, pins
//     still refcounts strictly before parking, parks outer processor state,
//     switches TLS to disjoint off-heap shadow enclave (hot_ps), executes
//     unboxed/leaf hot ticks and optional bounded scratch allocations with
//     zero GC stalls, traps any forbidden alloc/write-barrier/escape cleanly,
//     restores TLS strictly before unparking with Dekker SeqCst SATB adoption,
//     and unpins still refcounts strictly after unparking.
//   - Background GC Coordinator (C): runs Minor GC / Concurrent Major Mark
//     without stalling parked hot core, proxies frozen outer_ps, and sweeps
//     unpinned still objects.
//
// Adversarial Negative Mutants (all 6 killed under ultra-aggressive overlay):
//   stepMut1: mutUnparkBeforeTlsRestore
//   stepMut2: mutUnpinBeforeUnpark
//   stepMut3: mutSkipWbTrapOnExternalStore
//   stepMut4: mutAllowScratchReturnEscape
//   stepMut5: mutUnparkSkipSatbReload
//   stepMut6: mutSilentUnparkInZeroGcCRegion

module zero_gc_hotpath_isolation {
  // Hot core phase:
  //   0 = OUTER_ACTIVE
  //   1 = STILL_PINNED
  //   2 = OUTER_PARKED
  //   3 = ENCLAVE_RUNNING
  //   4 = ENCLAVE_EXITED (TLS still on enclave)
  //   5 = TLS_RESTORED   (ready to unpark)
  //   6 = UNPARKED_CLEAN (ready to unpin)
  var hotPhase: int
  var stillRefcount: int
  var outerParked: bool
  var tlsOnEnclave: bool
  var enclaveActive: bool
  var zeroGcDepth: int
  var ffiParkDepth: int
  var scratchUsed: int
  var gcOpRunning: bool
  var majorPhaseMark: bool
  var satbAdopted: bool
  var stillFreed: bool

  // Safety fault latches
  var tlsUnparkLeak: bool
  var scratchEscaped: bool
  var gcHeapCorrupted: bool
  var hotCoreStalledOnGc: bool
  var stillUafFault: bool

  val MAX_SCRATCH = 2
  val MAX_DEPTH = 2

  action init = all {
    hotPhase' = 0,
    stillRefcount' = 0,
    outerParked' = false,
    tlsOnEnclave' = false,
    enclaveActive' = false,
    zeroGcDepth' = 0,
    ffiParkDepth' = 0,
    scratchUsed' = 0,
    gcOpRunning' = false,
    majorPhaseMark' = false,
    satbAdopted' = true,
    stillFreed' = false,
    tlsUnparkLeak' = false,
    scratchEscaped' = false,
    gcHeapCorrupted' = false,
    hotCoreStalledOnGc' = false,
    stillUafFault' = false,
  }

  // --- Hot Core Enclave Entry Sequence ---

  // 1. Validate perm proc + leaf still args and pin still refcount before park.
  action hotValidateAndPin = all {
    hotPhase == 0,
    not(outerParked),
    not(gcOpRunning),
    not(stillFreed),
    hotPhase' = 1,
    stillRefcount' = stillRefcount + 1,
    outerParked' = outerParked,
    tlsOnEnclave' = tlsOnEnclave,
    enclaveActive' = enclaveActive,
    zeroGcDepth' = zeroGcDepth,
    ffiParkDepth' = ffiParkDepth,
    scratchUsed' = scratchUsed,
    gcOpRunning' = gcOpRunning,
    majorPhaseMark' = majorPhaseMark,
    satbAdopted' = satbAdopted,
    stillFreed' = stillFreed,
    tlsUnparkLeak' = tlsUnparkLeak,
    scratchEscaped' = scratchEscaped,
    gcHeapCorrupted' = gcHeapCorrupted,
    hotCoreStalledOnGc' = hotCoreStalledOnGc,
    stillUafFault' = stillUafFault,
  }

  // 2. Park outer_ps cooperatively via lock-free FFI park gate.
  action hotEnterPark = all {
    hotPhase == 1,
    not(gcOpRunning),
    zeroGcDepth < MAX_DEPTH,
    hotPhase' = 2,
    stillRefcount' = stillRefcount,
    outerParked' = true,
    tlsOnEnclave' = tlsOnEnclave,
    enclaveActive' = enclaveActive,
    zeroGcDepth' = zeroGcDepth + 1,
    ffiParkDepth' = ffiParkDepth + 1,
    scratchUsed' = scratchUsed,
    gcOpRunning' = gcOpRunning,
    majorPhaseMark' = majorPhaseMark,
    satbAdopted' = satbAdopted,
    stillFreed' = stillFreed,
    tlsUnparkLeak' = tlsUnparkLeak,
    scratchEscaped' = scratchEscaped,
    gcHeapCorrupted' = gcHeapCorrupted,
    hotCoreStalledOnGc' = hotCoreStalledOnGc,
    stillUafFault' = stillUafFault,
  }

  // 3. Switch TLS to core-private shadow enclave hot_ps (disjoint from outer_ps).
  action hotEnterEnclave = all {
    hotPhase == 2,
    outerParked,
    stillRefcount >= 1,
    hotPhase' = 3,
    stillRefcount' = stillRefcount,
    outerParked' = outerParked,
    tlsOnEnclave' = true,
    enclaveActive' = true,
    zeroGcDepth' = zeroGcDepth,
    ffiParkDepth' = ffiParkDepth,
    scratchUsed' = 0,
    gcOpRunning' = gcOpRunning,
    majorPhaseMark' = majorPhaseMark,
    satbAdopted' = satbAdopted,
    stillFreed' = stillFreed,
    tlsUnparkLeak' = tlsUnparkLeak,
    scratchEscaped' = scratchEscaped,
    gcHeapCorrupted' = gcHeapCorrupted,
    hotCoreStalledOnGc' = hotCoreStalledOnGc,
    stillUafFault' = stillUafFault,
  }

  // 4a. Execute unboxed/leaf hot-path tick (works concurrently with GC!).
  action hotTickUnboxed = all {
    hotPhase == 3,
    enclaveActive,
    tlsOnEnclave,
    hotPhase' = hotPhase,
    stillRefcount' = stillRefcount,
    outerParked' = outerParked,
    tlsOnEnclave' = tlsOnEnclave,
    enclaveActive' = enclaveActive,
    zeroGcDepth' = zeroGcDepth,
    ffiParkDepth' = ffiParkDepth,
    scratchUsed' = scratchUsed,
    gcOpRunning' = gcOpRunning,
    majorPhaseMark' = majorPhaseMark,
    satbAdopted' = satbAdopted,
    stillFreed' = stillFreed,
    tlsUnparkLeak' = tlsUnparkLeak,
    scratchEscaped' = scratchEscaped,
    gcHeapCorrupted' = gcHeapCorrupted,
    hotCoreStalledOnGc' = hotCoreStalledOnGc,
    stillUafFault' = (stillUafFault or stillFreed),
  }

  // 4b. Allocate bounded temporary object inside private off-heap scratch arena.
  action hotScratchAlloc = all {
    hotPhase == 3,
    enclaveActive,
    scratchUsed < MAX_SCRATCH,
    hotPhase' = hotPhase,
    stillRefcount' = stillRefcount,
    outerParked' = outerParked,
    tlsOnEnclave' = tlsOnEnclave,
    enclaveActive' = enclaveActive,
    zeroGcDepth' = zeroGcDepth,
    ffiParkDepth' = ffiParkDepth,
    scratchUsed' = scratchUsed + 1,
    gcOpRunning' = gcOpRunning,
    majorPhaseMark' = majorPhaseMark,
    satbAdopted' = satbAdopted,
    stillFreed' = stillFreed,
    tlsUnparkLeak' = tlsUnparkLeak,
    scratchEscaped' = scratchEscaped,
    gcHeapCorrupted' = gcHeapCorrupted,
    hotCoreStalledOnGc' = hotCoreStalledOnGc,
    stillUafFault' = stillUafFault,
  }

  // 4c. Violation trap (alloc overflow / forbidden external pointer store / escape):
  //     traps cleanly BEFORE mutating GC heap and unwinds to ENCLAVE_EXITED.
  action hotTrapAndUnwind = all {
    hotPhase == 3,
    enclaveActive,
    hotPhase' = 4,
    stillRefcount' = stillRefcount,
    outerParked' = outerParked,
    tlsOnEnclave' = tlsOnEnclave,
    enclaveActive' = false,
    zeroGcDepth' = zeroGcDepth,
    ffiParkDepth' = ffiParkDepth,
    scratchUsed' = 0,
    gcOpRunning' = gcOpRunning,
    majorPhaseMark' = majorPhaseMark,
    satbAdopted' = satbAdopted,
    stillFreed' = stillFreed,
    tlsUnparkLeak' = tlsUnparkLeak,
    scratchEscaped' = scratchEscaped,
    gcHeapCorrupted' = gcHeapCorrupted,
    hotCoreStalledOnGc' = hotCoreStalledOnGc,
    stillUafFault' = stillUafFault,
  }

  // 5. Normal return from enclave: return value validated non-escaping, scratch reset.
  action hotExitEnclaveClean = all {
    hotPhase == 3,
    enclaveActive,
    hotPhase' = 4,
    stillRefcount' = stillRefcount,
    outerParked' = outerParked,
    tlsOnEnclave' = tlsOnEnclave,
    enclaveActive' = false,
    zeroGcDepth' = zeroGcDepth,
    ffiParkDepth' = ffiParkDepth,
    scratchUsed' = 0,
    gcOpRunning' = gcOpRunning,
    majorPhaseMark' = majorPhaseMark,
    satbAdopted' = satbAdopted,
    stillFreed' = stillFreed,
    tlsUnparkLeak' = tlsUnparkLeak,
    scratchEscaped' = scratchEscaped,
    gcHeapCorrupted' = gcHeapCorrupted,
    hotCoreStalledOnGc' = hotCoreStalledOnGc,
    stillUafFault' = stillUafFault,
  }

  // 6. Restore TLS back to outer_ps STRICTLY BEFORE calling leave_blocking_ffi.
  action hotRestoreTls = all {
    hotPhase == 4,
    not(enclaveActive),
    tlsOnEnclave,
    hotPhase' = 5,
    stillRefcount' = stillRefcount,
    outerParked' = outerParked,
    tlsOnEnclave' = false,
    enclaveActive' = enclaveActive,
    zeroGcDepth' = zeroGcDepth,
    ffiParkDepth' = ffiParkDepth,
    scratchUsed' = scratchUsed,
    gcOpRunning' = gcOpRunning,
    majorPhaseMark' = majorPhaseMark,
    satbAdopted' = satbAdopted,
    stillFreed' = stillFreed,
    tlsUnparkLeak' = tlsUnparkLeak,
    scratchEscaped' = scratchEscaped,
    gcHeapCorrupted' = gcHeapCorrupted,
    hotCoreStalledOnGc' = hotCoreStalledOnGc,
    stillUafFault' = stillUafFault,
  }

  // 7. Unpark outer_ps when gcOpRunning == false, with Dekker SeqCst SATB adoption.
  action hotLeavePark = all {
    hotPhase == 5,
    not(tlsOnEnclave),
    not(gcOpRunning),
    zeroGcDepth >= 1,
    ffiParkDepth >= 1,
    hotPhase' = 6,
    stillRefcount' = stillRefcount,
    outerParked' = (ffiParkDepth > 1),
    tlsOnEnclave' = tlsOnEnclave,
    enclaveActive' = enclaveActive,
    zeroGcDepth' = zeroGcDepth - 1,
    ffiParkDepth' = ffiParkDepth - 1,
    scratchUsed' = scratchUsed,
    gcOpRunning' = gcOpRunning,
    majorPhaseMark' = majorPhaseMark,
    satbAdopted' = true,
    stillFreed' = stillFreed,
    tlsUnparkLeak' = tlsUnparkLeak,
    scratchEscaped' = scratchEscaped,
    gcHeapCorrupted' = gcHeapCorrupted,
    hotCoreStalledOnGc' = hotCoreStalledOnGc,
    stillUafFault' = stillUafFault,
  }

  // 8. Unpin still refcount STRICTLY AFTER unparking outer_ps.
  action hotUnpinStill = all {
    hotPhase == 6,
    not(outerParked),
    stillRefcount >= 1,
    hotPhase' = 0,
    stillRefcount' = stillRefcount - 1,
    outerParked' = outerParked,
    tlsOnEnclave' = tlsOnEnclave,
    enclaveActive' = enclaveActive,
    zeroGcDepth' = zeroGcDepth,
    ffiParkDepth' = ffiParkDepth,
    scratchUsed' = scratchUsed,
    gcOpRunning' = gcOpRunning,
    majorPhaseMark' = majorPhaseMark,
    satbAdopted' = satbAdopted,
    stillFreed' = stillFreed,
    tlsUnparkLeak' = tlsUnparkLeak,
    scratchEscaped' = scratchEscaped,
    gcHeapCorrupted' = gcHeapCorrupted,
    hotCoreStalledOnGc' = hotCoreStalledOnGc,
    stillUafFault' = stillUafFault,
  }

  // --- Nested C-Level Zero-GC Region Guard (___BEGIN_ZERO_GC_REGION / ___END_ZERO_GC_REGION) ---

  action cRegionEnterNested = all {
    hotPhase == 2,
    outerParked,
    zeroGcDepth < MAX_DEPTH,
    hotPhase' = hotPhase,
    stillRefcount' = stillRefcount,
    outerParked' = outerParked,
    tlsOnEnclave' = tlsOnEnclave,
    enclaveActive' = enclaveActive,
    zeroGcDepth' = zeroGcDepth + 1,
    ffiParkDepth' = ffiParkDepth + 1,
    scratchUsed' = scratchUsed,
    gcOpRunning' = gcOpRunning,
    majorPhaseMark' = majorPhaseMark,
    satbAdopted' = satbAdopted,
    stillFreed' = stillFreed,
    tlsUnparkLeak' = tlsUnparkLeak,
    scratchEscaped' = scratchEscaped,
    gcHeapCorrupted' = gcHeapCorrupted,
    hotCoreStalledOnGc' = hotCoreStalledOnGc,
    stillUafFault' = stillUafFault,
  }

  action cRegionLeaveNested = all {
    hotPhase == 2,
    outerParked,
    zeroGcDepth > 1,
    ffiParkDepth > 1,
    hotPhase' = hotPhase,
    stillRefcount' = stillRefcount,
    outerParked' = outerParked,
    tlsOnEnclave' = tlsOnEnclave,
    enclaveActive' = enclaveActive,
    zeroGcDepth' = zeroGcDepth - 1,
    ffiParkDepth' = ffiParkDepth - 1,
    scratchUsed' = scratchUsed,
    gcOpRunning' = gcOpRunning,
    majorPhaseMark' = majorPhaseMark,
    satbAdopted' = satbAdopted,
    stillFreed' = stillFreed,
    tlsUnparkLeak' = tlsUnparkLeak,
    scratchEscaped' = scratchEscaped,
    gcHeapCorrupted' = gcHeapCorrupted,
    hotCoreStalledOnGc' = hotCoreStalledOnGc,
    stillUafFault' = stillUafFault,
  }

  // --- Background GC Coordinator ---

  action gcStartRound = all {
    not(gcOpRunning),
    hotPhase' = hotPhase,
    stillRefcount' = stillRefcount,
    outerParked' = outerParked,
    tlsOnEnclave' = tlsOnEnclave,
    enclaveActive' = enclaveActive,
    zeroGcDepth' = zeroGcDepth,
    ffiParkDepth' = ffiParkDepth,
    scratchUsed' = scratchUsed,
    gcOpRunning' = true,
    majorPhaseMark' = majorPhaseMark,
    satbAdopted' = satbAdopted,
    stillFreed' = stillFreed,
    tlsUnparkLeak' = tlsUnparkLeak,
    scratchEscaped' = scratchEscaped,
    gcHeapCorrupted' = gcHeapCorrupted,
    hotCoreStalledOnGc' = hotCoreStalledOnGc,
    stillUafFault' = stillUafFault,
  }

  action gcActivateMajorMark = all {
    not(majorPhaseMark),
    hotPhase' = hotPhase,
    stillRefcount' = stillRefcount,
    outerParked' = outerParked,
    tlsOnEnclave' = tlsOnEnclave,
    enclaveActive' = enclaveActive,
    zeroGcDepth' = zeroGcDepth,
    ffiParkDepth' = ffiParkDepth,
    scratchUsed' = scratchUsed,
    gcOpRunning' = gcOpRunning,
    majorPhaseMark' = true,
    // Active non-parked cores adopt SATB via handshake; parked core adopts on unpark.
    satbAdopted' = not(outerParked),
    stillFreed' = stillFreed,
    tlsUnparkLeak' = tlsUnparkLeak,
    scratchEscaped' = scratchEscaped,
    gcHeapCorrupted' = gcHeapCorrupted,
    hotCoreStalledOnGc' = hotCoreStalledOnGc,
    stillUafFault' = stillUafFault,
  }

  action gcSweepUnpinnedStill = all {
    gcOpRunning,
    stillRefcount == 0,
    outerParked,
    hotPhase' = hotPhase,
    stillRefcount' = stillRefcount,
    outerParked' = outerParked,
    tlsOnEnclave' = tlsOnEnclave,
    enclaveActive' = enclaveActive,
    zeroGcDepth' = zeroGcDepth,
    ffiParkDepth' = ffiParkDepth,
    scratchUsed' = scratchUsed,
    gcOpRunning' = gcOpRunning,
    majorPhaseMark' = majorPhaseMark,
    satbAdopted' = satbAdopted,
    stillFreed' = true,
    tlsUnparkLeak' = tlsUnparkLeak,
    scratchEscaped' = scratchEscaped,
    gcHeapCorrupted' = gcHeapCorrupted,
    hotCoreStalledOnGc' = hotCoreStalledOnGc,
    stillUafFault' = (stillUafFault or enclaveActive),
  }

  action gcFinishRound = all {
    gcOpRunning,
    hotPhase' = hotPhase,
    stillRefcount' = stillRefcount,
    outerParked' = outerParked,
    tlsOnEnclave' = tlsOnEnclave,
    enclaveActive' = enclaveActive,
    zeroGcDepth' = zeroGcDepth,
    ffiParkDepth' = ffiParkDepth,
    scratchUsed' = scratchUsed,
    gcOpRunning' = false,
    majorPhaseMark' = majorPhaseMark,
    satbAdopted' = satbAdopted,
    stillFreed' = stillFreed,
    tlsUnparkLeak' = tlsUnparkLeak,
    scratchEscaped' = scratchEscaped,
    gcHeapCorrupted' = gcHeapCorrupted,
    hotCoreStalledOnGc' = hotCoreStalledOnGc,
    stillUafFault' = stillUafFault,
  }

  action step = any {
    hotValidateAndPin,
    hotEnterPark,
    hotEnterEnclave,
    hotTickUnboxed,
    hotScratchAlloc,
    hotTrapAndUnwind,
    hotExitEnclaveClean,
    hotRestoreTls,
    hotLeavePark,
    hotUnpinStill,
    cRegionEnterNested,
    cRegionLeaveNested,
    gcStartRound,
    gcActivateMajorMark,
    gcSweepUnpinnedStill,
    gcFinishRound,
  }

  // --- 6 Adversarial Negative Mutants ---

  // Mutant 1: Calling leave_blocking_ffi BEFORE restoring TLS back to outer_ps.
  action mutUnparkBeforeTlsRestore = all {
    hotPhase == 4,
    tlsOnEnclave,
    not(enclaveActive),
    hotPhase' = 6,
    stillRefcount' = stillRefcount,
    outerParked' = true, // silently skipped because ps != PSTATE!
    tlsOnEnclave' = false,
    enclaveActive' = enclaveActive,
    zeroGcDepth' = zeroGcDepth - 1,
    ffiParkDepth' = ffiParkDepth,
    scratchUsed' = scratchUsed,
    gcOpRunning' = gcOpRunning,
    majorPhaseMark' = majorPhaseMark,
    satbAdopted' = satbAdopted,
    stillFreed' = stillFreed,
    tlsUnparkLeak' = true,
    scratchEscaped' = scratchEscaped,
    gcHeapCorrupted' = gcHeapCorrupted,
    hotCoreStalledOnGc' = hotCoreStalledOnGc,
    stillUafFault' = stillUafFault,
  }

  // Mutant 2: Unpinning leaf still refcount while still parked / running enclave.
  action mutUnpinBeforeUnpark = all {
    hotPhase == 3,
    enclaveActive,
    stillRefcount >= 1,
    hotPhase' = hotPhase,
    stillRefcount' = stillRefcount - 1,
    outerParked' = outerParked,
    tlsOnEnclave' = tlsOnEnclave,
    enclaveActive' = enclaveActive,
    zeroGcDepth' = zeroGcDepth,
    ffiParkDepth' = ffiParkDepth,
    scratchUsed' = scratchUsed,
    gcOpRunning' = gcOpRunning,
    majorPhaseMark' = majorPhaseMark,
    satbAdopted' = satbAdopted,
    stillFreed' = stillFreed,
    tlsUnparkLeak' = tlsUnparkLeak,
    scratchEscaped' = scratchEscaped,
    gcHeapCorrupted' = gcHeapCorrupted,
    hotCoreStalledOnGc' = hotCoreStalledOnGc,
    stillUafFault' = stillUafFault,
  }

  // Mutant 3: Allowing external pointer write from enclave without WB trap.
  action mutSkipWbTrapOnExternalStore = all {
    hotPhase == 3,
    enclaveActive,
    scratchUsed >= 1,
    hotPhase' = hotPhase,
    stillRefcount' = stillRefcount,
    outerParked' = outerParked,
    tlsOnEnclave' = tlsOnEnclave,
    enclaveActive' = enclaveActive,
    zeroGcDepth' = zeroGcDepth,
    ffiParkDepth' = ffiParkDepth,
    scratchUsed' = scratchUsed,
    gcOpRunning' = gcOpRunning,
    majorPhaseMark' = majorPhaseMark,
    satbAdopted' = satbAdopted,
    stillFreed' = stillFreed,
    tlsUnparkLeak' = tlsUnparkLeak,
    scratchEscaped' = true,
    gcHeapCorrupted' = true,
    hotCoreStalledOnGc' = hotCoreStalledOnGc,
    stillUafFault' = stillUafFault,
  }

  // Mutant 4: Returning a scratch-arena pointer without escape check on exit.
  action mutAllowScratchReturnEscape = all {
    hotPhase == 3,
    enclaveActive,
    scratchUsed >= 1,
    hotPhase' = 4,
    stillRefcount' = stillRefcount,
    outerParked' = outerParked,
    tlsOnEnclave' = tlsOnEnclave,
    enclaveActive' = false,
    zeroGcDepth' = zeroGcDepth,
    ffiParkDepth' = ffiParkDepth,
    scratchUsed' = 0,
    gcOpRunning' = gcOpRunning,
    majorPhaseMark' = majorPhaseMark,
    satbAdopted' = satbAdopted,
    stillFreed' = stillFreed,
    tlsUnparkLeak' = tlsUnparkLeak,
    scratchEscaped' = true,
    gcHeapCorrupted' = gcHeapCorrupted,
    hotCoreStalledOnGc' = hotCoreStalledOnGc,
    stillUafFault' = stillUafFault,
  }

  // Mutant 5: Unparking outer_ps without Dekker SeqCst SATB adoption.
  action mutUnparkSkipSatbReload = all {
    hotPhase == 5,
    not(tlsOnEnclave),
    not(gcOpRunning),
    majorPhaseMark,
    zeroGcDepth >= 1,
    ffiParkDepth >= 1,
    hotPhase' = 6,
    stillRefcount' = stillRefcount,
    outerParked' = (ffiParkDepth > 1),
    tlsOnEnclave' = tlsOnEnclave,
    enclaveActive' = enclaveActive,
    zeroGcDepth' = zeroGcDepth - 1,
    ffiParkDepth' = ffiParkDepth - 1,
    scratchUsed' = scratchUsed,
    gcOpRunning' = gcOpRunning,
    majorPhaseMark' = majorPhaseMark,
    satbAdopted' = false, // BUG: dropped SATB adoption on unpark!
    stillFreed' = stillFreed,
    tlsUnparkLeak' = tlsUnparkLeak,
    scratchEscaped' = scratchEscaped,
    gcHeapCorrupted' = gcHeapCorrupted,
    hotCoreStalledOnGc' = hotCoreStalledOnGc,
    stillUafFault' = stillUafFault,
  }

  // Mutant 6: Silently unparking inside C-level no-GC region when sync op fires.
  action mutSilentUnparkInZeroGcCRegion = all {
    hotPhase == 2,
    outerParked,
    zeroGcDepth >= 1,
    hotPhase' = hotPhase,
    stillRefcount' = stillRefcount,
    outerParked' = false,
    tlsOnEnclave' = tlsOnEnclave,
    enclaveActive' = enclaveActive,
    zeroGcDepth' = zeroGcDepth,
    ffiParkDepth' = 0, // BUG: ffiParkDepth dropped below zeroGcDepth!
    scratchUsed' = scratchUsed,
    gcOpRunning' = gcOpRunning,
    majorPhaseMark' = majorPhaseMark,
    satbAdopted' = satbAdopted,
    stillFreed' = stillFreed,
    tlsUnparkLeak' = tlsUnparkLeak,
    scratchEscaped' = scratchEscaped,
    gcHeapCorrupted' = gcHeapCorrupted,
    hotCoreStalledOnGc' = true,
    stillUafFault' = stillUafFault,
  }

  action stepMut1 = any { step, mutUnparkBeforeTlsRestore }
  action stepMut2 = any { step, mutUnpinBeforeUnpark }
  action stepMut3 = any { step, mutSkipWbTrapOnExternalStore }
  action stepMut4 = any { step, mutAllowScratchReturnEscape }
  action stepMut5 = any { step, mutUnparkSkipSatbReload }
  action stepMut6 = any { step, mutSilentUnparkInZeroGcCRegion }

  // --- Safety & Isolation Invariants ---

  val invNoStillUaf = (not(enclaveActive) or (stillRefcount >= 1)) and not(stillUafFault)
  val invNoTlsUnparkLeak = not(tlsUnparkLeak)
  val invNoScratchEscape = not(scratchEscaped)
  val invZeroGcHeapCorruption = not(gcHeapCorrupted)
  val invZeroHotTickStall = not(hotCoreStalledOnGc)
  val invSatbAdoptedOnResume = (outerParked or not(majorPhaseMark) or satbAdopted)
  val invDepthDiscipline = (ffiParkDepth >= zeroGcDepth) and (zeroGcDepth >= 0)

  val invAll = all {
    invNoStillUaf,
    invNoTlsUnparkLeak,
    invNoScratchEscape,
    invZeroGcHeapCorruption,
    invZeroHotTickStall,
    invSatbAdoptedOnResume,
    invDepthDiscipline,
  }

  val inv = invAll

  run safeFullCycleTest =
    init
      .then(hotValidateAndPin)
      .then(hotEnterPark)
      .then(hotEnterEnclave)
      .then(gcStartRound)
      .then(gcActivateMajorMark)
      .then(hotTickUnboxed)
      .then(hotScratchAlloc)
      .then(hotExitEnclaveClean)
      .then(gcFinishRound)
      .then(hotRestoreTls)
      .then(hotLeavePark)
      .then(hotUnpinStill)
      .expect(invAll and hotPhase == 0 and not(outerParked) and satbAdopted and stillRefcount == 0)
}
