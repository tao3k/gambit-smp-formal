// Adversarial 2D Cross-Axis Orthogonal Seam Quint Model:
//   Axis 1 (Orthogonal Zero-GC Layer): Scoped Request Arena + Two-Phase Safe
//     Boundary Export (Path R3: parked O(1) bump-reset arena, Phase 1 leaf
//     validation/staging strictly within [arena_base, hot_hp], TLS restore +
//     Dekker SeqCst unpark + Tier/WB re-sync, Phase 2 movable-young bump or
//     young-marked still materialization).
//   Axis 2 (Two-Tier Adaptive Managed GC Layer): Tier 1 Flat-Copy (p1) /
//     Zero-STW Core-Private Local Nursery (SMP) <-> Tier 2 Generational
//     Concurrent Immix + Yuasa SATB + Pause-SLA Closed-Loop + Dynamic VM Resize.
//
// Actively hunts 2D cross-axis interleaving bugs between P0 (Microservice
// Request Arena worker) and P1 (GC Coordinator / VM Resizer / Concurrent Major)
// with 7 concrete red-team seam mutants (all 7 killed under deep search).

module two_d_seam_base {

  pure val ARENA_CAP : int = 64
  pure val HEAP_LIMIT : int = 128

  // ===== Axis 2: VM-wide Managed GC State =====
  var vmProcs : int                 // 1 | 4
  var vmTier : str                  // "flat_copy" | "gen_concurrent"
  var hasMature : bool
  var majorPhase : str              // "idle" | "im_sync" | "mark" | "remark" | "sweep"
  var majorEpoch : int
  var stwActive : bool
  var pauseSlaActive : bool

  // ===== Axis 1: P0 Request Arena Worker State =====
  var p0Phase : str                 // "mutator" | "pinned" | "parked" | "enclave" | "staged" | "unparked"
  var p0TlsOnEnclave : bool
  var p0Parked : bool
  var p0StillArgPinned : bool
  var p0BlockingWait : bool
  var p0ArenaHp : int               // actual bump pointer inside [0..ARENA_CAP]
  var p0StagedValid : bool
  var p0StagedBytes : int
  var p0StagedIsLeaf : bool
  var p0StagedWithinHp : bool
  var p0OuterHp : int               // outer_ps->hp inside [0..HEAP_LIMIT]
  var p0WbTierSilent : bool
  var p0WbMask : str                // "silent" | "gen_align" | "satb_trap"
  var p0SatbActive : bool
  var p0ReturnedRawArenaPtr : bool
  var p0ExportedStillEpoch : int    // -1 = none, >=0 = allocation epoch
  var p0ExportedStillYoung : bool   // true = young/black (protected from active sweep)

  // ===== Fault Latches (must stay false in hardened model) =====
  var faultStaleWbAfterUnpark : bool
  var faultManagedAllocWhileParked : bool
  var faultReadPastArenaHp : bool
  var faultMovableHpOverflow : bool
  var faultArgFreedWhileInEnclave : bool
  var faultNonLeafExported : bool
  var faultSweepFreedFreshExport : bool
  var stepCount : int

  pure def expectedWbMask(tier: str, procs: int, hasMat: bool, satb: bool): str =
    if (satb) "satb_trap"
    else if (tier == "flat_copy" and procs <= 1 and not(hasMat)) "silent"
    else "gen_align"

  pure def expectedTierSilent(tier: str, procs: int, hasMat: bool, satb: bool): bool =
    (tier == "flat_copy" and procs <= 1 and not(hasMat) and not(satb))

  pure def phaseNeedsSatb(ph: str): bool =
    (ph == "im_sync" or ph == "mark")

  action init = all {
    vmProcs' = 1,
    vmTier' = "flat_copy",
    hasMature' = false,
    majorPhase' = "idle",
    majorEpoch' = 1,
    stwActive' = false,
    pauseSlaActive' = false,
    p0Phase' = "mutator",
    p0TlsOnEnclave' = false,
    p0Parked' = false,
    p0StillArgPinned' = false,
    p0BlockingWait' = false,
    p0ArenaHp' = 0,
    p0StagedValid' = false,
    p0StagedBytes' = 0,
    p0StagedIsLeaf' = true,
    p0StagedWithinHp' = true,
    p0OuterHp' = 16,
    p0WbTierSilent' = true,
    p0WbMask' = "silent",
    p0SatbActive' = false,
    p0ReturnedRawArenaPtr' = false,
    p0ExportedStillEpoch' = -1,
    p0ExportedStillYoung' = true,
    faultStaleWbAfterUnpark' = false,
    faultManagedAllocWhileParked' = false,
    faultReadPastArenaHp' = false,
    faultMovableHpOverflow' = false,
    faultArgFreedWhileInEnclave' = false,
    faultNonLeafExported' = false,
    faultSweepFreedFreshExport' = false,
    stepCount' = 0,
  }

  // ===== Axis 1 Actions: P0 Request Arena Two-Phase Lifecycle =====

  action p0PinArgsAndEnterPark = all {
    p0Phase == "mutator",
    not(stwActive),
    p0Phase' = "parked",
    p0StillArgPinned' = true,
    p0Parked' = true,
    p0BlockingWait' = true,
    stepCount' = stepCount + 1,
    vmProcs' = vmProcs, vmTier' = vmTier, hasMature' = hasMature,
    majorPhase' = majorPhase, majorEpoch' = majorEpoch, stwActive' = stwActive,
    pauseSlaActive' = pauseSlaActive, p0TlsOnEnclave' = false,
    p0ArenaHp' = 0, p0StagedValid' = false, p0StagedBytes' = 0,
    p0StagedIsLeaf' = true, p0StagedWithinHp' = true, p0OuterHp' = p0OuterHp,
    p0WbTierSilent' = p0WbTierSilent, p0WbMask' = p0WbMask, p0SatbActive' = p0SatbActive,
    p0ReturnedRawArenaPtr' = p0ReturnedRawArenaPtr,
    p0ExportedStillEpoch' = p0ExportedStillEpoch,
    p0ExportedStillYoung' = p0ExportedStillYoung,
    faultStaleWbAfterUnpark' = faultStaleWbAfterUnpark,
    faultManagedAllocWhileParked' = faultManagedAllocWhileParked,
    faultReadPastArenaHp' = faultReadPastArenaHp,
    faultMovableHpOverflow' = faultMovableHpOverflow,
    faultArgFreedWhileInEnclave' = faultArgFreedWhileInEnclave,
    faultNonLeafExported' = faultNonLeafExported,
    faultSweepFreedFreshExport' = faultSweepFreedFreshExport,
  }

  action p0EnterEnclaveAndBumpAlloc = {
    nondet allocWords = oneOf(Set(4, 16, 32, 48))
    all {
      p0Phase == "parked",
      p0Parked,
      p0StillArgPinned,
      p0Phase' = "enclave",
      p0TlsOnEnclave' = true,
      p0ArenaHp' = allocWords,
      stepCount' = stepCount + 1,
      vmProcs' = vmProcs, vmTier' = vmTier, hasMature' = hasMature,
      majorPhase' = majorPhase, majorEpoch' = majorEpoch, stwActive' = stwActive,
      pauseSlaActive' = pauseSlaActive, p0Parked' = p0Parked,
      p0StillArgPinned' = p0StillArgPinned, p0BlockingWait' = p0BlockingWait,
      p0StagedValid' = false, p0StagedBytes' = 0, p0StagedIsLeaf' = true,
      p0StagedWithinHp' = true, p0OuterHp' = p0OuterHp,
      p0WbTierSilent' = p0WbTierSilent, p0WbMask' = p0WbMask, p0SatbActive' = p0SatbActive,
      p0ReturnedRawArenaPtr' = p0ReturnedRawArenaPtr,
      p0ExportedStillEpoch' = p0ExportedStillEpoch,
      p0ExportedStillYoung' = p0ExportedStillYoung,
      faultStaleWbAfterUnpark' = faultStaleWbAfterUnpark,
      faultManagedAllocWhileParked' = faultManagedAllocWhileParked,
      faultReadPastArenaHp' = faultReadPastArenaHp,
      faultMovableHpOverflow' = faultMovableHpOverflow,
      faultArgFreedWhileInEnclave' = faultArgFreedWhileInEnclave,
      faultNonLeafExported' = faultNonLeafExported,
      faultSweepFreedFreshExport' = faultSweepFreedFreshExport,
    }
  }

  // Phase 1: Validate flat leaf strictly within [0, p0ArenaHp], stage off-heap,
  // reset hot_arena in O(1), and restore TLS strictly BEFORE unpark.
  action p0Phase1StageResetAndRestoreTls = {
    nondet reqBytes = oneOf(Set(0, 4, 16, 40))
    nondet isLeaf = oneOf(Set(true, false))
    val withinHp = (reqBytes <= p0ArenaHp)
    val accepted = (isLeaf and withinHp)
    all {
      p0Phase == "enclave",
      p0TlsOnEnclave,
      p0Parked,
      p0Phase' = "staged",
      p0TlsOnEnclave' = false,
      p0ArenaHp' = 0,
      p0StagedValid' = accepted,
      p0StagedBytes' = if (accepted) reqBytes else 0,
      p0StagedIsLeaf' = if (accepted) true else true,
      p0StagedWithinHp' = if (accepted) true else true,
      stepCount' = stepCount + 1,
      vmProcs' = vmProcs, vmTier' = vmTier, hasMature' = hasMature,
      majorPhase' = majorPhase, majorEpoch' = majorEpoch, stwActive' = stwActive,
      pauseSlaActive' = pauseSlaActive, p0Parked' = p0Parked,
      p0StillArgPinned' = p0StillArgPinned, p0BlockingWait' = p0BlockingWait,
      p0OuterHp' = p0OuterHp, p0WbTierSilent' = p0WbTierSilent,
      p0WbMask' = p0WbMask, p0SatbActive' = p0SatbActive,
      p0ReturnedRawArenaPtr' = p0ReturnedRawArenaPtr,
      p0ExportedStillEpoch' = p0ExportedStillEpoch,
      p0ExportedStillYoung' = p0ExportedStillYoung,
      faultStaleWbAfterUnpark' = faultStaleWbAfterUnpark,
      faultManagedAllocWhileParked' = faultManagedAllocWhileParked,
      faultReadPastArenaHp' = faultReadPastArenaHp,
      faultMovableHpOverflow' = faultMovableHpOverflow,
      faultArgFreedWhileInEnclave' = faultArgFreedWhileInEnclave,
      faultNonLeafExported' = faultNonLeafExported,
      faultSweepFreedFreshExport' = faultSweepFreedFreshExport,
    }
  }

  // Unpark P0 strictly when STW is idle, adopting BOTH majorPhase (SATB) AND
  // current (vmTier, vmProcs, hasMature) into (wb_tier_silent_, wb_fast_mask_)!
  action p0UnparkAdoptSatbAndTier = {
    val satb = phaseNeedsSatb(majorPhase)
    val silent = expectedTierSilent(vmTier, vmProcs, hasMature, satb)
    val mask = expectedWbMask(vmTier, vmProcs, hasMature, satb)
    all {
      p0Phase == "staged",
      not(p0TlsOnEnclave),
      not(stwActive),
      p0Phase' = "unparked",
      p0Parked' = false,
      p0StillArgPinned' = false,
      p0SatbActive' = satb,
      p0WbTierSilent' = silent,
      p0WbMask' = mask,
      stepCount' = stepCount + 1,
      vmProcs' = vmProcs, vmTier' = vmTier, hasMature' = hasMature,
      majorPhase' = majorPhase, majorEpoch' = majorEpoch, stwActive' = stwActive,
      pauseSlaActive' = pauseSlaActive, p0TlsOnEnclave' = false,
      p0BlockingWait' = p0BlockingWait, p0ArenaHp' = 0,
      p0StagedValid' = p0StagedValid, p0StagedBytes' = p0StagedBytes,
      p0StagedIsLeaf' = p0StagedIsLeaf, p0StagedWithinHp' = p0StagedWithinHp,
      p0OuterHp' = p0OuterHp, p0ReturnedRawArenaPtr' = p0ReturnedRawArenaPtr,
      p0ExportedStillEpoch' = p0ExportedStillEpoch,
      p0ExportedStillYoung' = p0ExportedStillYoung,
      faultStaleWbAfterUnpark' = faultStaleWbAfterUnpark,
      faultManagedAllocWhileParked' = faultManagedAllocWhileParked,
      faultReadPastArenaHp' = faultReadPastArenaHp,
      faultMovableHpOverflow' = faultMovableHpOverflow,
      faultArgFreedWhileInEnclave' = faultArgFreedWhileInEnclave,
      faultNonLeafExported' = faultNonLeafExported,
      faultSweepFreedFreshExport' = faultSweepFreedFreshExport,
    }
  }

  // Phase 2 (strictly AFTER unpark in normal mutator state):
  // Materialize small flat export directly in outer_ps->hp (movable young fast path),
  // or fall back to young-marked still allocation (protected from active sweep).
  action p0Phase2MaterializeAndFinish = {
    val need = p0StagedBytes + 1
    val canMovable = (p0StagedValid and p0StagedBytes <= 32 and (p0OuterHp + need <= HEAP_LIMIT))
    val useStill = (p0StagedValid and not(canMovable))
    all {
      p0Phase == "unparked",
      not(p0Parked),
      not(p0TlsOnEnclave),
      not(stwActive),
      p0Phase' = "mutator",
      p0BlockingWait' = false,
      p0StagedValid' = false,
      p0StagedBytes' = 0,
      p0OuterHp' = if (canMovable) p0OuterHp + need else p0OuterHp,
      p0ExportedStillEpoch' = if (useStill) majorEpoch else p0ExportedStillEpoch,
      p0ExportedStillYoung' = if (useStill) true else p0ExportedStillYoung,
      stepCount' = stepCount + 1,
      vmProcs' = vmProcs, vmTier' = vmTier, hasMature' = hasMature,
      majorPhase' = majorPhase, majorEpoch' = majorEpoch, stwActive' = stwActive,
      pauseSlaActive' = pauseSlaActive, p0Parked' = false,
      p0TlsOnEnclave' = false, p0StillArgPinned' = false, p0ArenaHp' = 0,
      p0StagedIsLeaf' = true, p0StagedWithinHp' = true,
      p0WbTierSilent' = p0WbTierSilent, p0WbMask' = p0WbMask, p0SatbActive' = p0SatbActive,
      p0ReturnedRawArenaPtr' = false,
      faultStaleWbAfterUnpark' = faultStaleWbAfterUnpark,
      faultManagedAllocWhileParked' = faultManagedAllocWhileParked,
      faultReadPastArenaHp' = faultReadPastArenaHp,
      faultMovableHpOverflow' = faultMovableHpOverflow,
      faultArgFreedWhileInEnclave' = faultArgFreedWhileInEnclave,
      faultNonLeafExported' = faultNonLeafExported,
      faultSweepFreedFreshExport' = faultSweepFreedFreshExport,
    }
  }

  // ===== Axis 2 Actions: P1 Managed GC / Tier / VM Resize / Concurrent SATB =====

  action p1StwEscalateToTier2 = {
    val satb = phaseNeedsSatb(majorPhase)
    all {
      not(stwActive),
      vmTier == "flat_copy",
      vmTier' = "gen_concurrent",
      hasMature' = true,
      p0OuterHp' = 8,
      p0WbTierSilent' = if (not(p0Parked)) false else p0WbTierSilent,
      p0WbMask' = if (not(p0Parked)) expectedWbMask("gen_concurrent", vmProcs, true, satb) else p0WbMask,
      stepCount' = stepCount + 1,
      vmProcs' = vmProcs, majorPhase' = majorPhase, majorEpoch' = majorEpoch,
      stwActive' = false, pauseSlaActive' = pauseSlaActive, p0Phase' = p0Phase,
      p0TlsOnEnclave' = p0TlsOnEnclave, p0Parked' = p0Parked,
      p0StillArgPinned' = p0StillArgPinned, p0BlockingWait' = p0BlockingWait,
      p0ArenaHp' = p0ArenaHp, p0StagedValid' = p0StagedValid,
      p0StagedBytes' = p0StagedBytes, p0StagedIsLeaf' = p0StagedIsLeaf,
      p0StagedWithinHp' = p0StagedWithinHp, p0SatbActive' = p0SatbActive,
      p0ReturnedRawArenaPtr' = p0ReturnedRawArenaPtr,
      p0ExportedStillEpoch' = p0ExportedStillEpoch,
      p0ExportedStillYoung' = p0ExportedStillYoung,
      faultStaleWbAfterUnpark' = faultStaleWbAfterUnpark,
      faultManagedAllocWhileParked' = faultManagedAllocWhileParked,
      faultReadPastArenaHp' = faultReadPastArenaHp,
      faultMovableHpOverflow' = faultMovableHpOverflow,
      faultArgFreedWhileInEnclave' = faultArgFreedWhileInEnclave,
      faultNonLeafExported' = faultNonLeafExported,
      faultSweepFreedFreshExport' = faultSweepFreedFreshExport,
    }
  }

  action p1StwDeescalateToTier1 = all {
    not(stwActive),
    vmTier == "gen_concurrent",
    vmProcs <= 1,
    majorPhase == "idle",
    vmTier' = "flat_copy",
    hasMature' = false,
    p0OuterHp' = 8,
    p0WbTierSilent' = if (not(p0Parked)) true else p0WbTierSilent,
    p0WbMask' = if (not(p0Parked)) "silent" else p0WbMask,
    stepCount' = stepCount + 1,
    vmProcs' = vmProcs, majorPhase' = majorPhase, majorEpoch' = majorEpoch,
    stwActive' = false, pauseSlaActive' = pauseSlaActive, p0Phase' = p0Phase,
    p0TlsOnEnclave' = p0TlsOnEnclave, p0Parked' = p0Parked,
    p0StillArgPinned' = p0StillArgPinned, p0BlockingWait' = p0BlockingWait,
    p0ArenaHp' = p0ArenaHp, p0StagedValid' = p0StagedValid,
    p0StagedBytes' = p0StagedBytes, p0StagedIsLeaf' = p0StagedIsLeaf,
    p0StagedWithinHp' = p0StagedWithinHp, p0SatbActive' = p0SatbActive,
    p0ReturnedRawArenaPtr' = p0ReturnedRawArenaPtr,
    p0ExportedStillEpoch' = p0ExportedStillEpoch,
    p0ExportedStillYoung' = p0ExportedStillYoung,
    faultStaleWbAfterUnpark' = faultStaleWbAfterUnpark,
    faultManagedAllocWhileParked' = faultManagedAllocWhileParked,
    faultReadPastArenaHp' = faultReadPastArenaHp,
    faultMovableHpOverflow' = faultMovableHpOverflow,
    faultArgFreedWhileInEnclave' = faultArgFreedWhileInEnclave,
    faultNonLeafExported' = faultNonLeafExported,
    faultSweepFreedFreshExport' = faultSweepFreedFreshExport,
  }

  // Dynamic VM Resize (1 <-> 4): resizing to 4 immediately forces Tier 2!
  action p1VmResize = {
    val nextProcs = if (vmProcs == 1) 4 else 1
    val nextTier = if (nextProcs > 1) "gen_concurrent" else vmTier
    val nextMat = if (nextProcs > 1) true else hasMature
    val nextMaj = if (nextProcs == 1) "idle" else majorPhase
    val satb = phaseNeedsSatb(nextMaj)
    all {
      not(stwActive),
      vmProcs' = nextProcs,
      vmTier' = nextTier,
      hasMature' = nextMat,
      majorPhase' = nextMaj,
      p0SatbActive' = if (not(p0Parked)) satb else p0SatbActive,
      p0WbTierSilent' = if (not(p0Parked)) expectedTierSilent(nextTier, nextProcs, nextMat, satb) else p0WbTierSilent,
      p0WbMask' = if (not(p0Parked)) expectedWbMask(nextTier, nextProcs, nextMat, satb) else p0WbMask,
      stepCount' = stepCount + 1,
      majorEpoch' = majorEpoch, stwActive' = false, pauseSlaActive' = pauseSlaActive,
      p0Phase' = p0Phase, p0TlsOnEnclave' = p0TlsOnEnclave, p0Parked' = p0Parked,
      p0StillArgPinned' = p0StillArgPinned, p0BlockingWait' = p0BlockingWait,
      p0ArenaHp' = p0ArenaHp, p0StagedValid' = p0StagedValid,
      p0StagedBytes' = p0StagedBytes, p0StagedIsLeaf' = p0StagedIsLeaf,
      p0StagedWithinHp' = p0StagedWithinHp, p0OuterHp' = p0OuterHp,
      p0ReturnedRawArenaPtr' = p0ReturnedRawArenaPtr,
      p0ExportedStillEpoch' = p0ExportedStillEpoch,
      p0ExportedStillYoung' = p0ExportedStillYoung,
      faultStaleWbAfterUnpark' = faultStaleWbAfterUnpark,
      faultManagedAllocWhileParked' = faultManagedAllocWhileParked,
      faultReadPastArenaHp' = faultReadPastArenaHp,
      faultMovableHpOverflow' = faultMovableHpOverflow,
      faultArgFreedWhileInEnclave' = faultArgFreedWhileInEnclave,
      faultNonLeafExported' = faultNonLeafExported,
      faultSweepFreedFreshExport' = faultSweepFreedFreshExport,
    }
  }

  // Concurrent Major SATB lifecycle on SMP (can interleave freely while P0 is parked!)
  action p1AdvanceMajor = {
    val nextPh =
      if (majorPhase == "idle") "im_sync"
      else if (majorPhase == "im_sync") "mark"
      else if (majorPhase == "mark") "remark"
      else if (majorPhase == "remark") "sweep"
      else "idle"
    val nextEpoch = if (majorPhase == "idle") majorEpoch + 1 else majorEpoch
    val satb = phaseNeedsSatb(nextPh)
    all {
      not(stwActive),
      vmProcs > 1,
      vmTier == "gen_concurrent",
      hasMature,
      majorPhase' = nextPh,
      majorEpoch' = nextEpoch,
      p0SatbActive' = if (not(p0Parked)) satb else p0SatbActive,
      p0WbTierSilent' = if (not(p0Parked)) false else p0WbTierSilent,
      p0WbMask' = if (not(p0Parked)) expectedWbMask(vmTier, vmProcs, hasMature, satb) else p0WbMask,
      stepCount' = stepCount + 1,
      vmProcs' = vmProcs, vmTier' = vmTier, hasMature' = hasMature,
      stwActive' = false, pauseSlaActive' = pauseSlaActive, p0Phase' = p0Phase,
      p0TlsOnEnclave' = p0TlsOnEnclave, p0Parked' = p0Parked,
      p0StillArgPinned' = p0StillArgPinned, p0BlockingWait' = p0BlockingWait,
      p0ArenaHp' = p0ArenaHp, p0StagedValid' = p0StagedValid,
      p0StagedBytes' = p0StagedBytes, p0StagedIsLeaf' = p0StagedIsLeaf,
      p0StagedWithinHp' = p0StagedWithinHp, p0OuterHp' = p0OuterHp,
      p0ReturnedRawArenaPtr' = p0ReturnedRawArenaPtr,
      p0ExportedStillEpoch' = p0ExportedStillEpoch,
      p0ExportedStillYoung' = p0ExportedStillYoung,
      faultStaleWbAfterUnpark' = faultStaleWbAfterUnpark,
      faultManagedAllocWhileParked' = faultManagedAllocWhileParked,
      faultReadPastArenaHp' = faultReadPastArenaHp,
      faultMovableHpOverflow' = faultMovableHpOverflow,
      faultArgFreedWhileInEnclave' = faultArgFreedWhileInEnclave,
      faultNonLeafExported' = faultNonLeafExported,
      faultSweepFreedFreshExport' = faultSweepFreedFreshExport,
    }
  }

  // Concurrent Sweep checks pinned still args and freshly exported still objects
  action p1ConcurrentSweepCheck = all {
    majorPhase == "sweep",
    // Hardened sweep NEVER frees pinned still args (refcount > 0) AND NEVER
    // frees young-marked stills (___STILL_YOUNG_CLEAN) allocated during/after mark!
    stepCount' = stepCount + 1,
    vmProcs' = vmProcs, vmTier' = vmTier, hasMature' = hasMature,
    majorPhase' = majorPhase, majorEpoch' = majorEpoch, stwActive' = stwActive,
    pauseSlaActive' = pauseSlaActive, p0Phase' = p0Phase,
    p0TlsOnEnclave' = p0TlsOnEnclave, p0Parked' = p0Parked,
    p0StillArgPinned' = p0StillArgPinned, p0BlockingWait' = p0BlockingWait,
    p0ArenaHp' = p0ArenaHp, p0StagedValid' = p0StagedValid,
    p0StagedBytes' = p0StagedBytes, p0StagedIsLeaf' = p0StagedIsLeaf,
    p0StagedWithinHp' = p0StagedWithinHp, p0OuterHp' = p0OuterHp,
    p0WbTierSilent' = p0WbTierSilent, p0WbMask' = p0WbMask, p0SatbActive' = p0SatbActive,
    p0ReturnedRawArenaPtr' = p0ReturnedRawArenaPtr,
    p0ExportedStillEpoch' = p0ExportedStillEpoch,
    p0ExportedStillYoung' = p0ExportedStillYoung,
    faultStaleWbAfterUnpark' = faultStaleWbAfterUnpark,
    faultManagedAllocWhileParked' = faultManagedAllocWhileParked,
    faultReadPastArenaHp' = faultReadPastArenaHp,
    faultMovableHpOverflow' = faultMovableHpOverflow,
    faultArgFreedWhileInEnclave' = faultArgFreedWhileInEnclave,
    faultNonLeafExported' = faultNonLeafExported,
    faultSweepFreedFreshExport' = faultSweepFreedFreshExport,
  }

  action base_step = any {
    p0PinArgsAndEnterPark,
    p0EnterEnclaveAndBumpAlloc,
    p0Phase1StageResetAndRestoreTls,
    p0UnparkAdoptSatbAndTier,
    p0Phase2MaterializeAndFinish,
    p1StwEscalateToTier2,
    p1StwDeescalateToTier1,
    p1VmResize,
    p1AdvanceMajor,
    p1ConcurrentSweepCheck,
  }

  // ===== 8 Cross-Axis Seam Safety Invariants =====

  val inv_no_stale_tier_wb_after_unpark =
    (not(p0Parked) and not(p0TlsOnEnclave)) implies (
      p0SatbActive == phaseNeedsSatb(majorPhase) and
      p0WbTierSilent == expectedTierSilent(vmTier, vmProcs, hasMature, p0SatbActive) and
      p0WbMask == expectedWbMask(vmTier, vmProcs, hasMature, p0SatbActive)
    )

  val inv_no_managed_alloc_while_parked = not(faultManagedAllocWhileParked)
  val inv_no_uninitialized_tail_export = not(faultReadPastArenaHp) and (p0StagedValid implies p0StagedWithinHp)
  val inv_no_uaf_after_arena_reset = not(p0ReturnedRawArenaPtr)
  val inv_phase2_movable_hp_safe = not(faultMovableHpOverflow) and (p0OuterHp <= HEAP_LIMIT)
  val inv_pinned_stills_live_in_enclave = not(faultArgFreedWhileInEnclave) and (p0TlsOnEnclave implies p0StillArgPinned)
  val inv_no_non_leaf_exported = not(faultNonLeafExported) and (p0StagedValid implies p0StagedIsLeaf)
  val inv_fresh_still_export_sweep_safe = not(faultSweepFreedFreshExport)
  val inv_hook_blocking_wait_balanced = (p0Phase == "mutator") implies not(p0BlockingWait)

  val seam_safety_all =
    not(faultStaleWbAfterUnpark) and
    inv_no_stale_tier_wb_after_unpark and
    inv_no_managed_alloc_while_parked and
    inv_no_uninitialized_tail_export and
    inv_no_uaf_after_arena_reset and
    inv_phase2_movable_hp_safe and
    inv_pinned_stills_live_in_enclave and
    inv_no_non_leaf_exported and
    inv_fresh_still_export_sweep_safe and
    inv_hook_blocking_wait_balanced

  val inv_all = seam_safety_all
}

module two_dimensional_orthogonal_seam {
  import two_d_seam_base.*
  action step = base_step
}

// ===== 7 Red-Team 2D Cross-Axis Seam Mutant Modules =====

module neg_unpark_stale_wb_tier_silent {
  import two_d_seam_base.*
  action bad_unpark = {
    val satb = phaseNeedsSatb(majorPhase)
    all {
      p0Phase == "staged",
      not(p0TlsOnEnclave),
      not(stwActive),
      // BUG (Seam Bug #1): adopts satb_active_ ONLY, forgets to re-sync wb_tier_silent_
      // after VM escalated or resized to SMP while P0 was parked!
      p0WbTierSilent == true,
      (vmTier == "gen_concurrent" or vmProcs > 1),
      p0Phase' = "unparked",
      p0Parked' = false,
      p0StillArgPinned' = false,
      p0SatbActive' = satb,
      p0WbTierSilent' = true,
      p0WbMask' = if (satb) "satb_trap" else "silent",
      faultStaleWbAfterUnpark' = true,
      stepCount' = stepCount + 1,
      vmProcs' = vmProcs, vmTier' = vmTier, hasMature' = hasMature,
      majorPhase' = majorPhase, majorEpoch' = majorEpoch, stwActive' = stwActive,
      pauseSlaActive' = pauseSlaActive, p0TlsOnEnclave' = false,
      p0BlockingWait' = p0BlockingWait, p0ArenaHp' = 0,
      p0StagedValid' = p0StagedValid, p0StagedBytes' = p0StagedBytes,
      p0StagedIsLeaf' = p0StagedIsLeaf, p0StagedWithinHp' = p0StagedWithinHp,
      p0OuterHp' = p0OuterHp, p0ReturnedRawArenaPtr' = p0ReturnedRawArenaPtr,
      p0ExportedStillEpoch' = p0ExportedStillEpoch,
      p0ExportedStillYoung' = p0ExportedStillYoung,
      faultManagedAllocWhileParked' = faultManagedAllocWhileParked,
      faultReadPastArenaHp' = faultReadPastArenaHp,
      faultMovableHpOverflow' = faultMovableHpOverflow,
      faultArgFreedWhileInEnclave' = faultArgFreedWhileInEnclave,
      faultNonLeafExported' = faultNonLeafExported,
      faultSweepFreedFreshExport' = faultSweepFreedFreshExport,
    }
  }
  action step = any { base_step, bad_unpark }
}

module neg_phase1_read_past_arena_hp {
  import two_d_seam_base.*
  action bad_tail_read = all {
    p0Phase == "enclave",
    p0TlsOnEnclave,
    p0ArenaHp < ARENA_CAP,
    // BUG (Seam Bug #2): validates against ARENA_CAP instead of hot_ps->hp
    p0Phase' = "staged",
    p0TlsOnEnclave' = false,
    p0ArenaHp' = 0,
    p0StagedValid' = true,
    p0StagedBytes' = p0ArenaHp + 8,
    p0StagedWithinHp' = false,
    faultReadPastArenaHp' = true,
    stepCount' = stepCount + 1,
    vmProcs' = vmProcs, vmTier' = vmTier, hasMature' = hasMature,
    majorPhase' = majorPhase, majorEpoch' = majorEpoch, stwActive' = stwActive,
    pauseSlaActive' = pauseSlaActive, p0Parked' = p0Parked,
    p0StillArgPinned' = p0StillArgPinned, p0BlockingWait' = p0BlockingWait,
    p0StagedIsLeaf' = true, p0OuterHp' = p0OuterHp,
    p0WbTierSilent' = p0WbTierSilent, p0WbMask' = p0WbMask, p0SatbActive' = p0SatbActive,
    p0ReturnedRawArenaPtr' = p0ReturnedRawArenaPtr,
    p0ExportedStillEpoch' = p0ExportedStillEpoch,
    p0ExportedStillYoung' = p0ExportedStillYoung,
    faultStaleWbAfterUnpark' = faultStaleWbAfterUnpark,
    faultManagedAllocWhileParked' = faultManagedAllocWhileParked,
    faultMovableHpOverflow' = faultMovableHpOverflow,
    faultArgFreedWhileInEnclave' = faultArgFreedWhileInEnclave,
    faultNonLeafExported' = faultNonLeafExported,
    faultSweepFreedFreshExport' = faultSweepFreedFreshExport,
  }
  action step = any { base_step, bad_tail_read }
}

module neg_phase2_alloc_before_unpark {
  import two_d_seam_base.*
  action bad_early_alloc = all {
    p0Phase == "staged",
    p0Parked,
    p0StagedValid,
    // BUG: materializes managed object BEFORE calling ___leave_zero_gc_region!
    faultManagedAllocWhileParked' = true,
    stepCount' = stepCount + 1,
    vmProcs' = vmProcs, vmTier' = vmTier, hasMature' = hasMature,
    majorPhase' = majorPhase, majorEpoch' = majorEpoch, stwActive' = stwActive,
    pauseSlaActive' = pauseSlaActive, p0Phase' = p0Phase,
    p0TlsOnEnclave' = p0TlsOnEnclave, p0Parked' = p0Parked,
    p0StillArgPinned' = p0StillArgPinned, p0BlockingWait' = p0BlockingWait,
    p0ArenaHp' = p0ArenaHp, p0StagedValid' = p0StagedValid,
    p0StagedBytes' = p0StagedBytes, p0StagedIsLeaf' = p0StagedIsLeaf,
    p0StagedWithinHp' = p0StagedWithinHp, p0OuterHp' = p0OuterHp,
    p0WbTierSilent' = p0WbTierSilent, p0WbMask' = p0WbMask, p0SatbActive' = p0SatbActive,
    p0ReturnedRawArenaPtr' = p0ReturnedRawArenaPtr,
    p0ExportedStillEpoch' = p0ExportedStillEpoch,
    p0ExportedStillYoung' = p0ExportedStillYoung,
    faultStaleWbAfterUnpark' = faultStaleWbAfterUnpark,
    faultReadPastArenaHp' = faultReadPastArenaHp,
    faultMovableHpOverflow' = faultMovableHpOverflow,
    faultArgFreedWhileInEnclave' = faultArgFreedWhileInEnclave,
    faultNonLeafExported' = faultNonLeafExported,
    faultSweepFreedFreshExport' = faultSweepFreedFreshExport,
  }
  action step = any { base_step, bad_early_alloc }
}

module neg_phase2_movable_overflow_hp {
  import two_d_seam_base.*
  action bad_hp_bump = all {
    p0Phase == "unparked",
    p0StagedValid,
    // BUG: bumps outer_ps->hp past HEAP_LIMIT without checking room!
    p0OuterHp' = HEAP_LIMIT + 16,
    faultMovableHpOverflow' = true,
    stepCount' = stepCount + 1,
    vmProcs' = vmProcs, vmTier' = vmTier, hasMature' = hasMature,
    majorPhase' = majorPhase, majorEpoch' = majorEpoch, stwActive' = stwActive,
    pauseSlaActive' = pauseSlaActive, p0Phase' = "mutator",
    p0TlsOnEnclave' = false, p0Parked' = false,
    p0StillArgPinned' = false, p0BlockingWait' = false,
    p0ArenaHp' = 0, p0StagedValid' = false,
    p0StagedBytes' = 0, p0StagedIsLeaf' = true,
    p0StagedWithinHp' = true, p0WbTierSilent' = p0WbTierSilent,
    p0WbMask' = p0WbMask, p0SatbActive' = p0SatbActive,
    p0ReturnedRawArenaPtr' = false,
    p0ExportedStillEpoch' = p0ExportedStillEpoch,
    p0ExportedStillYoung' = p0ExportedStillYoung,
    faultStaleWbAfterUnpark' = faultStaleWbAfterUnpark,
    faultManagedAllocWhileParked' = faultManagedAllocWhileParked,
    faultReadPastArenaHp' = faultReadPastArenaHp,
    faultArgFreedWhileInEnclave' = faultArgFreedWhileInEnclave,
    faultNonLeafExported' = faultNonLeafExported,
    faultSweepFreedFreshExport' = faultSweepFreedFreshExport,
  }
  action step = any { base_step, bad_hp_bump }
}

module neg_unpin_still_before_enclave_exit {
  import two_d_seam_base.*
  action bad_early_unpin = all {
    p0Phase == "enclave",
    p0TlsOnEnclave,
    p0StillArgPinned' = false, // BUG: unpinned leaf still while enclave still reading it
    faultArgFreedWhileInEnclave' = true,
    stepCount' = stepCount + 1,
    vmProcs' = vmProcs, vmTier' = vmTier, hasMature' = hasMature,
    majorPhase' = majorPhase, majorEpoch' = majorEpoch, stwActive' = stwActive,
    pauseSlaActive' = pauseSlaActive, p0Phase' = p0Phase,
    p0TlsOnEnclave' = p0TlsOnEnclave, p0Parked' = p0Parked,
    p0BlockingWait' = p0BlockingWait, p0ArenaHp' = p0ArenaHp,
    p0StagedValid' = p0StagedValid, p0StagedBytes' = p0StagedBytes,
    p0StagedIsLeaf' = p0StagedIsLeaf, p0StagedWithinHp' = p0StagedWithinHp,
    p0OuterHp' = p0OuterHp, p0WbTierSilent' = p0WbTierSilent,
    p0WbMask' = p0WbMask, p0SatbActive' = p0SatbActive,
    p0ReturnedRawArenaPtr' = p0ReturnedRawArenaPtr,
    p0ExportedStillEpoch' = p0ExportedStillEpoch,
    p0ExportedStillYoung' = p0ExportedStillYoung,
    faultStaleWbAfterUnpark' = faultStaleWbAfterUnpark,
    faultManagedAllocWhileParked' = faultManagedAllocWhileParked,
    faultReadPastArenaHp' = faultReadPastArenaHp,
    faultMovableHpOverflow' = faultMovableHpOverflow,
    faultNonLeafExported' = faultNonLeafExported,
    faultSweepFreedFreshExport' = faultSweepFreedFreshExport,
  }
  action step = any { base_step, bad_early_unpin }
}

module neg_export_non_leaf_pair {
  import two_d_seam_base.*
  action bad_pair_export = all {
    p0Phase == "enclave",
    p0TlsOnEnclave,
    // BUG: stages a pointer-bearing pair from hot_arena (dangling inner pointer after reset!)
    p0Phase' = "staged",
    p0TlsOnEnclave' = false,
    p0ArenaHp' = 0,
    p0StagedValid' = true,
    p0StagedBytes' = 16,
    p0StagedIsLeaf' = false,
    faultNonLeafExported' = true,
    stepCount' = stepCount + 1,
    vmProcs' = vmProcs, vmTier' = vmTier, hasMature' = hasMature,
    majorPhase' = majorPhase, majorEpoch' = majorEpoch, stwActive' = stwActive,
    pauseSlaActive' = pauseSlaActive, p0Parked' = p0Parked,
    p0StillArgPinned' = p0StillArgPinned, p0BlockingWait' = p0BlockingWait,
    p0StagedWithinHp' = true, p0OuterHp' = p0OuterHp,
    p0WbTierSilent' = p0WbTierSilent, p0WbMask' = p0WbMask, p0SatbActive' = p0SatbActive,
    p0ReturnedRawArenaPtr' = p0ReturnedRawArenaPtr,
    p0ExportedStillEpoch' = p0ExportedStillEpoch,
    p0ExportedStillYoung' = p0ExportedStillYoung,
    faultStaleWbAfterUnpark' = faultStaleWbAfterUnpark,
    faultManagedAllocWhileParked' = faultManagedAllocWhileParked,
    faultReadPastArenaHp' = faultReadPastArenaHp,
    faultMovableHpOverflow' = faultMovableHpOverflow,
    faultArgFreedWhileInEnclave' = faultArgFreedWhileInEnclave,
    faultSweepFreedFreshExport' = faultSweepFreedFreshExport,
  }
  action step = any { base_step, bad_pair_export }
}

module neg_sweep_frees_fresh_still_export {
  import two_d_seam_base.*
  action bad_sweep_export = all {
    majorPhase == "sweep",
    p0ExportedStillEpoch >= 0,
    // BUG: concurrent sweep frees freshly exported still object missing young/black mark
    faultSweepFreedFreshExport' = true,
    stepCount' = stepCount + 1,
    vmProcs' = vmProcs, vmTier' = vmTier, hasMature' = hasMature,
    majorPhase' = majorPhase, majorEpoch' = majorEpoch, stwActive' = stwActive,
    pauseSlaActive' = pauseSlaActive, p0Phase' = p0Phase,
    p0TlsOnEnclave' = p0TlsOnEnclave, p0Parked' = p0Parked,
    p0StillArgPinned' = p0StillArgPinned, p0BlockingWait' = p0BlockingWait,
    p0ArenaHp' = p0ArenaHp, p0StagedValid' = p0StagedValid,
    p0StagedBytes' = p0StagedBytes, p0StagedIsLeaf' = p0StagedIsLeaf,
    p0StagedWithinHp' = p0StagedWithinHp, p0OuterHp' = p0OuterHp,
    p0WbTierSilent' = p0WbTierSilent, p0WbMask' = p0WbMask, p0SatbActive' = p0SatbActive,
    p0ReturnedRawArenaPtr' = p0ReturnedRawArenaPtr,
    p0ExportedStillEpoch' = -1, p0ExportedStillYoung' = false,
    faultStaleWbAfterUnpark' = faultStaleWbAfterUnpark,
    faultManagedAllocWhileParked' = faultManagedAllocWhileParked,
    faultReadPastArenaHp' = faultReadPastArenaHp,
    faultMovableHpOverflow' = faultMovableHpOverflow,
    faultArgFreedWhileInEnclave' = faultArgFreedWhileInEnclave,
    faultNonLeafExported' = faultNonLeafExported,
  }
  action step = any { base_step, bad_sweep_export }
}
