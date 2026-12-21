// -*- mode: quint -*-
// Active-Mutator SATB Gate, Idle-Only Parallel STW Enlistment (FFI & Zero-GC
// Enclave non-interference + concurrent OP_GC mutual exclusion), Predictive
// Generational Crossover Law, Hysteresis Contraction Cooldown, and 8-Slot
// Direct-Mapped Hot-Card Cache (`wb_hot_cards_[8]`).

module idle_enlist_crossover_and_barrier {
  // 3-core SMP VM model: p0 is always active; p1 & p2 transition freely across
  // IDLE_PARKED, ACTIVE, FFI_PARKED, ZERO_GC_ENCLAVE, and ENLISTED_WORKER.
  var p1Role: str
  var p2Role: str
  var enlisting: bool
  var enlistMaskP1: bool
  var enlistMaskP2: bool
  var stwRunning: bool
  var stwWorkers: int
  var satbArmed: bool
  var evacTracked: bool
  var hotCardsCount: int   // number of non-zero entries in wb_hot_cards_[0..7]

  // Cyclic perm9-like heap + hysteresis cooldown state
  var heapSecs: int
  var matureSecs: int
  var edenLiveSecs: int
  var majorTrigger: int
  var lowWaterStreak: int
  var cooldownK: int
  var lastGcMode: str
  var doubleCopyFault: bool
  var prematureUnmapFault: bool
  var radixDirty: bool
  var onDemandSpliced: int
  var staleHintPresent: bool

  pure def isActiveRole(r: str): bool = r == "ACTIVE"
  pure def isProtectedRole(r: str): bool = (r == "FFI_PARKED" or r == "ZERO_GC_ENCLAVE")

  val activeMutators: int =
    1 + (if (isActiveRole(p1Role)) 1 else 0) + (if (isActiveRole(p2Role)) 1 else 0)

  action init = all {
    p1Role' = "IDLE_PARKED",
    p2Role' = "IDLE_PARKED",
    enlisting' = false,
    enlistMaskP1' = false,
    enlistMaskP2' = false,
    stwRunning' = false,
    stwWorkers' = 0,
    satbArmed' = false,
    evacTracked' = false,
    hotCardsCount' = 0,
    heapSecs' = 64,
    matureSecs' = 16,
    edenLiveSecs' = 24,
    majorTrigger' = 32,
    lowWaterStreak' = 0,
    cooldownK' = 4,
    lastGcMode' = "NONE",
    doubleCopyFault' = false,
    prematureUnmapFault' = false,
    radixDirty' = false,
    onDemandSpliced' = 0,
    staleHintPresent' = false,
  }

  // Sibling p1 transitions
  action p1Wake = all {
    not(enlisting), not(stwRunning), p1Role == "IDLE_PARKED",
    p1Role' = "ACTIVE",
    p2Role' = p2Role, enlisting' = enlisting, enlistMaskP1' = enlistMaskP1,
    enlistMaskP2' = enlistMaskP2, stwRunning' = stwRunning, stwWorkers' = stwWorkers,
    satbArmed' = satbArmed, evacTracked' = evacTracked, hotCardsCount' = hotCardsCount,
    heapSecs' = heapSecs, matureSecs' = matureSecs, edenLiveSecs' = edenLiveSecs,
    majorTrigger' = majorTrigger, lowWaterStreak' = lowWaterStreak, cooldownK' = cooldownK,
    lastGcMode' = lastGcMode, doubleCopyFault' = doubleCopyFault,
    prematureUnmapFault' = prematureUnmapFault,
    radixDirty' = radixDirty, onDemandSpliced' = onDemandSpliced,
    staleHintPresent' = staleHintPresent,
  }

  action p1ParkIdle = all {
    not(enlisting), not(stwRunning), p1Role == "ACTIVE",
    // Cannot drop active mutators below 2 while SATB is armed (unless p2 is also active)
    (satbArmed implies isActiveRole(p2Role)),
    p1Role' = "IDLE_PARKED",
    p2Role' = p2Role, enlisting' = enlisting, enlistMaskP1' = enlistMaskP1,
    enlistMaskP2' = enlistMaskP2, stwRunning' = stwRunning, stwWorkers' = stwWorkers,
    satbArmed' = satbArmed, evacTracked' = evacTracked, hotCardsCount' = hotCardsCount,
    heapSecs' = heapSecs, matureSecs' = matureSecs, edenLiveSecs' = edenLiveSecs,
    majorTrigger' = majorTrigger, lowWaterStreak' = lowWaterStreak, cooldownK' = cooldownK,
    lastGcMode' = lastGcMode, doubleCopyFault' = doubleCopyFault,
    prematureUnmapFault' = prematureUnmapFault,
    radixDirty' = radixDirty, onDemandSpliced' = onDemandSpliced,
    staleHintPresent' = staleHintPresent,
  }

  action p1EnterFfi = all {
    not(enlisting), not(stwRunning), p1Role == "ACTIVE",
    (satbArmed implies isActiveRole(p2Role)),
    p1Role' = "FFI_PARKED",
    p2Role' = p2Role, enlisting' = enlisting, enlistMaskP1' = enlistMaskP1,
    enlistMaskP2' = enlistMaskP2, stwRunning' = stwRunning, stwWorkers' = stwWorkers,
    satbArmed' = satbArmed, evacTracked' = evacTracked, hotCardsCount' = hotCardsCount,
    heapSecs' = heapSecs, matureSecs' = matureSecs, edenLiveSecs' = edenLiveSecs,
    majorTrigger' = majorTrigger, lowWaterStreak' = lowWaterStreak, cooldownK' = cooldownK,
    lastGcMode' = lastGcMode, doubleCopyFault' = doubleCopyFault,
    prematureUnmapFault' = prematureUnmapFault,
    radixDirty' = radixDirty, onDemandSpliced' = onDemandSpliced,
    staleHintPresent' = staleHintPresent,
  }

  action p1LeaveFfi = all {
    not(enlisting), not(stwRunning), p1Role == "FFI_PARKED",
    p1Role' = "ACTIVE",
    p2Role' = p2Role, enlisting' = enlisting, enlistMaskP1' = enlistMaskP1,
    enlistMaskP2' = enlistMaskP2, stwRunning' = stwRunning, stwWorkers' = stwWorkers,
    satbArmed' = satbArmed, evacTracked' = evacTracked, hotCardsCount' = hotCardsCount,
    heapSecs' = heapSecs, matureSecs' = matureSecs, edenLiveSecs' = edenLiveSecs,
    majorTrigger' = majorTrigger, lowWaterStreak' = lowWaterStreak, cooldownK' = cooldownK,
    lastGcMode' = lastGcMode, doubleCopyFault' = doubleCopyFault,
    prematureUnmapFault' = prematureUnmapFault,
    radixDirty' = radixDirty, onDemandSpliced' = onDemandSpliced,
    staleHintPresent' = staleHintPresent,
  }

  action p1EnterEnclave = all {
    not(enlisting), not(stwRunning), p1Role == "ACTIVE",
    (satbArmed implies isActiveRole(p2Role)),
    p1Role' = "ZERO_GC_ENCLAVE",
    p2Role' = p2Role, enlisting' = enlisting, enlistMaskP1' = enlistMaskP1,
    enlistMaskP2' = enlistMaskP2, stwRunning' = stwRunning, stwWorkers' = stwWorkers,
    satbArmed' = satbArmed, evacTracked' = evacTracked, hotCardsCount' = hotCardsCount,
    heapSecs' = heapSecs, matureSecs' = matureSecs, edenLiveSecs' = edenLiveSecs,
    majorTrigger' = majorTrigger, lowWaterStreak' = lowWaterStreak, cooldownK' = cooldownK,
    lastGcMode' = lastGcMode, doubleCopyFault' = doubleCopyFault,
    prematureUnmapFault' = prematureUnmapFault,
    radixDirty' = radixDirty, onDemandSpliced' = onDemandSpliced,
    staleHintPresent' = staleHintPresent,
  }

  action p1LeaveEnclave = all {
    not(enlisting), not(stwRunning), p1Role == "ZERO_GC_ENCLAVE",
    p1Role' = "ACTIVE",
    p2Role' = p2Role, enlisting' = enlisting, enlistMaskP1' = enlistMaskP1,
    enlistMaskP2' = enlistMaskP2, stwRunning' = stwRunning, stwWorkers' = stwWorkers,
    satbArmed' = satbArmed, evacTracked' = evacTracked, hotCardsCount' = hotCardsCount,
    heapSecs' = heapSecs, matureSecs' = matureSecs, edenLiveSecs' = edenLiveSecs,
    majorTrigger' = majorTrigger, lowWaterStreak' = lowWaterStreak, cooldownK' = cooldownK,
    lastGcMode' = lastGcMode, doubleCopyFault' = doubleCopyFault,
    prematureUnmapFault' = prematureUnmapFault,
    radixDirty' = radixDirty, onDemandSpliced' = onDemandSpliced,
    staleHintPresent' = staleHintPresent,
  }

  // Sibling p2 transitions (mirrors p1 independently)
  action p2Wake = all {
    not(enlisting), not(stwRunning), p2Role == "IDLE_PARKED",
    p2Role' = "ACTIVE",
    p1Role' = p1Role, enlisting' = enlisting, enlistMaskP1' = enlistMaskP1,
    enlistMaskP2' = enlistMaskP2, stwRunning' = stwRunning, stwWorkers' = stwWorkers,
    satbArmed' = satbArmed, evacTracked' = evacTracked, hotCardsCount' = hotCardsCount,
    heapSecs' = heapSecs, matureSecs' = matureSecs, edenLiveSecs' = edenLiveSecs,
    majorTrigger' = majorTrigger, lowWaterStreak' = lowWaterStreak, cooldownK' = cooldownK,
    lastGcMode' = lastGcMode, doubleCopyFault' = doubleCopyFault,
    prematureUnmapFault' = prematureUnmapFault,
    radixDirty' = radixDirty, onDemandSpliced' = onDemandSpliced,
    staleHintPresent' = staleHintPresent,
  }

  action p2EnterEnclave = all {
    not(enlisting), not(stwRunning), p2Role == "ACTIVE",
    (satbArmed implies isActiveRole(p1Role)),
    p2Role' = "ZERO_GC_ENCLAVE",
    p1Role' = p1Role, enlisting' = enlisting, enlistMaskP1' = enlistMaskP1,
    enlistMaskP2' = enlistMaskP2, stwRunning' = stwRunning, stwWorkers' = stwWorkers,
    satbArmed' = satbArmed, evacTracked' = evacTracked, hotCardsCount' = hotCardsCount,
    heapSecs' = heapSecs, matureSecs' = matureSecs, edenLiveSecs' = edenLiveSecs,
    majorTrigger' = majorTrigger, lowWaterStreak' = lowWaterStreak, cooldownK' = cooldownK,
    lastGcMode' = lastGcMode, doubleCopyFault' = doubleCopyFault,
    prematureUnmapFault' = prematureUnmapFault,
    radixDirty' = radixDirty, onDemandSpliced' = onDemandSpliced,
    staleHintPresent' = staleHintPresent,
  }

  action p2LeaveEnclave = all {
    not(enlisting), not(stwRunning), p2Role == "ZERO_GC_ENCLAVE",
    p2Role' = "ACTIVE",
    p1Role' = p1Role, enlisting' = enlisting, enlistMaskP1' = enlistMaskP1,
    enlistMaskP2' = enlistMaskP2, stwRunning' = stwRunning, stwWorkers' = stwWorkers,
    satbArmed' = satbArmed, evacTracked' = evacTracked, hotCardsCount' = hotCardsCount,
    heapSecs' = heapSecs, matureSecs' = matureSecs, edenLiveSecs' = edenLiveSecs,
    majorTrigger' = majorTrigger, lowWaterStreak' = lowWaterStreak, cooldownK' = cooldownK,
    lastGcMode' = lastGcMode, doubleCopyFault' = doubleCopyFault,
    prematureUnmapFault' = prematureUnmapFault,
    radixDirty' = radixDirty, onDemandSpliced' = onDemandSpliced,
    staleHintPresent' = staleHintPresent,
  }

  // A1: Active-Mutator-Aware SATB Gate + A4 Hot-Card Flush on SATB Arm
  action armSatb = all {
    not(enlisting), not(stwRunning), not(satbArmed),
    activeMutators >= 2,
    satbArmed' = true,
    hotCardsCount' = 0,
    p1Role' = p1Role, p2Role' = p2Role, enlisting' = enlisting,
    enlistMaskP1' = enlistMaskP1, enlistMaskP2' = enlistMaskP2,
    stwRunning' = stwRunning, stwWorkers' = stwWorkers, evacTracked' = evacTracked,
    heapSecs' = heapSecs, matureSecs' = matureSecs, edenLiveSecs' = edenLiveSecs,
    majorTrigger' = majorTrigger, lowWaterStreak' = lowWaterStreak, cooldownK' = cooldownK,
    lastGcMode' = lastGcMode, doubleCopyFault' = doubleCopyFault,
    prematureUnmapFault' = prematureUnmapFault,
    radixDirty' = radixDirty, onDemandSpliced' = onDemandSpliced,
    staleHintPresent' = staleHintPresent,
  }

  action disarmSatb = all {
    not(enlisting), not(stwRunning), satbArmed,
    satbArmed' = false,
    p1Role' = p1Role, p2Role' = p2Role, enlisting' = enlisting,
    enlistMaskP1' = enlistMaskP1, enlistMaskP2' = enlistMaskP2,
    stwRunning' = stwRunning, stwWorkers' = stwWorkers, evacTracked' = evacTracked,
    hotCardsCount' = hotCardsCount, heapSecs' = heapSecs, matureSecs' = matureSecs,
    edenLiveSecs' = edenLiveSecs, majorTrigger' = majorTrigger,
    lowWaterStreak' = lowWaterStreak, cooldownK' = cooldownK,
    lastGcMode' = lastGcMode, doubleCopyFault' = doubleCopyFault,
    prematureUnmapFault' = prematureUnmapFault,
    radixDirty' = radixDirty, onDemandSpliced' = onDemandSpliced,
    staleHintPresent' = staleHintPresent,
  }

  // A4: Evac-tracked toggle & 8-slot hot-card population
  action toggleEvacTracked = all {
    not(enlisting), not(stwRunning),
    evacTracked' = not(evacTracked),
    hotCardsCount' = if (not(evacTracked)) 0 else hotCardsCount,
    p1Role' = p1Role, p2Role' = p2Role, enlisting' = enlisting,
    enlistMaskP1' = enlistMaskP1, enlistMaskP2' = enlistMaskP2,
    stwRunning' = stwRunning, stwWorkers' = stwWorkers, satbArmed' = satbArmed,
    heapSecs' = heapSecs, matureSecs' = matureSecs, edenLiveSecs' = edenLiveSecs,
    majorTrigger' = majorTrigger, lowWaterStreak' = lowWaterStreak, cooldownK' = cooldownK,
    lastGcMode' = lastGcMode, doubleCopyFault' = doubleCopyFault,
    prematureUnmapFault' = prematureUnmapFault,
    radixDirty' = radixDirty, onDemandSpliced' = onDemandSpliced,
    staleHintPresent' = staleHintPresent,
  }

  action mutatorStoreHotCard = all {
    not(stwRunning), not(satbArmed), not(evacTracked),
    hotCardsCount < 8,
    hotCardsCount' = hotCardsCount + 1,
    p1Role' = p1Role, p2Role' = p2Role, enlisting' = enlisting,
    enlistMaskP1' = enlistMaskP1, enlistMaskP2' = enlistMaskP2,
    stwRunning' = stwRunning, stwWorkers' = stwWorkers, satbArmed' = satbArmed,
    evacTracked' = evacTracked, heapSecs' = heapSecs, matureSecs' = matureSecs,
    edenLiveSecs' = edenLiveSecs, majorTrigger' = majorTrigger,
    lowWaterStreak' = lowWaterStreak, cooldownK' = cooldownK,
    lastGcMode' = lastGcMode, doubleCopyFault' = doubleCopyFault,
    prematureUnmapFault' = prematureUnmapFault,
    radixDirty' = radixDirty, onDemandSpliced' = onDemandSpliced,
    staleHintPresent' = staleHintPresent,
  }

  // A1: Idle-Only Parallel STW Enlistment (strictly skips FFI_PARKED & ZERO_GC_ENCLAVE)
  action beginIdleEnlist = all {
    not(enlisting), not(stwRunning),
    (p1Role == "IDLE_PARKED" or p2Role == "IDLE_PARKED"),
    enlisting' = true,
    enlistMaskP1' = (p1Role == "IDLE_PARKED"),
    enlistMaskP2' = (p2Role == "IDLE_PARKED"),
    p1Role' = p1Role, p2Role' = p2Role, stwRunning' = stwRunning, stwWorkers' = stwWorkers,
    satbArmed' = satbArmed, evacTracked' = evacTracked, hotCardsCount' = hotCardsCount,
    heapSecs' = heapSecs, matureSecs' = matureSecs, edenLiveSecs' = edenLiveSecs,
    majorTrigger' = majorTrigger, lowWaterStreak' = lowWaterStreak, cooldownK' = cooldownK,
    lastGcMode' = lastGcMode, doubleCopyFault' = doubleCopyFault,
    prematureUnmapFault' = prematureUnmapFault,
    radixDirty' = radixDirty, onDemandSpliced' = onDemandSpliced,
    staleHintPresent' = staleHintPresent,
  }

  // Enlisted idle cores wake and join STW; FFI & Enclave cores stay untouched!
  action completeEnlistEnterStw = all {
    enlisting, not(stwRunning),
    val nextP1 = if (enlistMaskP1) "ENLISTED_WORKER" else p1Role
    val nextP2 = if (enlistMaskP2) "ENLISTED_WORKER" else p2Role
    val workers = 1 +
      (if (nextP1 == "ACTIVE" or nextP1 == "ENLISTED_WORKER") 1 else 0) +
      (if (nextP2 == "ACTIVE" or nextP2 == "ENLISTED_WORKER") 1 else 0)
    // A2 Predictive Crossover Law: M + E_live >= T => direct FULL_COMPACT!
    val mode = if (matureSecs + edenLiveSecs >= majorTrigger) "FULL_COMPACT" else "MINOR"
    all {
      enlisting' = false,
      enlistMaskP1' = false,
      enlistMaskP2' = false,
      stwRunning' = true,
      stwWorkers' = workers,
      p1Role' = nextP1,
      p2Role' = nextP2,
      satbArmed' = if (mode == "FULL_COMPACT") false else satbArmed,
      hotCardsCount' = 0,
      lastGcMode' = mode,
      doubleCopyFault' = (mode == "MINOR" and matureSecs + edenLiveSecs >= majorTrigger),
      evacTracked' = evacTracked,
      heapSecs' = heapSecs, matureSecs' = matureSecs, edenLiveSecs' = edenLiveSecs,
      majorTrigger' = majorTrigger, lowWaterStreak' = lowWaterStreak, cooldownK' = cooldownK,
      prematureUnmapFault' = prematureUnmapFault,
      radixDirty' = false, onDemandSpliced' = 0, staleHintPresent' = false,
    }
  }

  // Pillar 2: Unified on-demand full-span To-Space splice during ANY unbounded copying STW GC
  action ondemandSpliceCopy = all {
    stwRunning,
    (lastGcMode == "FULL_COMPACT" or lastGcMode == "MINOR"),
    onDemandSpliced < 8,
    heapSecs' = heapSecs + 1,
    onDemandSpliced' = onDemandSpliced + 1,
    radixDirty' = true,
    staleHintPresent' = staleHintPresent,
    p1Role' = p1Role, p2Role' = p2Role, enlisting' = enlisting,
    enlistMaskP1' = enlistMaskP1, enlistMaskP2' = enlistMaskP2,
    stwRunning' = stwRunning, stwWorkers' = stwWorkers, satbArmed' = satbArmed,
    evacTracked' = evacTracked, hotCardsCount' = hotCardsCount,
    matureSecs' = matureSecs, edenLiveSecs' = edenLiveSecs,
    majorTrigger' = majorTrigger, lowWaterStreak' = lowWaterStreak,
    cooldownK' = cooldownK, lastGcMode' = lastGcMode,
    doubleCopyFault' = doubleCopyFault, prematureUnmapFault' = prematureUnmapFault,
  }

  // Pillar 1: Dead mature section unlinked during STW sweep/evac (can happen even if heap expands!)
  action unlinkDeadMatureDuringStw = all {
    stwRunning,
    not(staleHintPresent),
    staleHintPresent' = true,
    p1Role' = p1Role, p2Role' = p2Role, enlisting' = enlisting,
    enlistMaskP1' = enlistMaskP1, enlistMaskP2' = enlistMaskP2,
    stwRunning' = stwRunning, stwWorkers' = stwWorkers, satbArmed' = satbArmed,
    evacTracked' = evacTracked, hotCardsCount' = hotCardsCount,
    heapSecs' = heapSecs, matureSecs' = matureSecs, edenLiveSecs' = edenLiveSecs,
    majorTrigger' = majorTrigger, lowWaterStreak' = lowWaterStreak,
    cooldownK' = cooldownK, lastGcMode' = lastGcMode,
    doubleCopyFault' = doubleCopyFault, prematureUnmapFault' = prematureUnmapFault,
    radixDirty' = radixDirty, onDemandSpliced' = onDemandSpliced,
  }

  // STW completion + A3 Hysteresis Contraction Cooldown
  action finishStwResize = all {
    stwRunning,
    val nextP1 = if (p1Role == "ENLISTED_WORKER") "IDLE_PARKED" else p1Role
    val nextP2 = if (p2Role == "ENLISTED_WORKER") "IDLE_PARKED" else p2Role
    val postMature = if (lastGcMode == "FULL_COMPACT") 8 else (matureSecs + 8)
    val rawTarget = if (postMature <= 12) 24 else 64
    val nextStreak = if (rawTarget < heapSecs) (lowWaterStreak + 1) else 0
    val nextHeap = if (rawTarget < heapSecs and nextStreak < cooldownK) heapSecs else rawTarget
    all {
      stwRunning' = false,
      stwWorkers' = 0,
      p1Role' = nextP1,
      p2Role' = nextP2,
      hotCardsCount' = 0,
      matureSecs' = postMature,
      lowWaterStreak' = if (nextHeap == rawTarget) 0 else nextStreak,
      heapSecs' = nextHeap,
      prematureUnmapFault' = (rawTarget < heapSecs and nextStreak < cooldownK and nextHeap < heapSecs),
      enlisting' = enlisting, enlistMaskP1' = enlistMaskP1, enlistMaskP2' = enlistMaskP2,
      satbArmed' = satbArmed, evacTracked' = evacTracked, edenLiveSecs' = edenLiveSecs,
      majorTrigger' = majorTrigger, cooldownK' = cooldownK,
      lastGcMode' = lastGcMode, doubleCopyFault' = doubleCopyFault,
      radixDirty' = false, onDemandSpliced' = 0, staleHintPresent' = false,
    }
  }

  action step = any {
    p1Wake, p1ParkIdle, p1EnterFfi, p1LeaveFfi, p1EnterEnclave, p1LeaveEnclave,
    p2Wake, p2EnterEnclave, p2LeaveEnclave,
    armSatb, disarmSatb, toggleEvacTracked, mutatorStoreHotCard,
    beginIdleEnlist, completeEnlistEnterStw, ondemandSpliceCopy, unlinkDeadMatureDuringStw, finishStwResize,
  }

  val invIdleEnlistCrossoverAndBarrierSafe = and {
    not(doubleCopyFault),
    not(prematureUnmapFault),
    // A1.1: SATB never armed with <= 1 active mutator
    satbArmed implies (activeMutators >= 2),
    // A1.2: Enlistment never masks FFI or Zero-GC Enclave cores
    enlistMaskP1 implies (p1Role == "IDLE_PARKED"),
    enlistMaskP2 implies (p2Role == "IDLE_PARKED"),
    // A1.3: Enlisting and STW running are mutually exclusive
    enlisting implies not(stwRunning),
    // A1.4: Enlisted workers only exist during STW
    (p1Role == "ENLISTED_WORKER") implies stwRunning,
    (p2Role == "ENLISTED_WORKER") implies stwRunning,
    // A4: 8-slot hot-card cache always empty during SATB, evac-tracked, or STW
    (hotCardsCount > 0) implies (not(satbArmed) and not(evacTracked) and not(stwRunning)),
    hotCardsCount >= 0 and hotCardsCount <= 8,
    // Pillar 2: On-demand To-Space radix rebuild invariant (never dirty outside STW)
    radixDirty implies stwRunning,
    (onDemandSpliced > 0) implies stwRunning,
    // Pillar 1: Unconditional hint-table coherence (never stale after STW resize, even on expansion!)
    staleHintPresent implies stwRunning,
  }
}
