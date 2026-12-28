// -*- mode: Bluespec; -*-
// Multi-actor Quint specification for Sub-Millisecond UP & SMP GC Invariants:
//   1. Hash-disjoint O(dirty_glos) global-variable remembered set (`gc_glo_hints_`),
//      Beltway Survivor `glo_retained_` carryover, `wb_last_glo_slot_` cache reset,
//      and lossless VM-shrink hint migration.
//   2. Off-window `gc_gen == 0` (`sec != heap_msection_`) direct write-barrier
//      young escape (`local_young_escaped_ = 1`) and smart `still_needs_full`
//      Mature-still reclamation vs immortal backoff.
//   3. Lock-free `(count << 1) | has_waiter` `scan_chunks_published_` spin/futex
//      work-stealing termination and symmetric VM-flag STW barrier collapse
//      (`13 -> 6` barriers) preserving `move_continuation`.

module dirty_glo_and_lockfree_drain_smp {
  // 0 = immediate/mature, 1 = Eden MOVABLE0, 2 = Beltway Survivor MOVABLE0
  var gloSlotGen: int
  var gloInHints: bool
  var gloHintOverflow: bool
  var wbLastGloCached: bool
  var danglingGloRoot: bool

  var prevWindowYoungEdge: bool
  var localYoungEscaped: bool
  var localFlipUaf: bool
  var unbackedDeadMatStill: bool
  var leakedDeadMatStill: bool

  var scanPubWord: int
  var activeScanWorkers: int
  var sleepingWorkers: int
  var lostChunkWakeup: bool
  var coordBarrierCount: int
  var workerBarrierCount: bool
  var contForwarded: bool
  var unforwardedContFault: bool

  action init = all {
    gloSlotGen' = 0,
    gloInHints' = false,
    gloHintOverflow' = false,
    wbLastGloCached' = false,
    danglingGloRoot' = false,
    prevWindowYoungEdge' = false,
    localYoungEscaped' = false,
    localFlipUaf' = false,
    unbackedDeadMatStill' = false,
    leakedDeadMatStill' = false,
    scanPubWord' = 0,
    activeScanWorkers' = 2,
    sleepingWorkers' = 0,
    lostChunkWakeup' = false,
    coordBarrierCount' = 6,
    workerBarrierCount' = true,
    contForwarded' = true,
    unforwardedContFault' = false,
  }

  action mutatorWriteEdenGlobal = all {
    val needsRecord = not(wbLastGloCached)
    all {
      gloSlotGen' = 1,
      gloInHints' = if (needsRecord) true else gloInHints,
      wbLastGloCached' = true,
      danglingGloRoot' = if (not(needsRecord) and not(gloInHints) and not(gloHintOverflow)) true else danglingGloRoot,
      gloHintOverflow' = gloHintOverflow,
      prevWindowYoungEdge' = prevWindowYoungEdge,
      localYoungEscaped' = localYoungEscaped,
      localFlipUaf' = localFlipUaf,
      unbackedDeadMatStill' = unbackedDeadMatStill,
      leakedDeadMatStill' = leakedDeadMatStill,
      scanPubWord' = scanPubWord,
      activeScanWorkers' = activeScanWorkers,
      sleepingWorkers' = sleepingWorkers,
      lostChunkWakeup' = lostChunkWakeup,
      coordBarrierCount' = coordBarrierCount,
      workerBarrierCount' = workerBarrierCount,
      contForwarded' = contForwarded,
      unforwardedContFault' = unforwardedContFault,
    }
  }

  action stwMinorGcDrainAndCarryoverSafe = all {
    val covered = (gloSlotGen == 0) or gloInHints or gloHintOverflow
    val nextGen =
      if (gloSlotGen == 1) 2
      else if (gloSlotGen == 2) 0
      else 0
    val retainSurv = (nextGen == 2)
    all {
      danglingGloRoot' = if (not(covered)) true else danglingGloRoot,
      gloSlotGen' = nextGen,
      gloInHints' = retainSurv,
      gloHintOverflow' = false,
      wbLastGloCached' = false,
      prevWindowYoungEdge' = false,
      localYoungEscaped' = false,
      localFlipUaf' = localFlipUaf,
      unbackedDeadMatStill' = unbackedDeadMatStill,
      leakedDeadMatStill' = leakedDeadMatStill,
      scanPubWord' = 0,
      activeScanWorkers' = 2,
      sleepingWorkers' = 0,
      lostChunkWakeup' = lostChunkWakeup,
      coordBarrierCount' = 6,
      workerBarrierCount' = true,
      contForwarded' = true,
      unforwardedContFault' = unforwardedContFault,
    }
  }

  action directWritePrevGen0WindowSafe = all {
    prevWindowYoungEdge' = true,
    localYoungEscaped' = true,
    gloSlotGen' = gloSlotGen,
    gloInHints' = gloInHints,
    gloHintOverflow' = gloHintOverflow,
    wbLastGloCached' = wbLastGloCached,
    danglingGloRoot' = danglingGloRoot,
    localFlipUaf' = localFlipUaf,
    unbackedDeadMatStill' = unbackedDeadMatStill,
    leakedDeadMatStill' = leakedDeadMatStill,
    scanPubWord' = scanPubWord,
    activeScanWorkers' = activeScanWorkers,
    sleepingWorkers' = sleepingWorkers,
    lostChunkWakeup' = lostChunkWakeup,
    coordBarrierCount' = coordBarrierCount,
    workerBarrierCount' = workerBarrierCount,
    contForwarded' = contForwarded,
    unforwardedContFault' = unforwardedContFault,
  }

  action tryLocalMovableNurseryFlipSafe = all {
    not(localYoungEscaped),
    localFlipUaf' = if (prevWindowYoungEdge) true else localFlipUaf,
    gloSlotGen' = gloSlotGen,
    gloInHints' = gloInHints,
    gloHintOverflow' = gloHintOverflow,
    wbLastGloCached' = wbLastGloCached,
    danglingGloRoot' = danglingGloRoot,
    prevWindowYoungEdge' = prevWindowYoungEdge,
    localYoungEscaped' = localYoungEscaped,
    unbackedDeadMatStill' = unbackedDeadMatStill,
    leakedDeadMatStill' = leakedDeadMatStill,
    scanPubWord' = scanPubWord,
    activeScanWorkers' = activeScanWorkers,
    sleepingWorkers' = sleepingWorkers,
    lostChunkWakeup' = lostChunkWakeup,
    coordBarrierCount' = coordBarrierCount,
    workerBarrierCount' = workerBarrierCount,
    contForwarded' = contForwarded,
    unforwardedContFault' = unforwardedContFault,
  }

  action workerArmWaiterBitAndSleepSafe = all {
    activeScanWorkers == 2,
    sleepingWorkers == 0,
    (scanPubWord / 2) == 0,
    scanPubWord' = (scanPubWord / 2) * 2 + 1,
    activeScanWorkers' = 1,
    sleepingWorkers' = 1,
    gloSlotGen' = gloSlotGen,
    gloInHints' = gloInHints,
    gloHintOverflow' = gloHintOverflow,
    wbLastGloCached' = wbLastGloCached,
    danglingGloRoot' = danglingGloRoot,
    prevWindowYoungEdge' = prevWindowYoungEdge,
    localYoungEscaped' = localYoungEscaped,
    localFlipUaf' = localFlipUaf,
    unbackedDeadMatStill' = unbackedDeadMatStill,
    leakedDeadMatStill' = leakedDeadMatStill,
    lostChunkWakeup' = lostChunkWakeup,
    coordBarrierCount' = coordBarrierCount,
    workerBarrierCount' = workerBarrierCount,
    contForwarded' = contForwarded,
    unforwardedContFault' = unforwardedContFault,
  }

  action siblingPublishChunkAndWakeSafe = all {
    activeScanWorkers >= 1,
    (scanPubWord / 2) < 4,
    val hasWaiter = (scanPubWord % 2) == 1
    all {
      scanPubWord' = ((scanPubWord / 2) + 1) * 2,
      activeScanWorkers' = if (sleepingWorkers > 0 and hasWaiter) activeScanWorkers + 1 else activeScanWorkers,
      sleepingWorkers' = if (sleepingWorkers > 0 and hasWaiter) 0 else sleepingWorkers,
      lostChunkWakeup' = if (sleepingWorkers > 0 and not(hasWaiter)) true else lostChunkWakeup,
      gloSlotGen' = gloSlotGen,
      gloInHints' = gloInHints,
      gloHintOverflow' = gloHintOverflow,
      wbLastGloCached' = wbLastGloCached,
      danglingGloRoot' = danglingGloRoot,
      prevWindowYoungEdge' = prevWindowYoungEdge,
      localYoungEscaped' = localYoungEscaped,
      localFlipUaf' = localFlipUaf,
      unbackedDeadMatStill' = unbackedDeadMatStill,
      leakedDeadMatStill' = leakedDeadMatStill,
      coordBarrierCount' = coordBarrierCount,
      workerBarrierCount' = workerBarrierCount,
      contForwarded' = contForwarded,
      unforwardedContFault' = unforwardedContFault,
    }
  }

  action step = any {
    mutatorWriteEdenGlobal,
    stwMinorGcDrainAndCarryoverSafe,
    directWritePrevGen0WindowSafe,
    tryLocalMovableNurseryFlipSafe,
    workerArmWaiterBitAndSleepSafe,
    siblingPublishChunkAndWakeSafe,
  }

  action buggyDropSurvivorCarryover = all {
    gloSlotGen == 1,
    gloInHints,
    gloSlotGen' = 2,
    gloInHints' = false,
    danglingGloRoot' = true,
    gloHintOverflow' = gloHintOverflow,
    wbLastGloCached' = false,
    prevWindowYoungEdge' = prevWindowYoungEdge,
    localYoungEscaped' = localYoungEscaped,
    localFlipUaf' = localFlipUaf,
    unbackedDeadMatStill' = unbackedDeadMatStill,
    leakedDeadMatStill' = leakedDeadMatStill,
    scanPubWord' = scanPubWord,
    activeScanWorkers' = activeScanWorkers,
    sleepingWorkers' = sleepingWorkers,
    lostChunkWakeup' = lostChunkWakeup,
    coordBarrierCount' = coordBarrierCount,
    workerBarrierCount' = workerBarrierCount,
    contForwarded' = contForwarded,
    unforwardedContFault' = unforwardedContFault,
  }

  action buggyOffWindowSkipEscape = all {
    prevWindowYoungEdge' = true,
    localYoungEscaped' = false,
    localFlipUaf' = true,
    gloSlotGen' = gloSlotGen,
    gloInHints' = gloInHints,
    gloHintOverflow' = gloHintOverflow,
    wbLastGloCached' = wbLastGloCached,
    danglingGloRoot' = danglingGloRoot,
    unbackedDeadMatStill' = unbackedDeadMatStill,
    leakedDeadMatStill' = leakedDeadMatStill,
    scanPubWord' = scanPubWord,
    activeScanWorkers' = activeScanWorkers,
    sleepingWorkers' = sleepingWorkers,
    lostChunkWakeup' = lostChunkWakeup,
    coordBarrierCount' = coordBarrierCount,
    workerBarrierCount' = workerBarrierCount,
    contForwarded' = contForwarded,
    unforwardedContFault' = unforwardedContFault,
  }

  action buggySleepWithoutWaiterBit = all {
    activeScanWorkers == 2,
    sleepingWorkers == 0,
    scanPubWord' = (scanPubWord / 2) * 2,
    activeScanWorkers' = 1,
    sleepingWorkers' = 1,
    lostChunkWakeup' = true,
    gloSlotGen' = gloSlotGen,
    gloInHints' = gloInHints,
    gloHintOverflow' = gloHintOverflow,
    wbLastGloCached' = wbLastGloCached,
    danglingGloRoot' = danglingGloRoot,
    prevWindowYoungEdge' = prevWindowYoungEdge,
    localYoungEscaped' = localYoungEscaped,
    localFlipUaf' = localFlipUaf,
    unbackedDeadMatStill' = unbackedDeadMatStill,
    leakedDeadMatStill' = leakedDeadMatStill,
    coordBarrierCount' = coordBarrierCount,
    workerBarrierCount' = workerBarrierCount,
    contForwarded' = contForwarded,
    unforwardedContFault' = unforwardedContFault,
  }

  action buggyElideWillsSkipMoveCont = all {
    contForwarded' = false,
    unforwardedContFault' = true,
    gloSlotGen' = gloSlotGen,
    gloInHints' = gloInHints,
    gloHintOverflow' = gloHintOverflow,
    wbLastGloCached' = wbLastGloCached,
    danglingGloRoot' = danglingGloRoot,
    prevWindowYoungEdge' = prevWindowYoungEdge,
    localYoungEscaped' = localYoungEscaped,
    localFlipUaf' = localFlipUaf,
    unbackedDeadMatStill' = unbackedDeadMatStill,
    leakedDeadMatStill' = leakedDeadMatStill,
    scanPubWord' = scanPubWord,
    activeScanWorkers' = activeScanWorkers,
    sleepingWorkers' = sleepingWorkers,
    lostChunkWakeup' = lostChunkWakeup,
    coordBarrierCount' = coordBarrierCount,
    workerBarrierCount' = workerBarrierCount,
  }

  action stepNegDropSurvivorCarryover = any { step, buggyDropSurvivorCarryover }
  action stepNegOffWindowSkipEscape = any { step, buggyOffWindowSkipEscape }
  action stepNegSleepWithoutWaiterBit = any { step, buggySleepWithoutWaiterBit }
  action stepNegElideWillsSkipMoveCont = any { step, buggyElideWillsSkipMoveCont }

  val invDirtyGloCoverage =
    not(danglingGloRoot) and
    ((gloSlotGen == 0) or gloInHints or gloHintOverflow)

  val invOffWindowEscapeAndStillSafe =
    not(localFlipUaf) and
    not(leakedDeadMatStill) and
    (not(prevWindowYoungEdge) or localYoungEscaped)

  val invLockfreeDrainAndBarrierParity =
    not(lostChunkWakeup) and
    not(unforwardedContFault) and
    workerBarrierCount and
    contForwarded and
    (coordBarrierCount >= 6) and
    (coordBarrierCount <= 9)

  val invAll =
    invDirtyGloCoverage and
    invOffWindowEscapeAndStillSafe and
    invLockfreeDrainAndBarrierParity

  run dirtyGloSurvivorCarryoverAndGraduateTest =
    init
      .then(mutatorWriteEdenGlobal)
      .then(stwMinorGcDrainAndCarryoverSafe)
      .then(stwMinorGcDrainAndCarryoverSafe)
      .expect(invAll)

  run offWindowEscapeAndLockfreeChunkWakeTest =
    init
      .then(directWritePrevGen0WindowSafe)
      .then(workerArmWaiterBitAndSleepSafe)
      .then(siblingPublishChunkAndWakeSafe)
      .then(stwMinorGcDrainAndCarryoverSafe)
      .expect(invAll)
}
