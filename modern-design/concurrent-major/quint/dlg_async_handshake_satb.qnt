module dlg_async_handshake_satb {
  // Paper-Backed Formal Model for Doligez-Leroy-Gonthier (DLG) Asynchronous Two-Handshake
  // Concurrent SATB Major GC + Concurrent Stack Watermark Lazy Root Scan + FFI-Park Proxy
  // & Online VM Resize Transfer:
  //   Grounded in Doligez & Gonthier (POPL '94), Yuasa (1990), JEP 312 (Thread-Local
  //   Handshakes), and JEP 376 (Concurrent Thread-Stack Processing via Return Barriers).
  //
  // Eliminates global `on_all_processors` stop-the-world synchronization at BOTH
  // Initial Mark and Remark:
  //   1. IM_SYNC1: Each processor independently arms `wb_satb = true` (or is proxied
  //      while FFI-parked, with acquire reload on unpark). No root scanning yet.
  //   2. IM_SYNC2: Only after ALL processors have acknowledged IM_SYNC1, each processor
  //      independently scans its own hot stack above `stack_watermark` and arms its
  //      return-barrier for cold frames below `stack_watermark`.
  //   3. MARKING: Concurrent marking drains the global queue; returning across
  //      `stack_watermark` triggers the return-barrier to shade cold-frame pointers
  //      before mutating/dropping them.
  //   4. RM_SYNC1: Each processor independently flushes its local SATB buffer and
  //      finishes any remaining unscanned cold-stack frames. If any new grey work
  //      arrived, coordinator drains and repeats RM_SYNC1 (bounded convergence).
  //   5. RM_SYNC2 -> SWEEPING: Once a full RM_SYNC1 round finds zero unflushed SATB
  //      entries, zero unscanned cold frames, and an empty global mark queue, coordinator
  //      commits weak/will cut and enters lock-free concurrent sweep.

  pure val PH_IDLE     = 0
  pure val PH_IM_SYNC1 = 1
  pure val PH_IM_SYNC2 = 2
  pure val PH_MARKING  = 3
  pure val PH_RM_SYNC1 = 4
  pure val PH_RM_SYNC2 = 5
  pure val PH_SWEEPING = 6

  type State = {
    // Coordinator DLG handshake phase
    coordPhase: int,

    // Processor 0 (independent mutator: scans roots early in IM_SYNC2)
    p0Phase: int,
    p0SatbArmed: bool,
    p0BlackObjHoldsX: bool,   // shared object A already scanned BLACK by p0 holds pointer to X

    // Processor 1 (independent mutator holding live snapshot object X in root/cold stack)
    p1Phase: int,
    p1SatbArmed: bool,
    p1SatbQueuedX: bool,      // unflushed local SATB buffer on p1 holds X
    p1Parked: bool,           // FFI_PARKED cooperative state
    p1ProxyArmedSatb: bool,   // coordinator armed p1's wb_satb while p1 was FFI_PARKED
    p1HotRootHasX: bool,      // X is in p1's hot stack/registers above watermark
    p1ColdFrameHasX: bool,    // X is in p1's cold stack frame below watermark
    p1WatermarkClean: bool,   // true once cold frame below watermark has been scanned
    p1Shrunk: bool,           // true if online VM shrink removed p1

    // Global mark / sweep state for tracked live snapshot object X
    xInGlobalQueue: bool,
    xMarked: bool,
    xSwept: bool,
    xLiveNow: bool,           // X is currently reachable from roots or black heap object

    // Asynchronous progress counters (confirming zero global STW barrier needed)
    asyncHandshakes: int,
    rmRounds: int,

    // Fault latch
    lostLiveObjBug: bool,
    steps: int
  }

  var s: State

  action init = {
    s' = {
      coordPhase: PH_IDLE,
      p0Phase: PH_IDLE,
      p0SatbArmed: false,
      p0BlackObjHoldsX: false,
      p1Phase: PH_IDLE,
      p1SatbArmed: false,
      p1SatbQueuedX: false,
      p1Parked: false,
      p1ProxyArmedSatb: false,
      p1HotRootHasX: false,
      p1ColdFrameHasX: true,  // X starts live inside p1's deep cold stack frame!
      p1WatermarkClean: false,
      p1Shrunk: false,
      xInGlobalQueue: false,
      xMarked: false,
      xSwept: false,
      xLiveNow: true,
      asyncHandshakes: 0,
      rmRounds: 0,
      lostLiveObjBug: false,
      steps: 0
    }
  }

  // Coordinator starts DLG Initial Mark Handshake 1 (arm SATB asynchronously)
  action coordStartImSync1 = all {
    s.coordPhase == PH_IDLE,
    not(s.xSwept),
    s.steps < 28,
    s' = {
      ...s,
      coordPhase: PH_IM_SYNC1,
      steps: s.steps + 1
    }
  }

  // p1 cooperatively enters FFI_PARKED (sync_ffi_gate_)
  action p1EnterFfiPark = all {
    not(s.p1Parked),
    not(s.p1Shrunk),
    s.steps < 28,
    s' = {
      ...s,
      p1Parked: true,
      steps: s.steps + 1
    }
  }

  // Safe FFI unpark: acquire-reloads wb_satb set by coordinator proxy while parked!
  action p1ExitFfiParkSafe = all {
    s.p1Parked,
    not(s.p1Shrunk),
    s.steps < 28,
    s' = {
      ...s,
      p1Parked: false,
      p1SatbArmed: s.p1SatbArmed or s.p1ProxyArmedSatb,
      steps: s.steps + 1
    }
  }

  // p0 independently acknowledges IM_SYNC1 (arms wb_satb = true)
  action p0AckImSync1 = all {
    s.coordPhase == PH_IM_SYNC1,
    s.p0Phase < PH_IM_SYNC1,
    s.steps < 28,
    s' = {
      ...s,
      p0Phase: PH_IM_SYNC1,
      p0SatbArmed: true,
      asyncHandshakes: s.asyncHandshakes + 1,
      steps: s.steps + 1
    }
  }

  // p1 independently acknowledges IM_SYNC1 (or coordinator proxies p1 while FFI_PARKED)
  action p1AckImSync1 = all {
    s.coordPhase == PH_IM_SYNC1,
    s.p1Phase < PH_IM_SYNC1,
    not(s.p1Shrunk),
    s.steps < 28,
    if (s.p1Parked) {
      // Coordinator proxies parked p1: arms p1ProxyArmedSatb (visible on unpark acquire)
      s' = {
        ...s,
        p1Phase: PH_IM_SYNC1,
        p1ProxyArmedSatb: true,
        asyncHandshakes: s.asyncHandshakes + 1,
        steps: s.steps + 1
      }
    } else {
      s' = {
        ...s,
        p1Phase: PH_IM_SYNC1,
        p1SatbArmed: true,
        asyncHandshakes: s.asyncHandshakes + 1,
        steps: s.steps + 1
      }
    }
  }

  // Coordinator advances IM_SYNC1 -> IM_SYNC2 ONLY after ALL active processors acked IM_SYNC1!
  action coordAdvanceToImSync2 = all {
    s.coordPhase == PH_IM_SYNC1,
    s.p0Phase == PH_IM_SYNC1,
    s.p1Shrunk or s.p1Phase == PH_IM_SYNC1,
    s.steps < 28,
    s' = {
      ...s,
      coordPhase: PH_IM_SYNC2,
      steps: s.steps + 1
    }
  }

  // p0 independently acknowledges IM_SYNC2 (scans p0's roots; if black obj already holds X, marks X)
  action p0AckImSync2 = all {
    s.coordPhase == PH_IM_SYNC2,
    s.p0Phase < PH_IM_SYNC2,
    s.steps < 28,
    s' = {
      ...s,
      p0Phase: PH_IM_SYNC2,
      xInGlobalQueue: s.xInGlobalQueue or s.p0BlackObjHoldsX,
      asyncHandshakes: s.asyncHandshakes + 1,
      steps: s.steps + 1
    }
  }

  // p1 independently acknowledges IM_SYNC2: scans ONLY hot stack above watermark
  // (leaving cold frame below watermark protected by return-barrier -> O(1) pause!)
  action p1AckImSync2 = all {
    s.coordPhase == PH_IM_SYNC2,
    s.p1Phase < PH_IM_SYNC2,
    not(s.p1Shrunk),
    s.steps < 28,
    s' = {
      ...s,
      p1Phase: PH_IM_SYNC2,
      xInGlobalQueue: s.xInGlobalQueue or s.p1HotRootHasX,
      asyncHandshakes: s.asyncHandshakes + 1,
      steps: s.steps + 1
    }
  }

  // Coordinator advances IM_SYNC2 -> MARKING once all processors acked IM_SYNC2
  action coordAdvanceToMarking = all {
    s.coordPhase == PH_IM_SYNC2,
    s.p0Phase == PH_IM_SYNC2,
    s.p1Shrunk or s.p1Phase == PH_IM_SYNC2,
    s.steps < 28,
    s' = {
      ...s,
      coordPhase: PH_MARKING,
      steps: s.steps + 1
    }
  }

  // Safe return across stack_watermark on p1: return-barrier scans cold frame BEFORE mutating!
  action p1ReturnAcrossWatermarkSafe = all {
    not(s.p1Parked),
    not(s.p1Shrunk),
    s.p1ColdFrameHasX,
    not(s.p1WatermarkClean),
    s.steps < 28,
    s' = {
      ...s,
      // Return-barrier shades cold frame pointer X (into SATB buffer if active) and promotes X to hot root
      p1ColdFrameHasX: false,
      p1HotRootHasX: true,
      p1WatermarkClean: true,
      p1SatbQueuedX: s.p1SatbQueuedX or (s.p1SatbArmed and s.p1ColdFrameHasX),
      steps: s.steps + 1
    }
  }

  // Mutator p1 transfers X from its hot root into p0's already-scanned BLACK object A
  // and overwrites/drops X from p1's hot root!
  // Because IM_SYNC1 armed p1SatbArmed BEFORE IM_SYNC2, the SATB barrier captures X!
  action p1TransferXToBlackAndDrop = all {
    not(s.p1Parked),
    not(s.p1Shrunk),
    s.p1HotRootHasX,
    s.steps < 28,
    s' = {
      ...s,
      p0BlackObjHoldsX: true,
      p1HotRootHasX: false,
      p1SatbQueuedX: s.p1SatbQueuedX or s.p1SatbArmed,
      steps: s.steps + 1
    }
  }

  // Concurrent marker drains global mark queue -> marks X BLACK
  action concurrentMarkDrain = all {
    s.coordPhase >= PH_IM_SYNC2 and s.coordPhase <= PH_RM_SYNC1,
    s.xInGlobalQueue,
    not(s.xMarked),
    s.steps < 28,
    s' = {
      ...s,
      xInGlobalQueue: false,
      xMarked: true,
      steps: s.steps + 1
    }
  }

  // Safe online VM shrink of p1 (`___transfer_mem_pstate_on_shrink`):
  // transfers unflushed SATB buffer and scans remaining roots/cold stack to global queue!
  action safeShrinkP1 = all {
    not(s.p1Shrunk),
    s.coordPhase >= PH_IM_SYNC2 and s.coordPhase <= PH_RM_SYNC1,
    s.steps < 28,
    s' = {
      ...s,
      p1Shrunk: true,
      p1Parked: false,
      xInGlobalQueue: s.xInGlobalQueue or s.p1SatbQueuedX or s.p1HotRootHasX or s.p1ColdFrameHasX,
      p1SatbQueuedX: false,
      p1HotRootHasX: false,
      p1ColdFrameHasX: false,
      p1WatermarkClean: true,
      p1Phase: s.coordPhase,
      steps: s.steps + 1
    }
  }

  // Coordinator starts RM_SYNC1 (asynchronous flush of local SATB buffers & remaining cold frames)
  action coordStartRmSync1 = all {
    s.coordPhase == PH_MARKING,
    not(s.xInGlobalQueue),
    s.steps < 28,
    s' = {
      ...s,
      coordPhase: PH_RM_SYNC1,
      rmRounds: s.rmRounds + 1,
      steps: s.steps + 1
    }
  }

  // p0 acknowledges RM_SYNC1
  action p0AckRmSync1 = all {
    s.coordPhase == PH_RM_SYNC1,
    s.p0Phase < PH_RM_SYNC1,
    s.steps < 28,
    s' = {
      ...s,
      p0Phase: PH_RM_SYNC1,
      asyncHandshakes: s.asyncHandshakes + 1,
      steps: s.steps + 1
    }
  }

  // p1 acknowledges RM_SYNC1 (flushes p1SatbQueuedX & scans any remaining cold frame below watermark)
  action p1AckRmSync1 = all {
    s.coordPhase == PH_RM_SYNC1,
    s.p1Phase < PH_RM_SYNC1,
    not(s.p1Shrunk),
    s.steps < 28,
    s' = {
      ...s,
      p1Phase: PH_RM_SYNC1,
      xInGlobalQueue: s.xInGlobalQueue or s.p1SatbQueuedX or (not(s.p1WatermarkClean) and s.p1ColdFrameHasX),
      p1SatbQueuedX: false,
      p1WatermarkClean: true,
      asyncHandshakes: s.asyncHandshakes + 1,
      steps: s.steps + 1
    }
  }

  // Coordinator commits RM_SYNC2 -> SWEEPING ONLY when RM_SYNC1 completed AND global queue empty!
  action coordCommitRmSync2AndSweep = all {
    s.coordPhase == PH_RM_SYNC1,
    s.p0Phase == PH_RM_SYNC1,
    s.p1Shrunk or (s.p1Phase == PH_RM_SYNC1 and not(s.p1SatbQueuedX) and s.p1WatermarkClean),
    not(s.xInGlobalQueue),
    s.steps < 28,
    s' = {
      ...s,
      coordPhase: PH_SWEEPING,
      p0Phase: PH_RM_SYNC2,
      p1Phase: if (s.p1Shrunk) s.p1Phase else PH_RM_SYNC2,
      p0SatbArmed: false,
      p1SatbArmed: false,
      p1ProxyArmedSatb: false,
      steps: s.steps + 1
    }
  }

  // Lock-free concurrent sweep reclaims unmarked object X!
  // If X is STILL live (`xLiveNow` and not `xMarked`), sweeping X causes a fatal UAF (`lostLiveObjBug`)!
  action concurrentSweepX = all {
    s.coordPhase == PH_SWEEPING,
    not(s.xSwept),
    not(s.xMarked),
    s.steps < 28,
    s' = {
      ...s,
      xSwept: true,
      lostLiveObjBug: s.lostLiveObjBug or s.xLiveNow,
      steps: s.steps + 1
    }
  }

  action stepSafe = any {
    coordStartImSync1,
    p1EnterFfiPark,
    p1ExitFfiParkSafe,
    p0AckImSync1,
    p1AckImSync1,
    coordAdvanceToImSync2,
    p0AckImSync2,
    p1AckImSync2,
    coordAdvanceToMarking,
    p1ReturnAcrossWatermarkSafe,
    p1TransferXToBlackAndDrop,
    concurrentMarkDrain,
    safeShrinkP1,
    coordStartRmSync1,
    p0AckRmSync1,
    p1AckRmSync1,
    coordCommitRmSync2AndSweep,
    concurrentSweepX
  }

  // =========================================================================
  // ADVERSARIAL NEGATIVE MUTANTS (each MUST violate `inv` / `invAll`!)
  // =========================================================================

  // MUTANT 1 (Classic DLG 1-Handshake Attack): Coordinator skips IM_SYNC1 and jumps
  // straight to IM_SYNC2 -> p0 scans roots while p1 still has p1SatbArmed == false!
  // p1 transfers X to p0's already-black object and drops X -> X is lost and swept!
  action mutSingleHandshakeIm = all {
    s.coordPhase == PH_IDLE,
    s.steps < 28,
    s' = {
      ...s,
      coordPhase: PH_IM_SYNC2,
      p0Phase: PH_IM_SYNC1,
      p0SatbArmed: true,
      // BUG: p1SatbArmed is still false while IM_SYNC2 is already open!
      steps: s.steps + 1
    }
  }
  action stepMutSingleHandshakeIm = any { mutSingleHandshakeIm, stepSafe }

  // MUTANT 2: Coordinator jumps from MARKING to SWEEPING without RM_SYNC1 flushing p1's SATB buffer!
  action mutSweepWithoutRmHandshake = all {
    s.coordPhase == PH_MARKING,
    not(s.xInGlobalQueue),
    not(s.xMarked),
    s.p1SatbQueuedX or (not(s.p1WatermarkClean) and s.p1ColdFrameHasX),
    s.steps < 28,
    s' = {
      ...s,
      coordPhase: PH_SWEEPING,
      steps: s.steps + 1
    }
  }
  action stepMutSweepWithoutRmHandshake = any { mutSweepWithoutRmHandshake, stepSafe }

  // MUTANT 3: p1 returns across stack_watermark into cold frame WITHOUT running return-barrier!
  // p1 moves X directly to p0's black object and clears cold frame without shading X -> lost!
  action mutReturnUnscannedColdFrame = all {
    s.coordPhase == PH_MARKING,
    not(s.p1Parked),
    not(s.p1Shrunk),
    s.p1ColdFrameHasX,
    not(s.p1WatermarkClean),
    s.steps < 28,
    s' = {
      ...s,
      p1ColdFrameHasX: false,
      p0BlackObjHoldsX: true,
      p1WatermarkClean: true, // BUG: cleared watermark without shading X!
      steps: s.steps + 1
    }
  }
  action stepMutReturnUnscannedColdFrame = any { mutReturnUnscannedColdFrame, stepSafe }

  // MUTANT 4: p1 exits FFI_PARKED without acquire-reloading p1ProxyArmedSatb ->
  // resumes mutating with stale p1SatbArmed == false during IM_SYNC2 / MARKING!
  action mutProxyStaleParkExit = all {
    s.p1Parked,
    s.p1ProxyArmedSatb,
    not(s.p1SatbArmed),
    not(s.p1Shrunk),
    s.steps < 28,
    s' = {
      ...s,
      p1Parked: false,
      // BUG: forgot to reload p1SatbArmed := true from p1ProxyArmedSatb!
      steps: s.steps + 1
    }
  }
  action stepMutProxyStaleParkExit = any { mutProxyStaleParkExit, stepSafe }

  // MUTANT 5: Online VM shrink drops p1's unflushed SATB buffer without transferring to global queue!
  action mutResizeDropSatb = all {
    not(s.p1Shrunk),
    s.coordPhase >= PH_IM_SYNC2 and s.coordPhase <= PH_RM_SYNC1,
    s.p1SatbQueuedX,
    s.steps < 28,
    s' = {
      ...s,
      p1Shrunk: true,
      p1Parked: false,
      p1SatbQueuedX: false, // BUG: dropped unflushed SATB entry!
      p1HotRootHasX: false,
      p1ColdFrameHasX: false,
      p1WatermarkClean: true,
      p1Phase: s.coordPhase,
      steps: s.steps + 1
    }
  }
  action stepMutResizeDropSatb = any { mutResizeDropSatb, stepSafe }

  // =========================================================================
  // SAFETY INVARIANTS (DLG Two-Handshake Tri-Color Snapshot Completeness)
  // =========================================================================

  // 1. After IM_SYNC1 completes (coordPhase >= PH_IM_SYNC2 and <= PH_RM_SYNC1),
  //    every active unparked processor MUST have SATB armed!
  val invImSync1ArmsAllMutators: bool =
    ((s.coordPhase >= PH_IM_SYNC2 and s.coordPhase <= PH_RM_SYNC1) implies
      (s.p0SatbArmed and
       (s.p1Shrunk or s.p1SatbArmed or (s.p1Parked and s.p1ProxyArmedSatb))))

  // 2. Snapshot Preservation Invariant: while marking is active (PH_IM_SYNC2..PH_RM_SYNC1),
  //    live snapshot object X MUST remain protected by at least one of:
  //      - already marked BLACK (`xMarked`),
  //      - in global mark queue (`xInGlobalQueue`),
  //      - in p1's local SATB buffer (`p1SatbQueuedX`),
  //      - in an unscanned root (`p0Phase < PH_IM_SYNC2` with `p0BlackObjHoldsX`, or
  //        `p1Phase < PH_IM_SYNC2` with `p1HotRootHasX`),
  //      - in an unscanned cold stack frame (`not(p1WatermarkClean) and p1ColdFrameHasX`).
  val invSnapshotCompleteness: bool =
    (s.coordPhase >= PH_IM_SYNC2 and s.coordPhase <= PH_RM_SYNC1 and s.xLiveNow) implies
      (s.xMarked or
       s.xInGlobalQueue or
       s.p1SatbQueuedX or
       (s.p0Phase < PH_IM_SYNC2 and s.p0BlackObjHoldsX) or
       (not(s.p1Shrunk) and s.p1Phase < PH_IM_SYNC2 and s.p1HotRootHasX) or
       (not(s.p1Shrunk) and not(s.p1WatermarkClean) and s.p1ColdFrameHasX))

  // 3. No Live Snapshot Object Ever Swept (Zero UAF)
  val invNoLostLiveObject: bool =
    not(s.lostLiveObjBug) and
    (s.coordPhase == PH_SWEEPING and s.xLiveNow implies s.xMarked)

  val invAll: bool = and {
    invImSync1ArmsAllMutators,
    invSnapshotCompleteness,
    invNoLostLiveObject
  }

  // LeanPoo.Quint.Loader master invariant alias
  val inv: bool = invAll

  action step = stepSafe

  // =========================================================================
  // DETERMINISTIC LIFECYCLE & RED-TEAM TESTS
  // =========================================================================

  run safeAsyncDlgTwoHandshakeWithWatermarkAndParkTest = {
    init
      .then(p1EnterFfiPark)
      .then(coordStartImSync1)
      .then(p0AckImSync1)
      .then(p1AckImSync1)               // proxied while p1 is FFI-parked!
      .then(coordAdvanceToImSync2)
      .then(p0AckImSync2)               // p0 scans roots asynchronously
      .then(p1ExitFfiParkSafe)          // p1 unparks and acquire-reloads wb_satb!
      .then(p1AckImSync2)               // p1 scans hot stack only (cold frame stays lazy!)
      .then(coordAdvanceToMarking)
      .then(p1ReturnAcrossWatermarkSafe)// return-barrier shades X before crossing watermark!
      .then(p1TransferXToBlackAndDrop)  // X moves to p0's black obj and drops from p1
      .then(coordStartRmSync1)
      .then(p0AckRmSync1)
      .then(p1AckRmSync1)               // flushes p1SatbQueuedX -> xInGlobalQueue!
      .then(concurrentMarkDrain)        // marks X BLACK!
      .then(coordCommitRmSync2AndSweep)
      .expect(invAll and s.xMarked and not(s.xSwept) and s.asyncHandshakes >= 6)
  }

  run redTeamSingleHandshakeImKilledTest = {
    init
      .then(mutSingleHandshakeIm)
      .then(p0AckImSync2)
      .then(p1ReturnAcrossWatermarkSafe)
      .then(p1TransferXToBlackAndDrop)
      .then(p1AckImSync2)
      .then(coordAdvanceToMarking)
      .then(coordStartRmSync1)
      .then(p0AckRmSync1)
      .then(p1AckRmSync1)
      .then(coordCommitRmSync2AndSweep)
      .then(concurrentSweepX)
      .expect(not(invAll) and s.lostLiveObjBug)
  }

  run redTeamReturnUnscannedColdFrameKilledTest = {
    init
      .then(coordStartImSync1)
      .then(p0AckImSync1)
      .then(p1AckImSync1)
      .then(coordAdvanceToImSync2)
      .then(p0AckImSync2)
      .then(p1AckImSync2)
      .then(coordAdvanceToMarking)
      .then(mutReturnUnscannedColdFrame)
      .expect(not(invAll))
  }

  run redTeamProxyStaleParkExitKilledTest = {
    init
      .then(p1EnterFfiPark)
      .then(coordStartImSync1)
      .then(p0AckImSync1)
      .then(p1AckImSync1)
      .then(coordAdvanceToImSync2)
      .then(mutProxyStaleParkExit)
      .expect(not(invAll))
  }
}
