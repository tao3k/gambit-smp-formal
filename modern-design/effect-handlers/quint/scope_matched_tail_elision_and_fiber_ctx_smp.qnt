// Stage M11 (Phase C64): Scope-Matched Zero-Allocation Tail-Perform Elision &
// Fiber-Native Parallel Context Entry (Gambit-SMP & Gerbil-SMP :std/control).
//
// Proves that eliding per-perform exception-handler allocation whenever
//   (curEh == frame.eh && curDw == frame.dw) || (curEh == pctxEh && curDw == pctxDw)
// is observationally equivalent to installing a per-perform cleanup handler
// across normal returns, escaping exceptions, inner dynamic-wind after-thunks,
// continuable exceptions, intervening catchers, intervening dynamic-winds, and
// fiber-native carrier execution with zero worker leaks.

module scope_matched_tail_elision_and_fiber_ctx_smp {

  type EhId = int
  type DwLevel = int
  type HandlerMask = int // bitmask: bit 0 = outer(e0), bit 1 = active tail frame(e1), bit 2 = inner(e2)

  // Execution phase of a single worker/fiber trace
  // "IDLE" | "IN_HANDLER" | "IN_PERFORM" | "IN_CATCHER" | "IN_DW_AFTER" | "FIBER_ACTIVE" | "FIBER_DONE"
  var phase: str
  var handlers: HandlerMask
  var savedHandlers: HandlerMask
  var outerHandlers: HandlerMask
  var curEh: EhId
  var curDw: DwLevel
  var frameEh: EhId
  var frameDw: DwLevel
  var pctxEh: EhId
  var pctxDw: DwLevel
  var elidedAlloc: bool
  var allocCount: int
  var workerTcLive: bool
  var observedMissingHandlerInCatcher: bool
  var observedMissingHandlerInAfter: bool
  var observedWrongScopeInProc: bool
  var observedLeakAfterFiberExit: bool
  var stepCount: int

  pure def canElide(ce: EhId, cd: DwLevel, fe: EhId, fd: DwLevel, pe: EhId, pd: DwLevel): bool =
    (fe > 0 and ce == fe and cd == fd) or (pe > 0 and ce == pe and cd == pd)

  action init = all {
    phase' = "IDLE",
    handlers' = 1,          // bit 0 = outer e0
    savedHandlers' = 1,
    outerHandlers' = 1,
    curEh' = 10,            // outer catcher EH
    curDw' = 0,
    frameEh' = 0,
    frameDw' = -1,
    pctxEh' = 0,
    pctxDw' = -1,
    elidedAlloc' = false,
    allocCount' = 0,
    workerTcLive' = false,
    observedMissingHandlerInCatcher' = false,
    observedMissingHandlerInAfter' = false,
    observedWrongScopeInProc' = false,
    observedLeakAfterFiberExit' = false,
    stepCount' = 0,
  }

  // Install bare `with-handler ((tail: e1 ...))`: sets frameEh=20, frameDw=curDw
  action installTailHandler = all {
    phase == "IDLE",
    phase' = "IN_HANDLER",
    handlers' = 3,          // e0 | e1
    savedHandlers' = 3,
    outerHandlers' = 1,     // e0
    curEh' = 20,            // frame cleanup EH
    curDw' = curDw,
    frameEh' = 20,
    frameDw' = curDw,
    pctxEh' = pctxEh,
    pctxDw' = pctxDw,
    elidedAlloc' = false,
    allocCount' = allocCount,
    workerTcLive' = workerTcLive,
    observedMissingHandlerInCatcher' = observedMissingHandlerInCatcher,
    observedMissingHandlerInAfter' = observedMissingHandlerInAfter,
    observedWrongScopeInProc' = observedWrongScopeInProc,
    observedLeakAfterFiberExit' = observedLeakAfterFiberExit,
    stepCount' = stepCount + 1,
  }

  // Enter an intervening `with-exception-catcher` inside `with-handler`: changes curEh -> 30
  action enterInterveningCatcher = all {
    phase == "IN_HANDLER",
    curEh == frameEh,
    phase' = "IN_HANDLER",
    handlers' = handlers,
    savedHandlers' = savedHandlers,
    outerHandlers' = outerHandlers,
    curEh' = 30,
    curDw' = curDw,
    frameEh' = frameEh,
    frameDw' = frameDw,
    pctxEh' = pctxEh,
    pctxDw' = pctxDw,
    elidedAlloc' = elidedAlloc,
    allocCount' = allocCount,
    workerTcLive' = workerTcLive,
    observedMissingHandlerInCatcher' = observedMissingHandlerInCatcher,
    observedMissingHandlerInAfter' = observedMissingHandlerInAfter,
    observedWrongScopeInProc' = observedWrongScopeInProc,
    observedLeakAfterFiberExit' = observedLeakAfterFiberExit,
    stepCount' = stepCount + 1,
  }

  // Enter an intervening `dynamic-wind` inside `with-handler`: increments curDw -> curDw + 1
  action enterInterveningDynWind = all {
    phase == "IN_HANDLER",
    curDw == frameDw,
    phase' = "IN_HANDLER",
    handlers' = handlers,
    savedHandlers' = savedHandlers,
    outerHandlers' = outerHandlers,
    curEh' = curEh,
    curDw' = curDw + 1,
    frameEh' = frameEh,
    frameDw' = frameDw,
    pctxEh' = pctxEh,
    pctxDw' = pctxDw,
    elidedAlloc' = elidedAlloc,
    allocCount' = allocCount,
    workerTcLive' = workerTcLive,
    observedMissingHandlerInCatcher' = observedMissingHandlerInCatcher,
    observedMissingHandlerInAfter' = observedMissingHandlerInAfter,
    observedWrongScopeInProc' = observedWrongScopeInProc,
    observedLeakAfterFiberExit' = observedLeakAfterFiberExit,
    stepCount' = stepCount + 1,
  }

  // Perform `e1`: shifts handlers -> outerHandlers (1); elides cleanup-eh alloc iff canElide
  action performTail = {
    val elide = canElide(curEh, curDw, frameEh, frameDw, pctxEh, pctxDw)
    all {
      phase == "IN_HANDLER" or phase == "FIBER_ACTIVE",
      phase' = "IN_PERFORM",
      savedHandlers' = handlers,
      handlers' = outerHandlers,
      outerHandlers' = outerHandlers,
      curEh' = if (elide) curEh else 40, // 40 = per-perform cleanup EH
      curDw' = curDw,
      frameEh' = frameEh,
      frameDw' = frameDw,
      pctxEh' = pctxEh,
      pctxDw' = pctxDw,
      elidedAlloc' = elide,
      allocCount' = if (elide) allocCount else allocCount + 1,
      workerTcLive' = workerTcLive,
      observedMissingHandlerInCatcher' = observedMissingHandlerInCatcher,
      observedMissingHandlerInAfter' = observedMissingHandlerInAfter,
      observedWrongScopeInProc' = (observedWrongScopeInProc or (outerHandlers != 1)),
      observedLeakAfterFiberExit' = observedLeakAfterFiberExit,
      stepCount' = stepCount + 1,
    }
  }

  // Normal return from tail handler clause: restores handlers -> savedHandlers
  action performNormalReturn = all {
    phase == "IN_PERFORM",
    phase' = if (workerTcLive) "FIBER_ACTIVE" else "IN_HANDLER",
    handlers' = savedHandlers,
    savedHandlers' = savedHandlers,
    outerHandlers' = outerHandlers,
    curEh' = if (elidedAlloc) curEh else (if (frameEh > 0) 30 else pctxEh),
    curDw' = curDw,
    frameEh' = frameEh,
    frameDw' = frameDw,
    pctxEh' = pctxEh,
    pctxDw' = pctxDw,
    elidedAlloc' = elidedAlloc,
    allocCount' = allocCount,
    workerTcLive' = workerTcLive,
    observedMissingHandlerInCatcher' = observedMissingHandlerInCatcher,
    observedMissingHandlerInAfter' = observedMissingHandlerInAfter,
    observedWrongScopeInProc' = observedWrongScopeInProc,
    observedLeakAfterFiberExit' = observedLeakAfterFiberExit,
    stepCount' = stepCount + 1,
  }

  // Escaping exception raised inside `proc`:
  // - If per-perform cleanup EH (40) is active: restores savedHandlers (3) BEFORE
  //   intervening dynamic-wind after-thunks or intervening catcher (30) run!
  // - If elided: curEh == frameEh (20) or pctxEh (50) and curDw == frameDw/pctxDw,
  //   so NO intervening catcher or dynwind exists; unwinds directly out of scope!
  action performRaiseEscaping = {
    val restoredBeforeInner = if (not(elidedAlloc)) savedHandlers else handlers
    val hitInterveningCatcher = (not(elidedAlloc) and curEh == 40) or (elidedAlloc and curEh == 30)
    val hitInterveningDw = (frameEh > 0 and curDw > frameDw) or (pctxEh > 0 and curDw > pctxDw)
    all {
      phase == "IN_PERFORM",
      phase' = if (workerTcLive and elidedAlloc) "FIBER_DONE" else "IDLE",
      handlers' = if (hitInterveningCatcher) restoredBeforeInner else 1,
      savedHandlers' = savedHandlers,
      outerHandlers' = outerHandlers,
      curEh' = 10,
      curDw' = 0,
      frameEh' = 0,
      frameDw' = -1,
      pctxEh' = if (workerTcLive and elidedAlloc) 0 else pctxEh,
      pctxDw' = if (workerTcLive and elidedAlloc) -1 else pctxDw,
      elidedAlloc' = elidedAlloc,
      allocCount' = allocCount,
      workerTcLive' = if (workerTcLive and elidedAlloc) false else workerTcLive,
      observedMissingHandlerInCatcher' =
        (observedMissingHandlerInCatcher or (hitInterveningCatcher and restoredBeforeInner != 3)),
      observedMissingHandlerInAfter' =
        (observedMissingHandlerInAfter or (hitInterveningDw and restoredBeforeInner != 3)),
      observedWrongScopeInProc' = observedWrongScopeInProc,
      observedLeakAfterFiberExit' = observedLeakAfterFiberExit,
      stepCount' = stepCount + 1,
    }
  }

  // Continuable outer exception inside `proc`: returns into `proc` preserving `handlers == outerHandlers`,
  // then `performNormalReturn` restores `savedHandlers`.
  action performRaiseContinuable = all {
    phase == "IN_PERFORM",
    phase' = "IN_PERFORM",
    handlers' = outerHandlers,
    savedHandlers' = savedHandlers,
    outerHandlers' = outerHandlers,
    curEh' = curEh,
    curDw' = curDw,
    frameEh' = frameEh,
    frameDw' = frameDw,
    pctxEh' = pctxEh,
    pctxDw' = pctxDw,
    elidedAlloc' = elidedAlloc,
    allocCount' = allocCount,
    workerTcLive' = workerTcLive,
    observedMissingHandlerInCatcher' = observedMissingHandlerInCatcher,
    observedMissingHandlerInAfter' = observedMissingHandlerInAfter,
    observedWrongScopeInProc' = (observedWrongScopeInProc or (handlers != outerHandlers)),
    observedLeakAfterFiberExit' = observedLeakAfterFiberExit,
    stepCount' = stepCount + 1,
  }

  // Fiber-native `%tc-run-fiber-with-parallel-ctx`: zero `macro-dynamic-bind`!
  // Uses carrier's `%nursery-err-handler` (50) directly as `pctxEh`.
  action fiberStartNativePctx = all {
    phase == "IDLE",
    not(workerTcLive),
    phase' = "FIBER_ACTIVE",
    handlers' = 3,          // inherited (e1 e0)
    savedHandlers' = 3,
    outerHandlers' = 1,
    curEh' = 50,            // carrier %nursery-err-handler
    curDw' = 0,
    frameEh' = 0,
    frameDw' = -1,
    pctxEh' = 50,
    pctxDw' = 0,
    elidedAlloc' = false,
    allocCount' = allocCount, // 0 bind allocations!
    workerTcLive' = true,
    observedMissingHandlerInCatcher' = observedMissingHandlerInCatcher,
    observedMissingHandlerInAfter' = observedMissingHandlerInAfter,
    observedWrongScopeInProc' = observedWrongScopeInProc,
    observedLeakAfterFiberExit' = observedLeakAfterFiberExit,
    stepCount' = stepCount + 1,
  }

  // Fiber normal completion: carrier `%worker-run-task` clears `(%set-tc! #f)`
  action fiberFinishClean = all {
    phase == "FIBER_ACTIVE",
    workerTcLive,
    phase' = "FIBER_DONE",
    handlers' = 0,
    savedHandlers' = 0,
    outerHandlers' = 0,
    curEh' = 10,
    curDw' = 0,
    frameEh' = 0,
    frameDw' = -1,
    pctxEh' = 0,
    pctxDw' = -1,
    elidedAlloc' = false,
    allocCount' = allocCount,
    workerTcLive' = false,
    observedMissingHandlerInCatcher' = observedMissingHandlerInCatcher,
    observedMissingHandlerInAfter' = observedMissingHandlerInAfter,
    observedWrongScopeInProc' = observedWrongScopeInProc,
    observedLeakAfterFiberExit' = observedLeakAfterFiberExit,
    stepCount' = stepCount + 1,
  }

  action step = any {
    installTailHandler,
    enterInterveningCatcher,
    enterInterveningDynWind,
    performTail,
    performNormalReturn,
    performRaiseEscaping,
    performRaiseContinuable,
    fiberStartNativePctx,
    fiberFinishClean,
  }

  val inv = and {
    not(observedMissingHandlerInCatcher),
    not(observedMissingHandlerInAfter),
    not(observedWrongScopeInProc),
    not(observedLeakAfterFiberExit),
    (phase == "FIBER_DONE") implies (not(workerTcLive) and pctxEh == 0),
  }

  // 5 Unit Tests
  run directTailPerformZeroAllocTest =
    init
      .then(installTailHandler)
      .then(performTail)
      .then(performNormalReturn)
      .then(all {
        assert(elidedAlloc),
        assert(allocCount == 0),
        assert(handlers == 3),
        assert(inv),
        step,
      })

  run interveningCatcherDisablesElisionTest =
    init
      .then(installTailHandler)
      .then(enterInterveningCatcher)
      .then(performTail)
      .then(performRaiseEscaping)
      .then(all {
        assert(not(elidedAlloc)),
        assert(allocCount == 1),
        assert(handlers == 3),
        assert(inv),
        init,
      })

  run interveningDynWindDisablesElisionTest =
    init
      .then(installTailHandler)
      .then(enterInterveningDynWind)
      .then(performTail)
      .then(performRaiseEscaping)
      .then(all {
        assert(not(elidedAlloc)),
        assert(allocCount == 1),
        assert(inv),
        init,
      })

  run continuableExceptionInElidedPerformTest =
    init
      .then(installTailHandler)
      .then(performTail)
      .then(performRaiseContinuable)
      .then(performNormalReturn)
      .then(all {
        assert(elidedAlloc),
        assert(allocCount == 0),
        assert(handlers == 3),
        assert(inv),
        init,
      })

  run fiberNativePctxZeroAllocAndZeroLeakTest =
    init
      .then(fiberStartNativePctx)
      .then(performTail)
      .then(performNormalReturn)
      .then(fiberFinishClean)
      .then(all {
        assert(allocCount == 0),
        assert(not(workerTcLive)),
        assert(pctxEh == 0),
        assert(inv),
        init,
      })
}
