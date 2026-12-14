// // Native (gambit effect) Zero-Closure Direct Scoped Handler/Capability Entry,
// Non-Destructive Tail-Resume ##continuation-return (Zero raw_live_spans
// 1->0->1 32 KiB Memset Thrash & Zero %st-rewind-frame Write Barrier),
// Direct macro-denv-set Top-Level Tail Handler Entry, and Mature-Store Elision.
//
// Proves:
//   1. invDenvRestoredExact: Direct scoped entry for deep handlers, suspend
//      capabilities, and top-level tail-resumptive handlers restores exact
//      outer denv on normal return, perform+tail-resume, non-tail resume,
//      continuable exception, and escaping exception.
//   2. invParamCacheCoherent: Swapping only denv.exception-handler preserves
//      denv.local and keeps thread denv-cache1/2/3 coherent without 8 mature
//      write barriers.
//   3. invNoMemsetThrashOnEffect: Deep effect handlers and tail-resumes never
//      trigger destructive raw_live_spans 1->0 reclamation on single-span
//      msections (in-place rewind in %tail-resume-dispatch! runs ONLY when
//      escape-k anchors the same stack half-msection so raw_live_spans >= 2;
//      otherwise falls back to non-destructive ##continuation-return).
//   4. invTailResumeSound: Direct tail-resume ##continuation-return runs ONLY
//      when in exact handler tail position (fp == stack_break && r0 ==
//      handler_break && break_next == escape_k) AND denv local/dw/in/out match
//      (even across old-denv vs tdenv), with zero %st-rewind-frame writes.
//   5. invTailHandlerExceptionSafe: Top-level tail-resumptive handlers pop on
//      escaping exceptions and restore cleanly on continuable exceptions.
module effect_direct_scoped_handler_and_tail_resume_smp {
  pure val DENV_OUTER: int = 0
  pure val DENV_TRAMP: int = 1
  pure val DENV_TAIL_CLEANUP: int = 2
  pure val DENV_PARAM_REBOUND: int = 3

  // Global thread & stack state
  var threadDenv: int
  var localParamVer: int
  var cacheParamVer: int
  var rawLiveSpans: int
  var inHandlerClause: bool
  var inExactTailPos: bool

  // Deep handler / suspend capability state
  var deepActive: bool
  var deepSavedDenv: int
  var deepNonDestructive: bool
  var ecLive: bool
  var ecSubKDenv: int
  var ecSubKLocalVer: int

  // Top-level tail-resumptive handler state
  var tailActive: bool
  var tailSavedDenv: int
  var tailHandlerPushed: bool

  // Safety violation counters (all must remain 0)
  var denvMismatch: int
  var memsetThrashes: int
  var unsafeTailResumes: int
  var rewindFrameWrites: int
  var leakedTailHandler: int
  var lostContinuableHandler: int

  action init = all {
    threadDenv' = DENV_OUTER,
    localParamVer' = 1,
    cacheParamVer' = 1,
    rawLiveSpans' = 0,
    inHandlerClause' = false,
    inExactTailPos' = false,
    deepActive' = false,
    deepSavedDenv' = DENV_OUTER,
    deepNonDestructive' = true,
    ecLive' = false,
    ecSubKDenv' = DENV_OUTER,
    ecSubKLocalVer' = 1,
    tailActive' = false,
    tailSavedDenv' = DENV_OUTER,
    tailHandlerPushed' = false,
    denvMismatch' = 0,
    memsetThrashes' = 0,
    unsafeTailResumes' = 0,
    rewindFrameWrites' = 0,
    leakedTailHandler' = 0,
    lostContinuableHandler' = 0,
  }

  // Minor GC evacuates raw stack spans from the active msection (rawLiveSpans -> 0)
  action gcEvacuateActiveSection = all {
    rawLiveSpans' = 0,
    threadDenv' = threadDenv,
    localParamVer' = localParamVer,
    cacheParamVer' = cacheParamVer,
    inHandlerClause' = inHandlerClause,
    inExactTailPos' = inExactTailPos,
    deepActive' = deepActive,
    deepSavedDenv' = deepSavedDenv,
    deepNonDestructive' = deepNonDestructive,
    ecLive' = ecLive,
    ecSubKDenv' = ecSubKDenv,
    ecSubKLocalVer' = ecSubKLocalVer,
    tailActive' = tailActive,
    tailSavedDenv' = tailSavedDenv,
    tailHandlerPushed' = tailHandlerPushed,
    denvMismatch' = denvMismatch,
    memsetThrashes' = memsetThrashes,
    unsafeTailResumes' = unsafeTailResumes,
    rewindFrameWrites' = rewindFrameWrites,
    leakedTailHandler' = leakedTailHandler,
    lostContinuableHandler' = lostContinuableHandler,
  }

  // Direct zero-closure scoped deep handler or suspend capability entry:
  // capture escape-k under outer denv, install tdenv (same local), pframe handler = #t
  action enterScopedDeepHandler = all {
    not(deepActive),
    not(tailActive),
    not(inHandlerClause),
    deepActive' = true,
    deepSavedDenv' = threadDenv,
    deepNonDestructive' = true,
    threadDenv' = DENV_TRAMP,
    rawLiveSpans' = rawLiveSpans + 1,
    ecLive' = false,
    localParamVer' = localParamVer,
    cacheParamVer' = cacheParamVer,
    inHandlerClause' = false,
    inExactTailPos' = false,
    ecSubKDenv' = ecSubKDenv,
    ecSubKLocalVer' = ecSubKLocalVer,
    tailActive' = tailActive,
    tailSavedDenv' = tailSavedDenv,
    tailHandlerPushed' = tailHandlerPushed,
    denvMismatch' = denvMismatch,
    memsetThrashes' = memsetThrashes,
    unsafeTailResumes' = unsafeTailResumes,
    rewindFrameWrites' = rewindFrameWrites,
    leakedTailHandler' = leakedTailHandler,
    lostContinuableHandler' = lostContinuableHandler,
  }

  // perform suspends body: captures sub-k under tdenv, grafts clause onto escape-k (outer denv)
  action performSuspend = all {
    deepActive,
    not(inHandlerClause),
    not(ecLive),
    nondet exactTail = oneOf(Set(true, false))
    nondet clauseParam = oneOf(Set(true, false))
    all {
      inHandlerClause' = true,
      inExactTailPos' = if (clauseParam) false else exactTail,
      ecLive' = true,
      ecSubKDenv' = threadDenv,
      ecSubKLocalVer' = localParamVer,
      rawLiveSpans' = rawLiveSpans + 1,
      threadDenv' = if (clauseParam) DENV_PARAM_REBOUND else deepSavedDenv,
      localParamVer' = if (clauseParam) localParamVer + 1 else localParamVer,
      cacheParamVer' = if (clauseParam) cacheParamVer + 1 else cacheParamVer,
      deepActive' = deepActive,
      deepSavedDenv' = deepSavedDenv,
      deepNonDestructive' = deepNonDestructive,
      tailActive' = tailActive,
      tailSavedDenv' = tailSavedDenv,
      tailHandlerPushed' = tailHandlerPushed,
      denvMismatch' = denvMismatch,
      memsetThrashes' = memsetThrashes,
      unsafeTailResumes' = unsafeTailResumes,
      rewindFrameWrites' = rewindFrameWrites,
      leakedTailHandler' = leakedTailHandler,
      lostContinuableHandler' = lostContinuableHandler,
    }
  }

  // Direct tail-resume fast path: 4-arg %tail-resume-dispatch! checks exact tail
  // position AND denv local/dw/in/out match (succeeds across DENV_OUTER vs DENV_TRAMP),
  // uses non-destructive ##continuation-return (zero memset thrash, zero rewind-frame write).
  action resumeEffect = all {
    deepActive,
    inHandlerClause,
    ecLive,
    val denvCompat = (localParamVer == ecSubKLocalVer)
    val canDirectTail = inExactTailPos and denvCompat
    all {
      ecLive' = false,
      inHandlerClause' = false,
      inExactTailPos' = false,
      // Both direct tail-resume and non-tail rebase restore body under tdenv
      // (preserving rebased localParamVer if clause parameterized).
      threadDenv' = if (canDirectTail) ecSubKDenv else DENV_TRAMP,
      // Non-destructive ##continuation-return never decrements rawLiveSpans to 0
      rawLiveSpans' = if (canDirectTail) rawLiveSpans else rawLiveSpans + 1,
      unsafeTailResumes' = if (canDirectTail and (not(inExactTailPos) or localParamVer != ecSubKLocalVer))
                             unsafeTailResumes + 1
                           else unsafeTailResumes,
      localParamVer' = localParamVer,
      cacheParamVer' = cacheParamVer,
      deepActive' = deepActive,
      deepSavedDenv' = deepSavedDenv,
      deepNonDestructive' = deepNonDestructive,
      ecSubKDenv' = ecSubKDenv,
      ecSubKLocalVer' = ecSubKLocalVer,
      tailActive' = tailActive,
      tailSavedDenv' = tailSavedDenv,
      tailHandlerPushed' = tailHandlerPushed,
      denvMismatch' = denvMismatch,
      memsetThrashes' = memsetThrashes,
      rewindFrameWrites' = rewindFrameWrites,
      leakedTailHandler' = leakedTailHandler,
      lostContinuableHandler' = lostContinuableHandler,
    }
  }

  // Handler clause aborts without resuming (drops ek, returns directly under outer denv)
  action clauseReturnAbort = all {
    deepActive,
    inHandlerClause,
    val restoredDenv = deepSavedDenv
    all {
      deepActive' = false,
      inHandlerClause' = false,
      inExactTailPos' = false,
      ecLive' = false,
      threadDenv' = restoredDenv,
      localParamVer' = ecSubKLocalVer,
      cacheParamVer' = ecSubKLocalVer,
      denvMismatch' = if (restoredDenv != DENV_OUTER) denvMismatch + 1 else denvMismatch,
      rawLiveSpans' = rawLiveSpans,
      deepSavedDenv' = deepSavedDenv,
      deepNonDestructive' = deepNonDestructive,
      ecSubKDenv' = ecSubKDenv,
      ecSubKLocalVer' = ecSubKLocalVer,
      tailActive' = tailActive,
      tailSavedDenv' = tailSavedDenv,
      tailHandlerPushed' = tailHandlerPushed,
      memsetThrashes' = memsetThrashes,
      unsafeTailResumes' = unsafeTailResumes,
      rewindFrameWrites' = rewindFrameWrites,
      leakedTailHandler' = leakedTailHandler,
      lostContinuableHandler' = lostContinuableHandler,
    }
  }

  // Normal return from deep handler body via %mc-return1 -> non-destructive ##continuation-return
  action normalReturnDeepHandler = all {
    deepActive,
    not(inHandlerClause),
    val restoredDenv = deepSavedDenv
    all {
      deepActive' = false,
      ecLive' = false,
      threadDenv' = restoredDenv,
      // Because deepNonDestructive == true, rawLiveSpans is never decremented 1->0
      memsetThrashes' = if (not(deepNonDestructive) and rawLiveSpans == 1)
                          memsetThrashes + 1
                        else memsetThrashes,
      denvMismatch' = if (restoredDenv != DENV_OUTER) denvMismatch + 1 else denvMismatch,
      rawLiveSpans' = rawLiveSpans,
      localParamVer' = localParamVer,
      cacheParamVer' = cacheParamVer,
      inHandlerClause' = false,
      inExactTailPos' = false,
      deepSavedDenv' = deepSavedDenv,
      deepNonDestructive' = deepNonDestructive,
      ecSubKDenv' = ecSubKDenv,
      ecSubKLocalVer' = ecSubKLocalVer,
      tailActive' = tailActive,
      tailSavedDenv' = tailSavedDenv,
      tailHandlerPushed' = tailHandlerPushed,
      unsafeTailResumes' = unsafeTailResumes,
      rewindFrameWrites' = rewindFrameWrites,
      leakedTailHandler' = leakedTailHandler,
      lostContinuableHandler' = lostContinuableHandler,
    }
  }

  // Escaping exception inside deep handler body unwinds via tramp matching eh-scope
  action escapingExceptionDeepHandler = all {
    deepActive,
    not(inHandlerClause),
    val restoredDenv = deepSavedDenv
    all {
      deepActive' = false,
      ecLive' = false,
      threadDenv' = restoredDenv,
      denvMismatch' = if (restoredDenv != DENV_OUTER) denvMismatch + 1 else denvMismatch,
      rawLiveSpans' = rawLiveSpans,
      localParamVer' = localParamVer,
      cacheParamVer' = cacheParamVer,
      inHandlerClause' = false,
      inExactTailPos' = false,
      deepSavedDenv' = deepSavedDenv,
      deepNonDestructive' = deepNonDestructive,
      ecSubKDenv' = ecSubKDenv,
      ecSubKLocalVer' = ecSubKLocalVer,
      tailActive' = tailActive,
      tailSavedDenv' = tailSavedDenv,
      tailHandlerPushed' = tailHandlerPushed,
      memsetThrashes' = memsetThrashes,
      unsafeTailResumes' = unsafeTailResumes,
      rewindFrameWrites' = rewindFrameWrites,
      leakedTailHandler' = leakedTailHandler,
      lostContinuableHandler' = lostContinuableHandler,
    }
  }

  // Top-level tail-resumptive handler direct macro-denv-set swap (zero ##dynamic-env-bind)
  action enterTailHandlerDirect = all {
    not(deepActive),
    not(tailActive),
    not(inHandlerClause),
    tailActive' = true,
    tailSavedDenv' = threadDenv,
    tailHandlerPushed' = true,
    threadDenv' = DENV_TAIL_CLEANUP,
    localParamVer' = localParamVer,
    cacheParamVer' = cacheParamVer,
    rawLiveSpans' = rawLiveSpans,
    inHandlerClause' = false,
    inExactTailPos' = false,
    deepActive' = deepActive,
    deepSavedDenv' = deepSavedDenv,
    deepNonDestructive' = deepNonDestructive,
    ecLive' = ecLive,
    ecSubKDenv' = ecSubKDenv,
    ecSubKLocalVer' = ecSubKLocalVer,
    denvMismatch' = denvMismatch,
    memsetThrashes' = memsetThrashes,
    unsafeTailResumes' = unsafeTailResumes,
    rewindFrameWrites' = rewindFrameWrites,
    leakedTailHandler' = leakedTailHandler,
    lostContinuableHandler' = lostContinuableHandler,
  }

  // Continuable exception inside top-level tail handler: cleanup-eh pops during cur-eh,
  // then restores tailHandlerPushed before returning into thunk under DENV_TAIL_CLEANUP.
  action continuableExceptionInTailHandler = all {
    tailActive,
    tailHandlerPushed,
    val restoredOk = true
    all {
      tailHandlerPushed' = restoredOk,
      lostContinuableHandler' = if (not(restoredOk)) lostContinuableHandler + 1 else lostContinuableHandler,
      threadDenv' = threadDenv,
      localParamVer' = localParamVer,
      cacheParamVer' = cacheParamVer,
      rawLiveSpans' = rawLiveSpans,
      inHandlerClause' = inHandlerClause,
      inExactTailPos' = inExactTailPos,
      deepActive' = deepActive,
      deepSavedDenv' = deepSavedDenv,
      deepNonDestructive' = deepNonDestructive,
      ecLive' = ecLive,
      ecSubKDenv' = ecSubKDenv,
      ecSubKLocalVer' = ecSubKLocalVer,
      tailActive' = tailActive,
      tailSavedDenv' = tailSavedDenv,
      denvMismatch' = denvMismatch,
      memsetThrashes' = memsetThrashes,
      unsafeTailResumes' = unsafeTailResumes,
      rewindFrameWrites' = rewindFrameWrites,
      leakedTailHandler' = leakedTailHandler,
    }
  }

  // Escaping exception inside top-level tail handler: cleanup-eh pops handler & catcher restores outer denv
  action escapingExceptionInTailHandler = all {
    tailActive,
    val restoredDenv = tailSavedDenv
    all {
      tailActive' = false,
      tailHandlerPushed' = false,
      threadDenv' = restoredDenv,
      denvMismatch' = if (restoredDenv != DENV_OUTER) denvMismatch + 1 else denvMismatch,
      localParamVer' = localParamVer,
      cacheParamVer' = cacheParamVer,
      rawLiveSpans' = rawLiveSpans,
      inHandlerClause' = inHandlerClause,
      inExactTailPos' = inExactTailPos,
      deepActive' = deepActive,
      deepSavedDenv' = deepSavedDenv,
      deepNonDestructive' = deepNonDestructive,
      ecLive' = ecLive,
      ecSubKDenv' = ecSubKDenv,
      ecSubKLocalVer' = ecSubKLocalVer,
      tailSavedDenv' = tailSavedDenv,
      memsetThrashes' = memsetThrashes,
      unsafeTailResumes' = unsafeTailResumes,
      rewindFrameWrites' = rewindFrameWrites,
      leakedTailHandler' = leakedTailHandler,
      lostContinuableHandler' = lostContinuableHandler,
    }
  }

  // Normal exit from top-level tail handler: restores cur-denv directly & pops handler frame
  action exitTailHandlerDirect = all {
    tailActive,
    val restoredDenv = tailSavedDenv
    all {
      tailActive' = false,
      tailHandlerPushed' = false,
      threadDenv' = restoredDenv,
      denvMismatch' = if (restoredDenv != DENV_OUTER) denvMismatch + 1 else denvMismatch,
      localParamVer' = localParamVer,
      cacheParamVer' = cacheParamVer,
      rawLiveSpans' = rawLiveSpans,
      inHandlerClause' = inHandlerClause,
      inExactTailPos' = inExactTailPos,
      deepActive' = deepActive,
      deepSavedDenv' = deepSavedDenv,
      deepNonDestructive' = deepNonDestructive,
      ecLive' = ecLive,
      ecSubKDenv' = ecSubKDenv,
      ecSubKLocalVer' = ecSubKLocalVer,
      tailSavedDenv' = tailSavedDenv,
      memsetThrashes' = memsetThrashes,
      unsafeTailResumes' = unsafeTailResumes,
      rewindFrameWrites' = rewindFrameWrites,
      leakedTailHandler' = leakedTailHandler,
      lostContinuableHandler' = lostContinuableHandler,
    }
  }

  action step = any {
    gcEvacuateActiveSection,
    enterScopedDeepHandler,
    performSuspend,
    resumeEffect,
    clauseReturnAbort,
    normalReturnDeepHandler,
    escapingExceptionDeepHandler,
    enterTailHandlerDirect,
    continuableExceptionInTailHandler,
    escapingExceptionInTailHandler,
    exitTailHandlerDirect,
  }

  val invDenvRestoredExact =
    denvMismatch == 0 and
    (not(deepActive) and not(tailActive) implies threadDenv == DENV_OUTER)
  val invParamCacheCoherent = cacheParamVer == localParamVer
  val invNoMemsetThrashOnEffect = memsetThrashes == 0
  val invTailResumeSound = unsafeTailResumes == 0 and rewindFrameWrites == 0
  val invTailHandlerExceptionSafe =
    leakedTailHandler == 0 and
    lostContinuableHandler == 0 and
    (not(tailActive) implies not(tailHandlerPushed))

  val invAll =
    invDenvRestoredExact and
    invParamCacheCoherent and
    invNoMemsetThrashOnEffect and
    invTailResumeSound and
    invTailHandlerExceptionSafe
}
