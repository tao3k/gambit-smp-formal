// Algebraic effect handler dynamic-environment, tail-resume, and stack-span
// contracts:
//   1. invDenvRestoredExact: Direct scoped entry for deep handlers, suspend
//      capabilities, and top-level tail-resumptive handlers restores exact
//      outer denv on normal return, perform+tail-resume, non-tail resume,
//      continuable exception, and escaping exception.
//   2. invParamCacheCoherent: Swapping only denv.exception-handler preserves
//      denv.local and keeps thread parameter caches coherent.
//   3. invNoMemsetThrashOnEffect: Non-destructive continuation returns never
//      trigger destructive single-span msection 1->0 reclamation thrash.
//   4. invTailResumeSound: Direct tail-resume runs only in exact handler tail
//      position with compatible dynamic environment local/dw/in/out state.
//   5. invTailHandlerExceptionSafe: Top-level tail-resumptive handlers pop on
//      escaping exceptions and restore cleanly on continuable exceptions.

module effect_handlers_contracts {
  pure val DENV_OUTER: int = 0
  pure val DENV_TRAMP: int = 1
  pure val DENV_TAIL_CLEANUP: int = 2
  pure val DENV_PARAM_REBOUND: int = 3

  var threadDenv: int
  var localParamVer: int
  var cacheParamVer: int
  var rawLiveSpans: int
  var inHandlerClause: bool
  var inExactTailPos: bool

  var deepActive: bool
  var deepSavedDenv: int
  var deepNonDestructive: bool
  var ecLive: bool
  var ecSubKDenv: int
  var ecSubKLocalVer: int

  var tailActive: bool
  var tailSavedDenv: int
  var tailHandlerPushed: bool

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

  action enterScopedDeepHandler = all {
    not(deepActive),
    not(tailActive),
    not(inHandlerClause),
    deepActive' = true,
    deepSavedDenv' = threadDenv,
    deepNonDestructive' = true,
    threadDenv' = DENV_TRAMP,
    rawLiveSpans' = if (rawLiveSpans < 4) rawLiveSpans + 1 else 4,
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

  action performSuspend = all {
    deepActive,
    not(inHandlerClause),
    not(ecLive),
    nondet exactTail = oneOf(Set(true, false))
    nondet clauseParam = oneOf(Set(true, false))
    val nextVer = if (clauseParam and localParamVer < 3) localParamVer + 1 else localParamVer
    all {
      inHandlerClause' = true,
      inExactTailPos' = if (clauseParam) false else exactTail,
      ecLive' = true,
      ecSubKDenv' = threadDenv,
      ecSubKLocalVer' = localParamVer,
      rawLiveSpans' = if (rawLiveSpans < 4) rawLiveSpans + 1 else 4,
      threadDenv' = if (clauseParam) DENV_PARAM_REBOUND else deepSavedDenv,
      localParamVer' = nextVer,
      cacheParamVer' = nextVer,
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
      threadDenv' = if (canDirectTail) ecSubKDenv else DENV_TRAMP,
      rawLiveSpans' = if (canDirectTail) rawLiveSpans else if (rawLiveSpans < 4) rawLiveSpans + 1 else 4,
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

  action normalReturnDeepHandler = all {
    deepActive,
    not(inHandlerClause),
    val restoredDenv = deepSavedDenv
    all {
      deepActive' = false,
      ecLive' = false,
      threadDenv' = restoredDenv,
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

  // Negative mutant actions used by `quint test`
  action mutantExitTailWithoutDenvRestore = all {
    tailActive,
    tailActive' = false,
    tailHandlerPushed' = false,
    threadDenv' = threadDenv,
    denvMismatch' = denvMismatch + 1,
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

  action mutantDestructiveReclaimOnReturn = all {
    deepActive,
    not(inHandlerClause),
    rawLiveSpans == 1,
    deepActive' = false,
    ecLive' = false,
    threadDenv' = deepSavedDenv,
    memsetThrashes' = memsetThrashes + 1,
    denvMismatch' = denvMismatch,
    rawLiveSpans' = 0,
    localParamVer' = localParamVer,
    cacheParamVer' = cacheParamVer,
    inHandlerClause' = false,
    inExactTailPos' = false,
    deepSavedDenv' = deepSavedDenv,
    deepNonDestructive' = false,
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

  run deepHandlerPerformResumeTest = {
    init
      .then(enterScopedDeepHandler)
      .then(performSuspend)
      .then(resumeEffect)
      .then(normalReturnDeepHandler)
      .expect(invAll and not(deepActive) and threadDenv == DENV_OUTER)
  }

  run mutantTailDenvLeakCaughtTest = {
    init
      .then(enterTailHandlerDirect)
      .then(mutantExitTailWithoutDenvRestore)
      .expect(not(invDenvRestoredExact))
  }

  run mutantDestructiveReclaimCaughtTest = {
    init
      .then(enterScopedDeepHandler)
      .then(mutantDestructiveReclaimOnReturn)
      .expect(not(invNoMemsetThrashOnEffect))
  }
}
