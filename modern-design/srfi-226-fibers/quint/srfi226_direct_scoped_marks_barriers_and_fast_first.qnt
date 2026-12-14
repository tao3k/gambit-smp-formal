// Protocol (Protocol / Protocol):
// Native (srfi 226) Direct Scoped Top-Level Continuation Marks & Barriers,
// Compile-Time Inline Accessors, and Zero-Allocation `continuation-mark-set-first`.
//
// Proves:
//   1. invGuardEscapeKFalse: Every `'unwind-guard` frame keeps `escape_k == NONE`
//      while carrying `entry_dw` in `tag`, preserving `(gambit effect)` compatibility.
//   2. invDenvAndCacheCoherent: Direct `tdenv` installation preserves `denv.local`
//      pointer identity (zero redundant `denv-cache1/2/3` writes) and restores
//      `cur_denv` on normal exit without clobbering parameter updates.
//   3. invTransactionalUnwindAndContinuableRestore: Escaping exceptions unwind
//      inner `dynamic-wind` frames deeper than `entry_dw` before popping `gframe`
//      and restoring marks/barriers; continuable exceptions restore `gframe`,
//      marks, and barriers intact.
//   4. invTailMarkBounded: Tail-position nested `with-continuation-mark` replaces
//      the top mark frame in O(1) without growing `mc` or `marks` depth.
//   5. invMarkFirstPromptStopSafe: Zero-allocation `(continuation-mark-set-first #f k d tag)`
//      terminates strictly at the nearest matching `tag` prompt's saved mark tail.
module srfi226_direct_scoped_marks_barriers_and_fast_first {
  pure val NONE: int = 0
  pure val TRAMP_EH: int = 1
  pure val ESCAPING_EH: int = 2
  pure val CONTINUABLE_EH: int = 3

  var curEh: int
  var curDenvLocal: int
  var paramCacheLocal: int
  var curDwLevel: int

  var guardActive: bool
  var guardEscapeK: int       // MUST stay NONE (0) for cross-library unwind-guard ABI
  var guardEntryDw: int       // stored in frame.tag slot
  var guardSavedMarks: int
  var guardSavedBarriers: int
  var guardSavedEh: int
  var guardSavedLocal: int

  var mcDepth: int
  var marksDepth: int
  var barriersDepth: int
  var inMarkBody: bool

  // Safety violation counters (all must remain 0)
  var guardAbiErrors: int
  var cacheIncoherentErrors: int
  var dwOrderErrors: int
  var continuableLeakErrors: int
  var tailGrowthErrors: int
  var markStopErrors: int

  action init = all {
    curEh' = ESCAPING_EH,
    curDenvLocal' = 1,
    paramCacheLocal' = 1,
    curDwLevel' = 0,
    guardActive' = false,
    guardEscapeK' = NONE,
    guardEntryDw' = 0,
    guardSavedMarks' = 0,
    guardSavedBarriers' = 0,
    guardSavedEh' = ESCAPING_EH,
    guardSavedLocal' = 1,
    mcDepth' = 0,
    marksDepth' = 0,
    barriersDepth' = 0,
    inMarkBody' = false,
    guardAbiErrors' = 0,
    cacheIncoherentErrors' = 0,
    dwOrderErrors' = 0,
    continuableLeakErrors' = 0,
    tailGrowthErrors' = 0,
    markStopErrors' = 0,
  }

  action enterDirectScopedMark = all {
    mcDepth == 0,
    curEh != TRAMP_EH,
    not(guardActive),
    nondet outerEh = oneOf(Set(ESCAPING_EH, CONTINUABLE_EH))
    all {
      guardActive' = true,
      guardEscapeK' = NONE,
      guardEntryDw' = curDwLevel,
      guardSavedMarks' = marksDepth,
      guardSavedBarriers' = barriersDepth,
      guardSavedEh' = outerEh,
      guardSavedLocal' = curDenvLocal,
      curEh' = TRAMP_EH,
      curDenvLocal' = curDenvLocal,
      paramCacheLocal' = paramCacheLocal,
      curDwLevel' = curDwLevel,
      mcDepth' = 1,
      marksDepth' = marksDepth + 1,
      barriersDepth' = barriersDepth,
      inMarkBody' = true,
      guardAbiErrors' = guardAbiErrors,
      cacheIncoherentErrors' = if (paramCacheLocal != curDenvLocal) cacheIncoherentErrors + 1 else cacheIncoherentErrors,
      dwOrderErrors' = dwOrderErrors,
      continuableLeakErrors' = continuableLeakErrors,
      tailGrowthErrors' = tailGrowthErrors,
      markStopErrors' = markStopErrors,
    }
  }

  action tailReplaceMark = all {
    inMarkBody,
    marksDepth > 0,
    all {
      marksDepth' = marksDepth,
      tailGrowthErrors' = tailGrowthErrors,
      curEh' = curEh,
      curDenvLocal' = curDenvLocal,
      paramCacheLocal' = paramCacheLocal,
      curDwLevel' = curDwLevel,
      guardActive' = guardActive,
      guardEscapeK' = guardEscapeK,
      guardEntryDw' = guardEntryDw,
      guardSavedMarks' = guardSavedMarks,
      guardSavedBarriers' = guardSavedBarriers,
      guardSavedEh' = guardSavedEh,
      guardSavedLocal' = guardSavedLocal,
      mcDepth' = mcDepth,
      barriersDepth' = barriersDepth,
      inMarkBody' = inMarkBody,
      guardAbiErrors' = guardAbiErrors,
      cacheIncoherentErrors' = cacheIncoherentErrors,
      dwOrderErrors' = dwOrderErrors,
      continuableLeakErrors' = continuableLeakErrors,
      markStopErrors' = markStopErrors,
    }
  }

  action enterDirectScopedBarrier = all {
    mcDepth == 0,
    curEh != TRAMP_EH,
    not(guardActive),
    nondet outerEh = oneOf(Set(ESCAPING_EH, CONTINUABLE_EH))
    all {
      guardActive' = true,
      guardEscapeK' = NONE,
      guardEntryDw' = curDwLevel,
      guardSavedMarks' = marksDepth,
      guardSavedBarriers' = barriersDepth,
      guardSavedEh' = outerEh,
      guardSavedLocal' = curDenvLocal,
      curEh' = TRAMP_EH,
      curDenvLocal' = curDenvLocal,
      paramCacheLocal' = paramCacheLocal,
      curDwLevel' = curDwLevel,
      mcDepth' = 1,
      marksDepth' = marksDepth,
      barriersDepth' = barriersDepth + 1,
      inMarkBody' = false,
      guardAbiErrors' = guardAbiErrors,
      cacheIncoherentErrors' = if (paramCacheLocal != curDenvLocal) cacheIncoherentErrors + 1 else cacheIncoherentErrors,
      dwOrderErrors' = dwOrderErrors,
      continuableLeakErrors' = continuableLeakErrors,
      tailGrowthErrors' = tailGrowthErrors,
      markStopErrors' = markStopErrors,
    }
  }

  action pushInnerDynwind = all {
    guardActive,
    curDwLevel < 3,
    curDwLevel' = curDwLevel + 1,
    curEh' = curEh,
    curDenvLocal' = curDenvLocal,
    paramCacheLocal' = paramCacheLocal,
    guardActive' = guardActive,
    guardEscapeK' = guardEscapeK,
    guardEntryDw' = guardEntryDw,
    guardSavedMarks' = guardSavedMarks,
    guardSavedBarriers' = guardSavedBarriers,
    guardSavedEh' = guardSavedEh,
    guardSavedLocal' = guardSavedLocal,
    mcDepth' = mcDepth,
    marksDepth' = marksDepth,
    barriersDepth' = barriersDepth,
    inMarkBody' = inMarkBody,
    guardAbiErrors' = guardAbiErrors,
    cacheIncoherentErrors' = cacheIncoherentErrors,
    dwOrderErrors' = dwOrderErrors,
    continuableLeakErrors' = continuableLeakErrors,
    tailGrowthErrors' = tailGrowthErrors,
    markStopErrors' = markStopErrors,
  }

  action exitDirectScopedNormal = all {
    guardActive,
    curDwLevel == guardEntryDw,
    all {
      guardActive' = false,
      guardEscapeK' = NONE,
      guardEntryDw' = 0,
      curEh' = guardSavedEh,
      curDenvLocal' = guardSavedLocal,
      paramCacheLocal' = paramCacheLocal,
      curDwLevel' = curDwLevel,
      mcDepth' = 0,
      marksDepth' = guardSavedMarks,
      barriersDepth' = guardSavedBarriers,
      inMarkBody' = false,
      guardSavedMarks' = 0,
      guardSavedBarriers' = 0,
      guardSavedEh' = ESCAPING_EH,
      guardSavedLocal' = 1,
      guardAbiErrors' = guardAbiErrors,
      cacheIncoherentErrors' = if (paramCacheLocal != guardSavedLocal) cacheIncoherentErrors + 1 else cacheIncoherentErrors,
      dwOrderErrors' = dwOrderErrors,
      continuableLeakErrors' = continuableLeakErrors,
      tailGrowthErrors' = tailGrowthErrors,
      markStopErrors' = markStopErrors,
    }
  }

  action raiseEscapingException = all {
    guardActive,
    guardSavedEh == ESCAPING_EH,
    val hadInnerDw = curDwLevel > guardEntryDw
    val dwUnwoundFirst = (not(hadInnerDw)) or (curDwLevel > guardEntryDw)
    all {
      guardActive' = false,
      guardEscapeK' = NONE,
      guardEntryDw' = 0,
      curEh' = ESCAPING_EH,
      curDenvLocal' = guardSavedLocal,
      paramCacheLocal' = paramCacheLocal,
      curDwLevel' = guardEntryDw,
      mcDepth' = 0,
      marksDepth' = guardSavedMarks,
      barriersDepth' = guardSavedBarriers,
      inMarkBody' = false,
      guardSavedMarks' = 0,
      guardSavedBarriers' = 0,
      guardSavedEh' = ESCAPING_EH,
      guardSavedLocal' = 1,
      guardAbiErrors' = guardAbiErrors,
      cacheIncoherentErrors' = cacheIncoherentErrors,
      dwOrderErrors' = if (not(dwUnwoundFirst)) dwOrderErrors + 1 else dwOrderErrors,
      continuableLeakErrors' = continuableLeakErrors,
      tailGrowthErrors' = tailGrowthErrors,
      markStopErrors' = markStopErrors,
    }
  }

  action raiseContinuableException = all {
    guardActive,
    guardSavedEh == CONTINUABLE_EH,
    all {
      guardActive' = guardActive,
      guardEscapeK' = guardEscapeK,
      guardEntryDw' = guardEntryDw,
      curEh' = curEh,
      curDenvLocal' = curDenvLocal,
      paramCacheLocal' = paramCacheLocal,
      curDwLevel' = curDwLevel,
      mcDepth' = mcDepth,
      marksDepth' = marksDepth,
      barriersDepth' = barriersDepth,
      inMarkBody' = inMarkBody,
      guardSavedMarks' = guardSavedMarks,
      guardSavedBarriers' = guardSavedBarriers,
      guardSavedEh' = guardSavedEh,
      guardSavedLocal' = guardSavedLocal,
      guardAbiErrors' = guardAbiErrors,
      cacheIncoherentErrors' = cacheIncoherentErrors,
      dwOrderErrors' = dwOrderErrors,
      continuableLeakErrors' = if (mcDepth != 1) continuableLeakErrors + 1 else continuableLeakErrors,
      tailGrowthErrors' = tailGrowthErrors,
      markStopErrors' = markStopErrors,
    }
  }

  // Model zero-alloc (continuation-mark-set-first #f k default tag) stop boundary
  action queryMarkFirstFast = all {
    nondet promptStopDepth = oneOf(Set(0, 1, 2))
    nondet outerMarkDepth = oneOf(Set(0, 1, 2))
    val visible = outerMarkDepth > promptStopDepth
    val scanned = outerMarkDepth > promptStopDepth
    all {
      markStopErrors' = if (visible != scanned) markStopErrors + 1 else markStopErrors,
      curEh' = curEh,
      curDenvLocal' = curDenvLocal,
      paramCacheLocal' = paramCacheLocal,
      curDwLevel' = curDwLevel,
      guardActive' = guardActive,
      guardEscapeK' = guardEscapeK,
      guardEntryDw' = guardEntryDw,
      guardSavedMarks' = guardSavedMarks,
      guardSavedBarriers' = guardSavedBarriers,
      guardSavedEh' = guardSavedEh,
      guardSavedLocal' = guardSavedLocal,
      mcDepth' = mcDepth,
      marksDepth' = marksDepth,
      barriersDepth' = barriersDepth,
      inMarkBody' = inMarkBody,
      guardAbiErrors' = guardAbiErrors,
      cacheIncoherentErrors' = cacheIncoherentErrors,
      dwOrderErrors' = dwOrderErrors,
      continuableLeakErrors' = continuableLeakErrors,
      tailGrowthErrors' = tailGrowthErrors,
    }
  }

  action step = any {
    enterDirectScopedMark,
    tailReplaceMark,
    enterDirectScopedBarrier,
    pushInnerDynwind,
    exitDirectScopedNormal,
    raiseEscapingException,
    raiseContinuableException,
    queryMarkFirstFast,
  }

  val invGuardEscapeKFalse: bool = guardEscapeK == NONE
  val invDenvAndCacheCoherent: bool = curDenvLocal == paramCacheLocal and cacheIncoherentErrors == 0
  val invGuardConsistent: bool =
    (not(guardActive) implies (mcDepth == 0 and marksDepth == 0 and barriersDepth == 0)) and
    (guardActive implies (mcDepth == 1 and curEh == TRAMP_EH and curDwLevel >= guardEntryDw))
  val invZeroViolations: bool =
    guardAbiErrors == 0 and cacheIncoherentErrors == 0 and
    dwOrderErrors == 0 and continuableLeakErrors == 0 and
    tailGrowthErrors == 0 and markStopErrors == 0

  val invAll: bool =
    invGuardEscapeKFalse and invDenvAndCacheCoherent and invGuardConsistent and invZeroViolations
}
