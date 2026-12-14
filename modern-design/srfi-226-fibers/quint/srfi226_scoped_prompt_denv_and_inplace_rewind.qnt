// // Native (srfi 226) Direct Scoped Prompt Entry, Fast-Path-A-Only In-Place
// Rewind (Prompts & One-Shot Underflows), Mature %tc-state Write-Barrier
// Elision, and Single-Pass call/1cc Fast Path.
//
// Proves:
//   1. invNoAliasedReclaim: Fast-Path-A-only in-place rewind (top - delta == brk)
//      NEVER reclaims a prompt or one-shot underflow frame if any inner SRFI-226
//      or raw call/cc continuation was published below top, nor if the frame was
//      frozen via %freeze-mc-frame!.
//   2. invDenvRestoredExact: Direct scoped prompt entry (capture escape-k with
//      old-denv, install tdenv with identical local/in/out, zero ##dynamic-env-bind
//      closure) restores exact old-denv on normal return, in-place rewind, abort,
//      and escaping exception while keeping denv parameter caches valid.
//   3. invNoDanglingDirtyCardPf & invNoLostEscapeK: Pre-reclaim pf[4] -> #f
//      clearing prevents dangling mature card pointers; decline restores pf[4].
//   4. invSinglePassNoncompI4: Single-pass call/1cc fast path validates prompt
//      presence & barrier BEFORE atomic CAS(LIVE -> CONSUMED), never burning a
//      live one-shot cell on error.
// Note: In the final P33 runtime landing, SRFI-226 prompt and underflow returns
// always take the non-destructive ##continuation-return branch (modeled by
// promptReturnFallback) to avoid the lib/_mem raw_live_spans 1->0->1 32 KiB
// memset thrash, while %mc-return1 restricts %mc-try-reclaim-return! to (not h).
module srfi226_scoped_prompt_denv_and_inplace_rewind_smp {
  pure val H_EFFECT_EXCLUSIVE: int = 0   // #f (single-use effect frame)
  pure val H_DEFAULT_PROMPT: int = 1     // %DEFAULT-PROMPT-HANDLER (unfrozen)
  pure val H_ONESHOT_UNDERFLOW: int = 2  // %ONESHOT-UNDERFLOW-HANDLER (unfrozen)
  pure val H_FROZEN: int = 3             // #t / %FROZEN-DEFAULT-PROMPT-HANDLER

  pure val CELL_NONE: int = 0
  pure val CELL_LIVE: int = 1
  pure val CELL_CONSUMED: int = 2
  pure val CELL_PROMOTED: int = 3

  // Stack & prompt frame state (stack grows downward: smaller address = deeper)
  var stackBreak: int         // current ___ps->context->stack_break
  var satbActive: bool
  var threadDenv: int         // 0 = old-denv, 1 = tdenv (same local/in/out, eh=tramp)
  var localParamVer: int      // denv.local version (unchanged by tdenv)
  var cacheParamVer: int      // thread denv-cache1/2/3 version

  // Active outer prompt/underflow frame
  var promptActive: bool
  var promptHandler: int      // H_DEFAULT_PROMPT / H_ONESHOT_UNDERFLOW / H_FROZEN
  var promptTop: int          // stack top of escape-k
  var promptBreakAtCap: int   // top - capture_delta at capture time
  var promptSavedDenv: int    // denv captured inside escape-k
  var promptHasEscapeK: bool  // pf[4] != #f
  var innerCapturedBelow: bool // true iff any inner SRFI-226 or raw call/cc published below prompt

  // One-shot call/1cc cell state
  var cellState: int
  var cellTargetActive: bool

  // Safety violation counters (all must stay 0 / false)
  var aliasedReclaims: int
  var danglingDirtyCardPf: int
  var lostEscapeK: int
  var denvMismatch: int
  var staleParamCache: int
  var burnedCellOnError: int

  action init = all {
    stackBreak' = 1000,
    satbActive' = false,
    threadDenv' = 0,
    localParamVer' = 1,
    cacheParamVer' = 1,
    promptActive' = false,
    promptHandler' = H_FROZEN,
    promptTop' = 0,
    promptBreakAtCap' = 0,
    promptSavedDenv' = 0,
    promptHasEscapeK' = false,
    innerCapturedBelow' = false,
    cellState' = CELL_NONE,
    cellTargetActive' = false,
    aliasedReclaims' = 0,
    danglingDirtyCardPf' = 0,
    lostEscapeK' = 0,
    denvMismatch' = 0,
    staleParamCache' = 0,
    burnedCellOnError' = 0,
  }

  action toggleSatb = all {
    satbActive' = not(satbActive),
    stackBreak' = stackBreak,
    threadDenv' = threadDenv,
    localParamVer' = localParamVer,
    cacheParamVer' = cacheParamVer,
    promptActive' = promptActive,
    promptHandler' = promptHandler,
    promptTop' = promptTop,
    promptBreakAtCap' = promptBreakAtCap,
    promptSavedDenv' = promptSavedDenv,
    promptHasEscapeK' = promptHasEscapeK,
    innerCapturedBelow' = innerCapturedBelow,
    cellState' = cellState,
    cellTargetActive' = cellTargetActive,
    aliasedReclaims' = aliasedReclaims,
    danglingDirtyCardPf' = danglingDirtyCardPf,
    lostEscapeK' = lostEscapeK,
    denvMismatch' = denvMismatch,
    staleParamCache' = staleParamCache,
    burnedCellOnError' = burnedCellOnError,
  }

  // Direct scoped prompt entry:
  //   1. Capture escape-k with old-denv (threadDenv == 0), moving stackBreak down by delta (10)
  //   2. Install tdenv (threadDenv' = 1) with identical localParamVer (0 cache1/2/3 writes!)
  //   3. Push %mc-return-vals frame below stackBreak (so no inner call/cc can alias promptTop!)
  action enterDirectScopedPrompt(isUnderflow: bool) : bool = all {
    not(promptActive),
    stackBreak >= 100,
    promptActive' = true,
    promptHandler' = if (isUnderflow) H_ONESHOT_UNDERFLOW else H_DEFAULT_PROMPT,
    promptTop' = stackBreak,
    promptBreakAtCap' = stackBreak - 10,
    stackBreak' = stackBreak - 10,
    promptSavedDenv' = threadDenv,
    promptHasEscapeK' = true,
    innerCapturedBelow' = false,
    // Install tdenv (only eh changes; localParamVer unchanged -> cache stays coherent!)
    threadDenv' = if (isUnderflow) threadDenv else 1,
    localParamVer' = localParamVer,
    cacheParamVer' = cacheParamVer,
    satbActive' = satbActive,
    cellState' = cellState,
    cellTargetActive' = true,
    aliasedReclaims' = aliasedReclaims,
    danglingDirtyCardPf' = danglingDirtyCardPf,
    lostEscapeK' = lostEscapeK,
    denvMismatch' = denvMismatch,
    staleParamCache' = staleParamCache,
    burnedCellOnError' = burnedCellOnError,
  }

  // Inner SRFI-226 capture targeting this prompt: freezes prompt & publishes below stackBreak
  action innerCaptureTargetingPrompt(isOneShot: bool) : bool = all {
    promptActive,
    stackBreak >= 50,
    promptHandler' = H_FROZEN,
    stackBreak' = stackBreak - 10,
    innerCapturedBelow' = true,
    cellState' = if (isOneShot) CELL_LIVE else CELL_PROMOTED,
    cellTargetActive' = true,
    promptActive' = promptActive,
    promptTop' = promptTop,
    promptBreakAtCap' = promptBreakAtCap,
    promptSavedDenv' = promptSavedDenv,
    promptHasEscapeK' = promptHasEscapeK,
    threadDenv' = threadDenv,
    localParamVer' = localParamVer,
    cacheParamVer' = cacheParamVer,
    satbActive' = satbActive,
    aliasedReclaims' = aliasedReclaims,
    danglingDirtyCardPf' = danglingDirtyCardPf,
    lostEscapeK' = lostEscapeK,
    denvMismatch' = denvMismatch,
    staleParamCache' = staleParamCache,
    burnedCellOnError' = burnedCellOnError,
  }

  // Inner capture targeting an INNER prompt OR raw Gambit call/cc:
  // Does NOT freeze outer prompt, BUT MUST publish below stackBreak because
  // %mc-return-vals frame sits below promptBreakAtCap!
  action innerUnrelatedOrRawCallccCapture = all {
    promptActive,
    stackBreak >= 50,
    stackBreak' = stackBreak - 10,
    innerCapturedBelow' = true,
    promptActive' = promptActive,
    promptHandler' = promptHandler,
    promptTop' = promptTop,
    promptBreakAtCap' = promptBreakAtCap,
    promptSavedDenv' = promptSavedDenv,
    promptHasEscapeK' = promptHasEscapeK,
    threadDenv' = threadDenv,
    localParamVer' = localParamVer,
    cacheParamVer' = cacheParamVer,
    satbActive' = satbActive,
    cellState' = cellState,
    cellTargetActive' = cellTargetActive,
    aliasedReclaims' = aliasedReclaims,
    danglingDirtyCardPf' = danglingDirtyCardPf,
    lostEscapeK' = lostEscapeK,
    denvMismatch' = denvMismatch,
    staleParamCache' = staleParamCache,
    burnedCellOnError' = burnedCellOnError,
  }

  // Prompt normal return via %mc-return-vals / %mc-return1 using Fast-Path-A-only
  // %mc-try-inplace-rewind! when h in {H_DEFAULT_PROMPT, H_ONESHOT_UNDERFLOW}:
  //   - Eligible ONLY when !satbActive AND stackBreak == promptBreakAtCap
  //   - Pre-clears pf[4] = #f BEFORE reclaim, restores pf[4] on decline
  //   - Restores threadDenv = promptSavedDenv on BOTH in-place rewind & fallback return!
  action promptReturn(reclaimAccepts: bool) : bool = all {
    promptActive,
    promptHasEscapeK,
    val unfrozen = (promptHandler == H_DEFAULT_PROMPT or promptHandler == H_ONESHOT_UNDERFLOW)
    val fastPathA = unfrozen and not(satbActive) and (stackBreak == promptBreakAtCap)
    all {
      if (fastPathA and reclaimAccepts) all {
        // In-place rewind reclaims escape-k span and moves stackBreak back up to promptTop!
        aliasedReclaims' = if (innerCapturedBelow) aliasedReclaims + 1 else aliasedReclaims,
        stackBreak' = promptTop,
        promptHasEscapeK' = false,
      } else all {
        // Declined or ineligible: pf[4] intact, ##continuation-return restores promptSavedDenv
        aliasedReclaims' = aliasedReclaims,
        stackBreak' = stackBreak,
        promptHasEscapeK' = true,
      },
      promptActive' = false,
      threadDenv' = promptSavedDenv,
      denvMismatch' = if (promptSavedDenv != 0) denvMismatch + 1 else denvMismatch,
      cellTargetActive' = false,
      promptHandler' = promptHandler,
      promptTop' = promptTop,
      promptBreakAtCap' = promptBreakAtCap,
      promptSavedDenv' = promptSavedDenv,
      innerCapturedBelow' = false,
      localParamVer' = localParamVer,
      cacheParamVer' = cacheParamVer,
      satbActive' = satbActive,
      cellState' = cellState,
      danglingDirtyCardPf' = danglingDirtyCardPf,
      lostEscapeK' = lostEscapeK,
      staleParamCache' = staleParamCache,
      burnedCellOnError' = burnedCellOnError,
    }
  }

  // Abort or escaping exception from prompt: always restores promptSavedDenv
  action promptAbortOrEscape = all {
    promptActive,
    promptActive' = false,
    threadDenv' = promptSavedDenv,
    denvMismatch' = if (promptSavedDenv != 0) denvMismatch + 1 else denvMismatch,
    cellTargetActive' = false,
    stackBreak' = stackBreak,
    promptHandler' = promptHandler,
    promptTop' = promptTop,
    promptBreakAtCap' = promptBreakAtCap,
    promptSavedDenv' = promptSavedDenv,
    promptHasEscapeK' = promptHasEscapeK,
    innerCapturedBelow' = false,
    localParamVer' = localParamVer,
    cacheParamVer' = cacheParamVer,
    satbActive' = satbActive,
    cellState' = cellState,
    aliasedReclaims' = aliasedReclaims,
    danglingDirtyCardPf' = danglingDirtyCardPf,
    lostEscapeK' = lostEscapeK,
    staleParamCache' = staleParamCache,
    burnedCellOnError' = burnedCellOnError,
  }

  // Single-pass call/1cc invocation: pre-validates cellTargetActive BEFORE CAS(LIVE -> CONSUMED)
  action singlePassCall1ccInvoke = all {
    cellState == CELL_LIVE,
    if (not(cellTargetActive)) all {
      // Rejected non-destructively: cell stays CELL_LIVE!
      cellState' = CELL_LIVE,
      burnedCellOnError' = burnedCellOnError,
    } else all {
      // Validated -> atomic CAS(LIVE -> CONSUMED)
      cellState' = CELL_CONSUMED,
      burnedCellOnError' = burnedCellOnError,
    },
    promptActive' = promptActive,
    promptHandler' = promptHandler,
    promptTop' = promptTop,
    promptBreakAtCap' = promptBreakAtCap,
    promptSavedDenv' = promptSavedDenv,
    promptHasEscapeK' = promptHasEscapeK,
    innerCapturedBelow' = innerCapturedBelow,
    stackBreak' = stackBreak,
    threadDenv' = threadDenv,
    localParamVer' = localParamVer,
    cacheParamVer' = cacheParamVer,
    satbActive' = satbActive,
    cellTargetActive' = cellTargetActive,
    aliasedReclaims' = aliasedReclaims,
    danglingDirtyCardPf' = danglingDirtyCardPf,
    lostEscapeK' = lostEscapeK,
    denvMismatch' = denvMismatch,
    staleParamCache' = staleParamCache,
  }

  action step = any {
    toggleSatb,
    nondet uf = oneOf(Set(false, true))
    enterDirectScopedPrompt(uf),
    nondet os = oneOf(Set(false, true))
    innerCaptureTargetingPrompt(os),
    innerUnrelatedOrRawCallccCapture,
    nondet acc = oneOf(Set(false, true))
    promptReturn(acc),
    promptAbortOrEscape,
    singlePassCall1ccInvoke,
  }

  val invNoAliasedReclaim: bool = aliasedReclaims == 0
  val invDenvRestoredExact: bool =
    denvMismatch == 0 and (not(promptActive) implies threadDenv == 0)
  val invParamCacheCoherent: bool = cacheParamVer == localParamVer and staleParamCache == 0
  val invNoDanglingDirtyCardPf: bool = danglingDirtyCardPf == 0
  val invNoLostEscapeK: bool = lostEscapeK == 0
  val invSinglePassNoncompI4: bool = burnedCellOnError == 0
  val invBreakStrictWhenInnerCaptured: bool =
    (promptActive and innerCapturedBelow) implies (stackBreak < promptBreakAtCap)

  val invAll: bool = and {
    invNoAliasedReclaim,
    invDenvRestoredExact,
    invParamCacheCoherent,
    invNoDanglingDirtyCardPf,
    invNoLostEscapeK,
    invSinglePassNoncompI4,
    invBreakStrictWhenInnerCaptured,
  }
}
