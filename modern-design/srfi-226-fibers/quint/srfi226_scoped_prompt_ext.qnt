// Auto-generated via LeanPoo.Quint.Loader (common/lean/QuintSrfi226AndWeakExtensions.lean)

module srfi226_scoped_prompt_ext {
  import srfi226_scoped_prompt_denv_and_inplace_rewind_smp.* from "./srfi226_scoped_prompt_denv_and_inplace_rewind"

  action stepNeg_skip_denv_restore = any { step, buggy_skip_denv_restore }
  action stepNeg_aliased_prompt_reclaim = any { step, buggy_aliased_prompt_reclaim }

  action buggy_skip_denv_restore: bool = all {
    promptActive,
    promptActive' = false,
    denvMismatch' = (denvMismatch + 1),
    stackBreak' = stackBreak, satbActive' = satbActive, threadDenv' = threadDenv, localParamVer' = localParamVer, cacheParamVer' = cacheParamVer, promptHandler' = promptHandler,
    promptTop' = promptTop, promptBreakAtCap' = promptBreakAtCap, promptSavedDenv' = promptSavedDenv, promptHasEscapeK' = promptHasEscapeK, innerCapturedBelow' = innerCapturedBelow, cellState' = cellState,
    cellTargetActive' = cellTargetActive, aliasedReclaims' = aliasedReclaims, danglingDirtyCardPf' = danglingDirtyCardPf, lostEscapeK' = lostEscapeK, staleParamCache' = staleParamCache, burnedCellOnError' = burnedCellOnError,
  }

  action buggy_aliased_prompt_reclaim: bool = all {
    promptActive,
    innerCapturedBelow,
    aliasedReclaims' = (aliasedReclaims + 1),
    promptActive' = false,
    stackBreak' = stackBreak, satbActive' = satbActive, threadDenv' = threadDenv, localParamVer' = localParamVer, cacheParamVer' = cacheParamVer, promptHandler' = promptHandler,
    promptTop' = promptTop, promptBreakAtCap' = promptBreakAtCap, promptSavedDenv' = promptSavedDenv, promptHasEscapeK' = promptHasEscapeK, innerCapturedBelow' = innerCapturedBelow, cellState' = cellState,
    cellTargetActive' = cellTargetActive, danglingDirtyCardPf' = danglingDirtyCardPf, lostEscapeK' = lostEscapeK, denvMismatch' = denvMismatch, staleParamCache' = staleParamCache, burnedCellOnError' = burnedCellOnError,
  }

  run scopedPromptInplaceRewindAndCaptureFallbackTest =
    init
      .then(enterDirectScopedPrompt(false))
      .then(promptReturn(true))
      .then(enterDirectScopedPrompt(false))
      .then(innerCaptureTargetingPrompt(true))
      .then(promptReturn(true))
      .expect((invAll and not(promptActive)))

  run redTeamSkippedDenvRestoreKilledTest =
    init
      .then(enterDirectScopedPrompt(false))
      .then(buggy_skip_denv_restore)
      .expect(not(invAll))

  run redTeamAliasedPromptReclaimKilledTest =
    init
      .then(enterDirectScopedPrompt(false))
      .then(innerCaptureTargetingPrompt(true))
      .then(buggy_aliased_prompt_reclaim)
      .expect(not(invAll))
}
