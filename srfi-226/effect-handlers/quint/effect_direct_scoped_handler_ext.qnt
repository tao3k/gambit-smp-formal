// Auto-generated via LeanPoo.Quint.Loader (common/lean/QuintConcurrencyExtensions.lean)

module effect_direct_scoped_handler_ext {
  import effect_direct_scoped_handler_and_tail_resume_smp.* from "./effect_direct_scoped_handler_and_tail_resume"

  action stepNeg_exit_tail_handler_without_pop = any { step, buggy_exit_tail_handler_without_pop }

  action buggy_exit_tail_handler_without_pop: bool = all {
    tailActive,
    tailHandlerPushed,
    tailActive' = false,
    threadDenv' = threadDenv, localParamVer' = localParamVer, cacheParamVer' = cacheParamVer, rawLiveSpans' = rawLiveSpans, inHandlerClause' = inHandlerClause, inExactTailPos' = inExactTailPos,
    deepActive' = deepActive, deepSavedDenv' = deepSavedDenv, deepNonDestructive' = deepNonDestructive, ecLive' = ecLive, ecSubKDenv' = ecSubKDenv, ecSubKLocalVer' = ecSubKLocalVer,
    tailSavedDenv' = tailSavedDenv, tailHandlerPushed' = tailHandlerPushed, denvMismatch' = denvMismatch, memsetThrashes' = memsetThrashes, unsafeTailResumes' = unsafeTailResumes, rewindFrameWrites' = rewindFrameWrites,
    leakedTailHandler' = leakedTailHandler, lostContinuableHandler' = lostContinuableHandler,
  }

  run deepPerformResumeAndTailExitTest =
    init
      .then(enterScopedDeepHandler)
      .then(performSuspend)
      .then(resumeEffect)
      .then(normalReturnDeepHandler)
      .then(enterTailHandlerDirect)
      .then(exitTailHandlerDirect)
      .expect((invAll and not(tailHandlerPushed)))

  run redTeamLeakedTailHandlerKilledTest =
    init
      .then(enterTailHandlerDirect)
      .then(buggy_exit_tail_handler_without_pop)
      .expect(not(invAll))
}
