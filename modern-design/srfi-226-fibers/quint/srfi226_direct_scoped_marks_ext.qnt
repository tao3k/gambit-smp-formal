// Auto-generated via LeanPoo.Quint.Loader (common/lean/QuintSrfi226AndWeakExtensions.lean)

module srfi226_direct_scoped_marks_ext {
  import srfi226_direct_scoped_marks_barriers_and_fast_first.* from "./srfi226_direct_scoped_marks_barriers_and_fast_first"

  action stepNeg_desync_param_cache = any { step, buggy_desync_param_cache }
  action stepNeg_install_escape_k_on_guard = any { step, buggy_install_escape_k_on_guard }

  action buggy_desync_param_cache: bool = all {
    guardActive,
    curDenvLocal' = (curDenvLocal + 1),
    curEh' = curEh, paramCacheLocal' = paramCacheLocal, curDwLevel' = curDwLevel, guardActive' = guardActive, guardEscapeK' = guardEscapeK, guardEntryDw' = guardEntryDw,
    guardSavedMarks' = guardSavedMarks, guardSavedBarriers' = guardSavedBarriers, guardSavedEh' = guardSavedEh, guardSavedLocal' = guardSavedLocal, mcDepth' = mcDepth, marksDepth' = marksDepth,
    barriersDepth' = barriersDepth, inMarkBody' = inMarkBody, guardAbiErrors' = guardAbiErrors, cacheIncoherentErrors' = cacheIncoherentErrors, dwOrderErrors' = dwOrderErrors, continuableLeakErrors' = continuableLeakErrors,
    tailGrowthErrors' = tailGrowthErrors, markStopErrors' = markStopErrors,
  }

  action buggy_install_escape_k_on_guard: bool = all {
    guardActive,
    guardEscapeK' = 1,
    guardAbiErrors' = (guardAbiErrors + 1),
    curEh' = curEh, curDenvLocal' = curDenvLocal, paramCacheLocal' = paramCacheLocal, curDwLevel' = curDwLevel, guardActive' = guardActive, guardEntryDw' = guardEntryDw,
    guardSavedMarks' = guardSavedMarks, guardSavedBarriers' = guardSavedBarriers, guardSavedEh' = guardSavedEh, guardSavedLocal' = guardSavedLocal, mcDepth' = mcDepth, marksDepth' = marksDepth,
    barriersDepth' = barriersDepth, inMarkBody' = inMarkBody, cacheIncoherentErrors' = cacheIncoherentErrors, dwOrderErrors' = dwOrderErrors, continuableLeakErrors' = continuableLeakErrors, tailGrowthErrors' = tailGrowthErrors,
    markStopErrors' = markStopErrors,
  }

  run directScopedMarkTailReplaceAndExitTest =
    init
      .then(enterDirectScopedMark)
      .then(tailReplaceMark)
      .then(queryMarkFirstFast)
      .then(exitDirectScopedNormal)
      .then(enterDirectScopedBarrier)
      .then(exitDirectScopedNormal)
      .expect((invAll and not(guardActive)))

  run redTeamParamCacheDesyncKilledTest =
    init
      .then(enterDirectScopedMark)
      .then(buggy_desync_param_cache)
      .expect(not(invAll))

  run redTeamGuardEscapeKAbiViolationKilledTest =
    init
      .then(enterDirectScopedMark)
      .then(buggy_install_escape_k_on_guard)
      .expect(not(invAll))
}
