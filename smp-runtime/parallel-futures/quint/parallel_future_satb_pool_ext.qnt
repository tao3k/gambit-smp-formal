// Auto-generated via LeanPoo.Quint.Loader (common/lean/QuintSystemsExtensions.lean)

module parallel_future_satb_pool_ext {
  import parallel_future_satb_and_pool_shutdown_smp.* from "./parallel_future_satb_and_pool_shutdown"

  action stepNeg_publish_without_satb_shade = any { step, buggy_publish_without_satb_shade }
  action stepNeg_double_future_run = any { step, buggy_double_future_run }

  action buggy_publish_without_satb_shade: bool = all {
    (fState == F_RUNNING),
    fState' = F_DONE_OK,
    fThunkAlive' = false,
    fSatbShadedThunk' = false,
    fSatbActive' = fSatbActive, fRuns' = fRuns, fWinner' = fWinner, fClearedThunk' = fClearedThunk, fObservedVal' = fObservedVal, pShutState' = pShutState,
    pJoinCalls' = pJoinCalls, pWorkersAlive' = pWorkersAlive, pCallerReturned' = pCallerReturned, pCallerSawAliveOnReturn' = pCallerSawAliveOnReturn,
  }

  action buggy_double_future_run: bool = all {
    (fRuns == 1),
    fRuns' = (fRuns + 1),
    fState' = fState, fThunkAlive' = fThunkAlive, fSatbActive' = fSatbActive, fSatbShadedThunk' = fSatbShadedThunk, fWinner' = fWinner, fClearedThunk' = fClearedThunk,
    fObservedVal' = fObservedVal, pShutState' = pShutState, pJoinCalls' = pJoinCalls, pWorkersAlive' = pWorkersAlive, pCallerReturned' = pCallerReturned, pCallerSawAliveOnReturn' = pCallerSawAliveOnReturn,
  }

  run safeFutureClaimShadePublishAndShutdownTest =
    init
      .then(claimFuture(0))
      .then(clearThunkWithSatb(0))
      .then(publishFutureResult(0, false))
      .then(shutdownClaimAndJoin(0))
      .then(shutdownComplete(0))
      .expect(safety)

  run redTeamPublishWithoutSatbShadeKilledTest =
    init
      .then(claimFuture(0))
      .then(buggy_publish_without_satb_shade)
      .expect(not(safety))

  run redTeamDoubleFutureRunKilledTest =
    init
      .then(claimFuture(0))
      .then(buggy_double_future_run)
      .expect(not(safety))
}
