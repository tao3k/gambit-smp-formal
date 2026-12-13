// -*- mode: Bluespec; -*-
// Modern Design Formal Contract:
//   1. SATB-safe single-run parallel future (PENDING -> RUNNING -> DONE_OK/DONE_ERR)
//      with eager thunk clearing before release publication of DONE.
//   2. Concurrent multi-caller idempotent work-stealing pool shutdown
//      (RUNNING -> SHUTTING_DOWN -> SHUTDOWN_DONE) with unique joiner and quiescence.

module parallel_futures_contracts {
  pure val F_PENDING = 0
  pure val F_RUNNING = 1
  pure val F_DONE_OK = 2
  pure val F_DONE_ERR = 3

  pure val P_RUNNING = 0
  pure val P_SHUTTING_DOWN = 1
  pure val P_SHUTDOWN_DONE = 2

  pure val RACERS = Set(0, 1)
  pure val SHUTTERS = Set(0, 1)

  var fState: int
  var fThunkAlive: bool
  var fSatbShadedThunk: bool
  var fRuns: int
  var fWinner: int
  var fClearedThunk: bool
  var fObservedVal: int -> int

  var pShutState: int
  var pJoinCalls: int
  var pWorkersAlive: bool
  var pCallerReturned: int -> bool
  var pCallerSawAliveOnReturn: bool

  action init = all {
    fState' = F_PENDING,
    fThunkAlive' = true,
    fSatbShadedThunk' = false,
    fRuns' = 0,
    fWinner' = -1,
    fClearedThunk' = false,
    fObservedVal' = RACERS.mapBy(_ => -1),
    pShutState' = P_RUNNING,
    pJoinCalls' = 0,
    pWorkersAlive' = true,
    pCallerReturned' = SHUTTERS.mapBy(_ => false),
    pCallerSawAliveOnReturn' = false,
  }

  action claimFuture(r: int): bool = all {
    fState == F_PENDING,
    fWinner == -1,
    fState' = F_RUNNING,
    fWinner' = r,
    fRuns' = fRuns + 1,
    fThunkAlive' = fThunkAlive,
    fSatbShadedThunk' = fSatbShadedThunk,
    fClearedThunk' = fClearedThunk,
    fObservedVal' = fObservedVal,
    pShutState' = pShutState,
    pJoinCalls' = pJoinCalls,
    pWorkersAlive' = pWorkersAlive,
    pCallerReturned' = pCallerReturned,
    pCallerSawAliveOnReturn' = pCallerSawAliveOnReturn,
  }

  action clearThunkWithSatb(r: int): bool = all {
    fState == F_RUNNING,
    fWinner == r,
    fThunkAlive,
    fThunkAlive' = false,
    fSatbShadedThunk' = true,
    fClearedThunk' = true,
    fState' = fState,
    fRuns' = fRuns,
    fWinner' = fWinner,
    fObservedVal' = fObservedVal,
    pShutState' = pShutState,
    pJoinCalls' = pJoinCalls,
    pWorkersAlive' = pWorkersAlive,
    pCallerReturned' = pCallerReturned,
    pCallerSawAliveOnReturn' = pCallerSawAliveOnReturn,
  }

  action publishFutureResult(r: int, isErr: bool): bool = {
    val require_clear_before_publish = true
    all {
      fState == F_RUNNING,
      fWinner == r,
      if (require_clear_before_publish) fClearedThunk else true,
      fState' = if (isErr) F_DONE_ERR else F_DONE_OK,
      fThunkAlive' = fThunkAlive,
      fSatbShadedThunk' = fSatbShadedThunk,
      fRuns' = fRuns,
      fWinner' = fWinner,
      fClearedThunk' = fClearedThunk,
      fObservedVal' = fObservedVal,
      pShutState' = pShutState,
      pJoinCalls' = pJoinCalls,
      pWorkersAlive' = pWorkersAlive,
      pCallerReturned' = pCallerReturned,
      pCallerSawAliveOnReturn' = pCallerSawAliveOnReturn,
    }
  }

  action observeFuture(r: int): bool = all {
    (fState == F_DONE_OK or fState == F_DONE_ERR),
    fObservedVal.get(r) == -1,
    fObservedVal' = fObservedVal.set(r, if (fState == F_DONE_OK) 0 else 1),
    fState' = fState,
    fThunkAlive' = fThunkAlive,
    fSatbShadedThunk' = fSatbShadedThunk,
    fRuns' = fRuns,
    fWinner' = fWinner,
    fClearedThunk' = fClearedThunk,
    pShutState' = pShutState,
    pJoinCalls' = pJoinCalls,
    pWorkersAlive' = pWorkersAlive,
    pCallerReturned' = pCallerReturned,
    pCallerSawAliveOnReturn' = pCallerSawAliveOnReturn,
  }

  action shutdownClaimAndJoin(c: int): bool = {
    val cas_unique_joiner = true
    all {
      if (cas_unique_joiner) (pShutState == P_RUNNING) else (pShutState != P_SHUTDOWN_DONE),
      not(pCallerReturned.get(c)),
      pShutState' = P_SHUTTING_DOWN,
      pJoinCalls' = pJoinCalls + 1,
      pWorkersAlive' = false,
      pCallerReturned' = pCallerReturned,
      pCallerSawAliveOnReturn' = pCallerSawAliveOnReturn,
      fState' = fState,
      fThunkAlive' = fThunkAlive,
      fSatbShadedThunk' = fSatbShadedThunk,
      fRuns' = fRuns,
      fWinner' = fWinner,
      fClearedThunk' = fClearedThunk,
      fObservedVal' = fObservedVal,
    }
  }

  action shutdownComplete(c: int): bool = all {
    pShutState == P_SHUTTING_DOWN,
    not(pWorkersAlive),
    not(pCallerReturned.get(c)),
    pShutState' = P_SHUTDOWN_DONE,
    pCallerReturned' = pCallerReturned.set(c, true),
    pCallerSawAliveOnReturn' = (pCallerSawAliveOnReturn or pWorkersAlive),
    pJoinCalls' = pJoinCalls,
    pWorkersAlive' = pWorkersAlive,
    fState' = fState,
    fThunkAlive' = fThunkAlive,
    fSatbShadedThunk' = fSatbShadedThunk,
    fRuns' = fRuns,
    fWinner' = fWinner,
    fClearedThunk' = fClearedThunk,
    fObservedVal' = fObservedVal,
  }

  action shutdownWaiterReturn(c: int): bool = all {
    pShutState == P_SHUTDOWN_DONE,
    not(pCallerReturned.get(c)),
    pCallerReturned' = pCallerReturned.set(c, true),
    pCallerSawAliveOnReturn' = (pCallerSawAliveOnReturn or pWorkersAlive),
    pShutState' = pShutState,
    pJoinCalls' = pJoinCalls,
    pWorkersAlive' = pWorkersAlive,
    fState' = fState,
    fThunkAlive' = fThunkAlive,
    fSatbShadedThunk' = fSatbShadedThunk,
    fRuns' = fRuns,
    fWinner' = fWinner,
    fClearedThunk' = fClearedThunk,
    fObservedVal' = fObservedVal,
  }

  action step = any {
    nondet r = oneOf(RACERS)
    any {
      claimFuture(r),
      clearThunkWithSatb(r),
      publishFutureResult(r, false),
      publishFutureResult(r, true),
      observeFuture(r),
    },
    nondet c = oneOf(SHUTTERS)
    any {
      shutdownClaimAndJoin(c),
      shutdownComplete(c),
      shutdownWaiterReturn(c),
    },
    all {
      fState' = fState,
      fThunkAlive' = fThunkAlive,
      fSatbShadedThunk' = fSatbShadedThunk,
      fRuns' = fRuns,
      fWinner' = fWinner,
      fClearedThunk' = fClearedThunk,
      fObservedVal' = fObservedVal,
      pShutState' = pShutState,
      pJoinCalls' = pJoinCalls,
      pWorkersAlive' = pWorkersAlive,
      pCallerReturned' = pCallerReturned,
      pCallerSawAliveOnReturn' = pCallerSawAliveOnReturn,
    },
  }

  val inv_single_run = (fRuns <= 1)
  val inv_done_clears_thunk =
    ((fState == F_DONE_OK or fState == F_DONE_ERR) implies (not(fThunkAlive) and fSatbShadedThunk))
  val inv_consistent_obs =
    RACERS.forall(r1 => RACERS.forall(r2 =>
      (fObservedVal.get(r1) != -1 and fObservedVal.get(r2) != -1)
        implies (fObservedVal.get(r1) == fObservedVal.get(r2))))
  val inv_unique_joiner = (pJoinCalls <= 1)
  val inv_shutdown_quiescent = not(pCallerSawAliveOnReturn)

  val inv_all =
    inv_single_run and
    inv_done_clears_thunk and
    inv_consistent_obs and
    inv_unique_joiner and
    inv_shutdown_quiescent
}
