// Quint formal model for structured fiber nurseries:
//   1. Cooperative cancellation & automatic cancellation on first recorded error
//      with strict active == 0 quiescence before nursery exit.
//   2. Cross-scheduler nursery spawn guard and outside-scheduler yield guard.

module fiber_nursery_contracts {
  pure val CHILDREN = Set(0, 1, 2)

  var childState: int -> int
  var active: int
  var cancelled: bool
  var hasErr: bool
  var firstErrChild: int
  var parentBodyDone: bool
  var nurseryExited: bool
  var exitedWithActiveChildren: bool
  var lostErrorOnCancel: bool
  var crashedNullCtx: bool
  var corruptedForeignSched: bool

  action init = all {
    childState' = CHILDREN.mapBy(_ => 0),
    active' = 4,
    cancelled' = false,
    hasErr' = false,
    firstErrChild' = -1,
    parentBodyDone' = false,
    nurseryExited' = false,
    exitedWithActiveChildren' = false,
    lostErrorOnCancel' = false,
    crashedNullCtx' = false,
    corruptedForeignSched' = false,
  }

  action cancelNursery = all {
    not(nurseryExited),
    cancelled' = true,
    childState' = childState,
    active' = active,
    hasErr' = hasErr,
    firstErrChild' = firstErrChild,
    parentBodyDone' = parentBodyDone,
    nurseryExited' = nurseryExited,
    exitedWithActiveChildren' = exitedWithActiveChildren,
    lostErrorOnCancel' = lostErrorOnCancel,
    crashedNullCtx' = crashedNullCtx,
    corruptedForeignSched' = corruptedForeignSched,
  }

  action childCompleteNormal(c: int): bool = all {
    childState.get(c) == 0,
    childState' = childState.set(c, 1),
    active' = active - 1,
    cancelled' = cancelled,
    hasErr' = hasErr,
    firstErrChild' = firstErrChild,
    parentBodyDone' = parentBodyDone,
    nurseryExited' = nurseryExited,
    exitedWithActiveChildren' = exitedWithActiveChildren,
    lostErrorOnCancel' = lostErrorOnCancel,
    crashedNullCtx' = crashedNullCtx,
    corruptedForeignSched' = corruptedForeignSched,
  }

  action childObserveCancelAndExit(c: int): bool = all {
    childState.get(c) == 0,
    cancelled,
    childState' = childState.set(c, 2),
    active' = active - 1,
    cancelled' = cancelled,
    hasErr' = hasErr,
    firstErrChild' = firstErrChild,
    parentBodyDone' = parentBodyDone,
    nurseryExited' = nurseryExited,
    exitedWithActiveChildren' = exitedWithActiveChildren,
    lostErrorOnCancel' = lostErrorOnCancel,
    crashedNullCtx' = crashedNullCtx,
    corruptedForeignSched' = corruptedForeignSched,
  }

  action childAbortWithError(c: int): bool = all {
    childState.get(c) == 0,
    childState' = childState.set(c, 3),
    active' = active - 1,
    cancelled' = true,
    hasErr' = true,
    firstErrChild' = if (not(hasErr)) c else firstErrChild,
    parentBodyDone' = parentBodyDone,
    nurseryExited' = nurseryExited,
    exitedWithActiveChildren' = exitedWithActiveChildren,
    lostErrorOnCancel' = lostErrorOnCancel,
    crashedNullCtx' = crashedNullCtx,
    corruptedForeignSched' = corruptedForeignSched,
  }

  action parentFinishBody = all {
    not(parentBodyDone),
    parentBodyDone' = true,
    active' = active - 1,
    childState' = childState,
    cancelled' = cancelled,
    hasErr' = hasErr,
    firstErrChild' = firstErrChild,
    nurseryExited' = nurseryExited,
    exitedWithActiveChildren' = exitedWithActiveChildren,
    lostErrorOnCancel' = lostErrorOnCancel,
    crashedNullCtx' = crashedNullCtx,
    corruptedForeignSched' = corruptedForeignSched,
  }

  action nurseryExit = all {
    parentBodyDone,
    not(nurseryExited),
    active == 0,
    nurseryExited' = true,
    exitedWithActiveChildren' = (exitedWithActiveChildren or (active != 0)),
    lostErrorOnCancel' = (lostErrorOnCancel or (hasErr and firstErrChild == -1)),
    childState' = childState,
    active' = active,
    cancelled' = cancelled,
    hasErr' = hasErr,
    firstErrChild' = firstErrChild,
    parentBodyDone' = parentBodyDone,
    crashedNullCtx' = crashedNullCtx,
    corruptedForeignSched' = corruptedForeignSched,
  }

  action guardedYield(callerInFiber: bool): bool = all {
    crashedNullCtx' = crashedNullCtx,
    corruptedForeignSched' = corruptedForeignSched,
    childState' = childState,
    active' = active,
    cancelled' = cancelled,
    hasErr' = hasErr,
    firstErrChild' = firstErrChild,
    parentBodyDone' = parentBodyDone,
    nurseryExited' = nurseryExited,
    exitedWithActiveChildren' = exitedWithActiveChildren,
    lostErrorOnCancel' = lostErrorOnCancel,
  }

  action guardedSpawn(sameSched: bool): bool = all {
    corruptedForeignSched' = corruptedForeignSched,
    crashedNullCtx' = crashedNullCtx,
    childState' = childState,
    active' = active,
    cancelled' = cancelled,
    hasErr' = hasErr,
    firstErrChild' = firstErrChild,
    parentBodyDone' = parentBodyDone,
    nurseryExited' = nurseryExited,
    exitedWithActiveChildren' = exitedWithActiveChildren,
    lostErrorOnCancel' = lostErrorOnCancel,
  }

  action buggyChildAbortNoCancel(c: int): bool = all {
    childState.get(c) == 0,
    childState' = childState.set(c, 3),
    active' = active - 1,
    cancelled' = cancelled,
    hasErr' = true,
    firstErrChild' = if (not(hasErr)) c else firstErrChild,
    parentBodyDone' = parentBodyDone,
    nurseryExited' = nurseryExited,
    exitedWithActiveChildren' = exitedWithActiveChildren,
    lostErrorOnCancel' = lostErrorOnCancel,
    crashedNullCtx' = crashedNullCtx,
    corruptedForeignSched' = corruptedForeignSched,
  }

  action buggyExitEarlyOnCancel = all {
    cancelled,
    active > 0,
    nurseryExited' = true,
    exitedWithActiveChildren' = true,
    childState' = childState,
    active' = active,
    cancelled' = cancelled,
    hasErr' = hasErr,
    firstErrChild' = firstErrChild,
    parentBodyDone' = parentBodyDone,
    lostErrorOnCancel' = lostErrorOnCancel,
    crashedNullCtx' = crashedNullCtx,
    corruptedForeignSched' = corruptedForeignSched,
  }

  action step = any {
    cancelNursery,
    parentFinishBody,
    nurseryExit,
    guardedYield(false),
    guardedYield(true),
    guardedSpawn(false),
    guardedSpawn(true),
    nondet c = oneOf(CHILDREN)
    any {
      childCompleteNormal(c),
      childObserveCancelAndExit(c),
      childAbortWithError(c),
    },
    all {
      nurseryExited,
      childState' = childState,
      active' = active,
      cancelled' = cancelled,
      hasErr' = hasErr,
      firstErrChild' = firstErrChild,
      parentBodyDone' = parentBodyDone,
      nurseryExited' = nurseryExited,
      exitedWithActiveChildren' = exitedWithActiveChildren,
      lostErrorOnCancel' = lostErrorOnCancel,
      crashedNullCtx' = crashedNullCtx,
      corruptedForeignSched' = corruptedForeignSched,
    }
  }

  val invErrorImpliesCancelled: bool = (hasErr implies cancelled)
  val invNoExitWithActiveChildren: bool = not(exitedWithActiveChildren)
  val invExitImpliesAllChildrenDone: bool =
    (nurseryExited implies (active == 0 and CHILDREN.forall(c => childState.get(c) != 0)))
  val invErrorPreserved: bool = not(lostErrorOnCancel)
  val invGuardsClean: bool = (not(crashedNullCtx) and not(corruptedForeignSched))

  val safety: bool = all {
    invErrorImpliesCancelled,
    invNoExitWithActiveChildren,
    invExitImpliesAllChildrenDone,
    invErrorPreserved,
    invGuardsClean,
  }

  run cooperativeCancelQuiesceTest = {
    init
      .then(cancelNursery)
      .then(childObserveCancelAndExit(0))
      .then(childObserveCancelAndExit(1))
      .then(childCompleteNormal(2))
      .then(parentFinishBody)
      .then(nurseryExit)
      .expect(safety and nurseryExited and cancelled and not(hasErr))
  }

  run errorTriggersCancelTest = {
    init
      .then(childAbortWithError(1))
      .then(childObserveCancelAndExit(0))
      .then(childObserveCancelAndExit(2))
      .then(parentFinishBody)
      .then(nurseryExit)
      .expect(safety and nurseryExited and hasErr and cancelled and firstErrChild == 1)
  }

  run externalCancelBeforeErrorPreservesErrorTest = {
    init
      .then(cancelNursery)
      .then(childAbortWithError(2))
      .then(childObserveCancelAndExit(0))
      .then(childObserveCancelAndExit(1))
      .then(parentFinishBody)
      .then(nurseryExit)
      .expect(safety and hasErr and firstErrChild == 2)
  }

  run buggyErrorWithoutCancelDetectedTest = {
    init
      .then(buggyChildAbortNoCancel(0))
      .expect(not(invErrorImpliesCancelled))
  }

  run buggyEarlyExitOnCancelDetectedTest = {
    init
      .then(cancelNursery)
      .then(buggyExitEarlyOnCancel)
      .expect(not(invNoExitWithActiveChildren))
  }
}
