// Auto-generated via LeanPoo.Quint.Loader (common/lean/QuintConcurrencyExtensions.lean)

module parallel_workstealing_forkjoin_ext {
  import parallel_workstealing_forkjoin_smp.* from "./parallel_workstealing_forkjoin"

  action stepNeg_double_claim_future = any { step, buggy_double_claim_future }
  action stepNeg_parent_unwind_while_right_running = any { step, buggy_parent_unwind_while_right_running }

  action buggy_double_claim_future: bool = all {
    (futureState == 2),
    futureRuns' = (futureRuns + 1),
    wState' = wState, deques' = deques, injectQ' = injectQ, sleepers' = sleepers, injectMutAcquiresOnEmpty' = injectMutAcquiresOnEmpty, lostWakeupFault' = lostWakeupFault,
    rightState' = rightState, parentUnwound' = parentUnwound, orphanedChildFault' = orphanedChildFault, futureState' = futureState,
  }

  action buggy_parent_unwind_while_right_running: bool = all {
    (rightState == "RUNNING"),
    not(parentUnwound),
    parentUnwound' = true,
    orphanedChildFault' = true,
    wState' = wState, deques' = deques, injectQ' = injectQ, sleepers' = sleepers, injectMutAcquiresOnEmpty' = injectMutAcquiresOnEmpty, lostWakeupFault' = lostWakeupFault,
    rightState' = rightState, futureState' = futureState, futureRuns' = futureRuns,
  }

  run forkJoinQuiescenceAndFutureClaimTest =
    init
      .then(fjSpawnRight)
      .then(fjRightDone)
      .then(fjParentUnwindSafe)
      .then(claimFuture)
      .expect((allInvariants and (parentUnwound and (futureRuns == 1))))

  run redTeamDoubleRunFutureKilledTest =
    init
      .then(claimFuture)
      .then(buggy_double_claim_future)
      .expect(not(allInvariants))

  run redTeamOrphanedChildKilledTest =
    init
      .then(fjSpawnRight)
      .then(buggy_parent_unwind_while_right_running)
      .expect(not(allInvariants))
}
