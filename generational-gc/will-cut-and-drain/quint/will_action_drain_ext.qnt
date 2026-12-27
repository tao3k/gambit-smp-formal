// Auto-generated via LeanPoo.Quint.Loader (common/lean/QuintMemoryExtensions.lean)

module will_action_drain_ext {
  import will_action_drain.* from "./will_action_drain"

  action stepNeg_double_retire_will = any { step, buggy_double_retire_will }
  action stepNeg_issue_drain_cert_with_live_will = any { step, buggy_issue_drain_cert_with_live_will }

  action buggy_double_retire_will: bool = all {
    (s.created > 0),
    s' = { ...s, retired: (s.created + 1) },
  }

  action buggy_issue_drain_cert_with_live_will: bool = all {
    (s.weak > 0),
    s' = { ...s, issued: true },
  }

  run safeWillReserveCommitExecuteTest =
    init
      .then(reserveExternal)
      .then(commitWill)
      .then(makeExecutable)
      .then(dequeue)
      .then(loadOperands)
      .then(zapWillFields)
      .expect((invSafe and (s.runnable == 1)))

  run redTeamDoubleRetireWillKilledTest =
    init
      .then(reserveExternal)
      .then(commitWill)
      .then(buggy_double_retire_will)
      .expect(not(invSafe))

  run redTeamPrematureDrainCertKilledTest =
    init
      .then(reserveExternal)
      .then(commitWill)
      .then(buggy_issue_drain_cert_with_live_will)
      .expect(not(invSafe))
}
