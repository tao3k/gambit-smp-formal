// Auto-generated via LeanPoo.Quint.Loader (common/lean/QuintSrfi226AndWeakExtensions.lean)

module srfi226_oneshot_inspect_ext {
  import srfi226_oneshot_i6_atomic_inspect_and_satb_reclaim_smp.* from "./srfi226_oneshot_atomic_inspect_and_satb_reclaim"

  action stepNeg_clear_promoted_marks = any { step, buggy_clear_promoted_marks }
  action stepNeg_promote_after_consume = any { step, buggy_promote_after_consume }
  action stepNeg_double_consume_oneshot = any { step, buggy_double_consume_oneshot }

  action buggy_clear_promoted_marks: bool = all {
    (state == 2),
    marksLive' = false,
    state' = state, isComposable' = isComposable, prefixLive' = prefixLive, clearStage' = clearStage, winners' = winners, promoteWins' = promoteWins,
    errorContAttached' = errorContAttached, obsPc' = obsPc, obsSt1' = obsSt1, obsMarks' = obsMarks, obsPrefix' = obsPrefix, tornReadObserved' = tornReadObserved,
    satbActive' = satbActive, pfMature' = pfMature, pfEscapeKLive' = pfEscapeKLive, satbMissed' = satbMissed, danglingDirtyCardPf' = danglingDirtyCardPf, lostDeclinedEscapeK' = lostDeclinedEscapeK,
  }

  action buggy_promote_after_consume: bool = all {
    (winners == 1),
    promoteWins' = (promoteWins + 1),
    state' = state, isComposable' = isComposable, marksLive' = marksLive, prefixLive' = prefixLive, clearStage' = clearStage, winners' = winners,
    errorContAttached' = errorContAttached, obsPc' = obsPc, obsSt1' = obsSt1, obsMarks' = obsMarks, obsPrefix' = obsPrefix, tornReadObserved' = tornReadObserved,
    satbActive' = satbActive, pfMature' = pfMature, pfEscapeKLive' = pfEscapeKLive, satbMissed' = satbMissed, danglingDirtyCardPf' = danglingDirtyCardPf, lostDeclinedEscapeK' = lostDeclinedEscapeK,
  }

  action buggy_double_consume_oneshot: bool = all {
    (winners == 1),
    winners' = (winners + 1),
    state' = state, isComposable' = isComposable, marksLive' = marksLive, prefixLive' = prefixLive, clearStage' = clearStage, promoteWins' = promoteWins,
    errorContAttached' = errorContAttached, obsPc' = obsPc, obsSt1' = obsSt1, obsMarks' = obsMarks, obsPrefix' = obsPrefix, tornReadObserved' = tornReadObserved,
    satbActive' = satbActive, pfMature' = pfMature, pfEscapeKLive' = pfEscapeKLive, satbMissed' = satbMissed, danglingDirtyCardPf' = danglingDirtyCardPf, lostDeclinedEscapeK' = lostDeclinedEscapeK,
  }

  run consumeClearInspectAndReclaimTest =
    init
      .then(consumeCommit)
      .then(clearPrefixStep)
      .then(clearMarksStep)
      .then(invokeConsumed)
      .then(pfReclaimSuccess)
      .expect((allInvariants and (winners == 1)))

  run redTeamClearPromotedMarksKilledTest =
    init
      .then(promoteCommit)
      .then(buggy_clear_promoted_marks)
      .expect(not(allInvariants))

  run redTeamPromoteAfterConsumeKilledTest =
    init
      .then(consumeCommit)
      .then(buggy_promote_after_consume)
      .expect(not(allInvariants))

  run redTeamDoubleConsumeKilledTest =
    init
      .then(consumeCommit)
      .then(buggy_double_consume_oneshot)
      .expect(not(allInvariants))
}
