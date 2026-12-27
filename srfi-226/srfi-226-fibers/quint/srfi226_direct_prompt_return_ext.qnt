// Auto-generated via LeanPoo.Quint.Loader (common/lean/QuintSrfi226AndWeakExtensions.lean)

module srfi226_direct_prompt_return_ext {
  import srfi226_direct_prompt_return_call_in_fast_and_inline_frame.* from "./srfi226_direct_prompt_return_call_in_fast_and_inline_frame"

  action stepNeg_burn_cell_on_reject = any { step, buggy_burn_cell_on_reject }
  action stepNeg_clear_promoted_subk = any { step, buggy_clear_promoted_subk }

  action buggy_burn_cell_on_reject: bool = all {
    (cellState == 0),
    cellState' = 1,
    lastRejected' = true,
    burnedOnReject' = true,
    cellKind' = cellKind, cellHasSubK' = cellHasSubK, cellTag' = cellTag, cellHasBarrier' = cellHasBarrier, promptActiveTag' = promptActiveTag, curBarrier' = curBarrier,
    curDw' = curDw, subDw' = subDw, clearedPromoted' = clearedPromoted, dwCommittedEarly' = dwCommittedEarly, retArityIn' = retArityIn, retArityOut' = retArityOut,
    inlineFrameTypeMatch' = inlineFrameTypeMatch, inlineFrameSlotsMatch' = inlineFrameSlotsMatch,
  }

  action buggy_clear_promoted_subk: bool = all {
    (cellState == 2),
    cellHasSubK' = false,
    clearedPromoted' = true,
    cellState' = cellState, cellKind' = cellKind, cellTag' = cellTag, cellHasBarrier' = cellHasBarrier, promptActiveTag' = promptActiveTag, curBarrier' = curBarrier,
    curDw' = curDw, subDw' = subDw, lastRejected' = lastRejected, burnedOnReject' = burnedOnReject, dwCommittedEarly' = dwCommittedEarly, retArityIn' = retArityIn,
    retArityOut' = retArityOut, inlineFrameTypeMatch' = inlineFrameTypeMatch, inlineFrameSlotsMatch' = inlineFrameSlotsMatch,
  }

  run directPromptReturnAndCallInLifecycleTest =
    init
      .then(directPromptReturnAndInlineFrame)
      .then(promote)
      .then(returnToOneShot)
      .then(callInOneShot)
      .expect((AllInvariants and (cellState == 2)))

  run redTeamBurnOnRejectKilledTest =
    init
      .then(buggy_burn_cell_on_reject)
      .expect(not(AllInvariants))

  run redTeamClearPromotedSubKKilledTest =
    init
      .then(promote)
      .then(buggy_clear_promoted_subk)
      .expect(not(AllInvariants))
}
