// Auto-generated via LeanPoo.Quint.Loader (common/lean/QuintSrfi226AndWeakExtensions.lean)

module srfi226_zero_clone_rebind_ext {
  import srfi226_zero_clone_rebind_and_sparse_osc_clear.* from "./srfi226_zero_clone_rebind_and_sparse_osc_clear"

  action stepNeg_omit_satb_barrier_on_clear = any { step, buggy_omit_satb_barrier_on_clear }
  action stepNeg_skip_sparse_slot_clear = any { step, buggy_skip_sparse_slot_clear }

  action buggy_omit_satb_barrier_on_clear: bool = all {
    (cellState == 0),
    cellState' = 1,
    slotSubK' = 0,
    slotPrefix' = 0,
    slotMarks' = 0,
    slotHandlers' = 0,
    slotDelta' = 0,
    satbMissed' = true,
    origScope' = origScope, outerScope' = outerScope, curEh' = curEh, subEh' = subEh, fastTarget' = fastTarget, fullTarget' = fullTarget,
    satbActive' = satbActive,
  }

  action buggy_skip_sparse_slot_clear: bool = all {
    (cellState == 0),
    cellState' = 1,
    origScope' = origScope, outerScope' = outerScope, curEh' = curEh, subEh' = subEh, fastTarget' = fastTarget, fullTarget' = fullTarget,
    slotSubK' = slotSubK, slotPrefix' = slotPrefix, slotMarks' = slotMarks, slotHandlers' = slotHandlers, slotDelta' = slotDelta, satbActive' = satbActive,
    satbMissed' = satbMissed,
  }

  run zeroCloneRebindAndSparseClearLifecycleTest =
    init
      .then(testTopPromptRebind)
      .then(testNestedPromptRebind)
      .then(captureFreshCell)
      .then(consumeAndSparseClear)
      .then(captureFreshCell)
      .then(promoteCell)
      .expect((AllInvariants and (cellState == 2)))

  run redTeamMissedSatbBarrierOnSparseClearKilledTest =
    init
      .then(captureFreshCell)
      .then(buggy_omit_satb_barrier_on_clear)
      .expect(not(AllInvariants))

  run redTeamConsumedCellRetainsPinnedSubKKilledTest =
    init
      .then(captureFreshCell)
      .then(buggy_skip_sparse_slot_clear)
      .expect(not(AllInvariants))
}
