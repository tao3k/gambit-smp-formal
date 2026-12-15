// Auto-generated via LeanPoo.Quint.Loader (common/lean/QuintConcurrencyExtensions.lean)

module vyukov_mpmc_channel_ext {
  import vyukov_mpmc_channel_and_fk_pool_smp.* from "./vyukov_mpmc_channel_and_fk_pool"

  action stepNeg_nursery_done_without_after = any { step, buggy_nursery_done_without_after }
  action stepNeg_park_recv_without_recheck = any { step, buggy_park_recv_without_recheck }

  action buggy_nursery_done_without_after: bool = all {
    (childPhase == 1),
    not(afterRan),
    nurseryActive' = 1,
    rTail' = rTail, rHead' = rHead, seq0' = seq0, seq1' = seq1, buf0' = buf0, buf1' = buf1,
    waitLock' = waitLock, recvWaiters' = recvWaiters, sendWaiters' = sendWaiters, parkedSendMsg' = parkedSendMsg, parkedRecvFk' = parkedRecvFk, parkedSendFk' = parkedSendFk,
    prodPhase' = prodPhase, nextSendId' = nextSendId, consPhase' = consPhase, consGotMsg' = consGotMsg, nextRecvExpected' = nextRecvExpected, totalReceived' = totalReceived,
    fkState' = fkState, fkHasRawK' = fkHasRawK, childPhase' = childPhase, afterRan' = afterRan,
  }

  action buggy_park_recv_without_recheck: bool = all {
    (prodPhase == 0),
    (rTail > rHead),
    recvWaiters' = (recvWaiters + 1),
    rTail' = rTail, rHead' = rHead, seq0' = seq0, seq1' = seq1, buf0' = buf0, buf1' = buf1,
    waitLock' = waitLock, sendWaiters' = sendWaiters, parkedSendMsg' = parkedSendMsg, parkedRecvFk' = parkedRecvFk, parkedSendFk' = parkedSendFk, prodPhase' = prodPhase,
    nextSendId' = nextSendId, consPhase' = consPhase, consGotMsg' = consGotMsg, nextRecvExpected' = nextRecvExpected, totalReceived' = totalReceived, fkState' = fkState,
    fkHasRawK' = fkHasRawK, childPhase' = childPhase, nurseryActive' = nurseryActive, afterRan' = afterRan,
  }

  run pushPopAndNurseryUnwindTest =
    init
      .then(prod_vyukov_push)
      .then(prod_check_no_waiters)
      .then(cons_vyukov_pop)
      .then(cons_check_no_senders)
      .then(nursery_child_raise)
      .then(nursery_graft_runs_after)
      .then(nursery_abort_marks_done)
      .expect((inv_all and (afterRan and (totalReceived == 1))))

  run redTeamNurseryUnwindSkipKilledTest =
    init
      .then(nursery_child_raise)
      .then(buggy_nursery_done_without_after)
      .expect(not(inv_all))

  run redTeamLostWakeupKilledTest =
    init
      .then(prod_vyukov_push)
      .then(prod_check_no_waiters)
      .then(buggy_park_recv_without_recheck)
      .expect(not(inv_all))
}
