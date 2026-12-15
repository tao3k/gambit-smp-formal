// Auto-generated via LeanPoo.Quint.Loader (common/lean/QuintSystemsExtensions.lean)

module concurrent_lfq_wsdeque_table_ext {
  import concurrent_lfq_wsdeque_table_smp.* from "./concurrent_lfq_wsdeque_table_smp"

  action stepNeg_table_count_drift = any { step, buggy_table_count_drift }
  action stepNeg_lfq_livelock = any { step, buggyLfqLivelock }

  action buggy_table_count_drift: bool = all {
    (table_keys > 0),
    raw_count' = (raw_count - 2),
    seg0_h' = seg0_h, seg0_t' = seg0_t, seg0_next_linked' = seg0_next_linked, seg1_items' = seg1_items, lfq_livelocked' = lfq_livelocked, ws_top' = ws_top,
    ws_bot' = ws_bot, ws_slot0' = ws_slot0, ws_slot1' = ws_slot1, thief_saw_cleared' = thief_saw_cleared, table_keys' = table_keys, pending_inc' = pending_inc,
    pending_dec' = pending_dec, observed_neg_size' = observed_neg_size, invalid_accepted' = invalid_accepted,
  }

  run redTeamLfqLivelockKilledTest =
    init
      .then(lfqProducerClaimsOverflow)
      .then(buggyLfqLivelock)
      .expect(not(safety))

  run safeLfqWsDequeTableInterleavingTest =
    init
      .then(lfqProducerClaimsOverflow)
      .then(lfqProducerLinksAndEnq)
      .then(wsThiefSteal)
      .then(ctInsertCas)
      .then(ctFlushInc)
      .then(ctReadSize)
      .expect(safety)

  run redTeamTableCountDriftKilledTest =
    init
      .then(ctInsertCas)
      .then(ctFlushInc)
      .then(buggy_table_count_drift)
      .expect(not(safety))
}
