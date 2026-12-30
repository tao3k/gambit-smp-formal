// Auto-generated via LeanPoo.Quint.Loader (common/lean/QuintSystemsExtensions.lean)

module concurrent_lfq_wsdeque_table_ext {
  import concurrent_lfq_wsdeque_table_smp.* from "./concurrent_lfq_wsdeque_table_smp"

  action stepNeg_ct_early_state_swing = any { step, buggy_ct_early_state_swing }
  action stepNeg_ct_stale_helper_overwrite = any { step, buggy_ct_stale_helper_overwrite }
  action stepNeg_lfq_clear_before_claim = any { step, buggy_lfq_clear_before_claim }
  action stepNeg_table_count_drift = any { step, buggy_table_count_drift }
  action stepNeg_lfq_livelock = any { step, buggyLfqLivelock }

  action buggy_ct_early_state_swing: bool = all {
    ct_old_frozen,
    (ct_new_lo == -1),
    ct_state_swung' = true,
    seg0_h' = seg0_h, seg0_t' = seg0_t, seg0_next_linked' = seg0_next_linked, seg1_items' = seg1_items, lfq_livelocked' = lfq_livelocked, ws_top' = ws_top,
    ws_bot' = ws_bot, ws_slot0' = ws_slot0, ws_slot1' = ws_slot1, thief_saw_cleared' = thief_saw_cleared, table_keys' = table_keys, raw_count' = raw_count,
    pending_inc' = pending_inc, pending_dec' = pending_dec, observed_neg_size' = observed_neg_size, invalid_accepted' = invalid_accepted, lfq_slot_val' = lfq_slot_val, lfq_slot_claimed' = lfq_slot_claimed,
    lfq_deq_val' = lfq_deq_val, ct_old_frozen' = ct_old_frozen, ct_fwd_lo' = ct_fwd_lo, ct_new_lo' = ct_new_lo, ct_post_writes' = ct_post_writes,
  }

  action buggy_ct_stale_helper_overwrite: bool = all {
    ct_old_frozen,
    (ct_post_writes > 0),
    ct_new_lo' = ct_fwd_lo,
    seg0_h' = seg0_h, seg0_t' = seg0_t, seg0_next_linked' = seg0_next_linked, seg1_items' = seg1_items, lfq_livelocked' = lfq_livelocked, ws_top' = ws_top,
    ws_bot' = ws_bot, ws_slot0' = ws_slot0, ws_slot1' = ws_slot1, thief_saw_cleared' = thief_saw_cleared, table_keys' = table_keys, raw_count' = raw_count,
    pending_inc' = pending_inc, pending_dec' = pending_dec, observed_neg_size' = observed_neg_size, invalid_accepted' = invalid_accepted, lfq_slot_val' = lfq_slot_val, lfq_slot_claimed' = lfq_slot_claimed,
    lfq_deq_val' = lfq_deq_val, ct_old_frozen' = ct_old_frozen, ct_fwd_lo' = ct_fwd_lo, ct_post_writes' = ct_post_writes, ct_state_swung' = ct_state_swung,
  }

  action buggy_lfq_clear_before_claim: bool = all {
    (lfq_slot_val == 1),
    not(lfq_slot_claimed),
    lfq_slot_val' = 0,
    lfq_slot_claimed' = true,
    lfq_deq_val' = 0,
    seg0_h' = seg0_h, seg0_t' = seg0_t, seg0_next_linked' = seg0_next_linked, seg1_items' = seg1_items, lfq_livelocked' = lfq_livelocked, ws_top' = ws_top,
    ws_bot' = ws_bot, ws_slot0' = ws_slot0, ws_slot1' = ws_slot1, thief_saw_cleared' = thief_saw_cleared, table_keys' = table_keys, raw_count' = raw_count,
    pending_inc' = pending_inc, pending_dec' = pending_dec, observed_neg_size' = observed_neg_size, invalid_accepted' = invalid_accepted, ct_old_frozen' = ct_old_frozen, ct_fwd_lo' = ct_fwd_lo,
    ct_new_lo' = ct_new_lo, ct_post_writes' = ct_post_writes, ct_state_swung' = ct_state_swung,
  }

  action buggy_table_count_drift: bool = all {
    (table_keys > 0),
    raw_count' = (raw_count - 2),
    seg0_h' = seg0_h, seg0_t' = seg0_t, seg0_next_linked' = seg0_next_linked, seg1_items' = seg1_items, lfq_livelocked' = lfq_livelocked, ws_top' = ws_top,
    ws_bot' = ws_bot, ws_slot0' = ws_slot0, ws_slot1' = ws_slot1, thief_saw_cleared' = thief_saw_cleared, table_keys' = table_keys, pending_inc' = pending_inc,
    pending_dec' = pending_dec, observed_neg_size' = observed_neg_size, invalid_accepted' = invalid_accepted, lfq_slot_val' = lfq_slot_val, lfq_slot_claimed' = lfq_slot_claimed, lfq_deq_val' = lfq_deq_val,
    ct_old_frozen' = ct_old_frozen, ct_fwd_lo' = ct_fwd_lo, ct_new_lo' = ct_new_lo, ct_post_writes' = ct_post_writes, ct_state_swung' = ct_state_swung,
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
      .then(lfqPublishFlatSlot)
      .then(lfqConsumeFlatSlot)
      .then(wsThiefSteal)
      .then(ctInsertCas)
      .then(ctFlushInc)
      .then(ctReadSize)
      .then(ctFreezeBucket)
      .then(ctHelperPublishLo)
      .then(ctPostResizeWriteLo)
      .then(ctHelperPublishLo)
      .then(ctSwingState)
      .expect(safety)

  run redTeamCtEarlyStateSwingKilledTest =
    init
      .then(ctFreezeBucket)
      .then(buggy_ct_early_state_swing)
      .expect(not(safety))

  run redTeamCtStaleHelperOverwriteKilledTest =
    init
      .then(ctInsertCas)
      .then(ctFreezeBucket)
      .then(ctHelperPublishLo)
      .then(ctPostResizeWriteLo)
      .then(buggy_ct_stale_helper_overwrite)
      .expect(not(safety))

  run redTeamLfqClearBeforeClaimKilledTest =
    init
      .then(lfqPublishFlatSlot)
      .then(buggy_lfq_clear_before_claim)
      .expect(not(safety))

  run redTeamTableCountDriftKilledTest =
    init
      .then(ctInsertCas)
      .then(ctFlushInc)
      .then(buggy_table_count_drift)
      .expect(not(safety))
}
