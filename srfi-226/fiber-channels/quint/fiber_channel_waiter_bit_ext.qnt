// Auto-generated via LeanPoo.Quint.Loader (common/lean/QuintConcurrencyExtensions.lean)

module fiber_channel_waiter_bit_ext {
  import fiber_channel_waiter_bit_smp.* from "./fiber_channel_waiter_bit"

  action stepNeg_clear_rx_wait_without_recheck = any { step, buggy_clear_rx_wait_without_recheck }

  action buggy_clear_rx_wait_without_recheck: bool = all {
    rxf_parked,
    rx_wait,
    rx_wait' = false,
    tail_pos' = tail_pos, closed' = closed, head_pos' = head_pos, tx_wait' = tx_wait, committed_items' = committed_items, in_flight_push' = in_flight_push,
    in_flight_pop' = in_flight_pop, rxf_parked' = rxf_parked, rxf_woken' = rxf_woken, txf_parked' = txf_parked, txf_woken' = txf_woken, pending_rx_wakes' = pending_rx_wakes,
    pending_tx_wakes' = pending_tx_wakes, produced' = produced, consumed' = consumed, rx_pc' = rx_pc, clear_pc' = clear_pc,
  }

  run batchFillParkDrainCloseTest =
    init
      .then(producer_claim_batch(2))
      .then(producer_commit)
      .then(sender_park)
      .then(consumer_pop_batch(2))
      .then(wake_tx)
      .then(channel_close)
      .expect((inv_all and (closed and (consumed == 2))))

  run redTeamSkipDekkerRecheckKilledTest =
    init
      .then(receiver_park_install)
      .then(receiver_park_check_tail)
      .then(buggy_clear_rx_wait_without_recheck)
      .expect(not(inv_all))
}
