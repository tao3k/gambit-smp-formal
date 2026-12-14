// Waiter-Bit-in-Cursor & Fence-Amortized Batch Vyukov Ring
//
// Models:
//   - ch.tail packs (tail_pos, rx_wait_bit, closed_bit) in ONE atomic word
//   - ch.head packs (head_pos, tx_wait_bit) in ONE atomic word
//   - Uncontended single/batch push & pop pay ZERO seq_cst fences and ZERO
//     touches of rxf/rxw/txf/txw cache lines when wait bit == 0
//   - Receiver park sets rx_wait_bit via CAS(tail) when tail_pos == head_pos
//     (or reuses rx_wait_bit == 1 after seq_cst rxf install)
//   - Waker clears rx_wait_bit under lock ONLY followed by Dekker re-check of rxf
//   - Symmetric protocol for tx_wait_bit in ch.head

module fiber_channel_waiter_bit_smp {
  val CAP: int = 2
  val MAX_ITEMS: int = 4

  // Ring state
  var tail_pos: int
  var rx_wait: bool
  var closed: bool

  var head_pos: int
  var tx_wait: bool

  var committed_items: int   // items committed via seq[] release
  var in_flight_push: int    // slots claimed by CAS(tail) not yet committed
  var in_flight_pop: int     // slots claimed by CAS(head) not yet released

  // Fast-slot waiters
  var rxf_parked: bool
  var rxf_woken: bool
  var txf_parked: bool
  var txf_woken: bool

  // Producer / consumer progress & pending wakes
  var pending_rx_wakes: int
  var pending_tx_wakes: int
  var produced: int
  var consumed: int

  // 2-step receiver parker state (models interleaving between install_rxf and tail check)
  // 0=idle, 1=installed_rxf, 2=parked
  var rx_pc: int
  // 2-step waker clear-bit state
  // 0=idle, 1=cleared_bit_before_recheck
  var clear_pc: int

  action init = all {
    tail_pos' = 0,
    rx_wait' = false,
    closed' = false,
    head_pos' = 0,
    tx_wait' = false,
    committed_items' = 0,
    in_flight_push' = 0,
    in_flight_pop' = 0,
    rxf_parked' = false,
    rxf_woken' = false,
    txf_parked' = false,
    txf_woken' = false,
    pending_rx_wakes' = 0,
    pending_tx_wakes' = 0,
    produced' = 0,
    consumed' = 0,
    rx_pc' = 0,
    clear_pc' = 0,
  }

  // Producer batch claim (k in 1..2): single CAS on tail word (NO seq_cst!)
  action producer_claim_batch(k: int): bool = all {
    not(closed),
    k >= 1,
    k <= CAP,
    produced + k <= MAX_ITEMS,
    (tail_pos - head_pos) + k <= CAP,
    tail_pos' = tail_pos + k,
    in_flight_push' = in_flight_push + k,
    produced' = produced + k,
    // Single CAS on tail automatically observes rx_wait!
    pending_rx_wakes' = if (rx_wait) pending_rx_wakes + 1 else pending_rx_wakes,
    rx_wait' = rx_wait,
    closed' = closed,
    head_pos' = head_pos,
    tx_wait' = tx_wait,
    committed_items' = committed_items,
    in_flight_pop' = in_flight_pop,
    rxf_parked' = rxf_parked,
    rxf_woken' = rxf_woken,
    txf_parked' = txf_parked,
    txf_woken' = txf_woken,
    pending_tx_wakes' = pending_tx_wakes,
    consumed' = consumed,
    rx_pc' = rx_pc,
    clear_pc' = clear_pc,
  }

  // Producer fence-amortized release commit of in-flight slots
  action producer_commit = all {
    in_flight_push > 0,
    committed_items' = committed_items + in_flight_push,
    in_flight_push' = 0,
    tail_pos' = tail_pos,
    rx_wait' = rx_wait,
    closed' = closed,
    head_pos' = head_pos,
    tx_wait' = tx_wait,
    in_flight_pop' = in_flight_pop,
    rxf_parked' = rxf_parked,
    rxf_woken' = rxf_woken,
    txf_parked' = txf_parked,
    txf_woken' = txf_woken,
    pending_rx_wakes' = pending_rx_wakes,
    pending_tx_wakes' = pending_tx_wakes,
    produced' = produced,
    consumed' = consumed,
    rx_pc' = rx_pc,
    clear_pc' = clear_pc,
  }

  // Producer direct handoff when rx_wait == true && rxf_parked && ring empty
  action producer_direct_handoff = all {
    not(closed),
    produced < MAX_ITEMS,
    rx_wait,
    rxf_parked,
    tail_pos == head_pos,
    in_flight_push == 0,
    produced' = produced + 1,
    consumed' = consumed + 1,
    rxf_parked' = false,
    rxf_woken' = true,
    rx_pc' = 0,
    tail_pos' = tail_pos,
    rx_wait' = rx_wait,
    closed' = closed,
    head_pos' = head_pos,
    tx_wait' = tx_wait,
    committed_items' = committed_items,
    in_flight_push' = in_flight_push,
    in_flight_pop' = in_flight_pop,
    txf_parked' = txf_parked,
    txf_woken' = txf_woken,
    pending_rx_wakes' = pending_rx_wakes,
    pending_tx_wakes' = pending_tx_wakes,
    clear_pc' = clear_pc,
  }

  // Consumer batch pop (k in 1..committed_items): single CAS on head word
  action consumer_pop_batch(k: int): bool = all {
    k >= 1,
    k <= committed_items,
    head_pos' = head_pos + k,
    committed_items' = committed_items - k,
    consumed' = consumed + k,
    // Single CAS on head automatically observes tx_wait!
    pending_tx_wakes' = if (tx_wait) pending_tx_wakes + 1 else pending_tx_wakes,
    tail_pos' = tail_pos,
    rx_wait' = rx_wait,
    closed' = closed,
    tx_wait' = tx_wait,
    in_flight_push' = in_flight_push,
    in_flight_pop' = in_flight_pop,
    rxf_parked' = rxf_parked,
    rxf_woken' = rxf_woken,
    txf_parked' = txf_parked,
    txf_woken' = txf_woken,
    pending_rx_wakes' = pending_rx_wakes,
    produced' = produced,
    rx_pc' = rx_pc,
    clear_pc' = clear_pc,
  }

  // Receiver park step 1: CAS(rxf, null, fk)
  action receiver_park_install = all {
    rx_pc == 0,
    not(rxf_parked),
    not(closed),
    committed_items == 0,
    rxf_parked' = true,
    rxf_woken' = false,
    rx_pc' = 1,
    tail_pos' = tail_pos,
    rx_wait' = rx_wait,
    closed' = closed,
    head_pos' = head_pos,
    tx_wait' = tx_wait,
    committed_items' = committed_items,
    in_flight_push' = in_flight_push,
    in_flight_pop' = in_flight_pop,
    txf_parked' = txf_parked,
    txf_woken' = txf_woken,
    pending_rx_wakes' = pending_rx_wakes,
    pending_tx_wakes' = pending_tx_wakes,
    produced' = produced,
    consumed' = consumed,
    clear_pc' = clear_pc,
  }

  // Receiver park step 2: inspect/CAS(tail) to publish rx_wait = true
  action receiver_park_check_tail = all {
    rx_pc == 1,
    if (not(closed) and tail_pos == head_pos) all {
      // Either rx_wait was already true (reuse!) or CAS sets rx_wait = true
      rx_wait' = true,
      rx_pc' = 2,
      rxf_parked' = rxf_parked,
      rxf_woken' = rxf_woken,
    } else all {
      // Race detected (item claimed or closed): cancel rxf via exchange!
      rx_wait' = rx_wait,
      rx_pc' = 0,
      rxf_parked' = false,
      rxf_woken' = true,
    },
    tail_pos' = tail_pos,
    closed' = closed,
    head_pos' = head_pos,
    tx_wait' = tx_wait,
    committed_items' = committed_items,
    in_flight_push' = in_flight_push,
    in_flight_pop' = in_flight_pop,
    txf_parked' = txf_parked,
    txf_woken' = txf_woken,
    pending_rx_wakes' = pending_rx_wakes,
    pending_tx_wakes' = pending_tx_wakes,
    produced' = produced,
    consumed' = consumed,
    clear_pc' = clear_pc,
  }

  // Waker wakes parked receiver (or enters 2-step Dekker clear of rx_wait)
  action wake_rx_step1 = all {
    pending_rx_wakes > 0,
    clear_pc == 0,
    if (rxf_parked) all {
      rxf_parked' = false,
      rxf_woken' = true,
      rx_pc' = 0,
      pending_rx_wakes' = pending_rx_wakes - 1,
      rx_wait' = rx_wait,
      clear_pc' = 0,
    } else all {
      // No waiter visible: clear rx_wait then Dekker re-check rxf in step 2
      rxf_parked' = rxf_parked,
      rxf_woken' = rxf_woken,
      rx_pc' = rx_pc,
      pending_rx_wakes' = pending_rx_wakes - 1,
      rx_wait' = false,
      clear_pc' = 1,
    },
    tail_pos' = tail_pos,
    closed' = closed,
    head_pos' = head_pos,
    tx_wait' = tx_wait,
    committed_items' = committed_items,
    in_flight_push' = in_flight_push,
    in_flight_pop' = in_flight_pop,
    txf_parked' = txf_parked,
    txf_woken' = txf_woken,
    pending_tx_wakes' = pending_tx_wakes,
    produced' = produced,
    consumed' = consumed,
  }

  // Waker Dekker re-check after clearing rx_wait: if rxf_parked appeared, restore rx_wait & wake
  action wake_rx_clear_recheck = all {
    clear_pc == 1,
    clear_pc' = 0,
    if (rxf_parked) all {
      rxf_parked' = false,
      rxf_woken' = true,
      rx_pc' = 0,
      rx_wait' = true,
    } else all {
      rxf_parked' = rxf_parked,
      rxf_woken' = rxf_woken,
      rx_pc' = rx_pc,
      rx_wait' = rx_wait,
    },
    tail_pos' = tail_pos,
    closed' = closed,
    head_pos' = head_pos,
    tx_wait' = tx_wait,
    committed_items' = committed_items,
    in_flight_push' = in_flight_push,
    in_flight_pop' = in_flight_pop,
    txf_parked' = txf_parked,
    txf_woken' = txf_woken,
    pending_rx_wakes' = pending_rx_wakes,
    pending_tx_wakes' = pending_tx_wakes,
    produced' = produced,
    consumed' = consumed,
  }

  // Sender park when ring full: sets tx_wait in head word
  action sender_park = all {
    not(txf_parked),
    not(closed),
    (tail_pos - head_pos) == CAP,
    txf_parked' = true,
    txf_woken' = false,
    tx_wait' = true,
    tail_pos' = tail_pos,
    rx_wait' = rx_wait,
    closed' = closed,
    head_pos' = head_pos,
    committed_items' = committed_items,
    in_flight_push' = in_flight_push,
    in_flight_pop' = in_flight_pop,
    rxf_parked' = rxf_parked,
    rxf_woken' = rxf_woken,
    pending_rx_wakes' = pending_rx_wakes,
    pending_tx_wakes' = pending_tx_wakes,
    produced' = produced,
    consumed' = consumed,
    rx_pc' = rx_pc,
    clear_pc' = clear_pc,
  }

  action wake_tx = all {
    pending_tx_wakes > 0,
    pending_tx_wakes' = pending_tx_wakes - 1,
    if (txf_parked) all {
      txf_parked' = false,
      txf_woken' = true,
      tx_wait' = tx_wait,
    } else all {
      txf_parked' = txf_parked,
      txf_woken' = txf_woken,
      tx_wait' = false,
    },
    tail_pos' = tail_pos,
    rx_wait' = rx_wait,
    closed' = closed,
    head_pos' = head_pos,
    committed_items' = committed_items,
    in_flight_push' = in_flight_push,
    in_flight_pop' = in_flight_pop,
    rxf_parked' = rxf_parked,
    rxf_woken' = rxf_woken,
    pending_rx_wakes' = pending_rx_wakes,
    produced' = produced,
    consumed' = consumed,
    rx_pc' = rx_pc,
    clear_pc' = clear_pc,
  }

  // Linearizable channel close: seals closed bit and wakes all parked peers
  action channel_close = all {
    not(closed),
    closed' = true,
    rxf_parked' = false,
    rxf_woken' = if (rxf_parked) true else rxf_woken,
    rx_pc' = 0,
    txf_parked' = false,
    txf_woken' = if (txf_parked) true else txf_woken,
    tail_pos' = tail_pos,
    rx_wait' = rx_wait,
    head_pos' = head_pos,
    tx_wait' = tx_wait,
    committed_items' = committed_items,
    in_flight_push' = in_flight_push,
    in_flight_pop' = in_flight_pop,
    pending_rx_wakes' = pending_rx_wakes,
    pending_tx_wakes' = pending_tx_wakes,
    produced' = produced,
    consumed' = consumed,
    clear_pc' = clear_pc,
  }

  action step = any {
    producer_claim_batch(1),
    producer_claim_batch(2),
    producer_commit,
    producer_direct_handoff,
    consumer_pop_batch(1),
    consumer_pop_batch(2),
    receiver_park_install,
    receiver_park_check_tail,
    wake_rx_step1,
    wake_rx_clear_recheck,
    sender_park,
    wake_tx,
    channel_close,
  }

  // Invariant 1: Exact item conservation across ring + in-flight + direct handoff
  val inv_item_conservation =
    produced == consumed + committed_items + in_flight_push

  // Invariant 2: Bounded ring capacity never exceeded
  val inv_ring_bounds =
    tail_pos >= head_pos and (tail_pos - head_pos) <= CAP and
    (tail_pos - head_pos) == committed_items + in_flight_push

  // Invariant 3: Zero lost receiver wakeup (a fully parked receiver NEVER has rx_wait==false
  // without a pending clear recheck, and NEVER sits stranded with items available & 0 wakes)
  val inv_no_lost_rx_wake =
    ((rx_pc == 2 and rxf_parked) implies (rx_wait or clear_pc == 1)) and
    ((rx_pc == 2 and rxf_parked and tail_pos > head_pos) implies
      (pending_rx_wakes > 0 or clear_pc == 1))

  // Invariant 4: Zero lost sender wakeup
  val inv_no_lost_tx_wake =
    (txf_parked implies tx_wait) and
    ((txf_parked and (tail_pos - head_pos) < CAP) implies pending_tx_wakes > 0)

  // Invariant 5: Closed channel never strands parked peers
  val inv_closed_no_strand =
    closed implies (not(rxf_parked) and not(txf_parked))

  val inv_all =
    inv_item_conservation and inv_ring_bounds and
    inv_no_lost_rx_wake and inv_no_lost_tx_wake and inv_closed_no_strand

  run batchUncontendedZeroWaitersTest =
    init.then(producer_claim_batch(2)).then(producer_commit)
        .then(consumer_pop_batch(2)).expect(inv_all and consumed == 2 and not(rx_wait) and not(tx_wait))

  run directHandoffPingpongTest =
    init.then(receiver_park_install).then(receiver_park_check_tail)
        .then(producer_direct_handoff)
        .expect(inv_all and consumed == 1 and rxf_woken and rx_wait)

  run clearBitDekkerRaceTest =
    init.then(receiver_park_install).then(receiver_park_check_tail)
        .then(producer_direct_handoff)
        .then(producer_claim_batch(1))
        .then(wake_rx_step1)
        .then(receiver_park_install)
        .then(wake_rx_clear_recheck)
        .expect(inv_all and rxf_woken)

  run senderParkAndBatchWakeTest =
    init.then(producer_claim_batch(2)).then(producer_commit)
        .then(sender_park)
        .then(consumer_pop_batch(2))
        .then(wake_tx)
        .expect(inv_all and txf_woken and consumed == 2)

  run closeDrainsAndWakesTest =
    init.then(producer_claim_batch(1)).then(producer_commit)
        .then(channel_close)
        .then(consumer_pop_batch(1))
        .expect(inv_all and closed and consumed == 1)
}
