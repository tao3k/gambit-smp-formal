// Stage M25 (Phase C78): Zero-seq[] Cached-Index SPSC Channel & Bounded Ticker
//
// Models:
//   - SPSC ring with producer-private `cached_head` (word 1 of tail line) and
//     consumer-private `cached_tail` (word 1 of head line), ZERO seq[] array
//   - Payload written to buf[pos % cap] BEFORE release-CAS on tail (no in-flight window!)
//   - Single-item & batch SPSC push/pop preserving rx_wait (bit 1 of tail),
//     closed (bit 0 of tail), and tx_wait (bit 0 of head)
//   - Non-accumulating bounded cap=1 fiber-ticker with idempotent stop

module fiber_spsc_channel_and_ticker_smp {
  val CAP: int = 2
  val MAX_ITEMS: int = 5

  // SPSC channel state
  var tail_pos: int
  var cached_head: int
  var rx_wait: bool
  var closed: bool

  var head_pos: int
  var cached_tail: int
  var tx_wait: bool

  var buf0: int
  var buf1: int
  var produced: int
  var consumed: int
  var rxf_parked: bool
  var txf_parked: bool
  var pending_rx_wakes: int
  var pending_tx_wakes: int

  // Bounded non-accumulating fiber-ticker (cap=1)
  var ticker_stopped: bool
  var ticker_queued: int

  action init = all {
    tail_pos' = 0,
    cached_head' = 0,
    rx_wait' = false,
    closed' = false,
    head_pos' = 0,
    cached_tail' = 0,
    tx_wait' = false,
    buf0' = -1,
    buf1' = -1,
    produced' = 0,
    consumed' = 0,
    rxf_parked' = false,
    txf_parked' = false,
    pending_rx_wakes' = 0,
    pending_tx_wakes' = 0,
    ticker_stopped' = false,
    ticker_queued' = 0,
  }

  // Producer refreshes cached_head from head_pos (acquire load)
  action spsc_refresh_cached_head = all {
    cached_head < head_pos,
    cached_head' = head_pos,
    tail_pos' = tail_pos,
    rx_wait' = rx_wait,
    closed' = closed,
    head_pos' = head_pos,
    cached_tail' = cached_tail,
    tx_wait' = tx_wait,
    buf0' = buf0,
    buf1' = buf1,
    produced' = produced,
    consumed' = consumed,
    rxf_parked' = rxf_parked,
    txf_parked' = txf_parked,
    pending_rx_wakes' = pending_rx_wakes,
    pending_tx_wakes' = pending_tx_wakes,
    ticker_stopped' = ticker_stopped,
    ticker_queued' = ticker_queued,
  }

  // Consumer refreshes cached_tail from tail_pos (acquire load)
  action spsc_refresh_cached_tail = all {
    cached_tail < tail_pos,
    cached_tail' = tail_pos,
    tail_pos' = tail_pos,
    cached_head' = cached_head,
    rx_wait' = rx_wait,
    closed' = closed,
    head_pos' = head_pos,
    tx_wait' = tx_wait,
    buf0' = buf0,
    buf1' = buf1,
    produced' = produced,
    consumed' = consumed,
    rxf_parked' = rxf_parked,
    txf_parked' = txf_parked,
    pending_rx_wakes' = pending_rx_wakes,
    pending_tx_wakes' = pending_tx_wakes,
    ticker_stopped' = ticker_stopped,
    ticker_queued' = ticker_queued,
  }

  // SPSC push 1 item using cached_head (0 cross-core loads when tail - cached_head < CAP!)
  action spsc_push_one = all {
    not(closed),
    produced < MAX_ITEMS,
    (tail_pos - cached_head) < CAP,
    buf0' = if (tail_pos % 2 == 0) produced else buf0,
    buf1' = if (tail_pos % 2 == 1) produced else buf1,
    tail_pos' = tail_pos + 1,
    produced' = produced + 1,
    pending_rx_wakes' = if (rx_wait) pending_rx_wakes + 1 else pending_rx_wakes,
    cached_head' = cached_head,
    rx_wait' = rx_wait,
    closed' = closed,
    head_pos' = head_pos,
    cached_tail' = cached_tail,
    tx_wait' = tx_wait,
    consumed' = consumed,
    rxf_parked' = rxf_parked,
    txf_parked' = txf_parked,
    pending_tx_wakes' = pending_tx_wakes,
    ticker_stopped' = ticker_stopped,
    ticker_queued' = ticker_queued,
  }

  // SPSC batch push 2 items in a single release-CAS
  action spsc_push_batch2 = all {
    not(closed),
    produced + 2 <= MAX_ITEMS,
    (tail_pos - cached_head) == 0,
    buf0' = if (tail_pos % 2 == 0) produced else produced + 1,
    buf1' = if (tail_pos % 2 == 0) produced + 1 else produced,
    tail_pos' = tail_pos + 2,
    produced' = produced + 2,
    pending_rx_wakes' = if (rx_wait) pending_rx_wakes + 1 else pending_rx_wakes,
    cached_head' = cached_head,
    rx_wait' = rx_wait,
    closed' = closed,
    head_pos' = head_pos,
    cached_tail' = cached_tail,
    tx_wait' = tx_wait,
    consumed' = consumed,
    rxf_parked' = rxf_parked,
    txf_parked' = txf_parked,
    pending_tx_wakes' = pending_tx_wakes,
    ticker_stopped' = ticker_stopped,
    ticker_queued' = ticker_queued,
  }

  // SPSC pop 1 item using cached_tail (verifies exact FIFO item == consumed!)
  action spsc_pop_one = all {
    head_pos < cached_tail,
    val expected = if (head_pos % 2 == 0) buf0 else buf1
    all {
      expected == consumed,
      buf0' = if (head_pos % 2 == 0) -1 else buf0,
      buf1' = if (head_pos % 2 == 1) -1 else buf1,
      head_pos' = head_pos + 1,
      consumed' = consumed + 1,
      pending_tx_wakes' = if (tx_wait) pending_tx_wakes + 1 else pending_tx_wakes,
      tail_pos' = tail_pos,
      cached_head' = cached_head,
      rx_wait' = rx_wait,
      closed' = closed,
      cached_tail' = cached_tail,
      tx_wait' = tx_wait,
      produced' = produced,
      rxf_parked' = rxf_parked,
      txf_parked' = txf_parked,
      pending_rx_wakes' = pending_rx_wakes,
      ticker_stopped' = ticker_stopped,
      ticker_queued' = ticker_queued,
    }
  }

  // Receiver parks when ring is empty (sets rx_wait in tail word)
  action spsc_rx_park = all {
    not(rxf_parked),
    not(closed),
    tail_pos == head_pos,
    rxf_parked' = true,
    rx_wait' = true,
    tail_pos' = tail_pos,
    cached_head' = cached_head,
    closed' = closed,
    head_pos' = head_pos,
    cached_tail' = cached_tail,
    tx_wait' = tx_wait,
    buf0' = buf0,
    buf1' = buf1,
    produced' = produced,
    consumed' = consumed,
    txf_parked' = txf_parked,
    pending_rx_wakes' = pending_rx_wakes,
    pending_tx_wakes' = pending_tx_wakes,
    ticker_stopped' = ticker_stopped,
    ticker_queued' = ticker_queued,
  }

  action spsc_wake_rx = all {
    pending_rx_wakes > 0,
    pending_rx_wakes' = pending_rx_wakes - 1,
    rxf_parked' = false,
    rx_wait' = if (rxf_parked) rx_wait else false,
    tail_pos' = tail_pos,
    cached_head' = cached_head,
    closed' = closed,
    head_pos' = head_pos,
    cached_tail' = cached_tail,
    tx_wait' = tx_wait,
    buf0' = buf0,
    buf1' = buf1,
    produced' = produced,
    consumed' = consumed,
    txf_parked' = txf_parked,
    pending_tx_wakes' = pending_tx_wakes,
    ticker_stopped' = ticker_stopped,
    ticker_queued' = ticker_queued,
  }

  // Sender parks when ring is full (sets tx_wait in head word)
  action spsc_tx_park = all {
    not(txf_parked),
    not(closed),
    (tail_pos - head_pos) == CAP,
    txf_parked' = true,
    tx_wait' = true,
    tail_pos' = tail_pos,
    cached_head' = cached_head,
    rx_wait' = rx_wait,
    closed' = closed,
    head_pos' = head_pos,
    cached_tail' = cached_tail,
    buf0' = buf0,
    buf1' = buf1,
    produced' = produced,
    consumed' = consumed,
    rxf_parked' = rxf_parked,
    pending_rx_wakes' = pending_rx_wakes,
    pending_tx_wakes' = pending_tx_wakes,
    ticker_stopped' = ticker_stopped,
    ticker_queued' = ticker_queued,
  }

  action spsc_wake_tx = all {
    pending_tx_wakes > 0,
    pending_tx_wakes' = pending_tx_wakes - 1,
    txf_parked' = false,
    tx_wait' = if (txf_parked) tx_wait else false,
    tail_pos' = tail_pos,
    cached_head' = cached_head,
    rx_wait' = rx_wait,
    closed' = closed,
    head_pos' = head_pos,
    cached_tail' = cached_tail,
    buf0' = buf0,
    buf1' = buf1,
    produced' = produced,
    consumed' = consumed,
    rxf_parked' = rxf_parked,
    pending_rx_wakes' = pending_rx_wakes,
    ticker_stopped' = ticker_stopped,
    ticker_queued' = ticker_queued,
  }

  action spsc_close = all {
    not(closed),
    closed' = true,
    rxf_parked' = false,
    txf_parked' = false,
    tail_pos' = tail_pos,
    cached_head' = cached_head,
    rx_wait' = rx_wait,
    head_pos' = head_pos,
    cached_tail' = cached_tail,
    tx_wait' = tx_wait,
    buf0' = buf0,
    buf1' = buf1,
    produced' = produced,
    consumed' = consumed,
    pending_rx_wakes' = pending_rx_wakes,
    pending_tx_wakes' = pending_tx_wakes,
    ticker_stopped' = ticker_stopped,
    ticker_queued' = ticker_queued,
  }

  // Non-accumulating cap=1 ticker tick (drops when already 1 queued!)
  action ticker_fire = all {
    not(ticker_stopped),
    ticker_queued' = if (ticker_queued == 0) 1 else 1,
    ticker_stopped' = ticker_stopped,
    tail_pos' = tail_pos,
    cached_head' = cached_head,
    rx_wait' = rx_wait,
    closed' = closed,
    head_pos' = head_pos,
    cached_tail' = cached_tail,
    tx_wait' = tx_wait,
    buf0' = buf0,
    buf1' = buf1,
    produced' = produced,
    consumed' = consumed,
    rxf_parked' = rxf_parked,
    txf_parked' = txf_parked,
    pending_rx_wakes' = pending_rx_wakes,
    pending_tx_wakes' = pending_tx_wakes,
  }

  action ticker_recv = all {
    ticker_queued > 0,
    ticker_queued' = ticker_queued - 1,
    ticker_stopped' = ticker_stopped,
    tail_pos' = tail_pos,
    cached_head' = cached_head,
    rx_wait' = rx_wait,
    closed' = closed,
    head_pos' = head_pos,
    cached_tail' = cached_tail,
    tx_wait' = tx_wait,
    buf0' = buf0,
    buf1' = buf1,
    produced' = produced,
    consumed' = consumed,
    rxf_parked' = rxf_parked,
    txf_parked' = txf_parked,
    pending_rx_wakes' = pending_rx_wakes,
    pending_tx_wakes' = pending_tx_wakes,
  }

  action ticker_stop = all {
    ticker_stopped' = true,
    ticker_queued' = ticker_queued,
    tail_pos' = tail_pos,
    cached_head' = cached_head,
    rx_wait' = rx_wait,
    closed' = closed,
    head_pos' = head_pos,
    cached_tail' = cached_tail,
    tx_wait' = tx_wait,
    buf0' = buf0,
    buf1' = buf1,
    produced' = produced,
    consumed' = consumed,
    rxf_parked' = rxf_parked,
    txf_parked' = txf_parked,
    pending_rx_wakes' = pending_rx_wakes,
    pending_tx_wakes' = pending_tx_wakes,
  }

  action step = any {
    spsc_refresh_cached_head,
    spsc_refresh_cached_tail,
    spsc_push_one,
    spsc_push_batch2,
    spsc_pop_one,
    spsc_rx_park,
    spsc_wake_rx,
    spsc_tx_park,
    spsc_wake_tx,
    spsc_close,
    ticker_fire,
    ticker_recv,
    ticker_stop,
  }

  val inv_cache_monotone =
    cached_head <= head_pos and cached_tail <= tail_pos and head_pos <= tail_pos

  val inv_spsc_bounds =
    (tail_pos - head_pos) <= CAP and
    produced == tail_pos and consumed == head_pos

  val inv_no_lost_wake =
    (rxf_parked implies rx_wait) and
    ((rxf_parked and tail_pos > head_pos) implies pending_rx_wakes > 0) and
    (txf_parked implies tx_wait) and
    ((txf_parked and (tail_pos - head_pos) < CAP) implies pending_tx_wakes > 0)

  val inv_closed_clean =
    closed implies (not(rxf_parked) and not(txf_parked))

  val inv_ticker_bounded =
    ticker_queued >= 0 and ticker_queued <= 1

  val inv_all =
    inv_cache_monotone and inv_spsc_bounds and inv_no_lost_wake and
    inv_closed_clean and inv_ticker_bounded

  run spscCachedFifoTest =
    init.then(spsc_push_one).then(spsc_push_one)
        .then(spsc_refresh_cached_tail).then(spsc_pop_one).then(spsc_pop_one)
        .then(spsc_refresh_cached_head).then(spsc_push_one)
        .expect(inv_all and produced == 3 and consumed == 2)

  run spscBatch2Test =
    init.then(spsc_push_batch2).then(spsc_refresh_cached_tail)
        .then(spsc_pop_one).then(spsc_pop_one)
        .expect(inv_all and consumed == 2)

  run spscRxParkWakeTest =
    init.then(spsc_rx_park).then(spsc_push_one).then(spsc_wake_rx)
        .then(spsc_refresh_cached_tail).then(spsc_pop_one)
        .expect(inv_all and not(rxf_parked) and consumed == 1)

  run spscTxParkWakeTest =
    init.then(spsc_push_batch2).then(spsc_tx_park)
        .then(spsc_refresh_cached_tail).then(spsc_pop_one).then(spsc_wake_tx)
        .expect(inv_all and not(txf_parked) and consumed == 1)

  run tickerNonAccumulatingStopTest =
    init.then(ticker_fire).then(ticker_fire).then(ticker_fire)
        .then(ticker_recv).then(ticker_stop)
        .expect(inv_all and ticker_stopped and ticker_queued == 0)
}
