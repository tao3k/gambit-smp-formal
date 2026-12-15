// Stage M44 (Phase C97): Formal SMP model for:
//   (A) Deadline-bounded partial-progress `fiber-send-batch-timeout!` on bounded
//       channels (exact conservation, zero drop/dup on timeout, immediate close error),
//   (B) Deadline-bounded `fiber-recv-batch-timeout!` (opportunistic batch drain,
//       no premature EOF, clean timeout),
//   (C) Structured `with-fiber-ticker` lexical lifecycle + non-accumulating cap=1
//       backlog + native `fiber-ticker` delegation in `fiber-select`.

module fiber_batch_channel_timeout_and_ticker_scope_smp {
  // -------------------------------------------------------------------------
  // Part A & B: Bounded channel (cap=2) timed batch send & timed batch recv
  // -------------------------------------------------------------------------
  val CH_CAP = 2
  val TX_TOTAL = 4
  var ch_len: int
  var ch_closed: bool
  var ch_sent: int
  var ch_recvd: int
  var tx_off: int        // items delivered so far in current send-batch-timeout!
  var tx_phase: int      // 0=RUNNING, 1=DONE_FULL, 2=DONE_TIMEOUT_PARTIAL, 3=DONE_CLOSED_ERR
  var rx_phase: int      // 0=IDLE, 1=DONE_BATCH, 2=DONE_EOF, 3=DONE_TIMEOUT

  // -------------------------------------------------------------------------
  // Part C: with-fiber-ticker lexical scope & cap=1 non-accumulating ticker
  // -------------------------------------------------------------------------
  var tk_scope: int      // 0=BEFORE, 1=ACTIVE, 2=EXITED
  var tk_stopped: bool
  var tk_ch_closed: bool
  var tk_buf_len: int    // bounded in 0..1 (non-accumulating cap=1 SPSC!)
  var tk_last_sent: int  // monotonic tick counter 0, 1, 2, ...
  var tk_last_recvd: int // last tick observed by consumer (<= tk_last_sent)
  var tk_sel_ready: bool

  action init = all {
    ch_len' = 0,
    ch_closed' = false,
    ch_sent' = 0,
    ch_recvd' = 0,
    tx_off' = 0,
    tx_phase' = 0,
    rx_phase' = 0,

    tk_scope' = 0,
    tk_stopped' = false,
    tk_ch_closed' = false,
    tk_buf_len' = 0,
    tk_last_sent' = 0,
    tk_last_recvd' = 0,
    tk_sel_ready' = false,
  }

  action keepCh = all {
    ch_len' = ch_len,
    ch_closed' = ch_closed,
    ch_sent' = ch_sent,
    ch_recvd' = ch_recvd,
    tx_off' = tx_off,
    tx_phase' = tx_phase,
    rx_phase' = rx_phase,
  }

  action keepTk = all {
    tk_scope' = tk_scope,
    tk_stopped' = tk_stopped,
    tk_ch_closed' = tk_ch_closed,
    tk_buf_len' = tk_buf_len,
    tk_last_sent' = tk_last_sent,
    tk_last_recvd' = tk_last_recvd,
    tk_sel_ready' = tk_sel_ready,
  }

  // =========================================================================
  // Part A: fiber-send-batch-timeout! actions
  // =========================================================================

  // Batch send pushes min(rem, free) items into ring in one chunk
  action txBatchChunk = all {
    tx_phase == 0,
    not(ch_closed),
    tx_off < TX_TOTAL,
    ch_len < CH_CAP,
    val rem = TX_TOTAL - tx_off
    val free = CH_CAP - ch_len
    val k = if (rem < free) rem else free
    all {
      ch_len' = ch_len + k,
      ch_sent' = ch_sent + k,
      tx_off' = tx_off + k,
      tx_phase' = if (tx_off + k == TX_TOTAL) 1 else 0,
      ch_closed' = ch_closed,
      ch_recvd' = ch_recvd,
      rx_phase' = rx_phase,
    },
    keepTk,
  }

  // Batch send times out when ring is full -> returns exact partial count tx_off
  action txBatchTimeout = all {
    tx_phase == 0,
    not(ch_closed),
    tx_off < TX_TOTAL,
    ch_len == CH_CAP,
    tx_phase' = 2, // DONE_TIMEOUT_PARTIAL
    ch_len' = ch_len,
    ch_closed' = ch_closed,
    ch_sent' = ch_sent,
    ch_recvd' = ch_recvd,
    tx_off' = tx_off,
    rx_phase' = rx_phase,
    keepTk,
  }

  // Batch send observes channel closed -> raises error immediately
  action txBatchObserveClosed = all {
    tx_phase == 0,
    ch_closed,
    tx_off < TX_TOTAL,
    tx_phase' = 3, // DONE_CLOSED_ERR
    ch_len' = ch_len,
    ch_closed' = ch_closed,
    ch_sent' = ch_sent,
    ch_recvd' = ch_recvd,
    tx_off' = tx_off,
    rx_phase' = rx_phase,
    keepTk,
  }

  // =========================================================================
  // Part B: fiber-recv-batch-timeout! & channel close actions
  // =========================================================================

  // Batch recv drains 1..min(2, ch_len) items in one amortized batch
  action rxBatchDrain = all {
    ch_len > 0,
    val k = if (ch_len >= 2) 2 else ch_len
    all {
      ch_len' = ch_len - k,
      ch_recvd' = ch_recvd + k,
      rx_phase' = 1, // DONE_BATCH
      ch_closed' = ch_closed,
      ch_sent' = ch_sent,
      tx_off' = tx_off,
      tx_phase' = tx_phase,
    },
    keepTk,
  }

  // Batch recv times out when empty and open
  action rxBatchTimeout = all {
    ch_len == 0,
    not(ch_closed),
    rx_phase' = 3, // DONE_TIMEOUT
    ch_len' = ch_len,
    ch_closed' = ch_closed,
    ch_sent' = ch_sent,
    ch_recvd' = ch_recvd,
    tx_off' = tx_off,
    tx_phase' = tx_phase,
    keepTk,
  }

  // Batch recv observes EOF strictly when closed and drained (ch_len == 0)
  action rxBatchObserveEof = all {
    ch_closed,
    ch_len == 0,
    rx_phase' = 2, // DONE_EOF
    ch_len' = ch_len,
    ch_closed' = ch_closed,
    ch_sent' = ch_sent,
    ch_recvd' = ch_recvd,
    tx_off' = tx_off,
    tx_phase' = tx_phase,
    keepTk,
  }

  action chClose = all {
    not(ch_closed),
    ch_closed' = true,
    ch_len' = ch_len,
    ch_sent' = ch_sent,
    ch_recvd' = ch_recvd,
    tx_off' = tx_off,
    tx_phase' = tx_phase,
    rx_phase' = rx_phase,
    keepTk,
  }

  // =========================================================================
  // Part C: with-fiber-ticker & native fiber-select delegation actions
  // =========================================================================

  action tkEnterScope = all {
    tk_scope == 0,
    tk_scope' = 1,
    tk_stopped' = false,
    tk_ch_closed' = false,
    tk_buf_len' = 0,
    tk_last_sent' = 0,
    tk_last_recvd' = 0,
    tk_sel_ready' = false,
    keepCh,
  }

  // Ticker fires next monotonic tick (non-accumulating: drops if buf already 1)
  action tkFireTick = all {
    tk_scope == 1,
    not(tk_stopped),
    tk_last_sent < 5,
    val nextTick = tk_last_sent + 1
    all {
      tk_last_sent' = nextTick,
      tk_buf_len' = 1, // try-send into cap=1 SPSC: 0->1 or drops when already 1
      tk_sel_ready' = true,
      tk_scope' = tk_scope,
      tk_stopped' = tk_stopped,
      tk_ch_closed' = tk_ch_closed,
      tk_last_recvd' = tk_last_recvd,
    },
    keepCh,
  }

  // Consumer receives tick via fiber-ticker-tick! or fiber-select
  action tkConsumeTick = all {
    tk_buf_len == 1,
    tk_buf_len' = 0,
    tk_last_recvd' = tk_last_sent,
    tk_sel_ready' = tk_ch_closed,
    tk_scope' = tk_scope,
    tk_stopped' = tk_stopped,
    tk_ch_closed' = tk_ch_closed,
    tk_last_sent' = tk_last_sent,
    keepCh,
  }

  // with-fiber-ticker exits (normal or exception) -> stops ticker & closes tick-ch
  action tkExitScope = all {
    tk_scope == 1,
    tk_scope' = 2,
    tk_stopped' = true,
    tk_ch_closed' = true,
    tk_sel_ready' = true, // closed tick-ch is immediately EOF-ready in fiber-select!
    tk_buf_len' = tk_buf_len,
    tk_last_sent' = tk_last_sent,
    tk_last_recvd' = tk_last_recvd,
    keepCh,
  }

  action step = any {
    txBatchChunk,
    txBatchTimeout,
    txBatchObserveClosed,
    rxBatchDrain,
    rxBatchTimeout,
    rxBatchObserveEof,
    chClose,

    tkEnterScope,
    tkFireTick,
    tkConsumeTick,
    tkExitScope,
  }

  // =========================================================================
  // Safety Invariants
  // =========================================================================
  val chBatchInv =
    ch_len >= 0 and ch_len <= CH_CAP and
    tx_off >= 0 and tx_off <= TX_TOTAL and
    ch_sent == tx_off and
    ch_recvd + ch_len == ch_sent and
    ((tx_phase == 1) implies (tx_off == TX_TOTAL)) and
    ((tx_phase == 2) implies (tx_off < TX_TOTAL and ch_sent == tx_off)) and
    ((rx_phase == 2) implies (ch_closed and ch_len == 0))

  val tickerScopeInv =
    tk_buf_len >= 0 and tk_buf_len <= 1 and
    tk_last_recvd <= tk_last_sent and
    ((tk_scope == 2) implies (tk_stopped and tk_ch_closed and tk_sel_ready))

  val Inv = chBatchInv and tickerScopeInv

  // =========================================================================
  // Deterministic Unit Traces (run *Test)
  // =========================================================================

  run batchSendTimeoutPartialProgressTest =
    init
      .then(txBatchChunk)   // sends 2 of 4 (fills cap=2)
      .then(txBatchTimeout) // times out -> exact partial count 2
      .expect(Inv and tx_phase == 2 and tx_off == 2 and ch_len == 2)

  run batchSendFullDeliveryAcrossTwoChunksTest =
    init
      .then(txBatchChunk)   // sends 2 of 4
      .then(rxBatchDrain)   // drains 2
      .then(txBatchChunk)   // sends remaining 2 of 4 -> DONE_FULL
      .then(rxBatchDrain)   // drains 2
      .then(chClose)
      .then(rxBatchObserveEof)
      .expect(Inv and tx_phase == 1 and ch_recvd == 4 and rx_phase == 2)

  run batchSendClosedRaisesImmediatelyTest =
    init
      .then(txBatchChunk)
      .then(chClose)
      .then(txBatchObserveClosed)
      .expect(Inv and tx_phase == 3 and ch_sent == 2)

  run batchRecvTimeoutEmptyThenReceiveTest =
    init
      .then(rxBatchTimeout)
      .expect(Inv and rx_phase == 3 and ch_recvd == 0)
      .then(txBatchChunk)
      .then(rxBatchDrain)
      .expect(Inv and rx_phase == 1 and ch_recvd == 2)

  run tickerNonAccumulatingAndSelectReadyTest =
    init
      .then(tkEnterScope)
      .then(tkFireTick)
      .then(tkFireTick) // 2nd tick while unconsumed: buf stays bounded at 1!
      .expect(Inv and tk_buf_len == 1 and tk_last_sent == 2)
      .then(tkConsumeTick)
      .expect(Inv and tk_buf_len == 0 and tk_last_recvd == 2)

  run tickerScopeCleanExitStopsAndClosesTest =
    init
      .then(tkEnterScope)
      .then(tkFireTick)
      .then(tkExitScope)
      .expect(Inv and tk_scope == 2 and tk_stopped and tk_ch_closed and tk_sel_ready)
}
