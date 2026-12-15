// Stage M13 (Phase C66): Fused Direct-Handoff tx-fast Refill in fiber-recv! &
// Complete Gerbil :std/control Transactional Prompt / Mark / Barrier Unwinding Parity.

module fused_recv_txfast_refill_and_gerbil_tx_parity_smp {

  // Bounded ring (cap=1) + tx-fast direct refill state
  var ringCount: int       // 0 or 1
  var chClosed: bool
  var txFastActive: bool   // parked sender holding 1 pending message
  var lifoOccupied: bool   // carrier private LIFO slot
  var sentCount: int       // total messages submitted by senders
  var recvCount: int       // total messages received by receivers
  var wakeCount: int       // total sender wakeups delivered (either LIFO or slow wake)
  var pendingRetrySender: bool

  // Gerbil :std/control transactional prompt + mark + barrier state
  // txPhase: "OUTSIDE" | "INSIDE_DW" | "IN_AFTER" | "AT_CATCHER"
  var txPhase: str
  var promptLive: bool
  var markLive: bool
  var barrierLive: bool
  var badAfterState: bool
  var leakedAtCatcher: bool

  action init = all {
    ringCount' = 1,
    chClosed' = false,
    txFastActive' = false,
    lifoOccupied' = false,
    sentCount' = 1,
    recvCount' = 0,
    wakeCount' = 0,
    pendingRetrySender' = false,
    txPhase' = "OUTSIDE",
    promptLive' = false,
    markLive' = false,
    barrierLive' = false,
    badAfterState' = false,
    leakedAtCatcher' = false,
  }

  // Sender parks in tx-fast when ring is full (1 pending message held in sk.val)
  action senderParkTxFast = all {
    not(chClosed),
    ringCount == 1,
    not(txFastActive),
    not(pendingRetrySender),
    ringCount' = ringCount,
    chClosed' = chClosed,
    txFastActive' = true,
    lifoOccupied' = lifoOccupied,
    sentCount' = sentCount + 1,
    recvCount' = recvCount,
    wakeCount' = wakeCount,
    pendingRetrySender' = false,
    txPhase' = txPhase,
    promptLive' = promptLive,
    markLive' = markLive,
    barrierLive' = barrierLive,
    badAfterState' = badAfterState,
    leakedAtCatcher' = leakedAtCatcher,
  }

  // Fused single-C-block fiber-recv!: pops item, CAS-pops tx-fast, refills ring inline,
  // and places sk into carrier LIFO (or falls back to slow wake if LIFO busy).
  action fusedRecvAndInlineRefill = all {
    ringCount == 1,
    txFastActive,
    not(chClosed),
    ringCount' = 1,        // popped 1, refilled 1 from sk.val -> ringCount remains 1!
    chClosed' = chClosed,
    txFastActive' = false,
    lifoOccupied' = true,
    sentCount' = sentCount,
    recvCount' = recvCount + 1,
    wakeCount' = wakeCount + 1,
    pendingRetrySender' = false,
    txPhase' = txPhase,
    promptLive' = promptLive,
    markLive' = markLive,
    barrierLive' = barrierLive,
    badAfterState' = badAfterState,
    leakedAtCatcher' = leakedAtCatcher,
  }

  // Fused recv when ring refill races with another sender or channel close:
  // pops 1, wakes sk with %CH-RETRY so sender retries without dropping or duplicating!
  action fusedRecvRaceFallbackRetry = all {
    ringCount == 1,
    txFastActive,
    ringCount' = 0,
    chClosed' = chClosed,
    txFastActive' = false,
    lifoOccupied' = true,
    sentCount' = sentCount,
    recvCount' = recvCount + 1,
    wakeCount' = wakeCount + 1,
    pendingRetrySender' = true,
    txPhase' = txPhase,
    promptLive' = promptLive,
    markLive' = markLive,
    barrierLive' = barrierLive,
    badAfterState' = badAfterState,
    leakedAtCatcher' = leakedAtCatcher,
  }

  // Retrying sender pushes its pending message once ring has room
  action retrySenderPush = all {
    pendingRetrySender,
    ringCount == 0,
    not(chClosed),
    ringCount' = 1,
    chClosed' = chClosed,
    txFastActive' = txFastActive,
    lifoOccupied' = false,
    sentCount' = sentCount,
    recvCount' = recvCount,
    wakeCount' = wakeCount,
    pendingRetrySender' = false,
    txPhase' = txPhase,
    promptLive' = promptLive,
    markLive' = markLive,
    barrierLive' = barrierLive,
    badAfterState' = badAfterState,
    leakedAtCatcher' = leakedAtCatcher,
  }

  // Unparked ring-drain recv (tx-fast empty)
  action fusedRecvEmptyTxFast = all {
    ringCount == 1,
    not(txFastActive),
    ringCount' = 0,
    chClosed' = chClosed,
    txFastActive' = false,
    lifoOccupied' = lifoOccupied,
    sentCount' = sentCount,
    recvCount' = recvCount + 1,
    wakeCount' = wakeCount,
    pendingRetrySender' = pendingRetrySender,
    txPhase' = txPhase,
    promptLive' = promptLive,
    markLive' = markLive,
    barrierLive' = barrierLive,
    badAfterState' = badAfterState,
    leakedAtCatcher' = leakedAtCatcher,
  }

  // Normal push into empty ring
  action senderPushEmpty = all {
    ringCount == 0,
    not(chClosed),
    not(pendingRetrySender),
    ringCount' = 1,
    chClosed' = chClosed,
    txFastActive' = txFastActive,
    lifoOccupied' = false,
    sentCount' = sentCount + 1,
    recvCount' = recvCount,
    wakeCount' = wakeCount,
    pendingRetrySender' = false,
    txPhase' = txPhase,
    promptLive' = promptLive,
    markLive' = markLive,
    barrierLive' = barrierLive,
    badAfterState' = badAfterState,
    leakedAtCatcher' = leakedAtCatcher,
  }

  // Gerbil transactional scope entry: prompt + mark + barrier + inner dynamic-wind
  action gerbilEnterTxScope = all {
    txPhase == "OUTSIDE",
    ringCount' = ringCount,
    chClosed' = chClosed,
    txFastActive' = txFastActive,
    lifoOccupied' = lifoOccupied,
    sentCount' = sentCount,
    recvCount' = recvCount,
    wakeCount' = wakeCount,
    pendingRetrySender' = pendingRetrySender,
    txPhase' = "INSIDE_DW",
    promptLive' = true,
    markLive' = true,
    barrierLive' = true,
    badAfterState' = badAfterState,
    leakedAtCatcher' = leakedAtCatcher,
  }

  // Escaping exception unwinds inner dynamic-wind after-thunk FIRST while prompt/mark/barrier remain live
  action gerbilUnwindInnerAfter = all {
    txPhase == "INSIDE_DW",
    ringCount' = ringCount,
    chClosed' = chClosed,
    txFastActive' = txFastActive,
    lifoOccupied' = lifoOccupied,
    sentCount' = sentCount,
    recvCount' = recvCount,
    wakeCount' = wakeCount,
    pendingRetrySender' = pendingRetrySender,
    txPhase' = "IN_AFTER",
    promptLive' = promptLive,
    markLive' = markLive,
    barrierLive' = barrierLive,
    badAfterState' = (badAfterState or not(promptLive and markLive and barrierLive)),
    leakedAtCatcher' = leakedAtCatcher,
  }

  // After inner dynamic-wind completes, barrier/mark/prompt pop cleanly before outer catcher
  action gerbilPopAndDeliverCatcher = all {
    txPhase == "IN_AFTER",
    ringCount' = ringCount,
    chClosed' = chClosed,
    txFastActive' = txFastActive,
    lifoOccupied' = lifoOccupied,
    sentCount' = sentCount,
    recvCount' = recvCount,
    wakeCount' = wakeCount,
    pendingRetrySender' = pendingRetrySender,
    txPhase' = "OUTSIDE",
    promptLive' = false,
    markLive' = false,
    barrierLive' = false,
    badAfterState' = badAfterState,
    leakedAtCatcher' = leakedAtCatcher,
  }

  action step = any {
    senderParkTxFast,
    fusedRecvAndInlineRefill,
    fusedRecvRaceFallbackRetry,
    retrySenderPush,
    fusedRecvEmptyTxFast,
    senderPushEmpty,
    gerbilEnterTxScope,
    gerbilUnwindInnerAfter,
    gerbilPopAndDeliverCatcher,
  }

  // Exact conservation: sentCount == recvCount + ringCount + (txFastActive ? 1 : 0) + (pendingRetrySender ? 1 : 0)
  val inFlight = ringCount + (if (txFastActive) 1 else 0) + (if (pendingRetrySender) 1 else 0)

  val inv = and {
    sentCount == recvCount + inFlight,
    not(badAfterState),
    not(leakedAtCatcher),
    (txPhase == "OUTSIDE") implies (not(promptLive) and not(markLive) and not(barrierLive)),
  }

  // 5 Unit Tests
  run fusedInlineRefillConservationTest =
    init
      .then(senderParkTxFast)
      .then(fusedRecvAndInlineRefill)
      .then(fusedRecvEmptyTxFast)
      .then(all {
        assert(sentCount == 2),
        assert(recvCount == 2),
        assert(ringCount == 0),
        assert(wakeCount == 1),
        assert(inv),
        senderPushEmpty,
      })

  run fusedRaceFallbackRetryConservationTest =
    init
      .then(senderParkTxFast)
      .then(fusedRecvRaceFallbackRetry)
      .then(retrySenderPush)
      .then(fusedRecvEmptyTxFast)
      .then(all {
        assert(sentCount == 2),
        assert(recvCount == 2),
        assert(ringCount == 0),
        assert(inv),
        senderPushEmpty,
      })

  run gerbilTxPromptMarkBarrierOrderTest =
    init
      .then(gerbilEnterTxScope)
      .then(gerbilUnwindInnerAfter)
      .then(gerbilPopAndDeliverCatcher)
      .then(all {
        assert(not(badAfterState)),
        assert(not(promptLive)),
        assert(not(markLive)),
        assert(not(barrierLive)),
        assert(inv),
        gerbilEnterTxScope,
      })

  run unparkedRecvFastPathTest =
    init
      .then(fusedRecvEmptyTxFast)
      .then(senderPushEmpty)
      .then(all {
        assert(sentCount == 2),
        assert(recvCount == 1),
        assert(ringCount == 1),
        assert(inv),
        fusedRecvEmptyTxFast,
      })

  run interleavedChannelAndGerbilTxTest =
    init
      .then(gerbilEnterTxScope)
      .then(senderParkTxFast)
      .then(fusedRecvAndInlineRefill)
      .then(gerbilUnwindInnerAfter)
      .then(gerbilPopAndDeliverCatcher)
      .then(all {
        assert(inv),
        fusedRecvEmptyTxFast,
      })
}
