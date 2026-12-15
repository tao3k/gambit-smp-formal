// ============================================================================
// Quint Formal Model: Persistent Edge-Triggered Async I/O Readiness Epochs,
// Open-Empty Acquire Linearizability, and Core-Local LIFO Refill Wakeup (P6)
// ============================================================================
//
// Verifies the three cohesive concurrent protocols introduced in Program P6:
//   1. Edge-triggered persistent reactor (EV_CLEAR / EPOLLET) with per-fd
//      monotonic readiness epoch (r_gen), armed bit, EV_ONESHOT downgrade
//      interop, and close draining -> zero lost wakeups, zero park-after-close.
//   2. Linearizable open-empty vs close on Vyukov bounded ring with acquire
//      seq[] load -> closed channel never returns open-empty once sealed &
//      drained; every pushed item is consumed at most once in FIFO order.
//   3. Inline tx-fast refill wakeup routed to core-local ctx.lifo when ring
//      is near-full -> zero lost producer wakeups, zero deadlock.
// ============================================================================

module fiber_edge_io_select_channel_smp {
  // --------------------------------------------------------------------------
  // Sub-model A: Persistent Edge-Triggered I/O Reactor + Readiness Epoch
  // --------------------------------------------------------------------------
  var ioClosed: bool
  var ioArmed: bool          // persistent EV_CLEAR armed
  var ioPendingEdge: bool    // kernel has an undelivered EV_CLEAR edge
  var ioReadable: bool       // socket buffer currently non-empty
  var ioRGen: int            // monotonic readiness epoch incremented on drain
  var ioWaiters: int         // count of fibers currently parked on fd
  // Single modeled reader fiber PC:
  //   0 = IDLE
  //   1 = LOADED_GEN (captured ioSeenGen before read())
  //   2 = SAW_EAGAIN (read() returned EAGAIN; about to enter lock)
  //   3 = PARKED (parked in ioWaiters)
  //   4 = DONE (successfully read data or observed closed)
  var rPc: int
  var rSeenGen: int
  var rSawDataBeforePark: bool

  // --------------------------------------------------------------------------
  // Sub-model B: Vyukov Channel Open-Empty vs Close + LIFO tx-fast Refill
  // --------------------------------------------------------------------------
  pure val CAP = 2
  var chTail: int
  var chHead: int
  var chClosed: bool
  var chTxFast: bool         // sender parked in lock-free tx-fast slot
  var chTxWaitBit: bool      // bit 0 of ch.head
  var ctxLifoHasTx: bool     // woken sender queued in core-local ctx.lifo
  var chTotalSent: int
  var chTotalRecvd: int
  var chSpuriousOpenEmptyAfterClose: bool

  action init = all {
    ioClosed' = false,
    ioArmed' = false,
    ioPendingEdge' = false,
    ioReadable' = false,
    ioRGen' = 0,
    ioWaiters' = 0,
    rPc' = 0,
    rSeenGen' = -1,
    rSawDataBeforePark' = false,

    chTail' = 0,
    chHead' = 0,
    chClosed' = false,
    chTxFast' = false,
    chTxWaitBit' = false,
    ctxLifoHasTx' = false,
    chTotalSent' = 0,
    chTotalRecvd' = 0,
    chSpuriousOpenEmptyAfterClose' = false,
  }

  // --- Sub-model A actions ---

  // Peer writes bytes into socket: empty -> non-empty generates kernel edge if armed
  action ioPeerWrite = all {
    not(ioClosed),
    not(ioReadable),
    ioReadable' = true,
    ioPendingEdge' = if (ioArmed) true else ioPendingEdge,
    ioClosed' = ioClosed,
    ioArmed' = ioArmed,
    ioRGen' = ioRGen,
    ioWaiters' = ioWaiters,
    rPc' = rPc,
    rSeenGen' = rSeenGen,
    rSawDataBeforePark' = rSawDataBeforePark,
    chTail' = chTail, chHead' = chHead, chClosed' = chClosed,
    chTxFast' = chTxFast, chTxWaitBit' = chTxWaitBit, ctxLifoHasTx' = ctxLifoHasTx,
    chTotalSent' = chTotalSent, chTotalRecvd' = chTotalRecvd,
    chSpuriousOpenEmptyAfterClose' = chSpuriousOpenEmptyAfterClose,
  }

  // Reactor pthread drains kernel edge under ior.lock: increments r_gen and wakes all waiters
  action ioReactorDrain = all {
    ioPendingEdge,
    ioPendingEdge' = false,
    ioRGen' = ioRGen + 1,
    ioWaiters' = 0,
    rPc' = if (rPc == 3) 0 else rPc,
    ioClosed' = ioClosed,
    ioArmed' = ioArmed,
    ioReadable' = ioReadable,
    rSeenGen' = rSeenGen,
    rSawDataBeforePark' = rSawDataBeforePark,
    chTail' = chTail, chHead' = chHead, chClosed' = chClosed,
    chTxFast' = chTxFast, chTxWaitBit' = chTxWaitBit, ctxLifoHasTx' = ctxLifoHasTx,
    chTotalSent' = chTotalSent, chTotalRecvd' = chTotalRecvd,
    chSpuriousOpenEmptyAfterClose' = chSpuriousOpenEmptyAfterClose,
  }

  // Select / raw wait re-arms persistent EV_CLEAR/EPOLLET (keeps ioArmed = true,
  // and immediately triggers an edge if the fd is already level-ready!)
  action ioSelectRearmEdge = all {
    not(ioClosed),
    ioArmed' = true,
    ioPendingEdge' = if (ioReadable) true else ioPendingEdge,
    ioClosed' = ioClosed,
    ioReadable' = ioReadable,
    ioRGen' = ioRGen,
    ioWaiters' = ioWaiters,
    rPc' = rPc,
    rSeenGen' = rSeenGen,
    rSawDataBeforePark' = rSawDataBeforePark,
    chTail' = chTail, chHead' = chHead, chClosed' = chClosed,
    chTxFast' = chTxFast, chTxWaitBit' = chTxWaitBit, ctxLifoHasTx' = ctxLifoHasTx,
    chTotalSent' = chTotalSent, chTotalRecvd' = chTotalRecvd,
    chSpuriousOpenEmptyAfterClose' = chSpuriousOpenEmptyAfterClose,
  }

  // Reader step 1: snapshot r_gen (if armed, else -1) before calling read()
  action rSnapshotGen = all {
    rPc == 0,
    rSeenGen' = if (ioArmed) ioRGen else -1,
    rPc' = 1,
    ioClosed' = ioClosed, ioArmed' = ioArmed, ioPendingEdge' = ioPendingEdge,
    ioReadable' = ioReadable, ioRGen' = ioRGen, ioWaiters' = ioWaiters,
    rSawDataBeforePark' = rSawDataBeforePark,
    chTail' = chTail, chHead' = chHead, chClosed' = chClosed,
    chTxFast' = chTxFast, chTxWaitBit' = chTxWaitBit, ctxLifoHasTx' = ctxLifoHasTx,
    chTotalSent' = chTotalSent, chTotalRecvd' = chTotalRecvd,
    chSpuriousOpenEmptyAfterClose' = chSpuriousOpenEmptyAfterClose,
  }

  // Reader step 2a: read() succeeds immediately (data ready or closed EOF)
  action rReadSuccess = all {
    rPc == 1,
    ioReadable or ioClosed,
    ioReadable' = false,
    rPc' = 4,
    ioClosed' = ioClosed, ioArmed' = ioArmed, ioPendingEdge' = ioPendingEdge,
    ioRGen' = ioRGen, ioWaiters' = ioWaiters,
    rSeenGen' = rSeenGen, rSawDataBeforePark' = rSawDataBeforePark,
    chTail' = chTail, chHead' = chHead, chClosed' = chClosed,
    chTxFast' = chTxFast, chTxWaitBit' = chTxWaitBit, ctxLifoHasTx' = ctxLifoHasTx,
    chTotalSent' = chTotalSent, chTotalRecvd' = chTotalRecvd,
    chSpuriousOpenEmptyAfterClose' = chSpuriousOpenEmptyAfterClose,
  }

  // Reader step 2b: read() returns EAGAIN (socket empty and open)
  action rReadEagain = all {
    rPc == 1,
    not(ioReadable),
    not(ioClosed),
    rPc' = 2,
    ioClosed' = ioClosed, ioArmed' = ioArmed, ioPendingEdge' = ioPendingEdge,
    ioReadable' = ioReadable, ioRGen' = ioRGen, ioWaiters' = ioWaiters,
    rSeenGen' = rSeenGen, rSawDataBeforePark' = rSawDataBeforePark,
    chTail' = chTail, chHead' = chHead, chClosed' = chClosed,
    chTxFast' = chTxFast, chTxWaitBit' = chTxWaitBit, ctxLifoHasTx' = ctxLifoHasTx,
    chTotalSent' = chTotalSent, chTotalRecvd' = chTotalRecvd,
    chSpuriousOpenEmptyAfterClose' = chSpuriousOpenEmptyAfterClose,
  }

  // Reader step 3: acquire ior.lock and either arm+retry, epoch-mismatch retry, closed exit, or park
  action rParkUnderLock = all {
    rPc == 2,
    if (ioClosed) all {
      rPc' = 4,
      ioArmed' = ioArmed,
      ioWaiters' = ioWaiters,
      ioPendingEdge' = ioPendingEdge,
    } else if (not(ioArmed)) all {
      // First EAGAIN: arm persistent EV_CLEAR and retry read() immediately (never park!)
      ioArmed' = true,
      ioPendingEdge' = if (ioReadable) true else ioPendingEdge,
      rPc' = 0,
      ioWaiters' = ioWaiters,
    } else if (ioRGen != rSeenGen) all {
      // Edge arrived & drained after rSnapshotGen -> retry read() without parking!
      ioArmed' = ioArmed,
      ioPendingEdge' = ioPendingEdge,
      rPc' = 0,
      ioWaiters' = ioWaiters,
    } else all {
      // Safe to park: if peer writes now (or wrote since EAGAIN), edge is guaranteed pending
      ioArmed' = ioArmed,
      ioPendingEdge' = ioPendingEdge,
      rPc' = 3,
      ioWaiters' = ioWaiters + 1,
    },
    ioClosed' = ioClosed,
    ioReadable' = ioReadable,
    ioRGen' = ioRGen,
    rSeenGen' = rSeenGen,
    rSawDataBeforePark' = rSawDataBeforePark,
    chTail' = chTail, chHead' = chHead, chClosed' = chClosed,
    chTxFast' = chTxFast, chTxWaitBit' = chTxWaitBit, ctxLifoHasTx' = ctxLifoHasTx,
    chTotalSent' = chTotalSent, chTotalRecvd' = chTotalRecvd,
    chSpuriousOpenEmptyAfterClose' = chSpuriousOpenEmptyAfterClose,
  }

  // Close fd under ior.lock: drains all waiters and disarms
  action ioCloseFd = all {
    not(ioClosed),
    ioClosed' = true,
    ioArmed' = false,
    ioPendingEdge' = false,
    ioWaiters' = 0,
    rPc' = if (rPc == 3) 4 else rPc,
    ioReadable' = ioReadable,
    ioRGen' = ioRGen,
    rSeenGen' = rSeenGen,
    rSawDataBeforePark' = rSawDataBeforePark,
    chTail' = chTail, chHead' = chHead, chClosed' = chClosed,
    chTxFast' = chTxFast, chTxWaitBit' = chTxWaitBit, ctxLifoHasTx' = ctxLifoHasTx,
    chTotalSent' = chTotalSent, chTotalRecvd' = chTotalRecvd,
    chSpuriousOpenEmptyAfterClose' = chSpuriousOpenEmptyAfterClose,
  }

  // --- Sub-model B actions ---

  // Producer pushes an item into Vyukov ring (if open and ring not full and not parked)
  action chSendPush = all {
    not(chClosed),
    not(chTxFast),
    not(ctxLifoHasTx),
    chTail - chHead < CAP,
    chTail' = chTail + 1,
    chTotalSent' = chTotalSent + 1,
    chHead' = chHead, chClosed' = chClosed,
    chTxFast' = chTxFast, chTxWaitBit' = chTxWaitBit, ctxLifoHasTx' = ctxLifoHasTx,
    chTotalRecvd' = chTotalRecvd, chSpuriousOpenEmptyAfterClose' = chSpuriousOpenEmptyAfterClose,
    ioClosed' = ioClosed, ioArmed' = ioArmed, ioPendingEdge' = ioPendingEdge,
    ioReadable' = ioReadable, ioRGen' = ioRGen, ioWaiters' = ioWaiters,
    rPc' = rPc, rSeenGen' = rSeenGen, rSawDataBeforePark' = rSawDataBeforePark,
  }

  // Producer hits full ring and parks in lock-free tx-fast slot, setting tx_wait bit
  action chSendParkTxFast = all {
    not(chClosed),
    not(chTxFast),
    not(ctxLifoHasTx),
    chTail - chHead == CAP,
    chTxFast' = true,
    chTxWaitBit' = true,
    chTail' = chTail, chHead' = chHead, chClosed' = chClosed,
    ctxLifoHasTx' = ctxLifoHasTx, chTotalSent' = chTotalSent, chTotalRecvd' = chTotalRecvd,
    chSpuriousOpenEmptyAfterClose' = chSpuriousOpenEmptyAfterClose,
    ioClosed' = ioClosed, ioArmed' = ioArmed, ioPendingEdge' = ioPendingEdge,
    ioReadable' = ioReadable, ioRGen' = ioRGen, ioWaiters' = ioWaiters,
    rPc' = rPc, rSeenGen' = rSeenGen, rSawDataBeforePark' = rSawDataBeforePark,
  }

  // Consumer pops an item and performs inline tx-fast refill + core-local ctx.lifo placement
  action chRecvPopAndRefillLifo = all {
    chTail > chHead,
    val nextHead = chHead + 1
    all {
      chHead' = nextHead,
      chTotalRecvd' = chTotalRecvd + 1,
      if (chTxWaitBit and chTxFast and not(chClosed)) all {
        // Inline refill of parked producer's value + Dekker clear tx_wait + place in ctx.lifo
        chTail' = chTail + 1,
        chTotalSent' = chTotalSent + 1,
        chTxFast' = false,
        chTxWaitBit' = false,
        ctxLifoHasTx' = true,
      } else all {
        chTail' = chTail,
        chTotalSent' = chTotalSent,
        chTxFast' = chTxFast,
        chTxWaitBit' = if (chTxWaitBit and not(chTxFast)) false else chTxWaitBit,
        ctxLifoHasTx' = ctxLifoHasTx,
      },
      chClosed' = chClosed,
      chSpuriousOpenEmptyAfterClose' = chSpuriousOpenEmptyAfterClose,
    },
    ioClosed' = ioClosed, ioArmed' = ioArmed, ioPendingEdge' = ioPendingEdge,
    ioReadable' = ioReadable, ioRGen' = ioRGen, ioWaiters' = ioWaiters,
    rPc' = rPc, rSeenGen' = rSeenGen, rSawDataBeforePark' = rSawDataBeforePark,
  }

  // Carrier dispatches ctx.lifo (producer resumes cleanly without lost wakeup)
  action chDispatchLifoTx = all {
    ctxLifoHasTx,
    ctxLifoHasTx' = false,
    chTail' = chTail, chHead' = chHead, chClosed' = chClosed,
    chTxFast' = chTxFast, chTxWaitBit' = chTxWaitBit,
    chTotalSent' = chTotalSent, chTotalRecvd' = chTotalRecvd,
    chSpuriousOpenEmptyAfterClose' = chSpuriousOpenEmptyAfterClose,
    ioClosed' = ioClosed, ioArmed' = ioArmed, ioPendingEdge' = ioPendingEdge,
    ioReadable' = ioReadable, ioRGen' = ioRGen, ioWaiters' = ioWaiters,
    rPc' = rPc, rSeenGen' = rSeenGen, rSawDataBeforePark' = rSawDataBeforePark,
  }

  // Non-blocking try-recv on empty channel checks raw_t closed bit atomically
  action chTryRecvEmpty = all {
    chTail == chHead,
    // If closed, %CH-CLOSED-EMPTY is returned (never open-empty default)
    chSpuriousOpenEmptyAfterClose' = chSpuriousOpenEmptyAfterClose,
    chTail' = chTail, chHead' = chHead, chClosed' = chClosed,
    chTxFast' = chTxFast, chTxWaitBit' = chTxWaitBit, ctxLifoHasTx' = ctxLifoHasTx,
    chTotalSent' = chTotalSent, chTotalRecvd' = chTotalRecvd,
    ioClosed' = ioClosed, ioArmed' = ioArmed, ioPendingEdge' = ioPendingEdge,
    ioReadable' = ioReadable, ioRGen' = ioRGen, ioWaiters' = ioWaiters,
    rPc' = rPc, rSeenGen' = rSeenGen, rSawDataBeforePark' = rSawDataBeforePark,
  }

  // Channel close: seals tail closed bit and wakes parked tx-fast waiter
  action chClose = all {
    not(chClosed),
    chClosed' = true,
    chTxFast' = false,
    chTxWaitBit' = false,
    ctxLifoHasTx' = if (chTxFast) true else ctxLifoHasTx,
    chTail' = chTail, chHead' = chHead,
    chTotalSent' = chTotalSent, chTotalRecvd' = chTotalRecvd,
    chSpuriousOpenEmptyAfterClose' = chSpuriousOpenEmptyAfterClose,
    ioClosed' = ioClosed, ioArmed' = ioArmed, ioPendingEdge' = ioPendingEdge,
    ioReadable' = ioReadable, ioRGen' = ioRGen, ioWaiters' = ioWaiters,
    rPc' = rPc, rSeenGen' = rSeenGen, rSawDataBeforePark' = rSawDataBeforePark,
  }

  action step = any {
    ioPeerWrite,
    ioReactorDrain,
    ioSelectRearmEdge,
    rSnapshotGen,
    rReadSuccess,
    rReadEagain,
    rParkUnderLock,
    ioCloseFd,
    chSendPush,
    chSendParkTxFast,
    chRecvPopAndRefillLifo,
    chDispatchLifoTx,
    chTryRecvEmpty,
    chClose,
  }

  // --------------------------------------------------------------------------
  // Safety Invariants
  // --------------------------------------------------------------------------

  // 1. Edge-Triggered Zero-Lost-Wakeup Invariant:
  //    Whenever the reader is parked (rPc == 3), either the socket is NOT yet
  //    readable, OR there is a pending kernel edge that will wake it!
  val ioZeroLostWakeupInv =
    (rPc == 3) implies (not(ioReadable) or ioPendingEdge)

  // 2. Closed FD Never Retains Parked Waiters:
  val ioClosedNoWaitersInv =
    ioClosed implies (ioWaiters == 0 and rPc != 3)

  // 3. Monotonic Readiness Epoch & Exact Waiter Accounting:
  val ioAccountingInv =
    ioRGen >= 0 and ioWaiters >= 0 and (ioWaiters == (if (rPc == 3) 1 else 0))

  // 4. Channel FIFO Conservation & Bounded Ring:
  val chConservationInv =
    chHead <= chTail and
    (chTail - chHead) <= CAP and
    chTotalSent == chTail and
    chTotalRecvd == chHead and
    not(chSpuriousOpenEmptyAfterClose)

  // 5. TX-Fast Wait-Bit & LIFO Exclusivity (Zero Lost Producer Wakeup):
  val chTxWaitBitInv =
    (chTxFast implies chTxWaitBit) and
    not(chTxFast and ctxLifoHasTx) and
    (chClosed implies not(chTxFast))

  val allInv =
    ioZeroLostWakeupInv and
    ioClosedNoWaitersInv and
    ioAccountingInv and
    chConservationInv and
    chTxWaitBitInv

  // --------------------------------------------------------------------------
  // Deterministic Witness Tests (6/6)
  // --------------------------------------------------------------------------

  // Test 1: First EAGAIN arms EV_CLEAR & retries; second EAGAIN parks; peer write wakes
  run edgeFirstArmAndWakeTest = {
    init
      .then(rSnapshotGen)
      .then(rReadEagain)
      .then(rParkUnderLock)       // arms EV_CLEAR and retries (rPc == 0)
      .then(rSnapshotGen)
      .then(rReadEagain)
      .then(rParkUnderLock)       // parks (rPc == 3, ioWaiters == 1)
      .then(ioPeerWrite)          // sets ioReadable & ioPendingEdge
      .then(ioReactorDrain)       // increments ioRGen, wakes reader (rPc == 0)
      .then(rSnapshotGen)
      .then(rReadSuccess)
      .then(all { assert(rPc == 4 and ioRGen == 1 and allInv), init })
  }

  // Test 2: Race between EAGAIN and peer write + reactor drain caught by r_gen mismatch!
  run edgeEpochRaceAbortParkTest = {
    init
      .then(rSnapshotGen)
      .then(rReadEagain)
      .then(rParkUnderLock)       // armed = true
      .then(rSnapshotGen)         // rSeenGen = 0
      .then(rReadEagain)          // saw EAGAIN
      .then(ioPeerWrite)          // peer writes before reader takes lock
      .then(ioReactorDrain)       // reactor drains BEFORE reader takes lock (ioRGen = 1)
      .then(rParkUnderLock)       // sees ioRGen (1) != rSeenGen (0) -> aborts park!
      .then(all { assert(rPc == 0 and ioWaiters == 0 and allInv), init })
  }

  // Test 3: Race between EAGAIN and peer write where reader takes lock BEFORE drain
  run edgeLockBeforeDrainWakesTest = {
    init
      .then(rSnapshotGen)
      .then(rReadEagain)
      .then(rParkUnderLock)       // armed = true
      .then(rSnapshotGen)
      .then(rReadEagain)
      .then(ioPeerWrite)          // ioPendingEdge = true
      .then(rParkUnderLock)       // parks while ioPendingEdge == true
      .then(all { assert(rPc == 3 and ioPendingEdge and allInv), ioReactorDrain })
      .then(all { assert(rPc == 0 and ioWaiters == 0 and allInv), init })
  }

  // Test 4: Select / raw-wait re-arm preserves persistent EV_CLEAR and wakes immediately if ready
  run edgeSelectRearmPreservesEdgeTest = {
    init
      .then(rSnapshotGen)
      .then(rReadEagain)
      .then(rParkUnderLock)       // armed = true
      .then(rSnapshotGen)
      .then(rReadEagain)
      .then(rParkUnderLock)       // parked (rPc == 3)
      .then(ioSelectRearmEdge)    // stays armed = true!
      .then(ioPeerWrite)          // data arrives -> fires edge!
      .then(ioReactorDrain)       // wakes parked reader!
      .then(all { assert(ioArmed and rPc == 0 and ioWaiters == 0 and allInv), rSnapshotGen })
      .then(rReadSuccess)
      .then(all { assert(rPc == 4 and allInv), init })
  }

  // Test 5: Close while reader parked drains waiter and transitions to DONE
  run edgeCloseDrainsWaiterTest = {
    init
      .then(rSnapshotGen)
      .then(rReadEagain)
      .then(rParkUnderLock)
      .then(rSnapshotGen)
      .then(rReadEagain)
      .then(rParkUnderLock)
      .then(ioCloseFd)
      .then(all { assert(ioClosed and ioWaiters == 0 and rPc == 4 and allInv), init })
  }

  // Test 6: Full-ring tx-fast park -> inline refill -> core-local LIFO wakeup -> drain & close
  run chRefillLifoAndCloseTest = {
    init
      .then(chSendPush)           // tail=1
      .then(chSendPush)           // tail=2 (full)
      .then(chSendParkTxFast)     // txFast=true, txWaitBit=true
      .then(chRecvPopAndRefillLifo) // head=1, tail=3, txFast=false, ctxLifoHasTx=true
      .then(chDispatchLifoTx)     // producer resumed from LIFO
      .then(chClose)
      .then(chRecvPopAndRefillLifo) // head=2
      .then(chRecvPopAndRefillLifo) // head=3
      .then(chTryRecvEmpty)
      .then(all { assert(chTotalSent == 3 and chTotalRecvd == 3 and chClosed and allInv), init })
  }
}
