// Stage M15 (Phase C68):
// 1. Gerbil :std/control Scope-Matched Zero-Allocation tail: Perform Elision
//    (exact ##with-exception-handler identity vs intervening catch/dynamic-wind fallback)
// 2. Gambit (gambit fiber) Blocking Batched Vyukov Channel Primitives
//    (fiber-send-batch! / fiber-recv-batch! full-delivery, non-empty recv, pre-close drain)

module gerbil_tail_elision_and_blocking_batch_channel_smp {

  pure val CAP = 4

  // --- Part A: Gerbil scope-matched tail: elision state ---
  var frameEh: int         // EH installed by ##with-exception-handler on handler entry
  var frameDw: int         // DW depth on handler entry
  var curEh: int           // current thread's ##current-exception-handler
  var curDw: int           // current thread's dynwind depth
  var elidedCount: int     // count of zero-alloc elided tail: performs
  var fallbackCount: int   // count of transactional cleanup-eh fallback tail: performs
  var unsafeElision: bool  // true if elision fired despite EH or DW mismatch
  var leakedHandlers: bool // true if exception escaped without restoring handlers

  // --- Part B: Blocking batched Vyukov channel state ---
  var ringTail: int
  var ringHead: int
  var closed: bool
  var sentTotal: int
  var recvdTotal: int
  var sendBatchPending: int // remaining items in an in-progress blocking fiber-send-batch!
  var zeroOpenRecvBug: bool // true if blocking fiber-recv-batch! returned 0 on open channel
  var prematureEofBug: bool // true if blocking fiber-recv-batch! returned EOF while ringHead < ringTail

  action init = all {
    frameEh' = 1,
    frameDw' = 1,
    curEh' = 1,
    curDw' = 1,
    elidedCount' = 0,
    fallbackCount' = 0,
    unsafeElision' = false,
    leakedHandlers' = false,
    ringTail' = 0,
    ringHead' = 0,
    closed' = false,
    sentTotal' = 0,
    recvdTotal' = 0,
    sendBatchPending' = 0,
    zeroOpenRecvBug' = false,
    prematureEofBug' = false,
  }

  // Enter an inner with-catch (changes curEh so scope no longer matches)
  action enterInnerCatch = all {
    curEh == frameEh,
    frameEh' = frameEh,
    frameDw' = frameDw,
    curEh' = curEh + 1,
    curDw' = curDw,
    elidedCount' = elidedCount,
    fallbackCount' = fallbackCount,
    unsafeElision' = unsafeElision,
    leakedHandlers' = leakedHandlers,
    ringTail' = ringTail,
    ringHead' = ringHead,
    closed' = closed,
    sentTotal' = sentTotal,
    recvdTotal' = recvdTotal,
    sendBatchPending' = sendBatchPending,
    zeroOpenRecvBug' = zeroOpenRecvBug,
    prematureEofBug' = prematureEofBug,
  }

  action exitInnerCatch = all {
    curEh > frameEh,
    frameEh' = frameEh,
    frameDw' = frameDw,
    curEh' = curEh - 1,
    curDw' = curDw,
    elidedCount' = elidedCount,
    fallbackCount' = fallbackCount,
    unsafeElision' = unsafeElision,
    leakedHandlers' = leakedHandlers,
    ringTail' = ringTail,
    ringHead' = ringHead,
    closed' = closed,
    sentTotal' = sentTotal,
    recvdTotal' = recvdTotal,
    sendBatchPending' = sendBatchPending,
    zeroOpenRecvBug' = zeroOpenRecvBug,
    prematureEofBug' = prematureEofBug,
  }

  // Enter/exit an inner dynamic-wind (changes curDw so scope no longer matches)
  action enterInnerDw = all {
    curDw == frameDw,
    frameEh' = frameEh,
    frameDw' = frameDw,
    curEh' = curEh,
    curDw' = curDw + 1,
    elidedCount' = elidedCount,
    fallbackCount' = fallbackCount,
    unsafeElision' = unsafeElision,
    leakedHandlers' = leakedHandlers,
    ringTail' = ringTail,
    ringHead' = ringHead,
    closed' = closed,
    sentTotal' = sentTotal,
    recvdTotal' = recvdTotal,
    sendBatchPending' = sendBatchPending,
    zeroOpenRecvBug' = zeroOpenRecvBug,
    prematureEofBug' = prematureEofBug,
  }

  action exitInnerDw = all {
    curDw > frameDw,
    frameEh' = frameEh,
    frameDw' = frameDw,
    curEh' = curEh,
    curDw' = curDw - 1,
    elidedCount' = elidedCount,
    fallbackCount' = fallbackCount,
    unsafeElision' = unsafeElision,
    leakedHandlers' = leakedHandlers,
    ringTail' = ringTail,
    ringHead' = ringHead,
    closed' = closed,
    sentTotal' = sentTotal,
    recvdTotal' = recvdTotal,
    sendBatchPending' = sendBatchPending,
    zeroOpenRecvBug' = zeroOpenRecvBug,
    prematureEofBug' = prematureEofBug,
  }

  // Scope-matched zero-allocation tail: perform (fires iff curEh == frameEh and curDw == frameDw)
  action tailPerformElided = all {
    curEh == frameEh,
    curDw == frameDw,
    frameEh' = frameEh,
    frameDw' = frameDw,
    curEh' = curEh,
    curDw' = curDw,
    elidedCount' = elidedCount + 1,
    fallbackCount' = fallbackCount,
    unsafeElision' = (unsafeElision or (curEh != frameEh) or (curDw != frameDw)),
    leakedHandlers' = leakedHandlers,
    ringTail' = ringTail,
    ringHead' = ringHead,
    closed' = closed,
    sentTotal' = sentTotal,
    recvdTotal' = recvdTotal,
    sendBatchPending' = sendBatchPending,
    zeroOpenRecvBug' = zeroOpenRecvBug,
    prematureEofBug' = prematureEofBug,
  }

  // Fallback transactional cleanup-eh tail: perform (when inner catch or DW intervenes)
  action tailPerformFallback = all {
    (curEh != frameEh) or (curDw != frameDw),
    frameEh' = frameEh,
    frameDw' = frameDw,
    curEh' = curEh,
    curDw' = curDw,
    elidedCount' = elidedCount,
    fallbackCount' = fallbackCount + 1,
    unsafeElision' = unsafeElision,
    leakedHandlers' = false, // transactional cleanup-eh restores handlers before inner catcher / after-thunk
    ringTail' = ringTail,
    ringHead' = ringHead,
    closed' = closed,
    sentTotal' = sentTotal,
    recvdTotal' = recvdTotal,
    sendBatchPending' = sendBatchPending,
    zeroOpenRecvBug' = zeroOpenRecvBug,
    prematureEofBug' = prematureEofBug,
  }

  // Begin a blocking fiber-send-batch! of n items (1 <= n <= 6)
  action startBlockingSendBatch(n: int): bool = all {
    not(closed),
    sendBatchPending == 0,
    n >= 1,
    frameEh' = frameEh,
    frameDw' = frameDw,
    curEh' = curEh,
    curDw' = curDw,
    elidedCount' = elidedCount,
    fallbackCount' = fallbackCount,
    unsafeElision' = unsafeElision,
    leakedHandlers' = leakedHandlers,
    ringTail' = ringTail,
    ringHead' = ringHead,
    closed' = closed,
    sentTotal' = sentTotal,
    recvdTotal' = recvdTotal,
    sendBatchPending' = n,
    zeroOpenRecvBug' = zeroOpenRecvBug,
    prematureEofBug' = prematureEofBug,
  }

  // Advance blocking fiber-send-batch! by pushing k = min(sendBatchPending, free) items
  action stepBlockingSendBatch = {
    val free = CAP - (ringTail - ringHead)
    val k = if (sendBatchPending < free) sendBatchPending else free
    all {
      not(closed),
      sendBatchPending > 0,
      free > 0,
      frameEh' = frameEh,
      frameDw' = frameDw,
      curEh' = curEh,
      curDw' = curDw,
      elidedCount' = elidedCount,
      fallbackCount' = fallbackCount,
      unsafeElision' = unsafeElision,
      leakedHandlers' = leakedHandlers,
      ringTail' = ringTail + k,
      ringHead' = ringHead,
      closed' = closed,
      sentTotal' = sentTotal + k,
      recvdTotal' = recvdTotal,
      sendBatchPending' = sendBatchPending - k,
      zeroOpenRecvBug' = zeroOpenRecvBug,
      prematureEofBug' = prematureEofBug,
    }
  }

  // Blocking fiber-recv-batch! of up to maxCount items: pops k = min(maxCount, avail) >= 1
  action blockingRecvBatch(maxCount: int): bool = {
    val avail = ringTail - ringHead
    val k = if (maxCount < avail) maxCount else avail
    all {
      maxCount >= 1,
      avail >= 1,
      frameEh' = frameEh,
      frameDw' = frameDw,
      curEh' = curEh,
      curDw' = curDw,
      elidedCount' = elidedCount,
      fallbackCount' = fallbackCount,
      unsafeElision' = unsafeElision,
      leakedHandlers' = leakedHandlers,
      ringTail' = ringTail,
      ringHead' = ringHead + k,
      closed' = closed,
      sentTotal' = sentTotal,
      recvdTotal' = recvdTotal + k,
      sendBatchPending' = sendBatchPending,
      zeroOpenRecvBug' = (zeroOpenRecvBug or (k == 0)),
      prematureEofBug' = prematureEofBug,
    }
  }

  // Close channel (cancels any unpushed remainder in pending send-batch cleanly via error)
  action closeChan = all {
    not(closed),
    frameEh' = frameEh,
    frameDw' = frameDw,
    curEh' = curEh,
    curDw' = curDw,
    elidedCount' = elidedCount,
    fallbackCount' = fallbackCount,
    unsafeElision' = unsafeElision,
    leakedHandlers' = leakedHandlers,
    ringTail' = ringTail,
    ringHead' = ringHead,
    closed' = true,
    sentTotal' = sentTotal,
    recvdTotal' = recvdTotal,
    sendBatchPending' = 0,
    zeroOpenRecvBug' = zeroOpenRecvBug,
    prematureEofBug' = prematureEofBug,
  }

  // Blocking fiber-recv-batch! returns EOF only when closed AND ringHead == ringTail
  action blockingRecvEof = all {
    closed,
    ringHead == ringTail,
    frameEh' = frameEh,
    frameDw' = frameDw,
    curEh' = curEh,
    curDw' = curDw,
    elidedCount' = elidedCount,
    fallbackCount' = fallbackCount,
    unsafeElision' = unsafeElision,
    leakedHandlers' = leakedHandlers,
    ringTail' = ringTail,
    ringHead' = ringHead,
    closed' = closed,
    sentTotal' = sentTotal,
    recvdTotal' = recvdTotal,
    sendBatchPending' = sendBatchPending,
    zeroOpenRecvBug' = zeroOpenRecvBug,
    prematureEofBug' = (prematureEofBug or (ringHead < ringTail)),
  }

  action step = any {
    enterInnerCatch,
    exitInnerCatch,
    enterInnerDw,
    exitInnerDw,
    tailPerformElided,
    tailPerformFallback,
    startBlockingSendBatch(2),
    startBlockingSendBatch(6),
    stepBlockingSendBatch,
    blockingRecvBatch(2),
    blockingRecvBatch(4),
    closeChan,
    blockingRecvEof,
  }

  val inv = and {
    not(unsafeElision),
    not(leakedHandlers),
    ringTail >= ringHead,
    ringTail - ringHead <= CAP,
    sentTotal == recvdTotal + (ringTail - ringHead),
    not(zeroOpenRecvBug),
    not(prematureEofBug),
  }

  // 5 Unit Tests
  run scopeMatchedElisionHitsDirectlyTest =
    init
      .then(tailPerformElided)
      .then(tailPerformElided)
      .then(all {
        assert(elidedCount == 2),
        assert(fallbackCount == 0),
        assert(inv),
        enterInnerCatch,
      })

  run innerCatchForcesTransactionalFallbackTest =
    init
      .then(enterInnerCatch)
      .then(tailPerformFallback)
      .then(exitInnerCatch)
      .then(tailPerformElided)
      .then(all {
        assert(elidedCount == 1),
        assert(fallbackCount == 1),
        assert(inv),
        closeChan,
      })

  run innerDynwindForcesTransactionalFallbackTest =
    init
      .then(enterInnerDw)
      .then(tailPerformFallback)
      .then(exitInnerDw)
      .then(tailPerformElided)
      .then(all {
        assert(elidedCount == 1),
        assert(fallbackCount == 1),
        assert(inv),
        closeChan,
      })

  run blockingSendBatchExceedingCapCompletesFullyTest =
    init
      .then(startBlockingSendBatch(6))
      .then(stepBlockingSendBatch) // pushes 4, 2 remain pending
      .then(blockingRecvBatch(2))  // frees 2 slots
      .then(stepBlockingSendBatch) // pushes remaining 2 -> pending == 0
      .then(blockingRecvBatch(4))  // drains all 4
      .then(all {
        assert(sendBatchPending == 0),
        assert(sentTotal == 6),
        assert(recvdTotal == 6),
        assert(inv),
        closeChan,
      })

  run blockingRecvBatchDrainsBeforeEofTest =
    init
      .then(startBlockingSendBatch(3))
      .then(stepBlockingSendBatch)
      .then(closeChan)
      .then(blockingRecvBatch(2))
      .then(blockingRecvBatch(2))
      .then(blockingRecvEof)
      .then(all {
        assert(sentTotal == 3),
        assert(recvdTotal == 3),
        assert(inv),
        blockingRecvEof,
      })
}
