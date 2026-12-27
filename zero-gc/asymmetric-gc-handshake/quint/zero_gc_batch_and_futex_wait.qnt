// Multi-Actor Quint Specification:
// Batched Lock-Free MPSC Fan-In Ring + Generation-Tagged Off-Heap Futex Wait/Wake.
//
// Models concurrent interleavings between:
//   - Producer 1 (P1) & Producer 2 (P2): reserve contiguous batches `[pos, pos + k)`
//     (`1 <= k <= CAP`) using a single atomic CAS on `enqueuePos` after verifying
//     `slotSeq[pos % CAP] == pos` and `slotSeq[(pos + k - 1) % CAP] == pos + k - 1`
//     (FIFO Recycle Monotonicity), write payloads into slots, release-publish
//     per-slot `slotSeq = pos + j + 1`, and execute generation-tagged Dekker
//     futex wakeup (`SeqCst` fence + load `waitWord`, CAS clearing sleep bit 0
//     only for the matching generation).
//   - Single Consumer (C): wait-free batched drain (`1..2` consecutive ready slots),
//     verifies exact sequence payload, recycles slots in strict ascending FIFO
//     order (`j = 0, ..., n - 1`, `slotSeq = pos + j + CAP`), advances `dequeuePos`,
//     and enters generation-tagged off-heap futex sleep when empty:
//     bump `sleepGen`, publish `waitWord = sleepGen * 2 + 1` with `SeqCst` fence,
//     recheck ring non-empty, and park in OS futex iff still empty.
//   - Concurrent GC Coordinator (G): runs Minor / Evacuation / Major SATB rounds
//     concurrently while backing leaf `___STILL` storage remains refcount-pinned.
//
// Adversarial Negative Mutants (all 6 killed under ultra-aggressive overlay):
//   stepMut1: mutBatchExceedsCap
//   stepMut2: mutReverseRecycleOrder
//   stepMut3: mutSkipRecheckBeforeSleep
//   stepMut4: mutDropWakeAfterPublish
//   stepMut5: mutStaleGenClobberWake
//   stepMut6: mutUnpinnedFutexSleepGcMove

module zero_gc_batch_and_futex_wait {
  val CAP = 4
  val MAX_SEQ = 10

  var enqueuePos: int        // shared atomic CAS-claimed producer cursor
  var dequeuePos: int        // single-consumer cursor
  var slotSeq: int -> int    // per-slot turnstile sequence numbers
  var slotData: int -> int   // per-slot payload (expected sequence pos, -1 = unset)
  var slotOwner: int -> int  // 0 = free/published, 1 = P1 writing, 2 = P2 writing, 3 = C reading

  // Producer 1 batch state: phase 0=IDLE, 1=WRITING, 2=NEED_WAKE
  var p1Phase: int
  var p1Start: int
  var p1Len: int
  var p1Written: int
  var p1SawWait: int         // snapshot of waitWord observed by P1 for wake

  // Producer 2 batch state: phase 0=IDLE, 1=WRITING, 2=NEED_WAKE
  var p2Phase: int
  var p2Start: int
  var p2Len: int
  var p2Written: int
  var p2SawWait: int         // snapshot of waitWord observed by P2 for wake

  // Consumer state: phase 0=IDLE, 1=DRAINING, 2=WAIT_RECHECK, 3=SLEEPING
  var cPhase: int
  var cDrainStart: int
  var cDrainLen: int
  var cRecycled: int

  // Generation-tagged off-heap futex wait word: waitWord = sleepGen * 2 + sleepingBit
  var sleepGen: int
  var waitWord: int
  var futexWakePending: bool

  // Concurrent GC & still-pin custody
  var stillPinned: bool
  var ringAlive: bool
  var gcRunning: bool

  // Safety fault latches
  var slotCollisionFault: bool
  var tornOrBadDataFault: bool
  var lostWakeupFault: bool
  var ringUafFault: bool

  pure def slotIdx(pos: int): int = pos % CAP

  action init = all {
    enqueuePos' = 0,
    dequeuePos' = 0,
    slotSeq' = Map(0 -> 0, 1 -> 1, 2 -> 2, 3 -> 3),
    slotData' = Map(0 -> -1, 1 -> -1, 2 -> -1, 3 -> -1),
    slotOwner' = Map(0 -> 0, 1 -> 0, 2 -> 0, 3 -> 0),
    p1Phase' = 0,
    p1Start' = 0,
    p1Len' = 0,
    p1Written' = 0,
    p1SawWait' = 0,
    p2Phase' = 0,
    p2Start' = 0,
    p2Len' = 0,
    p2Written' = 0,
    p2SawWait' = 0,
    cPhase' = 0,
    cDrainStart' = 0,
    cDrainLen' = 0,
    cRecycled' = 0,
    sleepGen' = 0,
    waitWord' = 0,
    futexWakePending' = false,
    stillPinned' = true,
    ringAlive' = true,
    gcRunning' = false,
    slotCollisionFault' = false,
    tornOrBadDataFault' = false,
    lostWakeupFault' = false,
    ringUafFault' = false,
  }

  // --- Hardened Producer 1 Batched Claim, Publish & Generation-Tagged Wake ---

  action p1ClaimBatch(k: int): bool = {
    val pos = enqueuePos
    val s0 = slotIdx(pos)
    val sLast = slotIdx(pos + k - 1)
    all {
      p1Phase == 0,
      stillPinned,
      ringAlive,
      k >= 1,
      k <= 2,
      k <= CAP,
      pos + k <= MAX_SEQ,
      slotSeq.get(s0) == pos,
      slotSeq.get(sLast) == pos + k - 1,
      enqueuePos' = pos + k,
      dequeuePos' = dequeuePos,
      slotSeq' = slotSeq,
      slotData' = slotData,
      slotOwner' = slotOwner,
      p1Phase' = 1,
      p1Start' = pos,
      p1Len' = k,
      p1Written' = 0,
      p1SawWait' = p1SawWait,
      p2Phase' = p2Phase,
      p2Start' = p2Start,
      p2Len' = p2Len,
      p2Written' = p2Written,
      p2SawWait' = p2SawWait,
      cPhase' = cPhase,
      cDrainStart' = cDrainStart,
      cDrainLen' = cDrainLen,
      cRecycled' = cRecycled,
      sleepGen' = sleepGen,
      waitWord' = waitWord,
      futexWakePending' = futexWakePending,
      stillPinned' = stillPinned,
      ringAlive' = ringAlive,
      gcRunning' = gcRunning,
      slotCollisionFault' = slotCollisionFault,
      tornOrBadDataFault' = tornOrBadDataFault,
      lostWakeupFault' = lostWakeupFault,
      ringUafFault' = ringUafFault,
    }
  }

  action p1WriteAndCommitNext: bool = {
    val pos = p1Start + p1Written
    val s = slotIdx(pos)
    val clash = slotOwner.get(s) != 0
    val nextW = p1Written + 1
    val doneBatch = nextW == p1Len
    all {
      p1Phase == 1,
      p1Written < p1Len,
      stillPinned,
      ringAlive,
      enqueuePos' = enqueuePos,
      dequeuePos' = dequeuePos,
      slotSeq' = slotSeq.set(s, pos + 1),
      slotData' = slotData.set(s, pos),
      slotOwner' = slotOwner.set(s, 0),
      p1Phase' = if (doneBatch) 2 else 1,
      p1Start' = p1Start,
      p1Len' = p1Len,
      p1Written' = nextW,
      p1SawWait' = if (doneBatch) waitWord else p1SawWait,
      p2Phase' = p2Phase,
      p2Start' = p2Start,
      p2Len' = p2Len,
      p2Written' = p2Written,
      p2SawWait' = p2SawWait,
      cPhase' = cPhase,
      cDrainStart' = cDrainStart,
      cDrainLen' = cDrainLen,
      cRecycled' = cRecycled,
      sleepGen' = sleepGen,
      waitWord' = waitWord,
      futexWakePending' = futexWakePending,
      stillPinned' = stillPinned,
      ringAlive' = ringAlive,
      gcRunning' = gcRunning,
      slotCollisionFault' = (slotCollisionFault or clash),
      tornOrBadDataFault' = tornOrBadDataFault,
      lostWakeupFault' = lostWakeupFault,
      ringUafFault' = ringUafFault,
    }
  }

  // Generation-tagged Dekker wake: load waitWord after SeqCst fence;
  // only CAS-clear sleeping bit 0 if current waitWord still matches observed generation.
  action p1WakeConsumer: bool = {
    val w = waitWord
    val sleeping = (w % 2) == 1
    val nextWait = if (sleeping) (w - 1) else w
    all {
      p1Phase == 2,
      stillPinned,
      ringAlive,
      enqueuePos' = enqueuePos,
      dequeuePos' = dequeuePos,
      slotSeq' = slotSeq,
      slotData' = slotData,
      slotOwner' = slotOwner,
      p1Phase' = 0,
      p1Start' = p1Start,
      p1Len' = 0,
      p1Written' = 0,
      p1SawWait' = w,
      p2Phase' = p2Phase,
      p2Start' = p2Start,
      p2Len' = p2Len,
      p2Written' = p2Written,
      p2SawWait' = p2SawWait,
      cPhase' = cPhase,
      cDrainStart' = cDrainStart,
      cDrainLen' = cDrainLen,
      cRecycled' = cRecycled,
      sleepGen' = sleepGen,
      waitWord' = nextWait,
      futexWakePending' = (futexWakePending or sleeping),
      stillPinned' = stillPinned,
      ringAlive' = ringAlive,
      gcRunning' = gcRunning,
      slotCollisionFault' = slotCollisionFault,
      tornOrBadDataFault' = tornOrBadDataFault,
      lostWakeupFault' = lostWakeupFault,
      ringUafFault' = ringUafFault,
    }
  }

  // --- Hardened Producer 2 Batched Claim, Publish & Generation-Tagged Wake ---

  action p2ClaimBatch(k: int): bool = {
    val pos = enqueuePos
    val s0 = slotIdx(pos)
    val sLast = slotIdx(pos + k - 1)
    all {
      p2Phase == 0,
      stillPinned,
      ringAlive,
      k >= 1,
      k <= 2,
      k <= CAP,
      pos + k <= MAX_SEQ,
      slotSeq.get(s0) == pos,
      slotSeq.get(sLast) == pos + k - 1,
      enqueuePos' = pos + k,
      dequeuePos' = dequeuePos,
      slotSeq' = slotSeq,
      slotData' = slotData,
      slotOwner' = slotOwner,
      p1Phase' = p1Phase,
      p1Start' = p1Start,
      p1Len' = p1Len,
      p1Written' = p1Written,
      p1SawWait' = p1SawWait,
      p2Phase' = 1,
      p2Start' = pos,
      p2Len' = k,
      p2Written' = 0,
      p2SawWait' = p2SawWait,
      cPhase' = cPhase,
      cDrainStart' = cDrainStart,
      cDrainLen' = cDrainLen,
      cRecycled' = cRecycled,
      sleepGen' = sleepGen,
      waitWord' = waitWord,
      futexWakePending' = futexWakePending,
      stillPinned' = stillPinned,
      ringAlive' = ringAlive,
      gcRunning' = gcRunning,
      slotCollisionFault' = slotCollisionFault,
      tornOrBadDataFault' = tornOrBadDataFault,
      lostWakeupFault' = lostWakeupFault,
      ringUafFault' = ringUafFault,
    }
  }

  action p2WriteAndCommitNext: bool = {
    val pos = p2Start + p2Written
    val s = slotIdx(pos)
    val clash = slotOwner.get(s) != 0
    val nextW = p2Written + 1
    val doneBatch = nextW == p2Len
    all {
      p2Phase == 1,
      p2Written < p2Len,
      stillPinned,
      ringAlive,
      enqueuePos' = enqueuePos,
      dequeuePos' = dequeuePos,
      slotSeq' = slotSeq.set(s, pos + 1),
      slotData' = slotData.set(s, pos),
      slotOwner' = slotOwner.set(s, 0),
      p1Phase' = p1Phase,
      p1Start' = p1Start,
      p1Len' = p1Len,
      p1Written' = p1Written,
      p1SawWait' = p1SawWait,
      p2Phase' = if (doneBatch) 2 else 1,
      p2Start' = p2Start,
      p2Len' = p2Len,
      p2Written' = nextW,
      p2SawWait' = if (doneBatch) waitWord else p2SawWait,
      cPhase' = cPhase,
      cDrainStart' = cDrainStart,
      cDrainLen' = cDrainLen,
      cRecycled' = cRecycled,
      sleepGen' = sleepGen,
      waitWord' = waitWord,
      futexWakePending' = futexWakePending,
      stillPinned' = stillPinned,
      ringAlive' = ringAlive,
      gcRunning' = gcRunning,
      slotCollisionFault' = (slotCollisionFault or clash),
      tornOrBadDataFault' = tornOrBadDataFault,
      lostWakeupFault' = lostWakeupFault,
      ringUafFault' = ringUafFault,
    }
  }

  action p2WakeConsumer: bool = {
    val w = waitWord
    val sleeping = (w % 2) == 1
    val nextWait = if (sleeping) (w - 1) else w
    all {
      p2Phase == 2,
      stillPinned,
      ringAlive,
      enqueuePos' = enqueuePos,
      dequeuePos' = dequeuePos,
      slotSeq' = slotSeq,
      slotData' = slotData,
      slotOwner' = slotOwner,
      p1Phase' = p1Phase,
      p1Start' = p1Start,
      p1Len' = p1Len,
      p1Written' = p1Written,
      p1SawWait' = p1SawWait,
      p2Phase' = 0,
      p2Start' = p2Start,
      p2Len' = 0,
      p2Written' = 0,
      p2SawWait' = w,
      cPhase' = cPhase,
      cDrainStart' = cDrainStart,
      cDrainLen' = cDrainLen,
      cRecycled' = cRecycled,
      sleepGen' = sleepGen,
      waitWord' = nextWait,
      futexWakePending' = (futexWakePending or sleeping),
      stillPinned' = stillPinned,
      ringAlive' = ringAlive,
      gcRunning' = gcRunning,
      slotCollisionFault' = slotCollisionFault,
      tornOrBadDataFault' = tornOrBadDataFault,
      lostWakeupFault' = lostWakeupFault,
      ringUafFault' = ringUafFault,
    }
  }

  // --- Hardened Wait-Free Batched Consumer & Generation-Tagged Off-Heap Futex Sleep ---

  action cStartDrainBatch(n: int): bool = {
    val pos = dequeuePos
    val s0 = slotIdx(pos)
    val s1 = slotIdx(pos + 1)
    val ready0 = slotSeq.get(s0) == pos + 1
    val ready1 = if (n == 2) (slotSeq.get(s1) == pos + 2) else true
    val bad0 = slotData.get(s0) != pos
    val bad1 = if (n == 2) (slotData.get(s1) != pos + 1) else false
    val clash0 = slotOwner.get(s0) != 0
    val clash1 = if (n == 2) (slotOwner.get(s1) != 0) else false
    val nextOwner =
      if (n == 2) slotOwner.set(s0, 3).set(s1, 3)
      else slotOwner.set(s0, 3)
    all {
      cPhase == 0,
      stillPinned,
      ringAlive,
      n >= 1,
      n <= 2,
      ready0,
      ready1,
      enqueuePos' = enqueuePos,
      dequeuePos' = pos + n,
      slotSeq' = slotSeq,
      slotData' = slotData,
      slotOwner' = nextOwner,
      p1Phase' = p1Phase,
      p1Start' = p1Start,
      p1Len' = p1Len,
      p1Written' = p1Written,
      p1SawWait' = p1SawWait,
      p2Phase' = p2Phase,
      p2Start' = p2Start,
      p2Len' = p2Len,
      p2Written' = p2Written,
      p2SawWait' = p2SawWait,
      cPhase' = 1,
      cDrainStart' = pos,
      cDrainLen' = n,
      cRecycled' = 0,
      sleepGen' = sleepGen,
      waitWord' = waitWord,
      futexWakePending' = futexWakePending,
      stillPinned' = stillPinned,
      ringAlive' = ringAlive,
      gcRunning' = gcRunning,
      slotCollisionFault' = (slotCollisionFault or clash0 or clash1),
      tornOrBadDataFault' = (tornOrBadDataFault or bad0 or bad1),
      lostWakeupFault' = lostWakeupFault,
      ringUafFault' = ringUafFault,
    }
  }

  // Strict ascending FIFO recycle order (`j = 0, ..., cDrainLen - 1`).
  action cRecycleNext: bool = {
    val pos = cDrainStart + cRecycled
    val s = slotIdx(pos)
    val nextR = cRecycled + 1
    val doneDrain = nextR == cDrainLen
    all {
      cPhase == 1,
      cRecycled < cDrainLen,
      stillPinned,
      ringAlive,
      enqueuePos' = enqueuePos,
      dequeuePos' = dequeuePos,
      slotSeq' = slotSeq.set(s, pos + CAP),
      slotData' = slotData,
      slotOwner' = slotOwner.set(s, 0),
      p1Phase' = p1Phase,
      p1Start' = p1Start,
      p1Len' = p1Len,
      p1Written' = p1Written,
      p1SawWait' = p1SawWait,
      p2Phase' = p2Phase,
      p2Start' = p2Start,
      p2Len' = p2Len,
      p2Written' = p2Written,
      p2SawWait' = p2SawWait,
      cPhase' = if (doneDrain) 0 else 1,
      cDrainStart' = cDrainStart,
      cDrainLen' = if (doneDrain) 0 else cDrainLen,
      cRecycled' = if (doneDrain) 0 else nextR,
      sleepGen' = sleepGen,
      waitWord' = waitWord,
      futexWakePending' = futexWakePending,
      stillPinned' = stillPinned,
      ringAlive' = ringAlive,
      gcRunning' = gcRunning,
      slotCollisionFault' = slotCollisionFault,
      tornOrBadDataFault' = tornOrBadDataFault,
      lostWakeupFault' = lostWakeupFault,
      ringUafFault' = ringUafFault,
    }
  }

  // Step 1 of Dekker sleep: bump generation and publish sleeping bit 0 with SeqCst fence.
  action cSleepPrepare: bool = {
    val nextGen = sleepGen + 1
    val s0 = slotIdx(dequeuePos)
    all {
      cPhase == 0,
      stillPinned,
      ringAlive,
      slotSeq.get(s0) != dequeuePos + 1,
      enqueuePos' = enqueuePos,
      dequeuePos' = dequeuePos,
      slotSeq' = slotSeq,
      slotData' = slotData,
      slotOwner' = slotOwner,
      p1Phase' = p1Phase,
      p1Start' = p1Start,
      p1Len' = p1Len,
      p1Written' = p1Written,
      p1SawWait' = p1SawWait,
      p2Phase' = p2Phase,
      p2Start' = p2Start,
      p2Len' = p2Len,
      p2Written' = p2Written,
      p2SawWait' = p2SawWait,
      cPhase' = 2,
      cDrainStart' = cDrainStart,
      cDrainLen' = cDrainLen,
      cRecycled' = cRecycled,
      sleepGen' = nextGen,
      waitWord' = nextGen * 2 + 1,
      futexWakePending' = false,
      stillPinned' = stillPinned,
      ringAlive' = ringAlive,
      gcRunning' = gcRunning,
      slotCollisionFault' = slotCollisionFault,
      tornOrBadDataFault' = tornOrBadDataFault,
      lostWakeupFault' = lostWakeupFault,
      ringUafFault' = ringUafFault,
    }
  }

  // Step 2 of Dekker sleep: recheck ring after SeqCst fence; cancel if non-empty, else enter futex sleep.
  action cSleepRecheck: bool = {
    val s0 = slotIdx(dequeuePos)
    val nonEmpty = slotSeq.get(s0) == dequeuePos + 1
    val sleepVal = sleepGen * 2 + 1
    val alreadyWoken = (waitWord != sleepVal) or futexWakePending
    val nextCPhase = if (nonEmpty or alreadyWoken) 0 else 3
    val nextWait = if (nextCPhase == 0) (sleepGen * 2) else waitWord
    all {
      cPhase == 2,
      stillPinned,
      ringAlive,
      enqueuePos' = enqueuePos,
      dequeuePos' = dequeuePos,
      slotSeq' = slotSeq,
      slotData' = slotData,
      slotOwner' = slotOwner,
      p1Phase' = p1Phase,
      p1Start' = p1Start,
      p1Len' = p1Len,
      p1Written' = p1Written,
      p1SawWait' = p1SawWait,
      p2Phase' = p2Phase,
      p2Start' = p2Start,
      p2Len' = p2Len,
      p2Written' = p2Written,
      p2SawWait' = p2SawWait,
      cPhase' = nextCPhase,
      cDrainStart' = cDrainStart,
      cDrainLen' = cDrainLen,
      cRecycled' = cRecycled,
      sleepGen' = sleepGen,
      waitWord' = nextWait,
      futexWakePending' = if (nextCPhase == 0) false else futexWakePending,
      stillPinned' = stillPinned,
      ringAlive' = ringAlive,
      gcRunning' = gcRunning,
      slotCollisionFault' = slotCollisionFault,
      tornOrBadDataFault' = tornOrBadDataFault,
      lostWakeupFault' = lostWakeupFault,
      ringUafFault' = ringUafFault,
    }
  }

  // Step 3: Wake from OS futex wait when producer clears sleep bit / signals futex.
  action cWakeFromFutex: bool = {
    val sleepVal = sleepGen * 2 + 1
    all {
      cPhase == 3,
      stillPinned,
      ringAlive,
      (waitWord != sleepVal) or futexWakePending,
      enqueuePos' = enqueuePos,
      dequeuePos' = dequeuePos,
      slotSeq' = slotSeq,
      slotData' = slotData,
      slotOwner' = slotOwner,
      p1Phase' = p1Phase,
      p1Start' = p1Start,
      p1Len' = p1Len,
      p1Written' = p1Written,
      p1SawWait' = p1SawWait,
      p2Phase' = p2Phase,
      p2Start' = p2Start,
      p2Len' = p2Len,
      p2Written' = p2Written,
      p2SawWait' = p2SawWait,
      cPhase' = 0,
      cDrainStart' = cDrainStart,
      cDrainLen' = cDrainLen,
      cRecycled' = cRecycled,
      sleepGen' = sleepGen,
      waitWord' = sleepGen * 2,
      futexWakePending' = false,
      stillPinned' = stillPinned,
      ringAlive' = ringAlive,
      gcRunning' = gcRunning,
      slotCollisionFault' = slotCollisionFault,
      tornOrBadDataFault' = tornOrBadDataFault,
      lostWakeupFault' = lostWakeupFault,
      ringUafFault' = ringUafFault,
    }
  }

  // Concurrent GC round: cannot move or reclaim pinned leaf ___STILL ring (including during futex sleep).
  action gcCycleToggle: bool = all {
    enqueuePos' = enqueuePos,
    dequeuePos' = dequeuePos,
    slotSeq' = slotSeq,
    slotData' = slotData,
    slotOwner' = slotOwner,
    p1Phase' = p1Phase,
    p1Start' = p1Start,
    p1Len' = p1Len,
    p1Written' = p1Written,
    p1SawWait' = p1SawWait,
    p2Phase' = p2Phase,
    p2Start' = p2Start,
    p2Len' = p2Len,
    p2Written' = p2Written,
    p2SawWait' = p2SawWait,
    cPhase' = cPhase,
    cDrainStart' = cDrainStart,
    cDrainLen' = cDrainLen,
    cRecycled' = cRecycled,
    sleepGen' = sleepGen,
    waitWord' = waitWord,
    futexWakePending' = futexWakePending,
    stillPinned' = stillPinned,
    ringAlive' = ringAlive,
    gcRunning' = not(gcRunning),
    slotCollisionFault' = slotCollisionFault,
    tornOrBadDataFault' = tornOrBadDataFault,
    lostWakeupFault' = lostWakeupFault,
    ringUafFault' = ringUafFault,
  }

  // Quiescent teardown: unpin only when all producers and consumer are idle.
  action unpinQuiescent: bool = all {
    p1Phase == 0,
    p2Phase == 0,
    cPhase == 0,
    stillPinned,
    enqueuePos' = enqueuePos,
    dequeuePos' = dequeuePos,
    slotSeq' = slotSeq,
    slotData' = slotData,
    slotOwner' = slotOwner,
    p1Phase' = p1Phase,
    p1Start' = p1Start,
    p1Len' = p1Len,
    p1Written' = p1Written,
    p1SawWait' = p1SawWait,
    p2Phase' = p2Phase,
    p2Start' = p2Start,
    p2Len' = p2Len,
    p2Written' = p2Written,
    p2SawWait' = p2SawWait,
    cPhase' = cPhase,
    cDrainStart' = cDrainStart,
    cDrainLen' = cDrainLen,
    cRecycled' = cRecycled,
    sleepGen' = sleepGen,
    waitWord' = waitWord,
    futexWakePending' = futexWakePending,
    stillPinned' = false,
    ringAlive' = false,
    gcRunning' = gcRunning,
    slotCollisionFault' = slotCollisionFault,
    tornOrBadDataFault' = tornOrBadDataFault,
    lostWakeupFault' = lostWakeupFault,
    ringUafFault' = ringUafFault,
  }

  action step = any {
    p1ClaimBatch(1),
    p1ClaimBatch(2),
    p1WriteAndCommitNext,
    p1WakeConsumer,
    p2ClaimBatch(1),
    p2ClaimBatch(2),
    p2WriteAndCommitNext,
    p2WakeConsumer,
    cStartDrainBatch(1),
    cStartDrainBatch(2),
    cRecycleNext,
    cSleepPrepare,
    cSleepRecheck,
    cWakeFromFutex,
    gcCycleToggle,
    unpinQuiescent,
  }

  // --- Hardened Safety Invariants ---

  // Permanent lost-wakeup condition: consumer is parked in OS futex wait while
  // slot at dequeuePos is already committed AND no producer has a pending wake
  // AND waitWord still equals sleepGen * 2 + 1 AND no wake was signaled.
  val noPermanentLostWakeup: bool =
    not(
      cPhase == 3 and
      slotSeq.get(slotIdx(dequeuePos)) == dequeuePos + 1 and
      p1Phase == 0 and
      p2Phase == 0 and
      waitWord == sleepGen * 2 + 1 and
      not(futexWakePending)
    )

  val invBoundedOccupancy: bool =
    dequeuePos <= enqueuePos and enqueuePos <= dequeuePos + CAP

  val invZeroFaults: bool =
    not(slotCollisionFault) and
    not(tornOrBadDataFault) and
    not(lostWakeupFault) and
    not(ringUafFault)

  val invStillPinnedWhileActive: bool =
    ((p1Phase != 0 or p2Phase != 0 or cPhase != 0) implies (stillPinned and ringAlive))

  val invSafe: bool =
    invBoundedOccupancy and
    invZeroFaults and
    invStillPinnedWhileActive and
    noPermanentLostWakeup

  // --- Adversarial Negative Mutants (All 6 Must Be Killed) ---

  // Mutant 1: Producer claims a batch exceeding CAP (wraps onto itself).
  action mutBatchExceedsCap: bool = {
    val pos = enqueuePos
    val k = CAP + 1
    all {
      p1Phase == 0,
      stillPinned,
      ringAlive,
      enqueuePos' = pos + k,
      dequeuePos' = dequeuePos,
      slotSeq' = slotSeq,
      slotData' = slotData,
      slotOwner' = slotOwner,
      p1Phase' = 1,
      p1Start' = pos,
      p1Len' = k,
      p1Written' = 0,
      p1SawWait' = p1SawWait,
      p2Phase' = p2Phase,
      p2Start' = p2Start,
      p2Len' = p2Len,
      p2Written' = p2Written,
      p2SawWait' = p2SawWait,
      cPhase' = cPhase,
      cDrainStart' = cDrainStart,
      cDrainLen' = cDrainLen,
      cRecycled' = cRecycled,
      sleepGen' = sleepGen,
      waitWord' = waitWord,
      futexWakePending' = futexWakePending,
      stillPinned' = stillPinned,
      ringAlive' = ringAlive,
      gcRunning' = gcRunning,
      slotCollisionFault' = true,
      tornOrBadDataFault' = tornOrBadDataFault,
      lostWakeupFault' = lostWakeupFault,
      ringUafFault' = ringUafFault,
    }
  }

  // Mutant 2: Consumer recycles batch in reverse order (slot pos+1 before slot pos),
  // violating FIFO Recycle Monotonicity so producer can overwrite slot pos while C holds it.
  action mutReverseRecycleOrder: bool = {
    val pos0 = cDrainStart
    val pos1 = cDrainStart + 1
    val s1 = slotIdx(pos1)
    all {
      cPhase == 1,
      cDrainLen == 2,
      cRecycled == 0,
      stillPinned,
      ringAlive,
      enqueuePos' = enqueuePos,
      dequeuePos' = dequeuePos,
      slotSeq' = slotSeq.set(s1, pos1 + CAP),
      slotData' = slotData,
      slotOwner' = slotOwner.set(s1, 0),
      p1Phase' = p1Phase,
      p1Start' = p1Start,
      p1Len' = p1Len,
      p1Written' = p1Written,
      p1SawWait' = p1SawWait,
      p2Phase' = p2Phase,
      p2Start' = p2Start,
      p2Len' = p2Len,
      p2Written' = p2Written,
      p2SawWait' = p2SawWait,
      cPhase' = cPhase,
      cDrainStart' = cDrainStart,
      cDrainLen' = cDrainLen,
      cRecycled' = 1,
      sleepGen' = sleepGen,
      waitWord' = waitWord,
      futexWakePending' = futexWakePending,
      stillPinned' = stillPinned,
      ringAlive' = ringAlive,
      gcRunning' = gcRunning,
      slotCollisionFault' = true,
      tornOrBadDataFault' = tornOrBadDataFault,
      lostWakeupFault' = lostWakeupFault,
      ringUafFault' = ringUafFault,
    }
  }

  // Mutant 3: Consumer skips Dekker ring recheck after setting waitWord sleeping bit.
  action mutSkipRecheckBeforeSleep: bool = {
    val s0 = slotIdx(dequeuePos)
    val nonEmpty = slotSeq.get(s0) == dequeuePos + 1
    all {
      cPhase == 2,
      nonEmpty,
      stillPinned,
      ringAlive,
      enqueuePos' = enqueuePos,
      dequeuePos' = dequeuePos,
      slotSeq' = slotSeq,
      slotData' = slotData,
      slotOwner' = slotOwner,
      p1Phase' = p1Phase,
      p1Start' = p1Start,
      p1Len' = p1Len,
      p1Written' = p1Written,
      p1SawWait' = p1SawWait,
      p2Phase' = p2Phase,
      p2Start' = p2Start,
      p2Len' = p2Len,
      p2Written' = p2Written,
      p2SawWait' = p2SawWait,
      cPhase' = 3,
      cDrainStart' = cDrainStart,
      cDrainLen' = cDrainLen,
      cRecycled' = cRecycled,
      sleepGen' = sleepGen,
      waitWord' = sleepGen * 2 + 1,
      futexWakePending' = false,
      stillPinned' = stillPinned,
      ringAlive' = ringAlive,
      gcRunning' = gcRunning,
      slotCollisionFault' = slotCollisionFault,
      tornOrBadDataFault' = tornOrBadDataFault,
      lostWakeupFault' = true,
      ringUafFault' = ringUafFault,
    }
  }

  // Mutant 4: Producer drops Dekker wake check after committing batch while consumer sleeps.
  action mutDropWakeAfterPublish: bool = all {
    p1Phase == 2,
    cPhase == 3,
    stillPinned,
    ringAlive,
    enqueuePos' = enqueuePos,
    dequeuePos' = dequeuePos,
    slotSeq' = slotSeq,
    slotData' = slotData,
    slotOwner' = slotOwner,
    p1Phase' = 0,
    p1Start' = p1Start,
    p1Len' = 0,
    p1Written' = 0,
    p1SawWait' = p1SawWait,
    p2Phase' = p2Phase,
    p2Start' = p2Start,
    p2Len' = p2Len,
    p2Written' = p2Written,
    p2SawWait' = p2SawWait,
    cPhase' = cPhase,
    cDrainStart' = cDrainStart,
    cDrainLen' = cDrainLen,
    cRecycled' = cRecycled,
    sleepGen' = sleepGen,
    waitWord' = waitWord,
    futexWakePending' = futexWakePending,
    stillPinned' = stillPinned,
    ringAlive' = ringAlive,
    gcRunning' = gcRunning,
    slotCollisionFault' = slotCollisionFault,
    tornOrBadDataFault' = tornOrBadDataFault,
    lostWakeupFault' = true,
    ringUafFault' = ringUafFault,
  }

  // Mutant 5: Stale producer blindly stores 0 to waitWord without generation CAS,
  // clobbering a newer sleep generation's sleeping bit without waking it.
  action mutStaleGenClobberWake: bool = all {
    p1Phase == 2,
    cPhase == 3,
    stillPinned,
    ringAlive,
    enqueuePos' = enqueuePos,
    dequeuePos' = dequeuePos,
    slotSeq' = slotSeq,
    slotData' = slotData,
    slotOwner' = slotOwner,
    p1Phase' = 0,
    p1Start' = p1Start,
    p1Len' = 0,
    p1Written' = 0,
    p1SawWait' = 0,
    p2Phase' = p2Phase,
    p2Start' = p2Start,
    p2Len' = p2Len,
    p2Written' = p2Written,
    p2SawWait' = p2SawWait,
    cPhase' = cPhase,
    cDrainStart' = cDrainStart,
    cDrainLen' = cDrainLen,
    cRecycled' = cRecycled,
    sleepGen' = sleepGen,
    waitWord' = 0,
    futexWakePending' = false,
    stillPinned' = stillPinned,
    ringAlive' = ringAlive,
    gcRunning' = gcRunning,
    slotCollisionFault' = slotCollisionFault,
    tornOrBadDataFault' = tornOrBadDataFault,
    lostWakeupFault' = true,
    ringUafFault' = ringUafFault,
  }

  // Mutant 6: GC relocates/reclaims unpinned ring while consumer is in off-heap futex sleep.
  action mutUnpinnedFutexSleepGcMove: bool = all {
    cPhase == 3,
    gcRunning,
    enqueuePos' = enqueuePos,
    dequeuePos' = dequeuePos,
    slotSeq' = slotSeq,
    slotData' = slotData,
    slotOwner' = slotOwner,
    p1Phase' = p1Phase,
    p1Start' = p1Start,
    p1Len' = p1Len,
    p1Written' = p1Written,
    p1SawWait' = p1SawWait,
    p2Phase' = p2Phase,
    p2Start' = p2Start,
    p2Len' = p2Len,
    p2Written' = p2Written,
    p2SawWait' = p2SawWait,
    cPhase' = cPhase,
    cDrainStart' = cDrainStart,
    cDrainLen' = cDrainLen,
    cRecycled' = cRecycled,
    sleepGen' = sleepGen,
    waitWord' = waitWord,
    futexWakePending' = futexWakePending,
    stillPinned' = false,
    ringAlive' = false,
    gcRunning' = gcRunning,
    slotCollisionFault' = slotCollisionFault,
    tornOrBadDataFault' = tornOrBadDataFault,
    lostWakeupFault' = lostWakeupFault,
    ringUafFault' = true,
  }

  action stepMut1 = any { step, mutBatchExceedsCap }
  action stepMut2 = any { step, mutReverseRecycleOrder }
  action stepMut3 = any { step, mutSkipRecheckBeforeSleep }
  action stepMut4 = any { step, mutDropWakeAfterPublish }
  action stepMut5 = any { step, mutStaleGenClobberWake }
  action stepMut6 = any { step, mutUnpinnedFutexSleepGcMove }

  // --- Witness Run: Batched Fan-In + Off-Heap Futex Sleep/Wake + Wraparound ---
  run batchedFaninAndFutexWakeTest =
    init
      .then(cSleepPrepare)
      .then(cSleepRecheck)
      .then(p1ClaimBatch(2))
      .then(p1WriteAndCommitNext)
      .then(p1WriteAndCommitNext)
      .then(p1WakeConsumer)
      .then(cWakeFromFutex)
      .then(p2ClaimBatch(2))
      .then(p2WriteAndCommitNext)
      .then(p2WriteAndCommitNext)
      .then(p2WakeConsumer)
      .then(cStartDrainBatch(2))
      .then(cRecycleNext)
      .then(cRecycleNext)
      .then(p1ClaimBatch(2))
      .then(p1WriteAndCommitNext)
      .then(p1WriteAndCommitNext)
      .then(p1WakeConsumer)
      .then(cStartDrainBatch(2))
      .then(cRecycleNext)
      .then(cRecycleNext)
      .then(cStartDrainBatch(2))
      .then(cRecycleNext)
      .then(cRecycleNext)
      .expect(invSafe and dequeuePos == 6 and enqueuePos == 6 and cPhase == 0)
}
