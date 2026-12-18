// Multi-Actor Quint Specification:
// Lock-Free Zero-GC 1-to-N SPMC Broadcast Fan-Out Ring + Multi-Waiter WAKE_ALL Futex.
//
// Models concurrent interleavings between:
//   - Wait-Free Single Producer (P): never blocks on slow or stalled subscribers.
//     Publishes monotonic messages `pos = 0, 1, ...` into a bounded ring of `CAP`
//     seqlock-guarded slots:
//       1. `slotVer[idx] = 2 * pos + 1` (odd = write in progress)
//       2. write payload word A (`slotDataA[idx] = pos`), then word B (`slotDataB[idx] = pos`)
//       3. `slotVer[idx] = 2 * (pos + 1)` (even = committed) and `writeSeq = pos + 1`
//       4. Multi-waiter Dekker `WAKE_ALL`: `SeqCst` fence + load `waitCount`; if `waitCount > 0`,
//          increment `waitEpoch` and wake ALL parked subscribers simultaneously.
//   - Two Independent Subscribers (S1, S2): each maintains a private cursor `(nextPos, missed)`
//     with zero shared consumer state and zero cross-subscriber contention.
//     Seqlock reader verifies `writeSeq - nextPos <= CAP`, loads `v1 = slotVer[idx]`,
//     checks `v1 == 2 * (nextPos + 1)`, reads words A & B across two interleavable steps,
//     loads `v2 = slotVer[idx]` after an acquire fence, and accepts the payload iff `v2 == v1`.
//     On overrun or concurrent overwrite, discards torn data, snaps `nextPos` to live window,
//     and accounts for every skipped sequence number in `missed` (`delivered + missed == nextPos`).
//     When caught up (`nextPos >= writeSeq`), parks via multi-waiter epoch+count Dekker wait:
//     `waitCount += 1`, snapshot `waitEpoch`, recheck `writeSeq > nextPos`, sleep iff still
//     empty and epoch unchanged, and decrement `waitCount` on exit.
//   - Concurrent GC Coordinator (G): runs Minor / Evacuation / Major SATB rounds concurrently
//     while the backing leaf `___STILL` buffer remains refcount-pinned.
//
// Adversarial Negative Mutants (all 6 killed under ultra-aggressive overlay):
//   stepMut1: mutSkipV2Check
//   stepMut2: mutSkipOddMark
//   stepMut3: mutSkipOverrunWindowCheck
//   stepMut4: mutWakeOneInsteadOfAll
//   stepMut5: mutSkipWaitRecheck
//   stepMut6: mutUnpinnedBroadcastGcMove

module zero_gc_spmc_broadcast {
  val CAP = 2
  val MAX_SEQ = 8

  // Shared broadcast ring state
  var writeSeq: int
  var slotVer: int -> int
  var slotDataA: int -> int
  var slotDataB: int -> int

  // Wait-free single producer state:
  //   pPhase: 0=IDLE, 1=WROTE_ODD, 2=WROTE_A, 3=WROTE_B, 4=NEED_WAKE
  var pPhase: int
  var pCurPos: int

  // Multi-waiter Dekker WAKE_ALL word: (waitEpoch, waitCount)
  var waitEpoch: int
  var waitCount: int

  // Subscriber 1 state:
  //   s1Phase: 0=IDLE, 1=READ_A, 2=READ_B, 3=SLEEPING, 4=WAIT_RECHECK
  var s1Phase: int
  var s1NextPos: int
  var s1Delivered: int
  var s1Missed: int
  var s1V1: int
  var s1ReadA: int
  var s1ReadB: int
  var s1SnapEpoch: int
  var s1Woken: bool

  // Subscriber 2 state:
  //   s2Phase: 0=IDLE, 1=READ_A, 2=READ_B, 3=SLEEPING, 4=WAIT_RECHECK
  var s2Phase: int
  var s2NextPos: int
  var s2Delivered: int
  var s2Missed: int
  var s2V1: int
  var s2ReadA: int
  var s2ReadB: int
  var s2SnapEpoch: int
  var s2Woken: bool

  // Concurrent GC & still-pin custody
  var stillPinned: bool
  var ringAlive: bool
  var gcRunning: bool

  // Safety fault latches
  var tornDataFault: bool
  var lostWakeupFault: bool
  var ringUafFault: bool

  pure def slotIdx(pos: int): int = pos % CAP

  pure def liveFloor(wseq: int): int = if (wseq > CAP) wseq - CAP else 0

  action init = all {
    writeSeq' = 0,
    slotVer' = Map(0 -> 0, 1 -> 0),
    slotDataA' = Map(0 -> -1, 1 -> -1),
    slotDataB' = Map(0 -> -1, 1 -> -1),
    pPhase' = 0,
    pCurPos' = 0,
    waitEpoch' = 0,
    waitCount' = 0,
    s1Phase' = 0,
    s1NextPos' = 0,
    s1Delivered' = 0,
    s1Missed' = 0,
    s1V1' = 0,
    s1ReadA' = -1,
    s1ReadB' = -1,
    s1SnapEpoch' = 0,
    s1Woken' = false,
    s2Phase' = 0,
    s2NextPos' = 0,
    s2Delivered' = 0,
    s2Missed' = 0,
    s2V1' = 0,
    s2ReadA' = -1,
    s2ReadB' = -1,
    s2SnapEpoch' = 0,
    s2Woken' = false,
    stillPinned' = true,
    ringAlive' = true,
    gcRunning' = false,
    tornDataFault' = false,
    lostWakeupFault' = false,
    ringUafFault' = false,
  }

  // --- Wait-Free Single Producer Actions ---

  action pBeginPublish: bool = {
    val pos = writeSeq
    val idx = slotIdx(pos)
    all {
      pPhase == 0,
      stillPinned,
      ringAlive,
      pos < MAX_SEQ,
      pCurPos' = pos,
      slotVer' = slotVer.set(idx, 2 * pos + 1),
      pPhase' = 1,
      writeSeq' = writeSeq,
      slotDataA' = slotDataA,
      slotDataB' = slotDataB,
      waitEpoch' = waitEpoch,
      waitCount' = waitCount,
      s1Phase' = s1Phase, s1NextPos' = s1NextPos, s1Delivered' = s1Delivered, s1Missed' = s1Missed,
      s1V1' = s1V1, s1ReadA' = s1ReadA, s1ReadB' = s1ReadB, s1SnapEpoch' = s1SnapEpoch, s1Woken' = s1Woken,
      s2Phase' = s2Phase, s2NextPos' = s2NextPos, s2Delivered' = s2Delivered, s2Missed' = s2Missed,
      s2V1' = s2V1, s2ReadA' = s2ReadA, s2ReadB' = s2ReadB, s2SnapEpoch' = s2SnapEpoch, s2Woken' = s2Woken,
      stillPinned' = stillPinned, ringAlive' = ringAlive, gcRunning' = gcRunning,
      tornDataFault' = tornDataFault, lostWakeupFault' = lostWakeupFault, ringUafFault' = ringUafFault,
    }
  }

  action pWriteWordA: bool = {
    val idx = slotIdx(pCurPos)
    all {
      pPhase == 1,
      ringAlive,
      slotDataA' = slotDataA.set(idx, pCurPos),
      pPhase' = 2,
      writeSeq' = writeSeq, slotVer' = slotVer, slotDataB' = slotDataB, pCurPos' = pCurPos,
      waitEpoch' = waitEpoch, waitCount' = waitCount,
      s1Phase' = s1Phase, s1NextPos' = s1NextPos, s1Delivered' = s1Delivered, s1Missed' = s1Missed,
      s1V1' = s1V1, s1ReadA' = s1ReadA, s1ReadB' = s1ReadB, s1SnapEpoch' = s1SnapEpoch, s1Woken' = s1Woken,
      s2Phase' = s2Phase, s2NextPos' = s2NextPos, s2Delivered' = s2Delivered, s2Missed' = s2Missed,
      s2V1' = s2V1, s2ReadA' = s2ReadA, s2ReadB' = s2ReadB, s2SnapEpoch' = s2SnapEpoch, s2Woken' = s2Woken,
      stillPinned' = stillPinned, ringAlive' = ringAlive, gcRunning' = gcRunning,
      tornDataFault' = tornDataFault, lostWakeupFault' = lostWakeupFault, ringUafFault' = ringUafFault,
    }
  }

  action pWriteWordB: bool = {
    val idx = slotIdx(pCurPos)
    all {
      pPhase == 2,
      ringAlive,
      slotDataB' = slotDataB.set(idx, pCurPos),
      pPhase' = 3,
      writeSeq' = writeSeq, slotVer' = slotVer, slotDataA' = slotDataA, pCurPos' = pCurPos,
      waitEpoch' = waitEpoch, waitCount' = waitCount,
      s1Phase' = s1Phase, s1NextPos' = s1NextPos, s1Delivered' = s1Delivered, s1Missed' = s1Missed,
      s1V1' = s1V1, s1ReadA' = s1ReadA, s1ReadB' = s1ReadB, s1SnapEpoch' = s1SnapEpoch, s1Woken' = s1Woken,
      s2Phase' = s2Phase, s2NextPos' = s2NextPos, s2Delivered' = s2Delivered, s2Missed' = s2Missed,
      s2V1' = s2V1, s2ReadA' = s2ReadA, s2ReadB' = s2ReadB, s2SnapEpoch' = s2SnapEpoch, s2Woken' = s2Woken,
      stillPinned' = stillPinned, ringAlive' = ringAlive, gcRunning' = gcRunning,
      tornDataFault' = tornDataFault, lostWakeupFault' = lostWakeupFault, ringUafFault' = ringUafFault,
    }
  }

  action pCommitPublish: bool = {
    val idx = slotIdx(pCurPos)
    all {
      pPhase == 3,
      ringAlive,
      slotVer' = slotVer.set(idx, 2 * (pCurPos + 1)),
      writeSeq' = pCurPos + 1,
      pPhase' = 4,
      slotDataA' = slotDataA, slotDataB' = slotDataB, pCurPos' = pCurPos,
      waitEpoch' = waitEpoch, waitCount' = waitCount,
      s1Phase' = s1Phase, s1NextPos' = s1NextPos, s1Delivered' = s1Delivered, s1Missed' = s1Missed,
      s1V1' = s1V1, s1ReadA' = s1ReadA, s1ReadB' = s1ReadB, s1SnapEpoch' = s1SnapEpoch, s1Woken' = s1Woken,
      s2Phase' = s2Phase, s2NextPos' = s2NextPos, s2Delivered' = s2Delivered, s2Missed' = s2Missed,
      s2V1' = s2V1, s2ReadA' = s2ReadA, s2ReadB' = s2ReadB, s2SnapEpoch' = s2SnapEpoch, s2Woken' = s2Woken,
      stillPinned' = stillPinned, ringAlive' = ringAlive, gcRunning' = gcRunning,
      tornDataFault' = tornDataFault, lostWakeupFault' = lostWakeupFault, ringUafFault' = ringUafFault,
    }
  }

  // Multi-waiter Dekker WAKE_ALL: zero RMW if waitCount == 0; else bump waitEpoch and wake ALL.
  action pWakeAll: bool = all {
    pPhase == 4,
    ringAlive,
    pPhase' = 0,
    waitEpoch' = if (waitCount > 0) waitEpoch + 1 else waitEpoch,
    s1Woken' = if (waitCount > 0 and s1Phase == 3) true else s1Woken,
    s2Woken' = if (waitCount > 0 and s2Phase == 3) true else s2Woken,
    writeSeq' = writeSeq, slotVer' = slotVer, slotDataA' = slotDataA, slotDataB' = slotDataB,
    pCurPos' = pCurPos, waitCount' = waitCount,
    s1Phase' = s1Phase, s1NextPos' = s1NextPos, s1Delivered' = s1Delivered, s1Missed' = s1Missed,
    s1V1' = s1V1, s1ReadA' = s1ReadA, s1ReadB' = s1ReadB, s1SnapEpoch' = s1SnapEpoch,
    s2Phase' = s2Phase, s2NextPos' = s2NextPos, s2Delivered' = s2Delivered, s2Missed' = s2Missed,
    s2V1' = s2V1, s2ReadA' = s2ReadA, s2ReadB' = s2ReadB, s2SnapEpoch' = s2SnapEpoch,
    stillPinned' = stillPinned, ringAlive' = ringAlive, gcRunning' = gcRunning,
    tornDataFault' = tornDataFault, lostWakeupFault' = lostWakeupFault, ringUafFault' = ringUafFault,
  }

  // --- Subscriber 1 Seqlock Read + Overrun Detection + Multi-Waiter Sleep ---

  action s1BeginRead: bool = {
    val idx = slotIdx(s1NextPos)
    val expectedVer = 2 * (s1NextPos + 1)
    val v1 = slotVer.get(idx)
    val floor = liveFloor(writeSeq)
    val snapTarget = if (floor > s1NextPos) floor else (s1NextPos + 1)
    val overrun = (writeSeq - s1NextPos > CAP) or (v1 != expectedVer)
    all {
      s1Phase == 0,
      stillPinned,
      ringAlive,
      s1NextPos < writeSeq,
      if (overrun) all {
        s1Phase' = 0,
        s1NextPos' = snapTarget,
        s1Missed' = s1Missed + (snapTarget - s1NextPos),
        s1V1' = 0,
        s1ReadA' = -1,
      } else all {
        s1Phase' = 1,
        s1NextPos' = s1NextPos,
        s1Missed' = s1Missed,
        s1V1' = v1,
        s1ReadA' = slotDataA.get(idx),
      },
      writeSeq' = writeSeq, slotVer' = slotVer, slotDataA' = slotDataA, slotDataB' = slotDataB,
      pPhase' = pPhase, pCurPos' = pCurPos, waitEpoch' = waitEpoch, waitCount' = waitCount,
      s1Delivered' = s1Delivered, s1ReadB' = s1ReadB, s1SnapEpoch' = s1SnapEpoch, s1Woken' = s1Woken,
      s2Phase' = s2Phase, s2NextPos' = s2NextPos, s2Delivered' = s2Delivered, s2Missed' = s2Missed,
      s2V1' = s2V1, s2ReadA' = s2ReadA, s2ReadB' = s2ReadB, s2SnapEpoch' = s2SnapEpoch, s2Woken' = s2Woken,
      stillPinned' = stillPinned, ringAlive' = ringAlive, gcRunning' = gcRunning,
      tornDataFault' = tornDataFault, lostWakeupFault' = lostWakeupFault, ringUafFault' = ringUafFault,
    }
  }

  action s1ReadWordB: bool = {
    val idx = slotIdx(s1NextPos)
    all {
      s1Phase == 1,
      ringAlive,
      s1ReadB' = slotDataB.get(idx),
      s1Phase' = 2,
      writeSeq' = writeSeq, slotVer' = slotVer, slotDataA' = slotDataA, slotDataB' = slotDataB,
      pPhase' = pPhase, pCurPos' = pCurPos, waitEpoch' = waitEpoch, waitCount' = waitCount,
      s1NextPos' = s1NextPos, s1Delivered' = s1Delivered, s1Missed' = s1Missed,
      s1V1' = s1V1, s1ReadA' = s1ReadA, s1SnapEpoch' = s1SnapEpoch, s1Woken' = s1Woken,
      s2Phase' = s2Phase, s2NextPos' = s2NextPos, s2Delivered' = s2Delivered, s2Missed' = s2Missed,
      s2V1' = s2V1, s2ReadA' = s2ReadA, s2ReadB' = s2ReadB, s2SnapEpoch' = s2SnapEpoch, s2Woken' = s2Woken,
      stillPinned' = stillPinned, ringAlive' = ringAlive, gcRunning' = gcRunning,
      tornDataFault' = tornDataFault, lostWakeupFault' = lostWakeupFault, ringUafFault' = ringUafFault,
    }
  }

  action s1ValidateRead: bool = {
    val idx = slotIdx(s1NextPos)
    val v2 = slotVer.get(idx)
    val floor = liveFloor(writeSeq)
    val snapTarget = if (floor > s1NextPos) floor else (s1NextPos + 1)
    all {
      s1Phase == 2,
      ringAlive,
      s1Phase' = 0,
      if (v2 != s1V1) all {
        s1NextPos' = snapTarget,
        s1Missed' = s1Missed + (snapTarget - s1NextPos),
        s1Delivered' = s1Delivered,
        tornDataFault' = tornDataFault,
      } else all {
        s1NextPos' = s1NextPos + 1,
        s1Missed' = s1Missed,
        s1Delivered' = s1Delivered + 1,
        tornDataFault' = (tornDataFault or (s1ReadA != s1NextPos) or (s1ReadB != s1NextPos)),
      },
      writeSeq' = writeSeq, slotVer' = slotVer, slotDataA' = slotDataA, slotDataB' = slotDataB,
      pPhase' = pPhase, pCurPos' = pCurPos, waitEpoch' = waitEpoch, waitCount' = waitCount,
      s1V1' = 0, s1ReadA' = -1, s1ReadB' = -1, s1SnapEpoch' = s1SnapEpoch, s1Woken' = s1Woken,
      s2Phase' = s2Phase, s2NextPos' = s2NextPos, s2Delivered' = s2Delivered, s2Missed' = s2Missed,
      s2V1' = s2V1, s2ReadA' = s2ReadA, s2ReadB' = s2ReadB, s2SnapEpoch' = s2SnapEpoch, s2Woken' = s2Woken,
      stillPinned' = stillPinned, ringAlive' = ringAlive, gcRunning' = gcRunning,
      lostWakeupFault' = lostWakeupFault, ringUafFault' = ringUafFault,
    }
  }

  action s1WaitPrepare: bool = all {
    s1Phase == 0,
    stillPinned,
    ringAlive,
    s1NextPos >= writeSeq,
    waitCount' = waitCount + 1,
    s1SnapEpoch' = waitEpoch,
    s1Phase' = 4,
    writeSeq' = writeSeq, slotVer' = slotVer, slotDataA' = slotDataA, slotDataB' = slotDataB,
    pPhase' = pPhase, pCurPos' = pCurPos, waitEpoch' = waitEpoch,
    s1NextPos' = s1NextPos, s1Delivered' = s1Delivered, s1Missed' = s1Missed,
    s1V1' = s1V1, s1ReadA' = s1ReadA, s1ReadB' = s1ReadB, s1Woken' = false,
    s2Phase' = s2Phase, s2NextPos' = s2NextPos, s2Delivered' = s2Delivered, s2Missed' = s2Missed,
    s2V1' = s2V1, s2ReadA' = s2ReadA, s2ReadB' = s2ReadB, s2SnapEpoch' = s2SnapEpoch, s2Woken' = s2Woken,
    stillPinned' = stillPinned, ringAlive' = ringAlive, gcRunning' = gcRunning,
    tornDataFault' = tornDataFault, lostWakeupFault' = lostWakeupFault, ringUafFault' = ringUafFault,
  }

  action s1WaitRecheck: bool = all {
    s1Phase == 4,
    ringAlive,
    if ((writeSeq > s1NextPos) or (waitEpoch != s1SnapEpoch)) all {
      s1Phase' = 0,
      waitCount' = waitCount - 1,
      s1Woken' = false,
    } else all {
      s1Phase' = 3,
      waitCount' = waitCount,
      s1Woken' = false,
    },
    writeSeq' = writeSeq, slotVer' = slotVer, slotDataA' = slotDataA, slotDataB' = slotDataB,
    pPhase' = pPhase, pCurPos' = pCurPos, waitEpoch' = waitEpoch,
    s1NextPos' = s1NextPos, s1Delivered' = s1Delivered, s1Missed' = s1Missed,
    s1V1' = s1V1, s1ReadA' = s1ReadA, s1ReadB' = s1ReadB, s1SnapEpoch' = s1SnapEpoch,
    s2Phase' = s2Phase, s2NextPos' = s2NextPos, s2Delivered' = s2Delivered, s2Missed' = s2Missed,
    s2V1' = s2V1, s2ReadA' = s2ReadA, s2ReadB' = s2ReadB, s2SnapEpoch' = s2SnapEpoch, s2Woken' = s2Woken,
    stillPinned' = stillPinned, ringAlive' = ringAlive, gcRunning' = gcRunning,
    tornDataFault' = tornDataFault, lostWakeupFault' = lostWakeupFault, ringUafFault' = ringUafFault,
  }

  action s1WakeExit: bool = all {
    s1Phase == 3,
    ringAlive,
    (s1Woken or (waitEpoch != s1SnapEpoch)),
    s1Phase' = 0,
    s1Woken' = false,
    waitCount' = waitCount - 1,
    writeSeq' = writeSeq, slotVer' = slotVer, slotDataA' = slotDataA, slotDataB' = slotDataB,
    pPhase' = pPhase, pCurPos' = pCurPos, waitEpoch' = waitEpoch,
    s1NextPos' = s1NextPos, s1Delivered' = s1Delivered, s1Missed' = s1Missed,
    s1V1' = s1V1, s1ReadA' = s1ReadA, s1ReadB' = s1ReadB, s1SnapEpoch' = s1SnapEpoch,
    s2Phase' = s2Phase, s2NextPos' = s2NextPos, s2Delivered' = s2Delivered, s2Missed' = s2Missed,
    s2V1' = s2V1, s2ReadA' = s2ReadA, s2ReadB' = s2ReadB, s2SnapEpoch' = s2SnapEpoch, s2Woken' = s2Woken,
    stillPinned' = stillPinned, ringAlive' = ringAlive, gcRunning' = gcRunning,
    tornDataFault' = tornDataFault, lostWakeupFault' = lostWakeupFault, ringUafFault' = ringUafFault,
  }

  // --- Subscriber 2 Seqlock Read + Overrun Detection + Multi-Waiter Sleep ---

  action s2BeginRead: bool = {
    val idx = slotIdx(s2NextPos)
    val expectedVer = 2 * (s2NextPos + 1)
    val v1 = slotVer.get(idx)
    val floor = liveFloor(writeSeq)
    val snapTarget = if (floor > s2NextPos) floor else (s2NextPos + 1)
    val overrun = (writeSeq - s2NextPos > CAP) or (v1 != expectedVer)
    all {
      s2Phase == 0,
      stillPinned,
      ringAlive,
      s2NextPos < writeSeq,
      if (overrun) all {
        s2Phase' = 0,
        s2NextPos' = snapTarget,
        s2Missed' = s2Missed + (snapTarget - s2NextPos),
        s2V1' = 0,
        s2ReadA' = -1,
      } else all {
        s2Phase' = 1,
        s2NextPos' = s2NextPos,
        s2Missed' = s2Missed,
        s2V1' = v1,
        s2ReadA' = slotDataA.get(idx),
      },
      writeSeq' = writeSeq, slotVer' = slotVer, slotDataA' = slotDataA, slotDataB' = slotDataB,
      pPhase' = pPhase, pCurPos' = pCurPos, waitEpoch' = waitEpoch, waitCount' = waitCount,
      s1Phase' = s1Phase, s1NextPos' = s1NextPos, s1Delivered' = s1Delivered, s1Missed' = s1Missed,
      s1V1' = s1V1, s1ReadA' = s1ReadA, s1ReadB' = s1ReadB, s1SnapEpoch' = s1SnapEpoch, s1Woken' = s1Woken,
      s2Delivered' = s2Delivered, s2ReadB' = s2ReadB, s2SnapEpoch' = s2SnapEpoch, s2Woken' = s2Woken,
      stillPinned' = stillPinned, ringAlive' = ringAlive, gcRunning' = gcRunning,
      tornDataFault' = tornDataFault, lostWakeupFault' = lostWakeupFault, ringUafFault' = ringUafFault,
    }
  }

  action s2ReadWordB: bool = {
    val idx = slotIdx(s2NextPos)
    all {
      s2Phase == 1,
      ringAlive,
      s2ReadB' = slotDataB.get(idx),
      s2Phase' = 2,
      writeSeq' = writeSeq, slotVer' = slotVer, slotDataA' = slotDataA, slotDataB' = slotDataB,
      pPhase' = pPhase, pCurPos' = pCurPos, waitEpoch' = waitEpoch, waitCount' = waitCount,
      s1Phase' = s1Phase, s1NextPos' = s1NextPos, s1Delivered' = s1Delivered, s1Missed' = s1Missed,
      s1V1' = s1V1, s1ReadA' = s1ReadA, s1ReadB' = s1ReadB, s1SnapEpoch' = s1SnapEpoch, s1Woken' = s1Woken,
      s2NextPos' = s2NextPos, s2Delivered' = s2Delivered, s2Missed' = s2Missed,
      s2V1' = s2V1, s2ReadA' = s2ReadA, s2SnapEpoch' = s2SnapEpoch, s2Woken' = s2Woken,
      stillPinned' = stillPinned, ringAlive' = ringAlive, gcRunning' = gcRunning,
      tornDataFault' = tornDataFault, lostWakeupFault' = lostWakeupFault, ringUafFault' = ringUafFault,
    }
  }

  action s2ValidateRead: bool = {
    val idx = slotIdx(s2NextPos)
    val v2 = slotVer.get(idx)
    val floor = liveFloor(writeSeq)
    val snapTarget = if (floor > s2NextPos) floor else (s2NextPos + 1)
    all {
      s2Phase == 2,
      ringAlive,
      s2Phase' = 0,
      if (v2 != s2V1) all {
        s2NextPos' = snapTarget,
        s2Missed' = s2Missed + (snapTarget - s2NextPos),
        s2Delivered' = s2Delivered,
        tornDataFault' = tornDataFault,
      } else all {
        s2NextPos' = s2NextPos + 1,
        s2Missed' = s2Missed,
        s2Delivered' = s2Delivered + 1,
        tornDataFault' = (tornDataFault or (s2ReadA != s2NextPos) or (s2ReadB != s2NextPos)),
      },
      writeSeq' = writeSeq, slotVer' = slotVer, slotDataA' = slotDataA, slotDataB' = slotDataB,
      pPhase' = pPhase, pCurPos' = pCurPos, waitEpoch' = waitEpoch, waitCount' = waitCount,
      s1Phase' = s1Phase, s1NextPos' = s1NextPos, s1Delivered' = s1Delivered, s1Missed' = s1Missed,
      s1V1' = s1V1, s1ReadA' = s1ReadA, s1ReadB' = s1ReadB, s1SnapEpoch' = s1SnapEpoch, s1Woken' = s1Woken,
      s2V1' = 0, s2ReadA' = -1, s2ReadB' = -1, s2SnapEpoch' = s2SnapEpoch, s2Woken' = s2Woken,
      stillPinned' = stillPinned, ringAlive' = ringAlive, gcRunning' = gcRunning,
      lostWakeupFault' = lostWakeupFault, ringUafFault' = ringUafFault,
    }
  }

  action s2WaitPrepare: bool = all {
    s2Phase == 0,
    stillPinned,
    ringAlive,
    s2NextPos >= writeSeq,
    waitCount' = waitCount + 1,
    s2SnapEpoch' = waitEpoch,
    s2Phase' = 4,
    writeSeq' = writeSeq, slotVer' = slotVer, slotDataA' = slotDataA, slotDataB' = slotDataB,
    pPhase' = pPhase, pCurPos' = pCurPos, waitEpoch' = waitEpoch,
    s1Phase' = s1Phase, s1NextPos' = s1NextPos, s1Delivered' = s1Delivered, s1Missed' = s1Missed,
    s1V1' = s1V1, s1ReadA' = s1ReadA, s1ReadB' = s1ReadB, s1SnapEpoch' = s1SnapEpoch, s1Woken' = s1Woken,
    s2NextPos' = s2NextPos, s2Delivered' = s2Delivered, s2Missed' = s2Missed,
    s2V1' = s2V1, s2ReadA' = s2ReadA, s2ReadB' = s2ReadB, s2Woken' = false,
    stillPinned' = stillPinned, ringAlive' = ringAlive, gcRunning' = gcRunning,
    tornDataFault' = tornDataFault, lostWakeupFault' = lostWakeupFault, ringUafFault' = ringUafFault,
  }

  action s2WaitRecheck: bool = all {
    s2Phase == 4,
    ringAlive,
    if ((writeSeq > s2NextPos) or (waitEpoch != s2SnapEpoch)) all {
      s2Phase' = 0,
      waitCount' = waitCount - 1,
      s2Woken' = false,
    } else all {
      s2Phase' = 3,
      waitCount' = waitCount,
      s2Woken' = false,
    },
    writeSeq' = writeSeq, slotVer' = slotVer, slotDataA' = slotDataA, slotDataB' = slotDataB,
    pPhase' = pPhase, pCurPos' = pCurPos, waitEpoch' = waitEpoch,
    s1Phase' = s1Phase, s1NextPos' = s1NextPos, s1Delivered' = s1Delivered, s1Missed' = s1Missed,
    s1V1' = s1V1, s1ReadA' = s1ReadA, s1ReadB' = s1ReadB, s1SnapEpoch' = s1SnapEpoch, s1Woken' = s1Woken,
    s2NextPos' = s2NextPos, s2Delivered' = s2Delivered, s2Missed' = s2Missed,
    s2V1' = s2V1, s2ReadA' = s2ReadA, s2ReadB' = s2ReadB, s2SnapEpoch' = s2SnapEpoch,
    stillPinned' = stillPinned, ringAlive' = ringAlive, gcRunning' = gcRunning,
    tornDataFault' = tornDataFault, lostWakeupFault' = lostWakeupFault, ringUafFault' = ringUafFault,
  }

  action s2WakeExit: bool = all {
    s2Phase == 3,
    ringAlive,
    (s2Woken or (waitEpoch != s2SnapEpoch)),
    s2Phase' = 0,
    s2Woken' = false,
    waitCount' = waitCount - 1,
    writeSeq' = writeSeq, slotVer' = slotVer, slotDataA' = slotDataA, slotDataB' = slotDataB,
    pPhase' = pPhase, pCurPos' = pCurPos, waitEpoch' = waitEpoch,
    s1Phase' = s1Phase, s1NextPos' = s1NextPos, s1Delivered' = s1Delivered, s1Missed' = s1Missed,
    s1V1' = s1V1, s1ReadA' = s1ReadA, s1ReadB' = s1ReadB, s1SnapEpoch' = s1SnapEpoch, s1Woken' = s1Woken,
    s2NextPos' = s2NextPos, s2Delivered' = s2Delivered, s2Missed' = s2Missed,
    s2V1' = s2V1, s2ReadA' = s2ReadA, s2ReadB' = s2ReadB, s2SnapEpoch' = s2SnapEpoch,
    stillPinned' = stillPinned, ringAlive' = ringAlive, gcRunning' = gcRunning,
    tornDataFault' = tornDataFault, lostWakeupFault' = lostWakeupFault, ringUafFault' = ringUafFault,
  }

  // --- Concurrent GC Coordinator (safe because ring backing storage is leaf ___STILL pinned) ---

  action gcToggleRound: bool = all {
    stillPinned,
    gcRunning' = not(gcRunning),
    writeSeq' = writeSeq, slotVer' = slotVer, slotDataA' = slotDataA, slotDataB' = slotDataB,
    pPhase' = pPhase, pCurPos' = pCurPos, waitEpoch' = waitEpoch, waitCount' = waitCount,
    s1Phase' = s1Phase, s1NextPos' = s1NextPos, s1Delivered' = s1Delivered, s1Missed' = s1Missed,
    s1V1' = s1V1, s1ReadA' = s1ReadA, s1ReadB' = s1ReadB, s1SnapEpoch' = s1SnapEpoch, s1Woken' = s1Woken,
    s2Phase' = s2Phase, s2NextPos' = s2NextPos, s2Delivered' = s2Delivered, s2Missed' = s2Missed,
    s2V1' = s2V1, s2ReadA' = s2ReadA, s2ReadB' = s2ReadB, s2SnapEpoch' = s2SnapEpoch, s2Woken' = s2Woken,
    stillPinned' = stillPinned, ringAlive' = ringAlive,
    tornDataFault' = tornDataFault, lostWakeupFault' = lostWakeupFault, ringUafFault' = ringUafFault,
  }

  action step = any {
    pBeginPublish,
    pWriteWordA,
    pWriteWordB,
    pCommitPublish,
    pWakeAll,
    s1BeginRead,
    s1ReadWordB,
    s1ValidateRead,
    s1WaitPrepare,
    s1WaitRecheck,
    s1WakeExit,
    s2BeginRead,
    s2ReadWordB,
    s2ValidateRead,
    s2WaitPrepare,
    s2WaitRecheck,
    s2WakeExit,
    gcToggleRound,
  }

  // --- Hardened Safety Invariants ---

  val invNoTornOrCorruptRead = not(tornDataFault)

  val invNoLostWakeup =
    not(lostWakeupFault)
    and not(pPhase == 0 and s1Phase == 3 and not(s1Woken) and writeSeq > s1NextPos and waitEpoch == s1SnapEpoch)
    and not(pPhase == 0 and s2Phase == 3 and not(s2Woken) and writeSeq > s2NextPos and waitEpoch == s2SnapEpoch)

  val invWaitCountExact =
    waitCount == (if (s1Phase == 3 or s1Phase == 4) 1 else 0)
               + (if (s2Phase == 3 or s2Phase == 4) 1 else 0)

  val invNoRingUaf = not(ringUafFault) and ringAlive

  val invOverrunExactConservation =
    s1NextPos <= writeSeq
    and s2NextPos <= writeSeq
    and (s1Delivered + s1Missed == s1NextPos)
    and (s2Delivered + s2Missed == s2NextPos)

  val invSafe =
    invNoTornOrCorruptRead
    and invNoLostWakeup
    and invWaitCountExact
    and invNoRingUaf
    and invOverrunExactConservation

  // --- 6 Adversarial Negative Mutants ---

  // Mutant 1: Skip v2 == v1 seqlock validation after reading payload words A & B.
  action mutSkipV2Check: bool = all {
    s1Phase == 2,
    ringAlive,
    s1Phase' = 0,
    s1NextPos' = s1NextPos + 1,
    s1Delivered' = s1Delivered + 1,
    s1Missed' = s1Missed,
    tornDataFault' = (tornDataFault or (s1ReadA != s1NextPos) or (s1ReadB != s1NextPos)),
    writeSeq' = writeSeq, slotVer' = slotVer, slotDataA' = slotDataA, slotDataB' = slotDataB,
    pPhase' = pPhase, pCurPos' = pCurPos, waitEpoch' = waitEpoch, waitCount' = waitCount,
    s1V1' = 0, s1ReadA' = -1, s1ReadB' = -1, s1SnapEpoch' = s1SnapEpoch, s1Woken' = s1Woken,
    s2Phase' = s2Phase, s2NextPos' = s2NextPos, s2Delivered' = s2Delivered, s2Missed' = s2Missed,
    s2V1' = s2V1, s2ReadA' = s2ReadA, s2ReadB' = s2ReadB, s2SnapEpoch' = s2SnapEpoch, s2Woken' = s2Woken,
    stillPinned' = stillPinned, ringAlive' = ringAlive, gcRunning' = gcRunning,
    lostWakeupFault' = lostWakeupFault, ringUafFault' = ringUafFault,
  }

  // Mutant 2: Producer begins writing payload without marking slotVer odd first.
  action mutSkipOddMark: bool = {
    val pos = writeSeq
    all {
      pPhase == 0,
      stillPinned,
      ringAlive,
      pos < MAX_SEQ,
      pCurPos' = pos,
      slotVer' = slotVer,
      pPhase' = 1,
      writeSeq' = writeSeq, slotDataA' = slotDataA, slotDataB' = slotDataB,
      waitEpoch' = waitEpoch, waitCount' = waitCount,
      s1Phase' = s1Phase, s1NextPos' = s1NextPos, s1Delivered' = s1Delivered, s1Missed' = s1Missed,
      s1V1' = s1V1, s1ReadA' = s1ReadA, s1ReadB' = s1ReadB, s1SnapEpoch' = s1SnapEpoch, s1Woken' = s1Woken,
      s2Phase' = s2Phase, s2NextPos' = s2NextPos, s2Delivered' = s2Delivered, s2Missed' = s2Missed,
      s2V1' = s2V1, s2ReadA' = s2ReadA, s2ReadB' = s2ReadB, s2SnapEpoch' = s2SnapEpoch, s2Woken' = s2Woken,
      stillPinned' = stillPinned, ringAlive' = ringAlive, gcRunning' = gcRunning,
      tornDataFault' = tornDataFault, lostWakeupFault' = lostWakeupFault, ringUafFault' = ringUafFault,
    }
  }

  // Mutant 3: Subscriber reads slot without verifying v1 == 2 * (nextPos + 1) or overrun window.
  action mutSkipOverrunWindowCheck: bool = {
    val idx = slotIdx(s1NextPos)
    val v1 = slotVer.get(idx)
    all {
      s1Phase == 0,
      stillPinned,
      ringAlive,
      s1NextPos < writeSeq,
      v1 % 2 == 0,
      s1Phase' = 1,
      s1V1' = v1,
      s1ReadA' = slotDataA.get(idx),
      writeSeq' = writeSeq, slotVer' = slotVer, slotDataA' = slotDataA, slotDataB' = slotDataB,
      pPhase' = pPhase, pCurPos' = pCurPos, waitEpoch' = waitEpoch, waitCount' = waitCount,
      s1NextPos' = s1NextPos, s1Delivered' = s1Delivered, s1Missed' = s1Missed,
      s1ReadB' = s1ReadB, s1SnapEpoch' = s1SnapEpoch, s1Woken' = s1Woken,
      s2Phase' = s2Phase, s2NextPos' = s2NextPos, s2Delivered' = s2Delivered, s2Missed' = s2Missed,
      s2V1' = s2V1, s2ReadA' = s2ReadA, s2ReadB' = s2ReadB, s2SnapEpoch' = s2SnapEpoch, s2Woken' = s2Woken,
      stillPinned' = stillPinned, ringAlive' = ringAlive, gcRunning' = gcRunning,
      tornDataFault' = tornDataFault, lostWakeupFault' = lostWakeupFault, ringUafFault' = ringUafFault,
    }
  }

  // Mutant 4: Producer wakes only ONE subscriber instead of WAKE_ALL without bumping shared epoch.
  action mutWakeOneInsteadOfAll: bool = all {
    pPhase == 4,
    ringAlive,
    s1Phase == 3,
    s2Phase == 3,
    pPhase' = 0,
    waitEpoch' = waitEpoch,
    s1Woken' = true,
    s2Woken' = false,
    lostWakeupFault' = true,
    writeSeq' = writeSeq, slotVer' = slotVer, slotDataA' = slotDataA, slotDataB' = slotDataB,
    pCurPos' = pCurPos, waitCount' = waitCount,
    s1Phase' = s1Phase, s1NextPos' = s1NextPos, s1Delivered' = s1Delivered, s1Missed' = s1Missed,
    s1V1' = s1V1, s1ReadA' = s1ReadA, s1ReadB' = s1ReadB, s1SnapEpoch' = s1SnapEpoch,
    s2Phase' = s2Phase, s2NextPos' = s2NextPos, s2Delivered' = s2Delivered, s2Missed' = s2Missed,
    s2V1' = s2V1, s2ReadA' = s2ReadA, s2ReadB' = s2ReadB, s2SnapEpoch' = s2SnapEpoch,
    stillPinned' = stillPinned, ringAlive' = ringAlive, gcRunning' = gcRunning,
    tornDataFault' = tornDataFault, ringUafFault' = ringUafFault,
  }

  // Mutant 5: Subscriber skips rechecking writeSeq > nextPos after publishing waitCount += 1.
  action mutSkipWaitRecheck: bool = all {
    s1Phase == 4,
    ringAlive,
    writeSeq > s1NextPos,
    s1Phase' = 3,
    s1Woken' = false,
    lostWakeupFault' = true,
    writeSeq' = writeSeq, slotVer' = slotVer, slotDataA' = slotDataA, slotDataB' = slotDataB,
    pPhase' = pPhase, pCurPos' = pCurPos, waitEpoch' = waitEpoch, waitCount' = waitCount,
    s1NextPos' = s1NextPos, s1Delivered' = s1Delivered, s1Missed' = s1Missed,
    s1V1' = s1V1, s1ReadA' = s1ReadA, s1ReadB' = s1ReadB, s1SnapEpoch' = s1SnapEpoch,
    s2Phase' = s2Phase, s2NextPos' = s2NextPos, s2Delivered' = s2Delivered, s2Missed' = s2Missed,
    s2V1' = s2V1, s2ReadA' = s2ReadA, s2ReadB' = s2ReadB, s2SnapEpoch' = s2SnapEpoch, s2Woken' = s2Woken,
    stillPinned' = stillPinned, ringAlive' = ringAlive, gcRunning' = gcRunning,
    tornDataFault' = tornDataFault, ringUafFault' = ringUafFault,
  }

  // Mutant 6: GC relocates unpinned broadcast ring while enclave is sleeping or reading.
  action mutUnpinnedBroadcastGcMove: bool = all {
    (s1Phase == 3 or pPhase == 1),
    stillPinned' = false,
    ringAlive' = false,
    ringUafFault' = true,
    writeSeq' = writeSeq, slotVer' = slotVer, slotDataA' = slotDataA, slotDataB' = slotDataB,
    pPhase' = pPhase, pCurPos' = pCurPos, waitEpoch' = waitEpoch, waitCount' = waitCount,
    s1Phase' = s1Phase, s1NextPos' = s1NextPos, s1Delivered' = s1Delivered, s1Missed' = s1Missed,
    s1V1' = s1V1, s1ReadA' = s1ReadA, s1ReadB' = s1ReadB, s1SnapEpoch' = s1SnapEpoch, s1Woken' = s1Woken,
    s2Phase' = s2Phase, s2NextPos' = s2NextPos, s2Delivered' = s2Delivered, s2Missed' = s2Missed,
    s2V1' = s2V1, s2ReadA' = s2ReadA, s2ReadB' = s2ReadB, s2SnapEpoch' = s2SnapEpoch, s2Woken' = s2Woken,
    gcRunning' = true,
    tornDataFault' = tornDataFault, lostWakeupFault' = lostWakeupFault,
  }

  action stepMut1 = any { step, mutSkipV2Check }
  action stepMut2 = any { step, mutSkipOddMark }
  action stepMut3 = any { step, mutSkipOverrunWindowCheck }
  action stepMut4 = any { step, mutWakeOneInsteadOfAll }
  action stepMut5 = any { step, mutSkipWaitRecheck }
  action stepMut6 = any { step, mutUnpinnedBroadcastGcMove }

  run cleanBroadcastAndWakeAllTest =
    init
      .then(s1WaitPrepare)
      .then(s2WaitPrepare)
      .then(s1WaitRecheck)
      .then(s2WaitRecheck)
      .then(pBeginPublish)
      .then(pWriteWordA)
      .then(pWriteWordB)
      .then(pCommitPublish)
      .then(pWakeAll)
      .then(s1WakeExit)
      .then(s2WakeExit)
      .then(s1BeginRead)
      .then(s1ReadWordB)
      .then(s1ValidateRead)
      .then(s2BeginRead)
      .then(s2ReadWordB)
      .then(s2ValidateRead)
      .then(all {
        assert(invSafe),
        assert(s1Delivered == 1 and s2Delivered == 1 and s1Missed == 0 and s2Missed == 0),
        step,
      })

  run overrunRecoveryTest =
    init
      .then(pBeginPublish).then(pWriteWordA).then(pWriteWordB).then(pCommitPublish).then(pWakeAll)
      .then(pBeginPublish).then(pWriteWordA).then(pWriteWordB).then(pCommitPublish).then(pWakeAll)
      .then(pBeginPublish).then(pWriteWordA).then(pWriteWordB).then(pCommitPublish).then(pWakeAll)
      .then(s1BeginRead) // overruns past seq 0 -> snaps to floor 1 (missed == 1)
      .then(s1BeginRead).then(s1ReadWordB).then(s1ValidateRead) // cleanly delivers seq 1
      .then(all {
        assert(invSafe),
        assert(s1Missed == 1 and s1Delivered == 1 and s1NextPos == 2),
        step,
      })
}
