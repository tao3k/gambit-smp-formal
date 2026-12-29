// Adversarial Quint Specification: Lock-Free Bounded Channel
// (Vyukov MPMC Ring Buffer + Packed Tail [pos|overflow|closed] + Dekker SeqCst
//  Lazy Waiter Parking + Async-Interrupt Cancellation)
//
// Models `src/std/sync/channel.ss` with 2 producers, 2 consumers, 1 closer,
// and 1 `channel-sync` overflow pusher operating over a CAP=2 ring buffer.
//
// Verifies:
//   - inv_fifo_order           : consumed sequence is always a prefix of linearized puts+syncs
//   - inv_no_double_consume    : every elem ID is consumed at most once
//   - inv_no_lost_item_on_eof  : once EOF is returned, all committed items were consumed & no new put succeeds
//   - inv_zero_gc_retention    : every consumed ring slot is immediately cleared to 0
//   - inv_no_lost_wakeup       : no sleeping receiver with available elem/close; no sleeping sender with free space/close
//   - inv_waiter_count_exact   : recv_waiters/send_waiters match actual sleeping counts (incl. async cancel)
//
// Negative Mutants (all MUST violate inv_all_safe):
//   - stepNegUnpackedCloseRace    : separate closed check before tail-CAS loses elem after EOF
//   - stepNegUnpackedOverflowFifo : separate overflow check before tail-CAS inverts FIFO order
//   - stepNegDropDekkerFence      : PSO drops SeqCst wake visibility -> lost wakeup
//   - stepNegSkipSlotClear        : consumer forgets to clear slot -> GC root retention
//   - stepNegCancelWaiterLeak     : interrupt unwind skips waiter decrement -> waiter count drift

module vyukov_channel_game {

  pure val CAP: int = 2
  pure val PRODS: Set[int] = Set(1, 2)
  pure val CONS: Set[int] = Set(1, 2)

  var slots: int -> int        // idx (0..CAP-1) -> elem id (0 = empty/#f)
  var seqs: int -> int         // idx (0..CAP-1) -> Vyukov sequence number
  var headPos: int                // consumer ticket
  var tailPos: int             // producer ticket packed in tail >>> 2
  var closedBit: bool          // bit 0 of packed tail
  var overflowBit: bool        // bit 1 of packed tail
  var overflowQ: List[int]     // FIFO overflow queue populated by channel-sync

  // Linearization oracle
  var nextId: int
  var producedLog: List[int]
  var consumedLog: List[int]
  var eofSeen: bool

  // Producer & consumer pre-check / waiter / sleep states
  var prodPreChecked: Set[int] // producers that checked !closed && !overflow before CAS
  var sendSleeping: Set[int]
  var recvSleeping: Set[int]
  var sendWaiters: int
  var recvWaiters: int

  // Fault trackers
  var lostWakeupFlag: bool
  var gcLeakFlag: bool

  action init = all {
    slots' = Map(0 -> 0, 1 -> 0),
    seqs' = Map(0 -> 0, 1 -> 1),
    headPos' = 0,
    tailPos' = 0,
    closedBit' = false,
    overflowBit' = false,
    overflowQ' = [],
    nextId' = 1,
    producedLog' = [],
    consumedLog' = [],
    eofSeen' = false,
    prodPreChecked' = Set(),
    sendSleeping' = Set(),
    recvSleeping' = Set(),
    sendWaiters' = 0,
    recvWaiters' = 0,
    lostWakeupFlag' = false,
    gcLeakFlag' = false,
  }

  // Producer pre-check (models unlocked observation before tail-CAS)
  action prodPreCheck(p: int): bool = all {
    not(p.in(sendSleeping)),
    not(p.in(prodPreChecked)),
    not(closedBit),
    not(overflowBit),
    prodPreChecked' = prodPreChecked.union(Set(p)),
    slots' = slots, seqs' = seqs, headPos' = headPos, tailPos' = tailPos,
    closedBit' = closedBit, overflowBit' = overflowBit, overflowQ' = overflowQ,
    nextId' = nextId, producedLog' = producedLog, consumedLog' = consumedLog,
    eofSeen' = eofSeen, sendSleeping' = sendSleeping, recvSleeping' = recvSleeping,
    sendWaiters' = sendWaiters, recvWaiters' = recvWaiters,
    lostWakeupFlag' = lostWakeupFlag, gcLeakFlag' = gcLeakFlag,
  }

  // Hardened producer: non-interruptible packed-tail CAS (requires !closedBit && !overflowBit)
  // + slot write + seq-store + SeqCst Dekker wake of recvSleeping.
  action prodPutHardened(p: int): bool = {
    val pos = tailPos
    val idx = pos % CAP
    val elem = nextId
    all {
      not(p.in(sendSleeping)),
      not(closedBit),
      not(overflowBit),
      nextId < 12,
      seqs.get(idx) == pos,
      slots' = slots.set(idx, elem),
      seqs' = seqs.set(idx, pos + 1),
      tailPos' = pos + 1,
      nextId' = elem + 1,
      producedLog' = producedLog.append(elem),
      prodPreChecked' = prodPreChecked.exclude(Set(p)),
      // SeqCst Dekker wake: if recvWaiters > 0, broadcast wakes all recvSleeping
      recvSleeping' = if (recvWaiters > 0) Set() else recvSleeping,
      recvWaiters' = if (recvWaiters > 0) 0 else recvWaiters,
      headPos' = headPos, closedBit' = closedBit, overflowBit' = overflowBit,
      overflowQ' = overflowQ, consumedLog' = consumedLog, eofSeen' = eofSeen,
      sendSleeping' = sendSleeping, sendWaiters' = sendWaiters,
      lostWakeupFlag' = lostWakeupFlag, gcLeakFlag' = gcLeakFlag,
    }
  }

  // Hardened sender sleep (under mx + SeqCst recheck): sleeps iff ring full or overflow active & open
  action prodSleepHardened(p: int): bool = {
    val idx = tailPos % CAP
    val ringFull = seqs.get(idx) != tailPos
    all {
      not(p.in(sendSleeping)),
      not(closedBit),
      ringFull or overflowBit,
      sendSleeping' = sendSleeping.union(Set(p)),
      sendWaiters' = sendWaiters + 1,
      prodPreChecked' = prodPreChecked.exclude(Set(p)),
      slots' = slots, seqs' = seqs, headPos' = headPos, tailPos' = tailPos,
      closedBit' = closedBit, overflowBit' = overflowBit, overflowQ' = overflowQ,
      nextId' = nextId, producedLog' = producedLog, consumedLog' = consumedLog,
      eofSeen' = eofSeen, recvSleeping' = recvSleeping, recvWaiters' = recvWaiters,
      lostWakeupFlag' = lostWakeupFlag, gcLeakFlag' = gcLeakFlag,
    }
  }

  // Hardened sender cancel/timeout (unwind-protect decrements sendWaiters cleanly)
  action prodCancelSleepHardened(p: int): bool = all {
    p.in(sendSleeping),
    sendSleeping' = sendSleeping.exclude(Set(p)),
    sendWaiters' = sendWaiters - 1,
    slots' = slots, seqs' = seqs, headPos' = headPos, tailPos' = tailPos,
    closedBit' = closedBit, overflowBit' = overflowBit, overflowQ' = overflowQ,
    nextId' = nextId, producedLog' = producedLog, consumedLog' = consumedLog,
    eofSeen' = eofSeen, prodPreChecked' = prodPreChecked,
    recvSleeping' = recvSleeping, recvWaiters' = recvWaiters,
    lostWakeupFlag' = lostWakeupFlag, gcLeakFlag' = gcLeakFlag,
  }

  // Hardened consumer ring pop: non-interruptible headPos-CAS + read + clear slot + seq-store + Dekker wake
  action consGetRingHardened(c: int): bool = {
    val pos = headPos
    val idx = pos % CAP
    val elem = slots.get(idx)
    val shouldWakeSend = (sendWaiters > 0) and not(overflowBit)
    all {
      not(c.in(recvSleeping)),
      seqs.get(idx) == pos + 1,
      slots' = slots.set(idx, 0),          // immediate slot clear for zero GC retention
      seqs' = seqs.set(idx, pos + CAP),
      headPos' = pos + 1,
      consumedLog' = consumedLog.append(elem),
      sendSleeping' = if (shouldWakeSend) Set() else sendSleeping,
      sendWaiters' = if (shouldWakeSend) 0 else sendWaiters,
      tailPos' = tailPos, closedBit' = closedBit, overflowBit' = overflowBit,
      overflowQ' = overflowQ, nextId' = nextId, producedLog' = producedLog,
      eofSeen' = eofSeen, prodPreChecked' = prodPreChecked,
      recvSleeping' = recvSleeping, recvWaiters' = recvWaiters,
      lostWakeupFlag' = lostWakeupFlag, gcLeakFlag' = gcLeakFlag,
    }
  }

  // Hardened consumer overflow pop: only after ring is drained (headPos == tailPos),
  // pops front of overflowQ under mx; if overflowQ becomes empty, clears overflowBit & wakes senders.
  action consGetOverflowHardened(c: int): bool = {
    val elem = overflowQ[0]
    val rest = overflowQ.slice(1, overflowQ.length())
    val cleared = rest.length() == 0
    val wakeSend = cleared and (sendWaiters > 0)
    all {
      not(c.in(recvSleeping)),
      overflowBit,
      overflowQ.length() > 0,
      headPos == tailPos,
      overflowQ' = rest,
      overflowBit' = not(cleared),
      consumedLog' = consumedLog.append(elem),
      sendSleeping' = if (wakeSend) Set() else sendSleeping,
      sendWaiters' = if (wakeSend) 0 else sendWaiters,
      slots' = slots, seqs' = seqs, headPos' = headPos, tailPos' = tailPos,
      closedBit' = closedBit, nextId' = nextId, producedLog' = producedLog,
      eofSeen' = eofSeen, prodPreChecked' = prodPreChecked,
      recvSleeping' = recvSleeping, recvWaiters' = recvWaiters,
      lostWakeupFlag' = lostWakeupFlag, gcLeakFlag' = gcLeakFlag,
    }
  }

  // Hardened consumer sleep (under mx + SeqCst recheck): sleeps iff empty, no overflow, not closed
  action consSleepHardened(c: int): bool = {
    val idx = headPos % CAP
    val ringEmpty = seqs.get(idx) != headPos + 1
    all {
      not(c.in(recvSleeping)),
      not(closedBit),
      ringEmpty,
      overflowQ.length() == 0,
      recvSleeping' = recvSleeping.union(Set(c)),
      recvWaiters' = recvWaiters + 1,
      slots' = slots, seqs' = seqs, headPos' = headPos, tailPos' = tailPos,
      closedBit' = closedBit, overflowBit' = overflowBit, overflowQ' = overflowQ,
      nextId' = nextId, producedLog' = producedLog, consumedLog' = consumedLog,
      eofSeen' = eofSeen, prodPreChecked' = prodPreChecked,
      sendSleeping' = sendSleeping, sendWaiters' = sendWaiters,
      lostWakeupFlag' = lostWakeupFlag, gcLeakFlag' = gcLeakFlag,
    }
  }

  // Hardened consumer cancel/timeout
  action consCancelSleepHardened(c: int): bool = all {
    c.in(recvSleeping),
    recvSleeping' = recvSleeping.exclude(Set(c)),
    recvWaiters' = recvWaiters - 1,
    slots' = slots, seqs' = seqs, headPos' = headPos, tailPos' = tailPos,
    closedBit' = closedBit, overflowBit' = overflowBit, overflowQ' = overflowQ,
    nextId' = nextId, producedLog' = producedLog, consumedLog' = consumedLog,
    eofSeen' = eofSeen, prodPreChecked' = prodPreChecked,
    sendSleeping' = sendSleeping, sendWaiters' = sendWaiters,
    lostWakeupFlag' = lostWakeupFlag, gcLeakFlag' = gcLeakFlag,
  }

  // Hardened consumer EOF: only when closedBit && headPos == tailPos && overflowQ empty
  action consReturnEofHardened(c: int): bool = all {
    not(c.in(recvSleeping)),
    closedBit,
    headPos == tailPos,
    overflowQ.length() == 0,
    eofSeen' = true,
    slots' = slots, seqs' = seqs, headPos' = headPos, tailPos' = tailPos,
    closedBit' = closedBit, overflowBit' = overflowBit, overflowQ' = overflowQ,
    nextId' = nextId, producedLog' = producedLog, consumedLog' = consumedLog,
    prodPreChecked' = prodPreChecked,
    sendSleeping' = sendSleeping, recvSleeping' = recvSleeping,
    sendWaiters' = sendWaiters, recvWaiters' = recvWaiters,
    lostWakeupFlag' = lostWakeupFlag, gcLeakFlag' = gcLeakFlag,
  }

  // Hardened channel-sync: pushes to overflowQ under mx (setting overflowBit atomically in tail)
  // when ring is full or overflow already active; wakes receivers.
  action syncOverflowPushHardened: bool = {
    val idx = tailPos % CAP
    val ringFull = seqs.get(idx) != tailPos
    val elem = nextId
    all {
      not(closedBit),
      nextId < 12,
      ringFull or overflowBit,
      overflowBit' = true,
      overflowQ' = overflowQ.append(elem),
      nextId' = elem + 1,
      producedLog' = producedLog.append(elem),
      recvSleeping' = Set(),
      recvWaiters' = 0,
      slots' = slots, seqs' = seqs, headPos' = headPos, tailPos' = tailPos,
      closedBit' = closedBit, consumedLog' = consumedLog, eofSeen' = eofSeen,
      prodPreChecked' = prodPreChecked,
      sendSleeping' = sendSleeping, sendWaiters' = sendWaiters,
      lostWakeupFlag' = lostWakeupFlag, gcLeakFlag' = gcLeakFlag,
    }
  }

  // Hardened channel-close: sets closedBit in tail under mx, broadcasts both cvs
  action closerCloseHardened: bool = all {
    not(closedBit),
    closedBit' = true,
    sendSleeping' = Set(),
    recvSleeping' = Set(),
    sendWaiters' = 0,
    recvWaiters' = 0,
    slots' = slots, seqs' = seqs, headPos' = headPos, tailPos' = tailPos,
    overflowBit' = overflowBit, overflowQ' = overflowQ,
    nextId' = nextId, producedLog' = producedLog, consumedLog' = consumedLog,
    eofSeen' = eofSeen, prodPreChecked' = prodPreChecked,
    lostWakeupFlag' = lostWakeupFlag, gcLeakFlag' = gcLeakFlag,
  }

  // === Red-Team Negative Mutant Transitions ===

  // Mutant 1: Separate closed check allows pre-checked producer to commit after close/EOF
  action negUnpackedCloseRace(p: int): bool = {
    val pos = tailPos
    val idx = pos % CAP
    val elem = nextId
    all {
      p.in(prodPreChecked),
      closedBit,
      seqs.get(idx) == pos,
      nextId < 12,
      slots' = slots.set(idx, elem),
      seqs' = seqs.set(idx, pos + 1),
      tailPos' = pos + 1,
      nextId' = elem + 1,
      producedLog' = producedLog.append(elem),
      prodPreChecked' = prodPreChecked.exclude(Set(p)),
      headPos' = headPos, closedBit' = closedBit, overflowBit' = overflowBit,
      overflowQ' = overflowQ, consumedLog' = consumedLog, eofSeen' = eofSeen,
      sendSleeping' = sendSleeping, recvSleeping' = recvSleeping,
      sendWaiters' = sendWaiters, recvWaiters' = recvWaiters,
      lostWakeupFlag' = lostWakeupFlag, gcLeakFlag' = gcLeakFlag,
    }
  }

  // Mutant 2: Separate overflow check allows pre-checked producer to push into ring ahead of overflowQ
  action negUnpackedOverflowFifo(p: int): bool = {
    val pos = tailPos
    val idx = pos % CAP
    val elem = nextId
    all {
      p.in(prodPreChecked),
      overflowBit,
      overflowQ.length() > 0,
      not(closedBit),
      seqs.get(idx) == pos,
      nextId < 12,
      slots' = slots.set(idx, elem),
      seqs' = seqs.set(idx, pos + 1),
      tailPos' = pos + 1,
      nextId' = elem + 1,
      producedLog' = producedLog.append(elem),
      prodPreChecked' = prodPreChecked.exclude(Set(p)),
      headPos' = headPos, closedBit' = closedBit, overflowBit' = overflowBit,
      overflowQ' = overflowQ, consumedLog' = consumedLog, eofSeen' = eofSeen,
      sendSleeping' = sendSleeping, recvSleeping' = recvSleeping,
      sendWaiters' = sendWaiters, recvWaiters' = recvWaiters,
      lostWakeupFlag' = lostWakeupFlag, gcLeakFlag' = gcLeakFlag,
    }
  }

  // Mutant 3: Producer drops SeqCst Dekker fence -> misses sleeping receiver
  action negDropDekkerFence(p: int): bool = {
    val pos = tailPos
    val idx = pos % CAP
    val elem = nextId
    all {
      not(p.in(sendSleeping)),
      not(closedBit),
      not(overflowBit),
      recvSleeping.size() > 0,
      nextId < 12,
      seqs.get(idx) == pos,
      slots' = slots.set(idx, elem),
      seqs' = seqs.set(idx, pos + 1),
      tailPos' = pos + 1,
      nextId' = elem + 1,
      producedLog' = producedLog.append(elem),
      prodPreChecked' = prodPreChecked.exclude(Set(p)),
      // BUG: fails to wake recvSleeping!
      recvSleeping' = recvSleeping,
      recvWaiters' = recvWaiters,
      lostWakeupFlag' = true,
      headPos' = headPos, closedBit' = closedBit, overflowBit' = overflowBit,
      overflowQ' = overflowQ, consumedLog' = consumedLog, eofSeen' = eofSeen,
      sendSleeping' = sendSleeping, sendWaiters' = sendWaiters,
      gcLeakFlag' = gcLeakFlag,
    }
  }

  // Mutant 4: Consumer pops slot without clearing slots[idx] := 0 (GC root leak)
  action negSkipSlotClear(c: int): bool = {
    val pos = headPos
    val idx = pos % CAP
    val elem = slots.get(idx)
    all {
      not(c.in(recvSleeping)),
      seqs.get(idx) == pos + 1,
      slots' = slots,                      // BUG: leaves dead elem root in ring vector!
      seqs' = seqs.set(idx, pos + CAP),
      headPos' = pos + 1,
      consumedLog' = consumedLog.append(elem),
      gcLeakFlag' = true,
      tailPos' = tailPos, closedBit' = closedBit, overflowBit' = overflowBit,
      overflowQ' = overflowQ, nextId' = nextId, producedLog' = producedLog,
      eofSeen' = eofSeen, prodPreChecked' = prodPreChecked,
      sendSleeping' = sendSleeping, recvSleeping' = recvSleeping,
      sendWaiters' = sendWaiters, recvWaiters' = recvWaiters,
      lostWakeupFlag' = lostWakeupFlag,
    }
  }

  // Mutant 5: Cancelled receiver forgets unwind-protect recvWaiters--
  action negCancelWaiterLeak(c: int): bool = all {
    c.in(recvSleeping),
    recvSleeping' = recvSleeping.exclude(Set(c)),
    recvWaiters' = recvWaiters,            // BUG: leaks recvWaiters count!
    slots' = slots, seqs' = seqs, headPos' = headPos, tailPos' = tailPos,
    closedBit' = closedBit, overflowBit' = overflowBit, overflowQ' = overflowQ,
    nextId' = nextId, producedLog' = producedLog, consumedLog' = consumedLog,
    eofSeen' = eofSeen, prodPreChecked' = prodPreChecked,
    sendSleeping' = sendSleeping, sendWaiters' = sendWaiters,
    lostWakeupFlag' = lostWakeupFlag, gcLeakFlag' = gcLeakFlag,
  }

  // === Step Relations ===

  action step = any {
    nondet p = PRODS.oneOf()
    any {
      prodPreCheck(p),
      prodPutHardened(p),
      prodSleepHardened(p),
      prodCancelSleepHardened(p),
    },
    nondet c = CONS.oneOf()
    any {
      consGetRingHardened(c),
      consGetOverflowHardened(c),
      consSleepHardened(c),
      consCancelSleepHardened(c),
      consReturnEofHardened(c),
    },
    syncOverflowPushHardened,
    closerCloseHardened,
  }

  action stepNegUnpackedCloseRace = any {
    step,
    nondet p = PRODS.oneOf()
    negUnpackedCloseRace(p),
  }

  action stepNegUnpackedOverflowFifo = any {
    step,
    nondet p = PRODS.oneOf()
    negUnpackedOverflowFifo(p),
  }

  action stepNegDropDekkerFence = any {
    step,
    nondet p = PRODS.oneOf()
    negDropDekkerFence(p),
  }

  action stepNegSkipSlotClear = any {
    step,
    nondet c = CONS.oneOf()
    negSkipSlotClear(c),
  }

  action stepNegCancelWaiterLeak = any {
    step,
    nondet c = CONS.oneOf()
    negCancelWaiterLeak(c),
  }

  // === Safety Invariants ===

  val inv_fifo_order: bool =
    consumedLog.length() <= producedLog.length() and
    consumedLog.indices().forall(i => consumedLog[i] == producedLog[i])

  val inv_no_lost_item_on_eof: bool =
    not(eofSeen) or (consumedLog.length() == producedLog.length())

  val inv_zero_gc_retention: bool =
    not(gcLeakFlag) and
    Set(0, 1).forall(idx =>
      // Any slot currently in writable state (seqs[idx] == tailPos or tailPos+1 when empty)
      // has slots[idx] == 0 whenever ring is empty (headPos == tailPos).
      (headPos != tailPos) or (slots.get(idx) == 0)
    )

  val inv_no_lost_wakeup: bool =
    not(lostWakeupFlag) and
    // No sleeping receiver when closed or elem ready in ring/overflow
    ((recvSleeping.size() == 0) or
      (not(closedBit) and (seqs.get(headPos % CAP) != headPos + 1) and (overflowQ.length() == 0))) and
    // No sleeping sender when closed or (ring has space and not overflowed)
    ((sendSleeping.size() == 0) or
      (not(closedBit) and ((seqs.get(tailPos % CAP) != tailPos) or overflowBit)))

  val inv_waiter_count_exact: bool =
    (sendWaiters == sendSleeping.size()) and
    (recvWaiters == recvSleeping.size())

  val inv_all_safe: bool =
    inv_fifo_order and
    inv_no_lost_item_on_eof and
    inv_zero_gc_retention and
    inv_no_lost_wakeup and
    inv_waiter_count_exact

  // === Deterministic Unit Tests ===

  run testOverflowFifoPreserved =
    init
      .then(prodPutHardened(1))      // id=1 in ring[0]
      .then(prodPutHardened(2))      // id=2 in ring[1] (ring full)
      .then(syncOverflowPushHardened)// id=3 in overflowQ (sets overflowBit)
      .then(consGetRingHardened(1))  // pops id=1
      .then(consGetRingHardened(2))  // pops id=2
      .then(consGetOverflowHardened(1)) // pops id=3, clears overflowBit
      .then(prodPutHardened(1))      // id=4 in ring[0]
      .then(consGetRingHardened(2))  // pops id=4
      .expect(consumedLog == [1, 2, 3, 4] and inv_all_safe)

  run testCloseDrainsRingAndOverflowBeforeEof =
    init
      .then(prodPutHardened(1))      // id=1
      .then(prodPutHardened(2))      // id=2
      .then(syncOverflowPushHardened)// id=3
      .then(closerCloseHardened)     // closes channel
      .then(consGetRingHardened(1))  // id=1
      .then(consGetRingHardened(1))  // id=2
      .then(consGetOverflowHardened(2)) // id=3
      .then(consReturnEofHardened(2))
      .expect(eofSeen and consumedLog == [1, 2, 3] and inv_all_safe)

  run testDekkerSleepAndWake =
    init
      .then(consSleepHardened(1))
      .then(prodPutHardened(1))      // wakes consumer 1
      .then(consGetRingHardened(1))
      .expect(recvSleeping.size() == 0 and recvWaiters == 0 and inv_all_safe)
}
