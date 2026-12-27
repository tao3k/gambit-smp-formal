// Multi-Actor Quint Specification:
// Bounded Sequence-Stamped Lock-Free MPSC Fan-In Ring Channel for Zero-GC Isolation.
//
// Models concurrent interleavings between:
//   - Producer 1 (P1) & Producer 2 (P2): concurrently claim slots via CAS on
//     `enqueuePos` after observing per-slot turnstile `slotSeq[pos % CAP] == pos`,
//     write payload into slot `pos % CAP`, and release-publish `slotSeq = pos + 1`.
//     Producers may stall or complete out of claim order.
//   - Single Consumer (C): wait-free hot core polling `slotSeq[dequeuePos % CAP]`;
//     only reads when `slotSeq == dequeuePos + 1`, never blocks on a stalled
//     producer, verifies exact sequence payload, advances `dequeuePos`, and
//     release-recycles `slotSeq = dequeuePos + CAP`.
//   - Concurrent GC Coordinator (G): runs Minor / Evacuation / Major SATB rounds
//     concurrently; leaf `___STILL` pinning guarantees the backing u8vector ring
//     is never moved or reclaimed while active on any producer or consumer core.
//
// Adversarial Negative Mutants (all 6 killed under ultra-aggressive overlay):
//   stepMut1: mutPublishSeqBeforeWrite
//   stepMut2: mutRecycleSeqBeforeRead
//   stepMut3: mutNonAtomicClaimNoCas
//   stepMut4: mutSkipFullDiffCheck
//   stepMut5: mutWrongRecycleEpoch
//   stepMut6: mutUnpinnedRingGcMove

module zero_gc_mpsc_ring {
  val CAP = 3
  val MAX_SEQ = 9

  var enqueuePos: int        // shared atomic CAS-claimed producer cursor
  var dequeuePos: int        // single-consumer cursor
  var slotSeq: int -> int    // per-slot turnstile sequence numbers
  var slotData: int -> int   // per-slot payload (written sequence number, -1 = unset)
  var slotOwner: int -> int  // 0 = published/free, 1 = P1 writing, 2 = P2 writing, 3 = C reading

  var p1Phase: int           // 0 = IDLE, 1 = CLAIMED_WRITING
  var p1Pos: int             // monotonic position claimed by P1
  var p2Phase: int           // 0 = IDLE, 1 = CLAIMED_WRITING
  var p2Pos: int             // monotonic position claimed by P2
  var cPhase: int            // 0 = IDLE, 1 = READING
  var cPos: int              // monotonic position being read by C

  var stillPinned: bool      // backing leaf ___STILL u8vector refcount pinned
  var ringAlive: bool        // backing storage has not been reclaimed/moved
  var gcRunning: bool        // concurrent GC round active

  // Safety fault latches
  var slotCollisionFault: bool
  var tornOrBadDataFault: bool
  var ringUafFault: bool

  action init = all {
    enqueuePos' = 0,
    dequeuePos' = 0,
    slotSeq' = Map(0 -> 0, 1 -> 1, 2 -> 2),
    slotData' = Map(0 -> -1, 1 -> -1, 2 -> -1),
    slotOwner' = Map(0 -> 0, 1 -> 0, 2 -> 0),
    p1Phase' = 0,
    p1Pos' = 0,
    p2Phase' = 0,
    p2Pos' = 0,
    cPhase' = 0,
    cPos' = 0,
    stillPinned' = true,
    ringAlive' = true,
    gcRunning' = false,
    slotCollisionFault' = false,
    tornOrBadDataFault' = false,
    ringUafFault' = false,
  }

  // --- Hardened Lock-Free MPSC Producer 1 Actions ---

  // Atomically CAS-claim `enqueuePos` when per-slot turnstile `slotSeq[slot] == enqueuePos`.
  action p1ClaimSlot = {
    val pos = enqueuePos
    val slot = pos % CAP
    val clash = slotOwner.get(slot) != 0
    all {
      p1Phase == 0,
      stillPinned,
      ringAlive,
      pos < MAX_SEQ,
      slotSeq.get(slot) == pos,
      enqueuePos' = pos + 1,
      dequeuePos' = dequeuePos,
      slotSeq' = slotSeq,
      slotData' = slotData.set(slot, pos),
      slotOwner' = slotOwner.set(slot, 1),
      p1Phase' = 1,
      p1Pos' = pos,
      p2Phase' = p2Phase,
      p2Pos' = p2Pos,
      cPhase' = cPhase,
      cPos' = cPos,
      stillPinned' = stillPinned,
      ringAlive' = ringAlive,
      gcRunning' = gcRunning,
      slotCollisionFault' = (slotCollisionFault or clash),
      tornOrBadDataFault' = tornOrBadDataFault,
      ringUafFault' = ringUafFault,
    }
  }

  // Release-publish `slotSeq[slot] = p1Pos + 1` strictly AFTER payload write finishes.
  action p1CommitSlot = {
    val slot = p1Pos % CAP
    all {
      p1Phase == 1,
      stillPinned,
      ringAlive,
      enqueuePos' = enqueuePos,
      dequeuePos' = dequeuePos,
      slotSeq' = slotSeq.set(slot, p1Pos + 1),
      slotData' = slotData,
      slotOwner' = slotOwner.set(slot, 0),
      p1Phase' = 0,
      p1Pos' = p1Pos,
      p2Phase' = p2Phase,
      p2Pos' = p2Pos,
      cPhase' = cPhase,
      cPos' = cPos,
      stillPinned' = stillPinned,
      ringAlive' = ringAlive,
      gcRunning' = gcRunning,
      slotCollisionFault' = slotCollisionFault,
      tornOrBadDataFault' = tornOrBadDataFault,
      ringUafFault' = ringUafFault,
    }
  }

  // --- Hardened Lock-Free MPSC Producer 2 Actions ---

  action p2ClaimSlot = {
    val pos = enqueuePos
    val slot = pos % CAP
    val clash = slotOwner.get(slot) != 0
    all {
      p2Phase == 0,
      stillPinned,
      ringAlive,
      pos < MAX_SEQ,
      slotSeq.get(slot) == pos,
      enqueuePos' = pos + 1,
      dequeuePos' = dequeuePos,
      slotSeq' = slotSeq,
      slotData' = slotData.set(slot, pos),
      slotOwner' = slotOwner.set(slot, 2),
      p1Phase' = p1Phase,
      p1Pos' = p1Pos,
      p2Phase' = 1,
      p2Pos' = pos,
      cPhase' = cPhase,
      cPos' = cPos,
      stillPinned' = stillPinned,
      ringAlive' = ringAlive,
      gcRunning' = gcRunning,
      slotCollisionFault' = (slotCollisionFault or clash),
      tornOrBadDataFault' = tornOrBadDataFault,
      ringUafFault' = ringUafFault,
    }
  }

  action p2CommitSlot = {
    val slot = p2Pos % CAP
    all {
      p2Phase == 1,
      stillPinned,
      ringAlive,
      enqueuePos' = enqueuePos,
      dequeuePos' = dequeuePos,
      slotSeq' = slotSeq.set(slot, p2Pos + 1),
      slotData' = slotData,
      slotOwner' = slotOwner.set(slot, 0),
      p1Phase' = p1Phase,
      p1Pos' = p1Pos,
      p2Phase' = 0,
      p2Pos' = p2Pos,
      cPhase' = cPhase,
      cPos' = cPos,
      stillPinned' = stillPinned,
      ringAlive' = ringAlive,
      gcRunning' = gcRunning,
      slotCollisionFault' = slotCollisionFault,
      tornOrBadDataFault' = tornOrBadDataFault,
      ringUafFault' = ringUafFault,
    }
  }

  // --- Hardened Wait-Free Single Consumer Actions ---

  // Acquire-check `slotSeq[dequeuePos % CAP] == dequeuePos + 1` and read payload.
  action consStartRead = {
    val pos = dequeuePos
    val slot = pos % CAP
    val clash = slotOwner.get(slot) != 0
    val badData = slotData.get(slot) != pos
    all {
      cPhase == 0,
      stillPinned,
      ringAlive,
      slotSeq.get(slot) == pos + 1,
      enqueuePos' = enqueuePos,
      dequeuePos' = dequeuePos,
      slotSeq' = slotSeq,
      slotData' = slotData,
      slotOwner' = slotOwner.set(slot, 3),
      p1Phase' = p1Phase,
      p1Pos' = p1Pos,
      p2Phase' = p2Phase,
      p2Pos' = p2Pos,
      cPhase' = 1,
      cPos' = pos,
      stillPinned' = stillPinned,
      ringAlive' = ringAlive,
      gcRunning' = gcRunning,
      slotCollisionFault' = (slotCollisionFault or clash),
      tornOrBadDataFault' = (tornOrBadDataFault or badData),
      ringUafFault' = ringUafFault,
    }
  }

  // Advance `dequeuePos` and release-recycle `slotSeq[slot] = cPos + CAP` strictly AFTER read finishes.
  action consRecycleSlot = {
    val slot = cPos % CAP
    all {
      cPhase == 1,
      stillPinned,
      ringAlive,
      enqueuePos' = enqueuePos,
      dequeuePos' = cPos + 1,
      slotSeq' = slotSeq.set(slot, cPos + CAP),
      slotData' = slotData,
      slotOwner' = slotOwner.set(slot, 0),
      p1Phase' = p1Phase,
      p1Pos' = p1Pos,
      p2Phase' = p2Phase,
      p2Pos' = p2Pos,
      cPhase' = 0,
      cPos' = cPos,
      stillPinned' = stillPinned,
      ringAlive' = ringAlive,
      gcRunning' = gcRunning,
      slotCollisionFault' = slotCollisionFault,
      tornOrBadDataFault' = tornOrBadDataFault,
      ringUafFault' = ringUafFault,
    }
  }

  // --- Concurrent GC Coordinator Actions ---

  action gcStartRound = all {
    not(gcRunning),
    enqueuePos' = enqueuePos,
    dequeuePos' = dequeuePos,
    slotSeq' = slotSeq,
    slotData' = slotData,
    slotOwner' = slotOwner,
    p1Phase' = p1Phase,
    p1Pos' = p1Pos,
    p2Phase' = p2Phase,
    p2Pos' = p2Pos,
    cPhase' = cPhase,
    cPos' = cPos,
    stillPinned' = stillPinned,
    ringAlive' = ringAlive,
    gcRunning' = true,
    slotCollisionFault' = slotCollisionFault,
    tornOrBadDataFault' = tornOrBadDataFault,
    ringUafFault' = ringUafFault,
  }

  action gcFinishRound = all {
    gcRunning,
    enqueuePos' = enqueuePos,
    dequeuePos' = dequeuePos,
    slotSeq' = slotSeq,
    slotData' = slotData,
    slotOwner' = slotOwner,
    p1Phase' = p1Phase,
    p1Pos' = p1Pos,
    p2Phase' = p2Phase,
    p2Pos' = p2Pos,
    cPhase' = cPhase,
    cPos' = cPos,
    stillPinned' = stillPinned,
    ringAlive' = ringAlive,
    gcRunning' = false,
    slotCollisionFault' = slotCollisionFault,
    tornOrBadDataFault' = tornOrBadDataFault,
    ringUafFault' = ringUafFault,
  }

  // Safe unpin only after all producers and consumer have exited quiescently.
  action unpinQuiescent = all {
    stillPinned,
    p1Phase == 0,
    p2Phase == 0,
    cPhase == 0,
    enqueuePos' = enqueuePos,
    dequeuePos' = dequeuePos,
    slotSeq' = slotSeq,
    slotData' = slotData,
    slotOwner' = slotOwner,
    p1Phase' = p1Phase,
    p1Pos' = p1Pos,
    p2Phase' = p2Phase,
    p2Pos' = p2Pos,
    cPhase' = cPhase,
    cPos' = cPos,
    stillPinned' = false,
    ringAlive' = ringAlive,
    gcRunning' = gcRunning,
    slotCollisionFault' = slotCollisionFault,
    tornOrBadDataFault' = tornOrBadDataFault,
    ringUafFault' = ringUafFault,
  }

  // Hardened protocol transition relation.
  action step = any {
    p1ClaimSlot,
    p1CommitSlot,
    p2ClaimSlot,
    p2CommitSlot,
    consStartRead,
    consRecycleSlot,
    gcStartRound,
    gcFinishRound,
    unpinQuiescent,
  }

  // --- Adversarial Negative Mutants ---

  // Mutant 1: P1 publishes `slotSeq = pos + 1` BEFORE writing payload (torn read / collision).
  action mutPublishSeqBeforeWrite = {
    val pos = enqueuePos
    val slot = pos % CAP
    val clash = slotOwner.get(slot) != 0
    all {
      p1Phase == 0,
      stillPinned,
      ringAlive,
      pos < MAX_SEQ,
      slotSeq.get(slot) == pos,
      enqueuePos' = pos + 1,
      dequeuePos' = dequeuePos,
      slotSeq' = slotSeq.set(slot, pos + 1), // BUG: published before payload write!
      slotData' = slotData,                  // payload not yet written
      slotOwner' = slotOwner.set(slot, 1),
      p1Phase' = 1,
      p1Pos' = pos,
      p2Phase' = p2Phase,
      p2Pos' = p2Pos,
      cPhase' = cPhase,
      cPos' = cPos,
      stillPinned' = stillPinned,
      ringAlive' = ringAlive,
      gcRunning' = gcRunning,
      slotCollisionFault' = (slotCollisionFault or clash),
      tornOrBadDataFault' = tornOrBadDataFault,
      ringUafFault' = ringUafFault,
    }
  }

  // Mutant 2: Consumer recycles `slotSeq = pos + CAP` BEFORE finishing read.
  action mutRecycleSeqBeforeRead = {
    val pos = dequeuePos
    val slot = pos % CAP
    val clash = slotOwner.get(slot) != 0
    val badData = slotData.get(slot) != pos
    all {
      cPhase == 0,
      stillPinned,
      ringAlive,
      slotSeq.get(slot) == pos + 1,
      enqueuePos' = enqueuePos,
      dequeuePos' = pos + 1,
      slotSeq' = slotSeq.set(slot, pos + CAP), // BUG: recycled while consumer still reading!
      slotData' = slotData,
      slotOwner' = slotOwner.set(slot, 3),
      p1Phase' = p1Phase,
      p1Pos' = p1Pos,
      p2Phase' = p2Phase,
      p2Pos' = p2Pos,
      cPhase' = 1,
      cPos' = pos,
      stillPinned' = stillPinned,
      ringAlive' = ringAlive,
      gcRunning' = gcRunning,
      slotCollisionFault' = (slotCollisionFault or clash),
      tornOrBadDataFault' = (tornOrBadDataFault or badData),
      ringUafFault' = ringUafFault,
    }
  }

  // Mutant 3: P2 claims P1's active slot without CAS conflict check (non-atomic claim).
  action mutNonAtomicClaimNoCas = {
    val pos = p1Pos
    val slot = pos % CAP
    val clash = slotOwner.get(slot) != 0
    all {
      p1Phase == 1,
      p2Phase == 0,
      stillPinned,
      ringAlive,
      enqueuePos' = enqueuePos,
      dequeuePos' = dequeuePos,
      slotSeq' = slotSeq,
      slotData' = slotData.set(slot, pos),
      slotOwner' = slotOwner.set(slot, 2), // BUG: steals P1's in-flight slot!
      p1Phase' = p1Phase,
      p1Pos' = p1Pos,
      p2Phase' = 1,
      p2Pos' = pos,
      cPhase' = cPhase,
      cPos' = cPos,
      stillPinned' = stillPinned,
      ringAlive' = ringAlive,
      gcRunning' = gcRunning,
      slotCollisionFault' = (slotCollisionFault or clash),
      tornOrBadDataFault' = tornOrBadDataFault,
      ringUafFault' = ringUafFault,
    }
  }

  // Mutant 4: Producer skips `slotSeq == enqueuePos` (diff < 0 full check) and overwrites live slot.
  action mutSkipFullDiffCheck = {
    val pos = enqueuePos
    val slot = pos % CAP
    all {
      p1Phase == 0,
      stillPinned,
      ringAlive,
      pos < MAX_SEQ,
      slotSeq.get(slot) < pos, // BUG: ring is full / slot still live, yet producer writes!
      enqueuePos' = pos + 1,
      dequeuePos' = dequeuePos,
      slotSeq' = slotSeq,
      slotData' = slotData.set(slot, pos),
      slotOwner' = slotOwner.set(slot, 1),
      p1Phase' = 1,
      p1Pos' = pos,
      p2Phase' = p2Phase,
      p2Pos' = p2Pos,
      cPhase' = cPhase,
      cPos' = cPos,
      stillPinned' = stillPinned,
      ringAlive' = ringAlive,
      gcRunning' = gcRunning,
      slotCollisionFault' = slotCollisionFault,
      tornOrBadDataFault' = tornOrBadDataFault,
      ringUafFault' = ringUafFault,
    }
  }

  // Mutant 5: Consumer recycles `slotSeq` to `cPos + 1` instead of `cPos + CAP`.
  action mutWrongRecycleEpoch = {
    val slot = cPos % CAP
    all {
      cPhase == 1,
      stillPinned,
      ringAlive,
      enqueuePos' = enqueuePos,
      dequeuePos' = cPos + 1,
      slotSeq' = slotSeq.set(slot, cPos + 1), // BUG: wrong epoch leaves slotSeq stale!
      slotData' = slotData,
      slotOwner' = slotOwner.set(slot, 0),
      p1Phase' = p1Phase,
      p1Pos' = p1Pos,
      p2Phase' = p2Phase,
      p2Pos' = p2Pos,
      cPhase' = 0,
      cPos' = cPos,
      stillPinned' = stillPinned,
      ringAlive' = ringAlive,
      gcRunning' = gcRunning,
      slotCollisionFault' = slotCollisionFault,
      tornOrBadDataFault' = tornOrBadDataFault,
      ringUafFault' = ringUafFault,
    }
  }

  // Mutant 6: Concurrent GC relocates/reclaims unpinned ring while producer/consumer active.
  action mutUnpinnedRingGcMove = all {
    gcRunning,
    (p1Phase == 1) or (p2Phase == 1) or (cPhase == 1),
    enqueuePos' = enqueuePos,
    dequeuePos' = dequeuePos,
    slotSeq' = slotSeq,
    slotData' = slotData,
    slotOwner' = slotOwner,
    p1Phase' = p1Phase,
    p1Pos' = p1Pos,
    p2Phase' = p2Phase,
    p2Pos' = p2Pos,
    cPhase' = cPhase,
    cPos' = cPos,
    stillPinned' = false,
    ringAlive' = false,
    gcRunning' = gcRunning,
    slotCollisionFault' = slotCollisionFault,
    tornOrBadDataFault' = tornOrBadDataFault,
    ringUafFault' = true,
  }

  action stepMut1 = any { step, mutPublishSeqBeforeWrite }
  action stepMut2 = any { step, mutRecycleSeqBeforeRead }
  action stepMut3 = any { step, mutNonAtomicClaimNoCas }
  action stepMut4 = any { step, mutSkipFullDiffCheck }
  action stepMut5 = any { step, mutWrongRecycleEpoch }
  action stepMut6 = any { step, mutUnpinnedRingGcMove }

  // --- Core Safety Invariant ---
  val inv = and {
    not(slotCollisionFault),
    not(tornOrBadDataFault),
    not(ringUafFault),
    dequeuePos <= enqueuePos,
    enqueuePos - dequeuePos <= CAP,
    (p1Phase == 1 and p2Phase == 1) implies (p1Pos != p2Pos),
    (p1Phase == 1 and p2Phase == 1) implies ((p1Pos % CAP) != (p2Pos % CAP)),
    (p1Phase == 1 and cPhase == 1) implies ((p1Pos % CAP) != (cPos % CAP)),
    (p2Phase == 1 and cPhase == 1) implies ((p2Pos % CAP) != (cPos % CAP)),
    ((p1Phase == 1) or (p2Phase == 1) or (cPhase == 1)) implies (stillPinned and ringAlive),
    // Every recycled/idle slot turnstile must stay in valid lap range.
    slotSeq.get(0) >= 0,
    slotSeq.get(1) >= 1,
    slotSeq.get(2) >= 2,
    // A committed slot in [dequeuePos, enqueuePos) must carry its exact sequence number.
    (dequeuePos < enqueuePos and slotSeq.get(dequeuePos % CAP) == dequeuePos + 1) implies
      (slotData.get(dequeuePos % CAP) == dequeuePos),
    // Wait-free consumer never reads a recycled or future slot.
    (cPhase == 1) implies (slotSeq.get(cPos % CAP) == cPos + 1),
    // Recycled turnstile epoch check: after dequeuePos advances past slot k, slotSeq[k] must be >= dequeuePos + CAP - 1.
    (dequeuePos >= 1) implies (slotSeq.get((dequeuePos - 1) % CAP) >= dequeuePos + CAP - 1),
  }

  // Positive trace test: out-of-order P1/P2 completion + wraparound + concurrent GC.
  run outOfOrderFanInWraparoundTest = {
    init
      .then(gcStartRound)
      // P1 claims slot 0 and stalls before commit
      .then(p1ClaimSlot)
      // P2 claims slot 1 and commits ahead of P1!
      .then(p2ClaimSlot)
      .then(p2CommitSlot)
      // P2 claims slot 2 and commits ahead of P1!
      .then(p2ClaimSlot)
      .then(p2CommitSlot)
      // P1 finally commits slot 0
      .then(p1CommitSlot)
      // Consumer drains 0, 1, 2 cleanly across concurrent GC finish
      .then(consStartRead)
      .then(consRecycleSlot)
      .then(gcFinishRound)
      .then(consStartRead)
      .then(consRecycleSlot)
      .then(consStartRead)
      .then(consRecycleSlot)
      // Wraparound lap 2: P2 claims 3 (slot 0), P1 claims 4 (slot 1)
      .then(p2ClaimSlot)
      .then(p1ClaimSlot)
      .then(p2CommitSlot)
      .then(consStartRead)
      .then(consRecycleSlot)
      .then(p1CommitSlot)
      .then(consStartRead)
      .then(consRecycleSlot)
      .then(unpinQuiescent)
      .expect(inv and dequeuePos == 5 and enqueuePos == 5)
  }
}
