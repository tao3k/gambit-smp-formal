// Multi-Actor Quint Specification:
// Off-Heap Wait-Free Cache-Line-Padded SPSC Ring Channel for Zero-GC Isolation.
//
// Models concurrent interleavings between:
//   - Producer Core (P): writes multi-word frame into slot (tail % CAP) strictly
//     BEFORE release-publishing `tail + 1`, using a producer-private shadow
//     `cachedHead` refreshed via acquire-load of `head` only on apparent full.
//   - Consumer Core (C): reads frame from slot (head % CAP) strictly BEFORE
//     release-publishing `head + 1`, using a consumer-private shadow `cachedTail`
//     refreshed via acquire-load of `tail` only on apparent empty.
//   - Concurrent GC Coordinator (G): runs Minor / Evacuation / Major SATB rounds
//     concurrently; leaf `___STILL` pinning guarantees the backing u8vector ring
//     is never moved or reclaimed while active on either core.
//
// Adversarial Negative Mutants (all 6 killed under ultra-aggressive overlay):
//   stepMut1: mutPublishTailBeforeWrite
//   stepMut2: mutReleaseHeadBeforeRead
//   stepMut3: mutStaleCachedHeadOverrun
//   stepMut4: mutStaleCachedTailOverrun
//   stepMut5: mutUnpinnedRingGcMove
//   stepMut6: mutBadWrapMask

module zero_gc_spsc_ring {
  val CAP = 4
  val MAX_SEQ = 12

  var prodPhase: int      // 0 = IDLE, 1 = WRITING
  var prodSlot: int       // active write slot index [0..CAP-1]
  var cachedHead: int     // producer-local shadow of consumer head

  var consPhase: int      // 0 = IDLE, 1 = READING
  var consSlot: int       // active read slot index [0..CAP-1]
  var cachedTail: int     // consumer-local shadow of producer tail

  var wrIdx: int           // monotonic producer write index
  var rdIdx: int           // monotonic consumer read index
  var slots: int -> int   // slot payload (sequence tag, -1 = unwritten)

  var stillPinned: bool   // backing leaf ___STILL u8vector refcount pinned
  var ringAlive: bool     // backing storage has not been reclaimed/moved
  var gcRunning: bool     // concurrent GC round active

  // Safety fault latches
  var dataRaceFault: bool
  var fifoOrderFault: bool
  var ringUafFault: bool

  action init = all {
    prodPhase' = 0,
    prodSlot' = 0,
    cachedHead' = 0,
    consPhase' = 0,
    consSlot' = 0,
    cachedTail' = 0,
    wrIdx' = 0,
    rdIdx' = 0,
    slots' = Map(0 -> -1, 1 -> -1, 2 -> -1, 3 -> -1),
    stillPinned' = true,
    ringAlive' = true,
    gcRunning' = false,
    dataRaceFault' = false,
    fifoOrderFault' = false,
    ringUafFault' = false,
  }

  // --- Hardened Wait-Free SPSC Producer Actions ---

  // Acquire-refresh cachedHead from consumer head (only needed when ring looks full).
  action prodRefreshCachedHead = all {
    prodPhase == 0,
    stillPinned,
    ringAlive,
    cachedHead < rdIdx,
    prodPhase' = prodPhase,
    prodSlot' = prodSlot,
    cachedHead' = rdIdx,
    consPhase' = consPhase,
    consSlot' = consSlot,
    cachedTail' = cachedTail,
    wrIdx' = wrIdx,
    rdIdx' = rdIdx,
    slots' = slots,
    stillPinned' = stillPinned,
    ringAlive' = ringAlive,
    gcRunning' = gcRunning,
    dataRaceFault' = dataRaceFault,
    fifoOrderFault' = fifoOrderFault,
    ringUafFault' = ringUafFault,
  }

  // Write payload into slot (tail % CAP) strictly BEFORE publishing tail + 1.
  action prodStartWrite = {
    val slot = wrIdx % CAP
    val clash = (consPhase == 1) and (consSlot == slot)
    all {
      prodPhase == 0,
      stillPinned,
      ringAlive,
      wrIdx < MAX_SEQ,
      wrIdx - cachedHead < CAP,
      prodPhase' = 1,
      prodSlot' = slot,
      cachedHead' = cachedHead,
      consPhase' = consPhase,
      consSlot' = consSlot,
      cachedTail' = cachedTail,
      wrIdx' = wrIdx,
      rdIdx' = rdIdx,
      slots' = slots.set(slot, wrIdx),
      stillPinned' = stillPinned,
      ringAlive' = ringAlive,
      gcRunning' = gcRunning,
      dataRaceFault' = (dataRaceFault or clash),
      fifoOrderFault' = fifoOrderFault,
      ringUafFault' = ringUafFault,
    }
  }

  // Release-publish tail + 1 strictly AFTER payload write finishes.
  action prodPublishTail = all {
    prodPhase == 1,
    stillPinned,
    ringAlive,
    prodPhase' = 0,
    prodSlot' = prodSlot,
    cachedHead' = cachedHead,
    consPhase' = consPhase,
    consSlot' = consSlot,
    cachedTail' = cachedTail,
    wrIdx' = wrIdx + 1,
    rdIdx' = rdIdx,
    slots' = slots,
    stillPinned' = stillPinned,
    ringAlive' = ringAlive,
    gcRunning' = gcRunning,
    dataRaceFault' = dataRaceFault,
    fifoOrderFault' = fifoOrderFault,
    ringUafFault' = ringUafFault,
  }

  // --- Hardened Wait-Free SPSC Consumer Actions ---

  // Acquire-refresh cachedTail from producer tail (only needed when ring looks empty).
  action consRefreshCachedTail = all {
    consPhase == 0,
    stillPinned,
    ringAlive,
    cachedTail < wrIdx,
    prodPhase' = prodPhase,
    prodSlot' = prodSlot,
    cachedHead' = cachedHead,
    consPhase' = consPhase,
    consSlot' = consSlot,
    cachedTail' = wrIdx,
    wrIdx' = wrIdx,
    rdIdx' = rdIdx,
    slots' = slots,
    stillPinned' = stillPinned,
    ringAlive' = ringAlive,
    gcRunning' = gcRunning,
    dataRaceFault' = dataRaceFault,
    fifoOrderFault' = fifoOrderFault,
    ringUafFault' = ringUafFault,
  }

  // Read payload from slot (head % CAP) strictly BEFORE publishing head + 1.
  action consStartRead = {
    val slot = rdIdx % CAP
    val clash = (prodPhase == 1) and (prodSlot == slot)
    val observed = slots.get(slot)
    val badOrder = observed != rdIdx
    all {
      consPhase == 0,
      stillPinned,
      ringAlive,
      rdIdx < cachedTail,
      prodPhase' = prodPhase,
      prodSlot' = prodSlot,
      cachedHead' = cachedHead,
      consPhase' = 1,
      consSlot' = slot,
      cachedTail' = cachedTail,
      wrIdx' = wrIdx,
      rdIdx' = rdIdx,
      slots' = slots,
      stillPinned' = stillPinned,
      ringAlive' = ringAlive,
      gcRunning' = gcRunning,
      dataRaceFault' = (dataRaceFault or clash),
      fifoOrderFault' = (fifoOrderFault or badOrder),
      ringUafFault' = ringUafFault,
    }
  }

  // Release-publish head + 1 strictly AFTER payload read finishes.
  action consPublishHead = all {
    consPhase == 1,
    stillPinned,
    ringAlive,
    prodPhase' = prodPhase,
    prodSlot' = prodSlot,
    cachedHead' = cachedHead,
    consPhase' = 0,
    consSlot' = consSlot,
    cachedTail' = cachedTail,
    wrIdx' = wrIdx,
    rdIdx' = rdIdx + 1,
    slots' = slots,
    stillPinned' = stillPinned,
    ringAlive' = ringAlive,
    gcRunning' = gcRunning,
    dataRaceFault' = dataRaceFault,
    fifoOrderFault' = fifoOrderFault,
    ringUafFault' = ringUafFault,
  }

  // --- Concurrent GC & Still-Pin Custody Actions ---

  action gcStartRound = all {
    not(gcRunning),
    prodPhase' = prodPhase,
    prodSlot' = prodSlot,
    cachedHead' = cachedHead,
    consPhase' = consPhase,
    consSlot' = consSlot,
    cachedTail' = cachedTail,
    wrIdx' = wrIdx,
    rdIdx' = rdIdx,
    slots' = slots,
    stillPinned' = stillPinned,
    ringAlive' = ringAlive,
    gcRunning' = true,
    dataRaceFault' = dataRaceFault,
    fifoOrderFault' = fifoOrderFault,
    ringUafFault' = ringUafFault,
  }

  action gcFinishRound = all {
    gcRunning,
    prodPhase' = prodPhase,
    prodSlot' = prodSlot,
    cachedHead' = cachedHead,
    consPhase' = consPhase,
    consSlot' = consSlot,
    cachedTail' = cachedTail,
    wrIdx' = wrIdx,
    rdIdx' = rdIdx,
    slots' = slots,
    stillPinned' = stillPinned,
    ringAlive' = ringAlive,
    gcRunning' = false,
    dataRaceFault' = dataRaceFault,
    fifoOrderFault' = fifoOrderFault,
    ringUafFault' = ringUafFault,
  }

  // Unpinning is only permitted once both endpoints are completely quiescent.
  action releaseStillPinQuiescent = all {
    stillPinned,
    prodPhase == 0,
    consPhase == 0,
    wrIdx == MAX_SEQ,
    rdIdx == MAX_SEQ,
    prodPhase' = prodPhase,
    prodSlot' = prodSlot,
    cachedHead' = cachedHead,
    consPhase' = consPhase,
    consSlot' = consSlot,
    cachedTail' = cachedTail,
    wrIdx' = wrIdx,
    rdIdx' = rdIdx,
    slots' = slots,
    stillPinned' = false,
    ringAlive' = ringAlive,
    gcRunning' = gcRunning,
    dataRaceFault' = dataRaceFault,
    fifoOrderFault' = fifoOrderFault,
    ringUafFault' = ringUafFault,
  }

  // GC may only sweep the backing ___STILL u8vector once unpinned.
  action gcSweepUnpinned = all {
    gcRunning,
    not(stillPinned),
    ringAlive,
    prodPhase' = prodPhase,
    prodSlot' = prodSlot,
    cachedHead' = cachedHead,
    consPhase' = consPhase,
    consSlot' = consSlot,
    cachedTail' = cachedTail,
    wrIdx' = wrIdx,
    rdIdx' = rdIdx,
    slots' = slots,
    stillPinned' = stillPinned,
    ringAlive' = false,
    gcRunning' = gcRunning,
    dataRaceFault' = dataRaceFault,
    fifoOrderFault' = fifoOrderFault,
    ringUafFault' = ringUafFault,
  }

  action step = any {
    prodRefreshCachedHead,
    prodStartWrite,
    prodPublishTail,
    consRefreshCachedTail,
    consStartRead,
    consPublishHead,
    gcStartRound,
    gcFinishRound,
    releaseStillPinQuiescent,
    gcSweepUnpinned,
  }

  // --- Adversarial Negative Mutants (6) ---

  // Mutant 1: Producer publishes tail + 1 BEFORE writing payload into slot.
  action mutPublishTailBeforeWrite = all {
    prodPhase == 0,
    stillPinned,
    ringAlive,
    wrIdx < MAX_SEQ,
    wrIdx - cachedHead < CAP,
    prodPhase' = 0,
    prodSlot' = wrIdx % CAP,
    cachedHead' = cachedHead,
    consPhase' = consPhase,
    consSlot' = consSlot,
    cachedTail' = cachedTail,
    wrIdx' = wrIdx + 1, // BUG: tail visible before payload stored!
    rdIdx' = rdIdx,
    slots' = slots,
    stillPinned' = stillPinned,
    ringAlive' = ringAlive,
    gcRunning' = gcRunning,
    dataRaceFault' = dataRaceFault,
    fifoOrderFault' = fifoOrderFault,
    ringUafFault' = ringUafFault,
  }

  // Mutant 2: Consumer publishes head + 1 BEFORE finishing payload read.
  action mutReleaseHeadBeforeRead = {
    val slot = rdIdx % CAP
    all {
      consPhase == 0,
      stillPinned,
      ringAlive,
      rdIdx < cachedTail,
      prodPhase' = prodPhase,
      prodSlot' = prodSlot,
      cachedHead' = cachedHead,
      consPhase' = 1,   // BUG: still reading slot while head already advanced!
      consSlot' = slot,
      cachedTail' = cachedTail,
      wrIdx' = wrIdx,
      rdIdx' = rdIdx + 1, // BUG: frees slot before read completes!
      slots' = slots,
      stillPinned' = stillPinned,
      ringAlive' = ringAlive,
      gcRunning' = gcRunning,
      dataRaceFault' = dataRaceFault,
      fifoOrderFault' = fifoOrderFault,
      ringUafFault' = ringUafFault,
    }
  }

  // Mutant 3: Stale/corrupted cachedHead exceeds actual consumer head.
  action mutStaleCachedHeadOverrun = all {
    prodPhase == 0,
    stillPinned,
    ringAlive,
    wrIdx - rdIdx == CAP,
    prodPhase' = prodPhase,
    prodSlot' = prodSlot,
    cachedHead' = rdIdx + 1, // BUG: overestimates free space!
    consPhase' = consPhase,
    consSlot' = consSlot,
    cachedTail' = cachedTail,
    wrIdx' = wrIdx,
    rdIdx' = rdIdx,
    slots' = slots,
    stillPinned' = stillPinned,
    ringAlive' = ringAlive,
    gcRunning' = gcRunning,
    dataRaceFault' = dataRaceFault,
    fifoOrderFault' = fifoOrderFault,
    ringUafFault' = ringUafFault,
  }

  // Mutant 4: Stale/corrupted cachedTail exceeds actual producer tail.
  action mutStaleCachedTailOverrun = all {
    consPhase == 0,
    stillPinned,
    ringAlive,
    rdIdx == wrIdx,
    prodPhase' = prodPhase,
    prodSlot' = prodSlot,
    cachedHead' = cachedHead,
    consPhase' = consPhase,
    consSlot' = consSlot,
    cachedTail' = wrIdx + 1, // BUG: overestimates available messages!
    wrIdx' = wrIdx,
    rdIdx' = rdIdx,
    slots' = slots,
    stillPinned' = stillPinned,
    ringAlive' = ringAlive,
    gcRunning' = gcRunning,
    dataRaceFault' = dataRaceFault,
    fifoOrderFault' = fifoOrderFault,
    ringUafFault' = ringUafFault,
  }

  // Mutant 5: Ring is not still-pinned (movable/unpinned), GC moves/frees while active.
  action mutUnpinnedRingGcMove = all {
    gcRunning,
    prodPhase == 1 or consPhase == 1,
    prodPhase' = prodPhase,
    prodSlot' = prodSlot,
    cachedHead' = cachedHead,
    consPhase' = consPhase,
    consSlot' = consSlot,
    cachedTail' = cachedTail,
    wrIdx' = wrIdx,
    rdIdx' = rdIdx,
    slots' = slots,
    stillPinned' = false,
    ringAlive' = false,
    gcRunning' = gcRunning,
    dataRaceFault' = dataRaceFault,
    fifoOrderFault' = fifoOrderFault,
    ringUafFault' = true, // BUG: active ring moved/freed during enclave access!
  }

  // Mutant 6: Non-power-of-two / wrong wraparound mask aliases live slots.
  action mutBadWrapMask = {
    val badSlot = wrIdx % 3
    all {
      prodPhase == 0,
      stillPinned,
      ringAlive,
      wrIdx >= 3,
      wrIdx < MAX_SEQ,
      wrIdx - cachedHead < CAP,
      prodPhase' = 1,
      prodSlot' = badSlot,
      cachedHead' = cachedHead,
      consPhase' = consPhase,
      consSlot' = consSlot,
      cachedTail' = cachedTail,
      wrIdx' = wrIdx,
      rdIdx' = rdIdx,
      slots' = slots.set(badSlot, wrIdx), // BUG: aliases slot with bad modulus!
      stillPinned' = stillPinned,
      ringAlive' = ringAlive,
      gcRunning' = gcRunning,
      dataRaceFault' = (dataRaceFault or ((consPhase == 1) and (consSlot == badSlot))),
      fifoOrderFault' = fifoOrderFault,
      ringUafFault' = ringUafFault,
    }
  }

  action stepMut1 = any { step, mutPublishTailBeforeWrite }
  action stepMut2 = any { step, mutReleaseHeadBeforeRead }
  action stepMut3 = any { step, mutStaleCachedHeadOverrun }
  action stepMut4 = any { step, mutStaleCachedTailOverrun }
  action stepMut5 = any { step, mutUnpinnedRingGcMove }
  action stepMut6 = any { step, mutBadWrapMask }

  // --- Safety Invariants ---

  val invShadowCacheSound = (cachedHead <= rdIdx) and (cachedTail <= wrIdx)
  val invBoundedOccupancy = (rdIdx <= wrIdx) and (wrIdx - rdIdx <= CAP)
  val invDisjointSlotOwnership =
    not((prodPhase == 1) and (consPhase == 1) and (prodSlot == consSlot))
  val invNoDataRace = not(dataRaceFault)
  val invFifoExactOrder = not(fifoOrderFault)
  val invStillCustody =
    (not(prodPhase == 1 or consPhase == 1) or (stillPinned and ringAlive)) and not(ringUafFault)

  val invAll = all {
    invShadowCacheSound,
    invBoundedOccupancy,
    invDisjointSlotOwnership,
    invNoDataRace,
    invFifoExactOrder,
    invStillCustody,
  }

  val inv = invAll

  run safeWraparoundTest =
    init
      .then(gcStartRound)
      .then(prodStartWrite)
      .then(prodPublishTail)
      .then(prodStartWrite)
      .then(prodPublishTail)
      .then(consRefreshCachedTail)
      .then(consStartRead)
      .then(consPublishHead)
      .then(prodStartWrite)
      .then(prodPublishTail)
      .then(prodStartWrite)
      .then(prodPublishTail)
      .then(prodRefreshCachedHead)
      .then(prodStartWrite)
      .then(prodPublishTail)
      .then(gcFinishRound)
      .then(consRefreshCachedTail)
      .then(consStartRead)
      .then(consPublishHead)
      .then(consStartRead)
      .then(consPublishHead)
      .then(consStartRead)
      .then(consPublishHead)
      .then(consStartRead)
      .then(consPublishHead)
      .expect(invAll and wrIdx == 5 and rdIdx == 5)
}
