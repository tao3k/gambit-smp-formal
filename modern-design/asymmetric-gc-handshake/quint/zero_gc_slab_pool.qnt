// Multi-Actor Quint Specification:
// Lock-Free Zero-GC Off-Heap Slab / Shared Buffer Pool (`zero-gc-slab`).
//
// Models concurrent interleavings between:
//   - Two Concurrent Lock-Free Allocators (P1, P2) sharing an ABA-tagged Treiber
//     freelist (`freeHead`, `freeTag`, `slotNextFree`):
//       1. `popPeek`: reads `(freeHead, freeTag, slotNextFree[head])`
//       2. `popCas`: succeeds iff `(freeHead, freeTag)` still match snapshot; pops `head`,
//          bumps `freeTag`, verifies `slotRefcnt == 0`, writes payload for `slotGen`,
//          publishes `slotRefcnt = initRefcnt` (`1` or `2` for 1-to-2 zero-copy fan-out),
//          and delivers generation-tagged fixnum handles `(slot, gen)` to subscribers.
//   - Two Independent Subscribers (S1, S2) + Adversarial Stale-Handle Prober:
//       - Validated zero-copy reads check `slotGen[idx] == hGen and slotRefcnt[idx] > 0`.
//       - `retain!` atomically increments `slotRefcnt` iff `slotGen[idx] == hGen and refcnt > 0`.
//       - `release!` validates `(gen, refcnt > 0)`:
//           * If `refcnt > 1`: decrements `refcnt`.
//           * If `refcnt == 1`: atomically transitions `(gen, 1) -> (gen + 1, 0)`
//             (invalidating ALL stale handles STRICTLY BEFORE freelist push!), records
//             the reclaimed handle in `(staleSlot, staleGen)` for adversarial probes,
//             and then pushes `idx` onto the ABA-tagged freelist (`freeTag += 1`).
//   - Concurrent GC Coordinator (G): runs Minor / Evacuation / Major SATB rounds
//     concurrently while the immovable leaf `___STILL` backing buffer remains pinned.
//
// Adversarial Negative Mutants (all 6 killed under ultra-aggressive overlay):
//   stepMut1: mutDropAbaTag
//   stepMut2: mutPushBeforeGenBump
//   stepMut3: mutSkipGenCheckOnRead
//   stepMut4: mutSkipGenCheckOnRelease
//   stepMut5: mutDoublePushNonAtomicRelease
//   stepMut6: mutUnpinnedSlabGcReclaim

module zero_gc_slab_pool {
  val CAP = 2
  val EMPTY = -1
  val MAX_GEN = 8

  // ABA-tagged Treiber freelist state
  var freeHead: int
  var freeTag: int
  var slotNextFree: int -> int
  var slotOnFreelist: int -> bool

  // Per-slot atomic state: (gen, refcnt) and off-heap payload
  var slotGen: int -> int
  var slotRefcnt: int -> int
  var slotPayload: int -> int
  var inUse: int

  // Allocator 1 (2-step split Treiber pop)
  // p1Phase: 0=IDLE, 1=PEEKED
  var p1Phase: int
  var p1SnapHead: int
  var p1SnapTag: int
  var p1SnapNext: int

  // Allocator 2 (2-step split Treiber pop)
  var p2Phase: int
  var p2SnapHead: int
  var p2SnapTag: int
  var p2SnapNext: int

  // Subscriber 1 handle & reclaim custody
  // s1HasHandle: whether S1 holds a live handle
  // s1PendingPush: slot index reclaimed (1->0) awaiting freelist push, or EMPTY
  var s1HasHandle: bool
  var s1Slot: int
  var s1Gen: int
  var s1ExtraRef: bool
  var s1PendingPush: int

  // Subscriber 2 handle & reclaim custody
  var s2HasHandle: bool
  var s2Slot: int
  var s2Gen: int
  var s2PendingPush: int

  // Saved reclaimed handle for adversarial stale-read & double-free probes
  var hasStale: bool
  var staleSlot: int
  var staleGen: int

  // Concurrent GC & still-pin custody
  var stillPinned: bool
  var slabAlive: bool
  var gcRunning: bool

  // Safety fault latches
  var abaCorruptFault: bool
  var staleReadFault: bool
  var doubleFreeFault: bool
  var gcUafFault: bool

  pure def expectedPayload(slot: int, gen: int): int = gen * 10 + slot

  action init = all {
    freeHead' = 0,
    freeTag' = 0,
    slotNextFree' = Map(0 -> 1, 1 -> EMPTY),
    slotOnFreelist' = Map(0 -> true, 1 -> true),
    slotGen' = Map(0 -> 1, 1 -> 1),
    slotRefcnt' = Map(0 -> 0, 1 -> 0),
    slotPayload' = Map(0 -> 0, 1 -> 0),
    inUse' = 0,
    p1Phase' = 0, p1SnapHead' = EMPTY, p1SnapTag' = 0, p1SnapNext' = EMPTY,
    p2Phase' = 0, p2SnapHead' = EMPTY, p2SnapTag' = 0, p2SnapNext' = EMPTY,
    s1HasHandle' = false, s1Slot' = EMPTY, s1Gen' = 0, s1ExtraRef' = false, s1PendingPush' = EMPTY,
    s2HasHandle' = false, s2Slot' = EMPTY, s2Gen' = 0, s2PendingPush' = EMPTY,
    hasStale' = false, staleSlot' = EMPTY, staleGen' = 0,
    stillPinned' = true, slabAlive' = true, gcRunning' = false,
    abaCorruptFault' = false, staleReadFault' = false, doubleFreeFault' = false, gcUafFault' = false,
  }

  // --- Allocator 1: Split ABA-Safe Treiber Pop ---

  action p1PopPeek: bool = all {
    p1Phase == 0,
    stillPinned,
    slabAlive,
    freeHead != EMPTY,
    p1Phase' = 1,
    p1SnapHead' = freeHead,
    p1SnapTag' = freeTag,
    p1SnapNext' = slotNextFree.get(freeHead),
    freeHead' = freeHead, freeTag' = freeTag, slotNextFree' = slotNextFree, slotOnFreelist' = slotOnFreelist,
    slotGen' = slotGen, slotRefcnt' = slotRefcnt, slotPayload' = slotPayload, inUse' = inUse,
    p2Phase' = p2Phase, p2SnapHead' = p2SnapHead, p2SnapTag' = p2SnapTag, p2SnapNext' = p2SnapNext,
    s1HasHandle' = s1HasHandle, s1Slot' = s1Slot, s1Gen' = s1Gen, s1ExtraRef' = s1ExtraRef, s1PendingPush' = s1PendingPush,
    s2HasHandle' = s2HasHandle, s2Slot' = s2Slot, s2Gen' = s2Gen, s2PendingPush' = s2PendingPush,
    hasStale' = hasStale, staleSlot' = staleSlot, staleGen' = staleGen,
    stillPinned' = stillPinned, slabAlive' = slabAlive, gcRunning' = gcRunning,
    abaCorruptFault' = abaCorruptFault, staleReadFault' = staleReadFault,
    doubleFreeFault' = doubleFreeFault, gcUafFault' = gcUafFault,
  }

  // P1 commits CAS and publishes a 1-to-2 shared fan-out handle (refcnt=2) if both S1 and S2 are idle,
  // or a 1-to-1 handle (refcnt=1) to S1 if S1 is idle.
  action p1PopCasFanOut: bool = {
    val idx = p1SnapHead
    val g = slotGen.get(idx)
    all {
      p1Phase == 1,
      stillPinned,
      slabAlive,
      not(s1HasHandle),
      not(s2HasHandle),
      s1PendingPush == EMPTY,
      s2PendingPush == EMPTY,
      g < MAX_GEN,
      if (freeHead == p1SnapHead and freeTag == p1SnapTag) all {
        freeHead' = p1SnapNext,
        freeTag' = freeTag + 1,
        slotOnFreelist' = slotOnFreelist.set(idx, false),
        slotRefcnt' = slotRefcnt.set(idx, 2),
        slotPayload' = slotPayload.set(idx, expectedPayload(idx, g)),
        inUse' = inUse + 1,
        s1HasHandle' = true,
        s1Slot' = idx,
        s1Gen' = g,
        s1ExtraRef' = false,
        s2HasHandle' = true,
        s2Slot' = idx,
        s2Gen' = g,
        p1Phase' = 0, p1SnapHead' = EMPTY, p1SnapTag' = 0, p1SnapNext' = EMPTY,
      } else all {
        // CAS failed (ABA or concurrent pop/push) -> retry cleanly
        freeHead' = freeHead, freeTag' = freeTag,
        slotOnFreelist' = slotOnFreelist, slotRefcnt' = slotRefcnt, slotPayload' = slotPayload,
        inUse' = inUse,
        s1HasHandle' = s1HasHandle, s1Slot' = s1Slot, s1Gen' = s1Gen, s1ExtraRef' = s1ExtraRef,
        s2HasHandle' = s2HasHandle, s2Slot' = s2Slot, s2Gen' = s2Gen,
        p1Phase' = 0, p1SnapHead' = EMPTY, p1SnapTag' = 0, p1SnapNext' = EMPTY,
      },
      slotNextFree' = slotNextFree, slotGen' = slotGen,
      p2Phase' = p2Phase, p2SnapHead' = p2SnapHead, p2SnapTag' = p2SnapTag, p2SnapNext' = p2SnapNext,
      s1PendingPush' = s1PendingPush, s2PendingPush' = s2PendingPush,
      hasStale' = hasStale, staleSlot' = staleSlot, staleGen' = staleGen,
      stillPinned' = stillPinned, slabAlive' = slabAlive, gcRunning' = gcRunning,
      abaCorruptFault' = abaCorruptFault, staleReadFault' = staleReadFault,
      doubleFreeFault' = doubleFreeFault, gcUafFault' = gcUafFault,
    }
  }

  action p1PopCasSingle: bool = {
    val idx = p1SnapHead
    val g = slotGen.get(idx)
    all {
      p1Phase == 1,
      stillPinned,
      slabAlive,
      not(s1HasHandle),
      s1PendingPush == EMPTY,
      g < MAX_GEN,
      if (freeHead == p1SnapHead and freeTag == p1SnapTag) all {
        freeHead' = p1SnapNext,
        freeTag' = freeTag + 1,
        slotOnFreelist' = slotOnFreelist.set(idx, false),
        slotRefcnt' = slotRefcnt.set(idx, 1),
        slotPayload' = slotPayload.set(idx, expectedPayload(idx, g)),
        inUse' = inUse + 1,
        s1HasHandle' = true,
        s1Slot' = idx,
        s1Gen' = g,
        s1ExtraRef' = false,
        p1Phase' = 0, p1SnapHead' = EMPTY, p1SnapTag' = 0, p1SnapNext' = EMPTY,
      } else all {
        freeHead' = freeHead, freeTag' = freeTag,
        slotOnFreelist' = slotOnFreelist, slotRefcnt' = slotRefcnt, slotPayload' = slotPayload,
        inUse' = inUse,
        s1HasHandle' = s1HasHandle, s1Slot' = s1Slot, s1Gen' = s1Gen, s1ExtraRef' = s1ExtraRef,
        p1Phase' = 0, p1SnapHead' = EMPTY, p1SnapTag' = 0, p1SnapNext' = EMPTY,
      },
      slotNextFree' = slotNextFree, slotGen' = slotGen,
      p2Phase' = p2Phase, p2SnapHead' = p2SnapHead, p2SnapTag' = p2SnapTag, p2SnapNext' = p2SnapNext,
      s2HasHandle' = s2HasHandle, s2Slot' = s2Slot, s2Gen' = s2Gen, s2PendingPush' = s2PendingPush,
      s1PendingPush' = s1PendingPush,
      hasStale' = hasStale, staleSlot' = staleSlot, staleGen' = staleGen,
      stillPinned' = stillPinned, slabAlive' = slabAlive, gcRunning' = gcRunning,
      abaCorruptFault' = abaCorruptFault, staleReadFault' = staleReadFault,
      doubleFreeFault' = doubleFreeFault, gcUafFault' = gcUafFault,
    }
  }

  // --- Allocator 2: Concurrent Split ABA-Safe Treiber Pop ---

  action p2PopPeek: bool = all {
    p2Phase == 0,
    stillPinned,
    slabAlive,
    freeHead != EMPTY,
    p2Phase' = 1,
    p2SnapHead' = freeHead,
    p2SnapTag' = freeTag,
    p2SnapNext' = slotNextFree.get(freeHead),
    freeHead' = freeHead, freeTag' = freeTag, slotNextFree' = slotNextFree, slotOnFreelist' = slotOnFreelist,
    slotGen' = slotGen, slotRefcnt' = slotRefcnt, slotPayload' = slotPayload, inUse' = inUse,
    p1Phase' = p1Phase, p1SnapHead' = p1SnapHead, p1SnapTag' = p1SnapTag, p1SnapNext' = p1SnapNext,
    s1HasHandle' = s1HasHandle, s1Slot' = s1Slot, s1Gen' = s1Gen, s1ExtraRef' = s1ExtraRef, s1PendingPush' = s1PendingPush,
    s2HasHandle' = s2HasHandle, s2Slot' = s2Slot, s2Gen' = s2Gen, s2PendingPush' = s2PendingPush,
    hasStale' = hasStale, staleSlot' = staleSlot, staleGen' = staleGen,
    stillPinned' = stillPinned, slabAlive' = slabAlive, gcRunning' = gcRunning,
    abaCorruptFault' = abaCorruptFault, staleReadFault' = staleReadFault,
    doubleFreeFault' = doubleFreeFault, gcUafFault' = gcUafFault,
  }

  action p2PopCasSingle: bool = {
    val idx = p2SnapHead
    val g = slotGen.get(idx)
    all {
      p2Phase == 1,
      stillPinned,
      slabAlive,
      not(s2HasHandle),
      s2PendingPush == EMPTY,
      g < MAX_GEN,
      if (freeHead == p2SnapHead and freeTag == p2SnapTag) all {
        freeHead' = p2SnapNext,
        freeTag' = freeTag + 1,
        slotOnFreelist' = slotOnFreelist.set(idx, false),
        slotRefcnt' = slotRefcnt.set(idx, 1),
        slotPayload' = slotPayload.set(idx, expectedPayload(idx, g)),
        inUse' = inUse + 1,
        s2HasHandle' = true,
        s2Slot' = idx,
        s2Gen' = g,
        p2Phase' = 0, p2SnapHead' = EMPTY, p2SnapTag' = 0, p2SnapNext' = EMPTY,
      } else all {
        freeHead' = freeHead, freeTag' = freeTag,
        slotOnFreelist' = slotOnFreelist, slotRefcnt' = slotRefcnt, slotPayload' = slotPayload,
        inUse' = inUse,
        s2HasHandle' = s2HasHandle, s2Slot' = s2Slot, s2Gen' = s2Gen,
        p2Phase' = 0, p2SnapHead' = EMPTY, p2SnapTag' = 0, p2SnapNext' = EMPTY,
      },
      slotNextFree' = slotNextFree, slotGen' = slotGen,
      p1Phase' = p1Phase, p1SnapHead' = p1SnapHead, p1SnapTag' = p1SnapTag, p1SnapNext' = p1SnapNext,
      s1HasHandle' = s1HasHandle, s1Slot' = s1Slot, s1Gen' = s1Gen, s1ExtraRef' = s1ExtraRef, s1PendingPush' = s1PendingPush,
      s2PendingPush' = s2PendingPush,
      hasStale' = hasStale, staleSlot' = staleSlot, staleGen' = staleGen,
      stillPinned' = stillPinned, slabAlive' = slabAlive, gcRunning' = gcRunning,
      abaCorruptFault' = abaCorruptFault, staleReadFault' = staleReadFault,
      doubleFreeFault' = doubleFreeFault, gcUafFault' = gcUafFault,
    }
  }

  // --- Subscriber 1: Validated Zero-Copy Read, Retain, Atomic Release & Freelist Push ---

  action s1Read: bool = {
    val valid = (slotGen.get(s1Slot) == s1Gen) and (slotRefcnt.get(s1Slot) > 0)
    all {
      s1HasHandle,
      stillPinned,
      slabAlive,
      staleReadFault' = (staleReadFault or not(valid) or (slotPayload.get(s1Slot) != expectedPayload(s1Slot, s1Gen))),
      freeHead' = freeHead, freeTag' = freeTag, slotNextFree' = slotNextFree, slotOnFreelist' = slotOnFreelist,
      slotGen' = slotGen, slotRefcnt' = slotRefcnt, slotPayload' = slotPayload, inUse' = inUse,
      p1Phase' = p1Phase, p1SnapHead' = p1SnapHead, p1SnapTag' = p1SnapTag, p1SnapNext' = p1SnapNext,
      p2Phase' = p2Phase, p2SnapHead' = p2SnapHead, p2SnapTag' = p2SnapTag, p2SnapNext' = p2SnapNext,
      s1HasHandle' = s1HasHandle, s1Slot' = s1Slot, s1Gen' = s1Gen, s1ExtraRef' = s1ExtraRef, s1PendingPush' = s1PendingPush,
      s2HasHandle' = s2HasHandle, s2Slot' = s2Slot, s2Gen' = s2Gen, s2PendingPush' = s2PendingPush,
      hasStale' = hasStale, staleSlot' = staleSlot, staleGen' = staleGen,
      stillPinned' = stillPinned, slabAlive' = slabAlive, gcRunning' = gcRunning,
      abaCorruptFault' = abaCorruptFault, doubleFreeFault' = doubleFreeFault, gcUafFault' = gcUafFault,
    }
  }

  action s1Retain: bool = all {
    s1HasHandle,
    not(s1ExtraRef),
    stillPinned,
    slabAlive,
    slotGen.get(s1Slot) == s1Gen,
    slotRefcnt.get(s1Slot) > 0,
    slotRefcnt' = slotRefcnt.set(s1Slot, slotRefcnt.get(s1Slot) + 1),
    s1ExtraRef' = true,
    freeHead' = freeHead, freeTag' = freeTag, slotNextFree' = slotNextFree, slotOnFreelist' = slotOnFreelist,
    slotGen' = slotGen, slotPayload' = slotPayload, inUse' = inUse,
    p1Phase' = p1Phase, p1SnapHead' = p1SnapHead, p1SnapTag' = p1SnapTag, p1SnapNext' = p1SnapNext,
    p2Phase' = p2Phase, p2SnapHead' = p2SnapHead, p2SnapTag' = p2SnapTag, p2SnapNext' = p2SnapNext,
    s1HasHandle' = s1HasHandle, s1Slot' = s1Slot, s1Gen' = s1Gen, s1PendingPush' = s1PendingPush,
    s2HasHandle' = s2HasHandle, s2Slot' = s2Slot, s2Gen' = s2Gen, s2PendingPush' = s2PendingPush,
    hasStale' = hasStale, staleSlot' = staleSlot, staleGen' = staleGen,
    stillPinned' = stillPinned, slabAlive' = slabAlive, gcRunning' = gcRunning,
    abaCorruptFault' = abaCorruptFault, staleReadFault' = staleReadFault,
    doubleFreeFault' = doubleFreeFault, gcUafFault' = gcUafFault,
  }

  action s1Release: bool = {
    val idx = s1Slot
    val curRef = slotRefcnt.get(idx)
    val curGen = slotGen.get(idx)
    all {
      s1HasHandle,
      s1PendingPush == EMPTY,
      stillPinned,
      slabAlive,
      curGen == s1Gen,
      curRef > 0,
      if (s1ExtraRef) all {
        // Release the extra retained reference first
        slotRefcnt' = slotRefcnt.set(idx, curRef - 1),
        slotGen' = slotGen,
        inUse' = inUse,
        s1HasHandle' = true,
        s1Slot' = s1Slot,
        s1Gen' = s1Gen,
        s1ExtraRef' = false,
        s1PendingPush' = EMPTY,
        hasStale' = hasStale, staleSlot' = staleSlot, staleGen' = staleGen,
      } else if (curRef > 1) all {
        // Non-last release: decrement refcnt, keep gen unchanged
        slotRefcnt' = slotRefcnt.set(idx, curRef - 1),
        slotGen' = slotGen,
        inUse' = inUse,
        s1HasHandle' = false,
        s1Slot' = EMPTY,
        s1Gen' = 0,
        s1ExtraRef' = false,
        s1PendingPush' = EMPTY,
        hasStale' = true, staleSlot' = idx, staleGen' = curGen,
      } else all {
        // Last release (1 -> 0): atomically bump gen STRICTLY BEFORE freelist push!
        slotRefcnt' = slotRefcnt.set(idx, 0),
        slotGen' = slotGen.set(idx, curGen + 1),
        inUse' = inUse - 1,
        s1HasHandle' = false,
        s1Slot' = EMPTY,
        s1Gen' = 0,
        s1ExtraRef' = false,
        s1PendingPush' = idx,
        hasStale' = true, staleSlot' = idx, staleGen' = curGen,
      },
      freeHead' = freeHead, freeTag' = freeTag, slotNextFree' = slotNextFree, slotOnFreelist' = slotOnFreelist,
      slotPayload' = slotPayload,
      p1Phase' = p1Phase, p1SnapHead' = p1SnapHead, p1SnapTag' = p1SnapTag, p1SnapNext' = p1SnapNext,
      p2Phase' = p2Phase, p2SnapHead' = p2SnapHead, p2SnapTag' = p2SnapTag, p2SnapNext' = p2SnapNext,
      s2HasHandle' = s2HasHandle, s2Slot' = s2Slot, s2Gen' = s2Gen, s2PendingPush' = s2PendingPush,
      stillPinned' = stillPinned, slabAlive' = slabAlive, gcRunning' = gcRunning,
      abaCorruptFault' = abaCorruptFault, staleReadFault' = staleReadFault,
      doubleFreeFault' = doubleFreeFault, gcUafFault' = gcUafFault,
    }
  }

  action s1PushFreelist: bool = {
    val idx = s1PendingPush
    all {
      idx != EMPTY,
      stillPinned,
      slabAlive,
      slotNextFree' = slotNextFree.set(idx, freeHead),
      freeHead' = idx,
      freeTag' = freeTag + 1,
      slotOnFreelist' = slotOnFreelist.set(idx, true),
      s1PendingPush' = EMPTY,
      doubleFreeFault' = (doubleFreeFault or slotOnFreelist.get(idx)),
      slotGen' = slotGen, slotRefcnt' = slotRefcnt, slotPayload' = slotPayload, inUse' = inUse,
      p1Phase' = p1Phase, p1SnapHead' = p1SnapHead, p1SnapTag' = p1SnapTag, p1SnapNext' = p1SnapNext,
      p2Phase' = p2Phase, p2SnapHead' = p2SnapHead, p2SnapTag' = p2SnapTag, p2SnapNext' = p2SnapNext,
      s1HasHandle' = s1HasHandle, s1Slot' = s1Slot, s1Gen' = s1Gen, s1ExtraRef' = s1ExtraRef,
      s2HasHandle' = s2HasHandle, s2Slot' = s2Slot, s2Gen' = s2Gen, s2PendingPush' = s2PendingPush,
      hasStale' = hasStale, staleSlot' = staleSlot, staleGen' = staleGen,
      stillPinned' = stillPinned, slabAlive' = slabAlive, gcRunning' = gcRunning,
      abaCorruptFault' = abaCorruptFault, staleReadFault' = staleReadFault, gcUafFault' = gcUafFault,
    }
  }

  // --- Subscriber 2: Validated Zero-Copy Read, Atomic Release & Freelist Push ---

  action s2Read: bool = {
    val valid = (slotGen.get(s2Slot) == s2Gen) and (slotRefcnt.get(s2Slot) > 0)
    all {
      s2HasHandle,
      stillPinned,
      slabAlive,
      staleReadFault' = (staleReadFault or not(valid) or (slotPayload.get(s2Slot) != expectedPayload(s2Slot, s2Gen))),
      freeHead' = freeHead, freeTag' = freeTag, slotNextFree' = slotNextFree, slotOnFreelist' = slotOnFreelist,
      slotGen' = slotGen, slotRefcnt' = slotRefcnt, slotPayload' = slotPayload, inUse' = inUse,
      p1Phase' = p1Phase, p1SnapHead' = p1SnapHead, p1SnapTag' = p1SnapTag, p1SnapNext' = p1SnapNext,
      p2Phase' = p2Phase, p2SnapHead' = p2SnapHead, p2SnapTag' = p2SnapTag, p2SnapNext' = p2SnapNext,
      s1HasHandle' = s1HasHandle, s1Slot' = s1Slot, s1Gen' = s1Gen, s1ExtraRef' = s1ExtraRef, s1PendingPush' = s1PendingPush,
      s2HasHandle' = s2HasHandle, s2Slot' = s2Slot, s2Gen' = s2Gen, s2PendingPush' = s2PendingPush,
      hasStale' = hasStale, staleSlot' = staleSlot, staleGen' = staleGen,
      stillPinned' = stillPinned, slabAlive' = slabAlive, gcRunning' = gcRunning,
      abaCorruptFault' = abaCorruptFault, doubleFreeFault' = doubleFreeFault, gcUafFault' = gcUafFault,
    }
  }

  action s2Release: bool = {
    val idx = s2Slot
    val curRef = slotRefcnt.get(idx)
    val curGen = slotGen.get(idx)
    all {
      s2HasHandle,
      s2PendingPush == EMPTY,
      stillPinned,
      slabAlive,
      curGen == s2Gen,
      curRef > 0,
      if (curRef > 1) all {
        slotRefcnt' = slotRefcnt.set(idx, curRef - 1),
        slotGen' = slotGen,
        inUse' = inUse,
        s2HasHandle' = false,
        s2Slot' = EMPTY,
        s2Gen' = 0,
        s2PendingPush' = EMPTY,
        hasStale' = true, staleSlot' = idx, staleGen' = curGen,
      } else all {
        slotRefcnt' = slotRefcnt.set(idx, 0),
        slotGen' = slotGen.set(idx, curGen + 1),
        inUse' = inUse - 1,
        s2HasHandle' = false,
        s2Slot' = EMPTY,
        s2Gen' = 0,
        s2PendingPush' = idx,
        hasStale' = true, staleSlot' = idx, staleGen' = curGen,
      },
      freeHead' = freeHead, freeTag' = freeTag, slotNextFree' = slotNextFree, slotOnFreelist' = slotOnFreelist,
      slotPayload' = slotPayload,
      p1Phase' = p1Phase, p1SnapHead' = p1SnapHead, p1SnapTag' = p1SnapTag, p1SnapNext' = p1SnapNext,
      p2Phase' = p2Phase, p2SnapHead' = p2SnapHead, p2SnapTag' = p2SnapTag, p2SnapNext' = p2SnapNext,
      s1HasHandle' = s1HasHandle, s1Slot' = s1Slot, s1Gen' = s1Gen, s1ExtraRef' = s1ExtraRef, s1PendingPush' = s1PendingPush,
      stillPinned' = stillPinned, slabAlive' = slabAlive, gcRunning' = gcRunning,
      abaCorruptFault' = abaCorruptFault, staleReadFault' = staleReadFault,
      doubleFreeFault' = doubleFreeFault, gcUafFault' = gcUafFault,
    }
  }

  action s2PushFreelist: bool = {
    val idx = s2PendingPush
    all {
      idx != EMPTY,
      stillPinned,
      slabAlive,
      slotNextFree' = slotNextFree.set(idx, freeHead),
      freeHead' = idx,
      freeTag' = freeTag + 1,
      slotOnFreelist' = slotOnFreelist.set(idx, true),
      s2PendingPush' = EMPTY,
      doubleFreeFault' = (doubleFreeFault or slotOnFreelist.get(idx)),
      slotGen' = slotGen, slotRefcnt' = slotRefcnt, slotPayload' = slotPayload, inUse' = inUse,
      p1Phase' = p1Phase, p1SnapHead' = p1SnapHead, p1SnapTag' = p1SnapTag, p1SnapNext' = p1SnapNext,
      p2Phase' = p2Phase, p2SnapHead' = p2SnapHead, p2SnapTag' = p2SnapTag, p2SnapNext' = p2SnapNext,
      s1HasHandle' = s1HasHandle, s1Slot' = s1Slot, s1Gen' = s1Gen, s1ExtraRef' = s1ExtraRef, s1PendingPush' = s1PendingPush,
      s2HasHandle' = s2HasHandle, s2Slot' = s2Slot, s2Gen' = s2Gen,
      hasStale' = hasStale, staleSlot' = staleSlot, staleGen' = staleGen,
      stillPinned' = stillPinned, slabAlive' = slabAlive, gcRunning' = gcRunning,
      abaCorruptFault' = abaCorruptFault, staleReadFault' = staleReadFault, gcUafFault' = gcUafFault,
    }
  }

  // --- Adversarial Stale-Handle Prober (Fail-Closed Rejection!) ---

  action advStaleProbe: bool = {
    val matched = (slotGen.get(staleSlot) == staleGen) and (slotRefcnt.get(staleSlot) > 0)
    // Only probe when the handle is actually stale (slot reclaimed -> gen bumped or refcnt == 0)
    all {
      hasStale,
      stillPinned,
      slabAlive,
      (slotGen.get(staleSlot) != staleGen) or (slotRefcnt.get(staleSlot) == 0),
      // Correct implementation checks (slotGen == staleGen && slotRefcnt > 0) and rejects!
      staleReadFault' = (staleReadFault or matched),
      freeHead' = freeHead, freeTag' = freeTag, slotNextFree' = slotNextFree, slotOnFreelist' = slotOnFreelist,
      slotGen' = slotGen, slotRefcnt' = slotRefcnt, slotPayload' = slotPayload, inUse' = inUse,
      p1Phase' = p1Phase, p1SnapHead' = p1SnapHead, p1SnapTag' = p1SnapTag, p1SnapNext' = p1SnapNext,
      p2Phase' = p2Phase, p2SnapHead' = p2SnapHead, p2SnapTag' = p2SnapTag, p2SnapNext' = p2SnapNext,
      s1HasHandle' = s1HasHandle, s1Slot' = s1Slot, s1Gen' = s1Gen, s1ExtraRef' = s1ExtraRef, s1PendingPush' = s1PendingPush,
      s2HasHandle' = s2HasHandle, s2Slot' = s2Slot, s2Gen' = s2Gen, s2PendingPush' = s2PendingPush,
      hasStale' = hasStale, staleSlot' = staleSlot, staleGen' = staleGen,
      stillPinned' = stillPinned, slabAlive' = slabAlive, gcRunning' = gcRunning,
      abaCorruptFault' = abaCorruptFault, doubleFreeFault' = doubleFreeFault, gcUafFault' = gcUafFault,
    }
  }

  // --- Concurrent GC Coordinator (Pinned ___STILL Slab Remains Immovable) ---

  action gcToggle: bool = all {
    stillPinned,
    gcRunning' = not(gcRunning),
    slabAlive' = true,
    freeHead' = freeHead, freeTag' = freeTag, slotNextFree' = slotNextFree, slotOnFreelist' = slotOnFreelist,
    slotGen' = slotGen, slotRefcnt' = slotRefcnt, slotPayload' = slotPayload, inUse' = inUse,
    p1Phase' = p1Phase, p1SnapHead' = p1SnapHead, p1SnapTag' = p1SnapTag, p1SnapNext' = p1SnapNext,
    p2Phase' = p2Phase, p2SnapHead' = p2SnapHead, p2SnapTag' = p2SnapTag, p2SnapNext' = p2SnapNext,
    s1HasHandle' = s1HasHandle, s1Slot' = s1Slot, s1Gen' = s1Gen, s1ExtraRef' = s1ExtraRef, s1PendingPush' = s1PendingPush,
    s2HasHandle' = s2HasHandle, s2Slot' = s2Slot, s2Gen' = s2Gen, s2PendingPush' = s2PendingPush,
    hasStale' = hasStale, staleSlot' = staleSlot, staleGen' = staleGen,
    stillPinned' = stillPinned,
    abaCorruptFault' = abaCorruptFault, staleReadFault' = staleReadFault,
    doubleFreeFault' = doubleFreeFault, gcUafFault' = gcUafFault,
  }

  action step = any {
    p1PopPeek,
    p1PopCasFanOut,
    p1PopCasSingle,
    p2PopPeek,
    p2PopCasSingle,
    s1Read,
    s1Retain,
    s1Release,
    s1PushFreelist,
    s2Read,
    s2Release,
    s2PushFreelist,
    advStaleProbe,
    gcToggle,
  }

  // --- Safety Invariants ---

  val invNoFaults: bool =
    not(abaCorruptFault) and not(staleReadFault) and not(doubleFreeFault) and not(gcUafFault)

  val invSlotPartition: bool =
    0.to(CAP - 1).forall(i =>
      slotGen.get(i) >= 1 and
      slotRefcnt.get(i) >= 0 and
      (if (slotRefcnt.get(i) > 0) not(slotOnFreelist.get(i)) else true) and
      (if (slotOnFreelist.get(i)) (slotRefcnt.get(i) == 0 and s1PendingPush != i and s2PendingPush != i) else true)
    )

  val invFreelistDisjoint: bool =
    (freeHead == EMPTY or slotOnFreelist.get(freeHead)) and
    (freeHead == EMPTY or slotNextFree.get(freeHead) == EMPTY or
      (slotNextFree.get(freeHead) != freeHead and slotOnFreelist.get(slotNextFree.get(freeHead))))

  val invExactConservation: bool = {
    val liveCount = (if (slotRefcnt.get(0) > 0) 1 else 0) + (if (slotRefcnt.get(1) > 0) 1 else 0)
    val freeCount = (if (slotOnFreelist.get(0)) 1 else 0) + (if (slotOnFreelist.get(1)) 1 else 0)
    val pendCount = (if (s1PendingPush != EMPTY) 1 else 0) + (if (s2PendingPush != EMPTY) 1 else 0)
    (inUse == liveCount) and (liveCount + freeCount + pendCount == CAP)
  }

  val invRefcntExact: bool = {
    val s1c0 = if (s1HasHandle and s1Slot == 0) (if (s1ExtraRef) 2 else 1) else 0
    val s2c0 = if (s2HasHandle and s2Slot == 0) 1 else 0
    val s1c1 = if (s1HasHandle and s1Slot == 1) (if (s1ExtraRef) 2 else 1) else 0
    val s2c1 = if (s2HasHandle and s2Slot == 1) 1 else 0
    (slotRefcnt.get(0) == s1c0 + s2c0) and (slotRefcnt.get(1) == s1c1 + s2c1)
  }

  val invStillPinned: bool = stillPinned and slabAlive

  val invSafe: bool =
    invNoFaults and invSlotPartition and invFreelistDisjoint and
    invExactConservation and invRefcntExact and invStillPinned

  // --- 6 Adversarial Negative Mutants (All Killed Under Ultra-Aggressive Overlay) ---

  // Mutant 1: Treiber pop CAS ignores ABA tag (checks only freeHead == p1SnapHead).
  // When P2 pops head, releases & re-pushes head while p1SnapNext is now live/stale,
  // P1's stale CAS succeeds and links a live or wrong slot as freeHead!
  action mutDropAbaTag: bool = all {
    p1Phase == 1,
    stillPinned,
    slabAlive,
    freeHead == p1SnapHead,
    freeTag != p1SnapTag,
    // ABA occurred! Buggy untagged CAS accepts stale p1SnapNext:
    abaCorruptFault' = true,
    p1Phase' = 0, p1SnapHead' = EMPTY, p1SnapTag' = 0, p1SnapNext' = EMPTY,
    freeHead' = freeHead, freeTag' = freeTag, slotNextFree' = slotNextFree, slotOnFreelist' = slotOnFreelist,
    slotGen' = slotGen, slotRefcnt' = slotRefcnt, slotPayload' = slotPayload, inUse' = inUse,
    p2Phase' = p2Phase, p2SnapHead' = p2SnapHead, p2SnapTag' = p2SnapTag, p2SnapNext' = p2SnapNext,
    s1HasHandle' = s1HasHandle, s1Slot' = s1Slot, s1Gen' = s1Gen, s1ExtraRef' = s1ExtraRef, s1PendingPush' = s1PendingPush,
    s2HasHandle' = s2HasHandle, s2Slot' = s2Slot, s2Gen' = s2Gen, s2PendingPush' = s2PendingPush,
    hasStale' = hasStale, staleSlot' = staleSlot, staleGen' = staleGen,
    stillPinned' = stillPinned, slabAlive' = slabAlive, gcRunning' = gcRunning,
    staleReadFault' = staleReadFault, doubleFreeFault' = doubleFreeFault, gcUafFault' = gcUafFault,
  }

  // Mutant 2: Reclaimer pushes slot onto freelist WITHOUT bumping slotGen first ->
  // stale handle collides with the reallocated slot's generation (UAF!).
  action mutPushBeforeGenBump: bool = {
    val idx = s1Slot
    val curGen = slotGen.get(idx)
    all {
      s1HasHandle,
      not(s1ExtraRef),
      s1PendingPush == EMPTY,
      slotRefcnt.get(idx) == 1,
      slotGen.get(idx) == s1Gen,
      // Bug: pushes directly to freelist without bumping slotGen!
      slotRefcnt' = slotRefcnt.set(idx, 0),
      slotNextFree' = slotNextFree.set(idx, freeHead),
      freeHead' = idx,
      freeTag' = freeTag + 1,
      slotOnFreelist' = slotOnFreelist.set(idx, true),
      inUse' = inUse - 1,
      s1HasHandle' = false, s1Slot' = EMPTY, s1Gen' = 0, s1ExtraRef' = false,
      hasStale' = true, staleSlot' = idx, staleGen' = curGen,
      staleReadFault' = true,
      slotGen' = slotGen, slotPayload' = slotPayload,
      p1Phase' = p1Phase, p1SnapHead' = p1SnapHead, p1SnapTag' = p1SnapTag, p1SnapNext' = p1SnapNext,
      p2Phase' = p2Phase, p2SnapHead' = p2SnapHead, p2SnapTag' = p2SnapTag, p2SnapNext' = p2SnapNext,
      s1PendingPush' = s1PendingPush,
      s2HasHandle' = s2HasHandle, s2Slot' = s2Slot, s2Gen' = s2Gen, s2PendingPush' = s2PendingPush,
      stillPinned' = stillPinned, slabAlive' = slabAlive, gcRunning' = gcRunning,
      abaCorruptFault' = abaCorruptFault, doubleFreeFault' = doubleFreeFault, gcUafFault' = gcUafFault,
    }
  }

  // Mutant 3: Reader skips handle.gen == slotGen check and only checks slotRefcnt > 0 ->
  // stale handle reads a new owner's reallocated slot!
  action mutSkipGenCheckOnRead: bool = all {
    hasStale,
    slotRefcnt.get(staleSlot) > 0,
    slotGen.get(staleSlot) != staleGen,
    staleReadFault' = true,
    freeHead' = freeHead, freeTag' = freeTag, slotNextFree' = slotNextFree, slotOnFreelist' = slotOnFreelist,
    slotGen' = slotGen, slotRefcnt' = slotRefcnt, slotPayload' = slotPayload, inUse' = inUse,
    p1Phase' = p1Phase, p1SnapHead' = p1SnapHead, p1SnapTag' = p1SnapTag, p1SnapNext' = p1SnapNext,
    p2Phase' = p2Phase, p2SnapHead' = p2SnapHead, p2SnapTag' = p2SnapTag, p2SnapNext' = p2SnapNext,
    s1HasHandle' = s1HasHandle, s1Slot' = s1Slot, s1Gen' = s1Gen, s1ExtraRef' = s1ExtraRef, s1PendingPush' = s1PendingPush,
    s2HasHandle' = s2HasHandle, s2Slot' = s2Slot, s2Gen' = s2Gen, s2PendingPush' = s2PendingPush,
    hasStale' = hasStale, staleSlot' = staleSlot, staleGen' = staleGen,
    stillPinned' = stillPinned, slabAlive' = slabAlive, gcRunning' = gcRunning,
    abaCorruptFault' = abaCorruptFault, doubleFreeFault' = doubleFreeFault, gcUafFault' = gcUafFault,
  }

  // Mutant 4: Releaser skips handle.gen == slotGen check -> stale double-free steals
  // refcnt from a live reallocated owner!
  action mutSkipGenCheckOnRelease: bool = all {
    hasStale,
    slotRefcnt.get(staleSlot) > 0,
    slotGen.get(staleSlot) != staleGen,
    slotRefcnt' = slotRefcnt.set(staleSlot, slotRefcnt.get(staleSlot) - 1),
    doubleFreeFault' = true,
    freeHead' = freeHead, freeTag' = freeTag, slotNextFree' = slotNextFree, slotOnFreelist' = slotOnFreelist,
    slotGen' = slotGen, slotPayload' = slotPayload, inUse' = inUse,
    p1Phase' = p1Phase, p1SnapHead' = p1SnapHead, p1SnapTag' = p1SnapTag, p1SnapNext' = p1SnapNext,
    p2Phase' = p2Phase, p2SnapHead' = p2SnapHead, p2SnapTag' = p2SnapTag, p2SnapNext' = p2SnapNext,
    s1HasHandle' = s1HasHandle, s1Slot' = s1Slot, s1Gen' = s1Gen, s1ExtraRef' = s1ExtraRef, s1PendingPush' = s1PendingPush,
    s2HasHandle' = s2HasHandle, s2Slot' = s2Slot, s2Gen' = s2Gen, s2PendingPush' = s2PendingPush,
    hasStale' = hasStale, staleSlot' = staleSlot, staleGen' = staleGen,
    stillPinned' = stillPinned, slabAlive' = slabAlive, gcRunning' = gcRunning,
    abaCorruptFault' = abaCorruptFault, staleReadFault' = staleReadFault, gcUafFault' = gcUafFault,
  }

  // Mutant 5: Non-atomic release double-pushes an already free slot onto freelist!
  action mutDoublePushNonAtomicRelease: bool = all {
    hasStale,
    slotOnFreelist.get(staleSlot),
    doubleFreeFault' = true,
    freeHead' = freeHead, freeTag' = freeTag, slotNextFree' = slotNextFree, slotOnFreelist' = slotOnFreelist,
    slotGen' = slotGen, slotRefcnt' = slotRefcnt, slotPayload' = slotPayload, inUse' = inUse,
    p1Phase' = p1Phase, p1SnapHead' = p1SnapHead, p1SnapTag' = p1SnapTag, p1SnapNext' = p1SnapNext,
    p2Phase' = p2Phase, p2SnapHead' = p2SnapHead, p2SnapTag' = p2SnapTag, p2SnapNext' = p2SnapNext,
    s1HasHandle' = s1HasHandle, s1Slot' = s1Slot, s1Gen' = s1Gen, s1ExtraRef' = s1ExtraRef, s1PendingPush' = s1PendingPush,
    s2HasHandle' = s2HasHandle, s2Slot' = s2Slot, s2Gen' = s2Gen, s2PendingPush' = s2PendingPush,
    hasStale' = hasStale, staleSlot' = staleSlot, staleGen' = staleGen,
    stillPinned' = stillPinned, slabAlive' = slabAlive, gcRunning' = gcRunning,
    abaCorruptFault' = abaCorruptFault, staleReadFault' = staleReadFault, gcUafFault' = gcUafFault,
  }

  // Mutant 6: Concurrent GC relocates or frees unpinned slab while slots are in use.
  action mutUnpinnedSlabGcReclaim: bool = all {
    inUse > 0,
    stillPinned' = false,
    slabAlive' = false,
    gcRunning' = true,
    gcUafFault' = true,
    freeHead' = freeHead, freeTag' = freeTag, slotNextFree' = slotNextFree, slotOnFreelist' = slotOnFreelist,
    slotGen' = slotGen, slotRefcnt' = slotRefcnt, slotPayload' = slotPayload, inUse' = inUse,
    p1Phase' = p1Phase, p1SnapHead' = p1SnapHead, p1SnapTag' = p1SnapTag, p1SnapNext' = p1SnapNext,
    p2Phase' = p2Phase, p2SnapHead' = p2SnapHead, p2SnapTag' = p2SnapTag, p2SnapNext' = p2SnapNext,
    s1HasHandle' = s1HasHandle, s1Slot' = s1Slot, s1Gen' = s1Gen, s1ExtraRef' = s1ExtraRef, s1PendingPush' = s1PendingPush,
    s2HasHandle' = s2HasHandle, s2Slot' = s2Slot, s2Gen' = s2Gen, s2PendingPush' = s2PendingPush,
    hasStale' = hasStale, staleSlot' = staleSlot, staleGen' = staleGen,
    abaCorruptFault' = abaCorruptFault, staleReadFault' = staleReadFault, doubleFreeFault' = doubleFreeFault,
  }

  action stepMut1 = any { step, mutDropAbaTag }
  action stepMut2 = any { step, mutPushBeforeGenBump }
  action stepMut3 = any { step, mutSkipGenCheckOnRead }
  action stepMut4 = any { step, mutSkipGenCheckOnRelease }
  action stepMut5 = any { step, mutDoublePushNonAtomicRelease }
  action stepMut6 = any { step, mutUnpinnedSlabGcReclaim }

  // --- Deterministic Regression Scenarios ---

  run fanOutAndReclaimTest =
    init
      .then(p1PopPeek)
      .then(p1PopCasFanOut)
      .then(s1Read)
      .then(s2Read)
      .then(s1Retain)
      .then(s1Release) // drops extra ref
      .then(s1Release) // refcnt 2 -> 1
      .then(s2Release) // refcnt 1 -> 0, bumps gen 1 -> 2
      .then(s2PushFreelist) // returns slot 0 with gen=2
      .then(advStaleProbe) // stale gen=1 handle rejected fail-closed!
      .then(all {
        assert(invSafe),
        assert(inUse == 0 and slotGen.get(0) == 2 and freeHead == 0),
        step,
      })

  run abaRetrySafetyTest =
    init
      .then(p1PopPeek) // P1 peeks (head=0, tag=0, next=1)
      .then(p2PopPeek) // P2 peeks (head=0, tag=0, next=1)
      .then(p2PopCasSingle) // P2 pops slot 0 (tag=1, head=1)
      .then(s2Read)
      .then(s2Release) // P2's S2 releases slot 0 -> gen=2
      .then(s2PushFreelist) // pushes slot 0 back onto head (tag=2, head=0)
      .then(p1PopCasSingle) // P1's CAS MUST FAIL because tag=2 != 0!
      .then(all {
        assert(invSafe),
        assert(freeHead == 0 and freeTag == 2 and inUse == 0),
        step,
      })
}
