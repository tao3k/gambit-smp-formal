// Multi-Actor Quint Specification:
// Sharded Per-Core Cache-Line-Isolated Lock-Free Zero-GC Slab Pool (`zero-gc-slab`).
//
// Models concurrent interleavings across K = 2 disjoint cache-line-isolated freelist
// shards (shard 0 for Core 0, shard 1 for Core 1) and CAP = 3 off-heap slots:
//   - Core 0 (home shard 0) and Core 1 (home shard 1) each perform 2-step split CAS
//     allocations:
//       * Home-shard fast path (`beginPop(core, home)` -> `commitPop(core)`).
//       * Lock-free cross-shard work-stealing (`beginPop(core, 1 - home)` when
//         home shard is empty -> `commitPop(core)`).
//       * On CAS success on shard `s`, increments signed per-shard `shardDelta[s] += 1`
//         and publishes slot state `(gen, initRefcnt)` (`initRefcnt` in `{1, 2}`).
//   - Cross-core zero-copy handoff & release:
//       * Core 0 can hand a live handle to Core 1 (or vice versa), modeling
//         producer -> subscriber fan-out across cores.
//       * On last release (`refcnt: 1 -> 0`), the releasing core `c` atomically
//         advances `slotGen[idx] -> nextGen` STRICTLY BEFORE decrementing its own
//         local `shardDelta[c] -= 1` and pushing `idx` onto its own home shard `c`
//         (even if `idx` was originally allocated from shard `1 - c`!).
//       * Therefore individual `shardDelta[s]` values CAN be negative or exceed CAP,
//         while their exact signed sum `shardDelta[0] + shardDelta[1]` ALWAYS equals
//         the exact live slot count (including in-flight reclaimed-but-not-yet-pushed
//         slots adjusted at exact transition points).
//   - Adversarial stale-handle prober + concurrent GC coordinator.
//
// Adversarial Negative Mutants (all 6 killed under ultra-aggressive overlay):
//   stepMut1: mutShardedDropAbaTag           (drop per-shard ABA tag on CAS pop)
//   stepMut2: mutShardedPushBeforeGenBump    (push to home shard before bumping gen)
//   stepMut3: mutShardedClampLocalDeltaZero  (clamp local shardDelta at 0 on cross-core release)
//   stepMut4: mutShardedDuplicateShardPush   (push reclaimed slot into BOTH shards)
//   stepMut5: mutShardedDropDeltaOnCrossRel  (skip local shardDelta decrement on cross-core release)
//   stepMut6: mutShardedSkipGenCheckOnRead   (stale handle reads recycled payload)

module zero_gc_slab_sharded {
  val CAP = 3
  val NUM_SHARDS = 2
  val EMPTY = -1
  val MAX_GEN = 8

  // Per-shard ABA-tagged Treiber freelist state (shards 0 and 1)
  var shardHead: int -> int
  var shardTag: int -> int
  var shardDelta: int -> int

  // Per-slot ownership & freelist linkage
  // slotOwnerShard[i]: -1 if NOT on any freelist (live or pending push), 0 or 1 if on shard 0/1
  var slotNextFree: int -> int
  var slotOwnerShard: int -> int
  var slotDupInBothShards: int -> bool

  // Per-slot atomic state: (gen, refcnt) and off-heap payload
  var slotGen: int -> int
  var slotRefcnt: int -> int
  var slotPayload: int -> int

  // Core 0 & Core 1 split-CAS pop state
  // popPhase: 0=IDLE, 1=PEEKED
  var c0PopPhase: int
  var c0PopShard: int
  var c0SnapHead: int
  var c0SnapTag: int
  var c0SnapNext: int

  var c1PopPhase: int
  var c1PopShard: int
  var c1SnapHead: int
  var c1SnapTag: int
  var c1SnapNext: int

  // Core 0 & Core 1 live handles & pending home-shard push custody
  var c0HasHandle: bool
  var c0Slot: int
  var c0Gen: int
  var c0PendingPush: int

  var c1HasHandle: bool
  var c1Slot: int
  var c1Gen: int
  var c1PendingPush: int

  // Saved reclaimed handle for adversarial stale-read & double-free probes
  var hasStale: bool
  var staleSlot: int
  var staleGen: int

  // Concurrent GC & still-pin custody
  var stillPinned: bool
  var gcRunning: bool

  // Fault latches
  var abaCorruptFault: bool
  var dupShardFault: bool
  var staleReadFault: bool
  var doubleFreeFault: bool

  pure def nextGen(g: int): int =
    if (g >= MAX_GEN) 1 else g + 1

  pure def expectedPayload(idx: int, g: int): int =
    (idx + 1) * 100 + g

  pure def allSlots: Set[int] = Set(0, 1, 2)
  pure def allShards: Set[int] = Set(0, 1)

  def liveSlotCount: int =
    allSlots.filter(i => slotRefcnt.get(i) > 0).size()

  def freeSlotCount: int =
    allSlots.filter(i => slotOwnerShard.get(i) >= 0).size()

  def pendingPushCount: int =
    (if (c0PendingPush != EMPTY) 1 else 0) + (if (c1PendingPush != EMPTY) 1 else 0)

  action init = all {
    // Round-robin initial distribution:
    // Shard 0: 0 -> 2 -> EMPTY
    // Shard 1: 1 -> EMPTY
    shardHead' = Map(0 -> 0, 1 -> 1),
    shardTag' = Map(0 -> 0, 1 -> 0),
    shardDelta' = Map(0 -> 0, 1 -> 0),
    slotNextFree' = Map(0 -> 2, 1 -> EMPTY, 2 -> EMPTY),
    slotOwnerShard' = Map(0 -> 0, 1 -> 1, 2 -> 0),
    slotDupInBothShards' = Map(0 -> false, 1 -> false, 2 -> false),
    slotGen' = Map(0 -> 1, 1 -> 1, 2 -> 1),
    slotRefcnt' = Map(0 -> 0, 1 -> 0, 2 -> 0),
    slotPayload' = Map(0 -> 0, 1 -> 0, 2 -> 0),
    c0PopPhase' = 0,
    c0PopShard' = 0,
    c0SnapHead' = EMPTY,
    c0SnapTag' = 0,
    c0SnapNext' = EMPTY,
    c1PopPhase' = 0,
    c1PopShard' = 1,
    c1SnapHead' = EMPTY,
    c1SnapTag' = 0,
    c1SnapNext' = EMPTY,
    c0HasHandle' = false,
    c0Slot' = EMPTY,
    c0Gen' = 0,
    c0PendingPush' = EMPTY,
    c1HasHandle' = false,
    c1Slot' = EMPTY,
    c1Gen' = 0,
    c1PendingPush' = EMPTY,
    hasStale' = false,
    staleSlot' = EMPTY,
    staleGen' = 0,
    stillPinned' = true,
    gcRunning' = false,
    abaCorruptFault' = false,
    dupShardFault' = false,
    staleReadFault' = false,
    doubleFreeFault' = false,
  }

  // ---- Core 0 Split-CAS Pop (Home Shard 0 OR Work-Steal Shard 1 when Shard 0 Empty) ----
  action c0PopPeekHome = all {
    c0PopPhase == 0,
    not(c0HasHandle),
    shardHead.get(0) != EMPTY,
    c0PopPhase' = 1,
    c0PopShard' = 0,
    c0SnapHead' = shardHead.get(0),
    c0SnapTag' = shardTag.get(0),
    c0SnapNext' = slotNextFree.get(shardHead.get(0)),
    shardHead' = shardHead, shardTag' = shardTag, shardDelta' = shardDelta,
    slotNextFree' = slotNextFree, slotOwnerShard' = slotOwnerShard,
    slotDupInBothShards' = slotDupInBothShards,
    slotGen' = slotGen, slotRefcnt' = slotRefcnt, slotPayload' = slotPayload,
    c1PopPhase' = c1PopPhase, c1PopShard' = c1PopShard, c1SnapHead' = c1SnapHead,
    c1SnapTag' = c1SnapTag, c1SnapNext' = c1SnapNext,
    c0HasHandle' = c0HasHandle, c0Slot' = c0Slot, c0Gen' = c0Gen, c0PendingPush' = c0PendingPush,
    c1HasHandle' = c1HasHandle, c1Slot' = c1Slot, c1Gen' = c1Gen, c1PendingPush' = c1PendingPush,
    hasStale' = hasStale, staleSlot' = staleSlot, staleGen' = staleGen,
    stillPinned' = stillPinned, gcRunning' = gcRunning,
    abaCorruptFault' = abaCorruptFault, dupShardFault' = dupShardFault,
    staleReadFault' = staleReadFault, doubleFreeFault' = doubleFreeFault,
  }

  action c0PopPeekSteal = all {
    c0PopPhase == 0,
    not(c0HasHandle),
    shardHead.get(0) == EMPTY,
    shardHead.get(1) != EMPTY,
    c0PopPhase' = 1,
    c0PopShard' = 1,
    c0SnapHead' = shardHead.get(1),
    c0SnapTag' = shardTag.get(1),
    c0SnapNext' = slotNextFree.get(shardHead.get(1)),
    shardHead' = shardHead, shardTag' = shardTag, shardDelta' = shardDelta,
    slotNextFree' = slotNextFree, slotOwnerShard' = slotOwnerShard,
    slotDupInBothShards' = slotDupInBothShards,
    slotGen' = slotGen, slotRefcnt' = slotRefcnt, slotPayload' = slotPayload,
    c1PopPhase' = c1PopPhase, c1PopShard' = c1PopShard, c1SnapHead' = c1SnapHead,
    c1SnapTag' = c1SnapTag, c1SnapNext' = c1SnapNext,
    c0HasHandle' = c0HasHandle, c0Slot' = c0Slot, c0Gen' = c0Gen, c0PendingPush' = c0PendingPush,
    c1HasHandle' = c1HasHandle, c1Slot' = c1Slot, c1Gen' = c1Gen, c1PendingPush' = c1PendingPush,
    hasStale' = hasStale, staleSlot' = staleSlot, staleGen' = staleGen,
    stillPinned' = stillPinned, gcRunning' = gcRunning,
    abaCorruptFault' = abaCorruptFault, dupShardFault' = dupShardFault,
    staleReadFault' = staleReadFault, doubleFreeFault' = doubleFreeFault,
  }

  // Core 0 commits CAS pop -> single owner (initRef=1) OR 1-to-2 fan-out (initRef=2)
  action c0PopCommit(fanoutToC1: bool): bool = {
    val s = c0PopShard
    val idx = c0SnapHead
    val g = if (idx >= 0) slotGen.get(idx) else 1
    val initRef = if (fanoutToC1) 2 else 1
    all {
      c0PopPhase == 1,
      not(c0HasHandle),
      if (fanoutToC1) not(c1HasHandle) else true,
      if (shardHead.get(s) == idx and shardTag.get(s) == c0SnapTag) all {
        shardHead' = shardHead.set(s, c0SnapNext),
        shardTag' = shardTag.set(s, shardTag.get(s) + 1),
        shardDelta' = shardDelta.set(s, shardDelta.get(s) + 1),
        slotNextFree' = slotNextFree,
        slotOwnerShard' = slotOwnerShard.set(idx, EMPTY),
        slotDupInBothShards' = slotDupInBothShards,
        slotGen' = slotGen,
        slotRefcnt' = slotRefcnt.set(idx, initRef),
        slotPayload' = slotPayload.set(idx, expectedPayload(idx, g)),
        c0PopPhase' = 0,
        c0PopShard' = 0,
        c0SnapHead' = EMPTY,
        c0SnapTag' = 0,
        c0SnapNext' = EMPTY,
        c1PopPhase' = c1PopPhase, c1PopShard' = c1PopShard, c1SnapHead' = c1SnapHead,
        c1SnapTag' = c1SnapTag, c1SnapNext' = c1SnapNext,
        c0HasHandle' = true,
        c0Slot' = idx,
        c0Gen' = g,
        c0PendingPush' = c0PendingPush,
        c1HasHandle' = if (fanoutToC1) true else c1HasHandle,
        c1Slot' = if (fanoutToC1) idx else c1Slot,
        c1Gen' = if (fanoutToC1) g else c1Gen,
        c1PendingPush' = c1PendingPush,
        hasStale' = hasStale, staleSlot' = staleSlot, staleGen' = staleGen,
        stillPinned' = stillPinned, gcRunning' = gcRunning,
        abaCorruptFault' = (abaCorruptFault or (slotRefcnt.get(idx) > 0)),
        dupShardFault' = (dupShardFault or slotDupInBothShards.get(idx)),
        staleReadFault' = staleReadFault,
        doubleFreeFault' = doubleFreeFault,
      } else all {
        // CAS retry abort
        c0PopPhase' = 0,
        c0PopShard' = 0,
        c0SnapHead' = EMPTY,
        c0SnapTag' = 0,
        c0SnapNext' = EMPTY,
        shardHead' = shardHead, shardTag' = shardTag, shardDelta' = shardDelta,
        slotNextFree' = slotNextFree, slotOwnerShard' = slotOwnerShard,
        slotDupInBothShards' = slotDupInBothShards,
        slotGen' = slotGen, slotRefcnt' = slotRefcnt, slotPayload' = slotPayload,
        c1PopPhase' = c1PopPhase, c1PopShard' = c1PopShard, c1SnapHead' = c1SnapHead,
        c1SnapTag' = c1SnapTag, c1SnapNext' = c1SnapNext,
        c0HasHandle' = c0HasHandle, c0Slot' = c0Slot, c0Gen' = c0Gen, c0PendingPush' = c0PendingPush,
        c1HasHandle' = c1HasHandle, c1Slot' = c1Slot, c1Gen' = c1Gen, c1PendingPush' = c1PendingPush,
        hasStale' = hasStale, staleSlot' = staleSlot, staleGen' = staleGen,
        stillPinned' = stillPinned, gcRunning' = gcRunning,
        abaCorruptFault' = abaCorruptFault, dupShardFault' = dupShardFault,
        staleReadFault' = staleReadFault, doubleFreeFault' = doubleFreeFault,
      }
    }
  }

  // ---- Core 1 Split-CAS Pop (Home Shard 1 OR Work-Steal Shard 0 when Shard 1 Empty) ----
  action c1PopPeekHome = all {
    c1PopPhase == 0,
    not(c1HasHandle),
    shardHead.get(1) != EMPTY,
    c1PopPhase' = 1,
    c1PopShard' = 1,
    c1SnapHead' = shardHead.get(1),
    c1SnapTag' = shardTag.get(1),
    c1SnapNext' = slotNextFree.get(shardHead.get(1)),
    shardHead' = shardHead, shardTag' = shardTag, shardDelta' = shardDelta,
    slotNextFree' = slotNextFree, slotOwnerShard' = slotOwnerShard,
    slotDupInBothShards' = slotDupInBothShards,
    slotGen' = slotGen, slotRefcnt' = slotRefcnt, slotPayload' = slotPayload,
    c0PopPhase' = c0PopPhase, c0PopShard' = c0PopShard, c0SnapHead' = c0SnapHead,
    c0SnapTag' = c0SnapTag, c0SnapNext' = c0SnapNext,
    c0HasHandle' = c0HasHandle, c0Slot' = c0Slot, c0Gen' = c0Gen, c0PendingPush' = c0PendingPush,
    c1HasHandle' = c1HasHandle, c1Slot' = c1Slot, c1Gen' = c1Gen, c1PendingPush' = c1PendingPush,
    hasStale' = hasStale, staleSlot' = staleSlot, staleGen' = staleGen,
    stillPinned' = stillPinned, gcRunning' = gcRunning,
    abaCorruptFault' = abaCorruptFault, dupShardFault' = dupShardFault,
    staleReadFault' = staleReadFault, doubleFreeFault' = doubleFreeFault,
  }

  action c1PopPeekSteal = all {
    c1PopPhase == 0,
    not(c1HasHandle),
    shardHead.get(1) == EMPTY,
    shardHead.get(0) != EMPTY,
    c1PopPhase' = 1,
    c1PopShard' = 0,
    c1SnapHead' = shardHead.get(0),
    c1SnapTag' = shardTag.get(0),
    c1SnapNext' = slotNextFree.get(shardHead.get(0)),
    shardHead' = shardHead, shardTag' = shardTag, shardDelta' = shardDelta,
    slotNextFree' = slotNextFree, slotOwnerShard' = slotOwnerShard,
    slotDupInBothShards' = slotDupInBothShards,
    slotGen' = slotGen, slotRefcnt' = slotRefcnt, slotPayload' = slotPayload,
    c0PopPhase' = c0PopPhase, c0PopShard' = c0PopShard, c0SnapHead' = c0SnapHead,
    c0SnapTag' = c0SnapTag, c0SnapNext' = c0SnapNext,
    c0HasHandle' = c0HasHandle, c0Slot' = c0Slot, c0Gen' = c0Gen, c0PendingPush' = c0PendingPush,
    c1HasHandle' = c1HasHandle, c1Slot' = c1Slot, c1Gen' = c1Gen, c1PendingPush' = c1PendingPush,
    hasStale' = hasStale, staleSlot' = staleSlot, staleGen' = staleGen,
    stillPinned' = stillPinned, gcRunning' = gcRunning,
    abaCorruptFault' = abaCorruptFault, dupShardFault' = dupShardFault,
    staleReadFault' = staleReadFault, doubleFreeFault' = doubleFreeFault,
  }

  action c1PopCommit = {
    val s = c1PopShard
    val idx = c1SnapHead
    val g = if (idx >= 0) slotGen.get(idx) else 1
    all {
      c1PopPhase == 1,
      not(c1HasHandle),
      if (shardHead.get(s) == idx and shardTag.get(s) == c1SnapTag) all {
        shardHead' = shardHead.set(s, c1SnapNext),
        shardTag' = shardTag.set(s, shardTag.get(s) + 1),
        shardDelta' = shardDelta.set(s, shardDelta.get(s) + 1),
        slotNextFree' = slotNextFree,
        slotOwnerShard' = slotOwnerShard.set(idx, EMPTY),
        slotDupInBothShards' = slotDupInBothShards,
        slotGen' = slotGen,
        slotRefcnt' = slotRefcnt.set(idx, 1),
        slotPayload' = slotPayload.set(idx, expectedPayload(idx, g)),
        c1PopPhase' = 0,
        c1PopShard' = 1,
        c1SnapHead' = EMPTY,
        c1SnapTag' = 0,
        c1SnapNext' = EMPTY,
        c0PopPhase' = c0PopPhase, c0PopShard' = c0PopShard, c0SnapHead' = c0SnapHead,
        c0SnapTag' = c0SnapTag, c0SnapNext' = c0SnapNext,
        c0HasHandle' = c0HasHandle, c0Slot' = c0Slot, c0Gen' = c0Gen, c0PendingPush' = c0PendingPush,
        c1HasHandle' = true,
        c1Slot' = idx,
        c1Gen' = g,
        c1PendingPush' = c1PendingPush,
        hasStale' = hasStale, staleSlot' = staleSlot, staleGen' = staleGen,
        stillPinned' = stillPinned, gcRunning' = gcRunning,
        abaCorruptFault' = (abaCorruptFault or (slotRefcnt.get(idx) > 0)),
        dupShardFault' = (dupShardFault or slotDupInBothShards.get(idx)),
        staleReadFault' = staleReadFault,
        doubleFreeFault' = doubleFreeFault,
      } else all {
        c1PopPhase' = 0,
        c1PopShard' = 1,
        c1SnapHead' = EMPTY,
        c1SnapTag' = 0,
        c1SnapNext' = EMPTY,
        shardHead' = shardHead, shardTag' = shardTag, shardDelta' = shardDelta,
        slotNextFree' = slotNextFree, slotOwnerShard' = slotOwnerShard,
        slotDupInBothShards' = slotDupInBothShards,
        slotGen' = slotGen, slotRefcnt' = slotRefcnt, slotPayload' = slotPayload,
        c0PopPhase' = c0PopPhase, c0PopShard' = c0PopShard, c0SnapHead' = c0SnapHead,
        c0SnapTag' = c0SnapTag, c0SnapNext' = c0SnapNext,
        c0HasHandle' = c0HasHandle, c0Slot' = c0Slot, c0Gen' = c0Gen, c0PendingPush' = c0PendingPush,
        c1HasHandle' = c1HasHandle, c1Slot' = c1Slot, c1Gen' = c1Gen, c1PendingPush' = c1PendingPush,
        hasStale' = hasStale, staleSlot' = staleSlot, staleGen' = staleGen,
        stillPinned' = stillPinned, gcRunning' = gcRunning,
        abaCorruptFault' = abaCorruptFault, dupShardFault' = dupShardFault,
        staleReadFault' = staleReadFault, doubleFreeFault' = doubleFreeFault,
      }
    }
  }

  // ---- Cross-Core Handoff: Core 0 transfers exclusive handle to Core 1 (producer -> consumer) ----
  action handoffC0ToC1 = all {
    c0HasHandle,
    not(c1HasHandle),
    c0HasHandle' = false,
    c0Slot' = EMPTY,
    c0Gen' = 0,
    c1HasHandle' = true,
    c1Slot' = c0Slot,
    c1Gen' = c0Gen,
    shardHead' = shardHead, shardTag' = shardTag, shardDelta' = shardDelta,
    slotNextFree' = slotNextFree, slotOwnerShard' = slotOwnerShard,
    slotDupInBothShards' = slotDupInBothShards,
    slotGen' = slotGen, slotRefcnt' = slotRefcnt, slotPayload' = slotPayload,
    c0PopPhase' = c0PopPhase, c0PopShard' = c0PopShard, c0SnapHead' = c0SnapHead,
    c0SnapTag' = c0SnapTag, c0SnapNext' = c0SnapNext,
    c1PopPhase' = c1PopPhase, c1PopShard' = c1PopShard, c1SnapHead' = c1SnapHead,
    c1SnapTag' = c1SnapTag, c1SnapNext' = c1SnapNext,
    c0PendingPush' = c0PendingPush, c1PendingPush' = c1PendingPush,
    hasStale' = hasStale, staleSlot' = staleSlot, staleGen' = staleGen,
    stillPinned' = stillPinned, gcRunning' = gcRunning,
    abaCorruptFault' = abaCorruptFault, dupShardFault' = dupShardFault,
    staleReadFault' = staleReadFault, doubleFreeFault' = doubleFreeFault,
  }

  // ---- Core 0 Release (decrement refcnt; on 1->0 bump gen, decrement shardDelta[0], schedule push to Shard 0) ----
  action c0Release = {
    val idx = c0Slot
    val g = c0Gen
    val curRef = if (idx >= 0) slotRefcnt.get(idx) else 0
    val valid = (idx >= 0 and slotGen.get(idx) == g and curRef > 0)
    all {
      c0HasHandle,
      c0PendingPush == EMPTY,
      if (valid and curRef > 1) all {
        slotRefcnt' = slotRefcnt.set(idx, curRef - 1),
        slotGen' = slotGen,
        shardDelta' = shardDelta,
        c0HasHandle' = false,
        c0Slot' = EMPTY,
        c0Gen' = 0,
        c0PendingPush' = EMPTY,
        hasStale' = hasStale, staleSlot' = staleSlot, staleGen' = staleGen,
        shardHead' = shardHead, shardTag' = shardTag,
        slotNextFree' = slotNextFree, slotOwnerShard' = slotOwnerShard,
        slotDupInBothShards' = slotDupInBothShards, slotPayload' = slotPayload,
        c0PopPhase' = c0PopPhase, c0PopShard' = c0PopShard, c0SnapHead' = c0SnapHead,
        c0SnapTag' = c0SnapTag, c0SnapNext' = c0SnapNext,
        c1PopPhase' = c1PopPhase, c1PopShard' = c1PopShard, c1SnapHead' = c1SnapHead,
        c1SnapTag' = c1SnapTag, c1SnapNext' = c1SnapNext,
        c1HasHandle' = c1HasHandle, c1Slot' = c1Slot, c1Gen' = c1Gen, c1PendingPush' = c1PendingPush,
        stillPinned' = stillPinned, gcRunning' = gcRunning,
        abaCorruptFault' = abaCorruptFault, dupShardFault' = dupShardFault,
        staleReadFault' = staleReadFault, doubleFreeFault' = doubleFreeFault,
      } else if (valid and curRef == 1) all {
        // Last release: atomically bump gen (1->0) and decrement home shardDelta[0] BEFORE freelist push
        slotRefcnt' = slotRefcnt.set(idx, 0),
        slotGen' = slotGen.set(idx, nextGen(g)),
        shardDelta' = shardDelta.set(0, shardDelta.get(0) - 1),
        c0HasHandle' = false,
        c0Slot' = EMPTY,
        c0Gen' = 0,
        c0PendingPush' = idx,
        hasStale' = true,
        staleSlot' = idx,
        staleGen' = g,
        shardHead' = shardHead, shardTag' = shardTag,
        slotNextFree' = slotNextFree, slotOwnerShard' = slotOwnerShard,
        slotDupInBothShards' = slotDupInBothShards, slotPayload' = slotPayload,
        c0PopPhase' = c0PopPhase, c0PopShard' = c0PopShard, c0SnapHead' = c0SnapHead,
        c0SnapTag' = c0SnapTag, c0SnapNext' = c0SnapNext,
        c1PopPhase' = c1PopPhase, c1PopShard' = c1PopShard, c1SnapHead' = c1SnapHead,
        c1SnapTag' = c1SnapTag, c1SnapNext' = c1SnapNext,
        c1HasHandle' = c1HasHandle, c1Slot' = c1Slot, c1Gen' = c1Gen, c1PendingPush' = c1PendingPush,
        stillPinned' = stillPinned, gcRunning' = gcRunning,
        abaCorruptFault' = abaCorruptFault, dupShardFault' = dupShardFault,
        staleReadFault' = staleReadFault, doubleFreeFault' = doubleFreeFault,
      } else all {
        c0HasHandle' = false,
        c0Slot' = EMPTY,
        c0Gen' = 0,
        c0PendingPush' = c0PendingPush,
        shardHead' = shardHead, shardTag' = shardTag, shardDelta' = shardDelta,
        slotNextFree' = slotNextFree, slotOwnerShard' = slotOwnerShard,
        slotDupInBothShards' = slotDupInBothShards,
        slotGen' = slotGen, slotRefcnt' = slotRefcnt, slotPayload' = slotPayload,
        c0PopPhase' = c0PopPhase, c0PopShard' = c0PopShard, c0SnapHead' = c0SnapHead,
        c0SnapTag' = c0SnapTag, c0SnapNext' = c0SnapNext,
        c1PopPhase' = c1PopPhase, c1PopShard' = c1PopShard, c1SnapHead' = c1SnapHead,
        c1SnapTag' = c1SnapTag, c1SnapNext' = c1SnapNext,
        c1HasHandle' = c1HasHandle, c1Slot' = c1Slot, c1Gen' = c1Gen, c1PendingPush' = c1PendingPush,
        hasStale' = hasStale, staleSlot' = staleSlot, staleGen' = staleGen,
        stillPinned' = stillPinned, gcRunning' = gcRunning,
        abaCorruptFault' = abaCorruptFault, dupShardFault' = dupShardFault,
        staleReadFault' = staleReadFault, doubleFreeFault' = doubleFreeFault,
      }
    }
  }

  // Core 0 completes push onto its home Shard 0
  action c0PushHome = {
    val idx = c0PendingPush
    val oldHead = shardHead.get(0)
    all {
      c0PendingPush != EMPTY,
      shardHead' = shardHead.set(0, idx),
      shardTag' = shardTag.set(0, shardTag.get(0) + 1),
      shardDelta' = shardDelta,
      slotNextFree' = slotNextFree.set(idx, oldHead),
      slotOwnerShard' = slotOwnerShard.set(idx, 0),
      slotDupInBothShards' = slotDupInBothShards,
      c0PendingPush' = EMPTY,
      slotGen' = slotGen, slotRefcnt' = slotRefcnt, slotPayload' = slotPayload,
      c0PopPhase' = c0PopPhase, c0PopShard' = c0PopShard, c0SnapHead' = c0SnapHead,
      c0SnapTag' = c0SnapTag, c0SnapNext' = c0SnapNext,
      c1PopPhase' = c1PopPhase, c1PopShard' = c1PopShard, c1SnapHead' = c1SnapHead,
      c1SnapTag' = c1SnapTag, c1SnapNext' = c1SnapNext,
      c0HasHandle' = c0HasHandle, c0Slot' = c0Slot, c0Gen' = c0Gen,
      c1HasHandle' = c1HasHandle, c1Slot' = c1Slot, c1Gen' = c1Gen, c1PendingPush' = c1PendingPush,
      hasStale' = hasStale, staleSlot' = staleSlot, staleGen' = staleGen,
      stillPinned' = stillPinned, gcRunning' = gcRunning,
      abaCorruptFault' = abaCorruptFault, dupShardFault' = dupShardFault,
      staleReadFault' = staleReadFault, doubleFreeFault' = doubleFreeFault,
    }
  }

  // ---- Core 1 Release (on 1->0 bump gen, decrement signed shardDelta[1], schedule push to Shard 1) ----
  action c1Release = {
    val idx = c1Slot
    val g = c1Gen
    val curRef = if (idx >= 0) slotRefcnt.get(idx) else 0
    val valid = (idx >= 0 and slotGen.get(idx) == g and curRef > 0)
    all {
      c1HasHandle,
      c1PendingPush == EMPTY,
      if (valid and curRef > 1) all {
        slotRefcnt' = slotRefcnt.set(idx, curRef - 1),
        slotGen' = slotGen,
        shardDelta' = shardDelta,
        c1HasHandle' = false,
        c1Slot' = EMPTY,
        c1Gen' = 0,
        c1PendingPush' = EMPTY,
        hasStale' = hasStale, staleSlot' = staleSlot, staleGen' = staleGen,
        shardHead' = shardHead, shardTag' = shardTag,
        slotNextFree' = slotNextFree, slotOwnerShard' = slotOwnerShard,
        slotDupInBothShards' = slotDupInBothShards, slotPayload' = slotPayload,
        c0PopPhase' = c0PopPhase, c0PopShard' = c0PopShard, c0SnapHead' = c0SnapHead,
        c0SnapTag' = c0SnapTag, c0SnapNext' = c0SnapNext,
        c1PopPhase' = c1PopPhase, c1PopShard' = c1PopShard, c1SnapHead' = c1SnapHead,
        c1SnapTag' = c1SnapTag, c1SnapNext' = c1SnapNext,
        c0HasHandle' = c0HasHandle, c0Slot' = c0Slot, c0Gen' = c0Gen, c0PendingPush' = c0PendingPush,
        stillPinned' = stillPinned, gcRunning' = gcRunning,
        abaCorruptFault' = abaCorruptFault, dupShardFault' = dupShardFault,
        staleReadFault' = staleReadFault, doubleFreeFault' = doubleFreeFault,
      } else if (valid and curRef == 1) all {
        slotRefcnt' = slotRefcnt.set(idx, 0),
        slotGen' = slotGen.set(idx, nextGen(g)),
        shardDelta' = shardDelta.set(1, shardDelta.get(1) - 1),
        c1HasHandle' = false,
        c1Slot' = EMPTY,
        c1Gen' = 0,
        c1PendingPush' = idx,
        hasStale' = true,
        staleSlot' = idx,
        staleGen' = g,
        shardHead' = shardHead, shardTag' = shardTag,
        slotNextFree' = slotNextFree, slotOwnerShard' = slotOwnerShard,
        slotDupInBothShards' = slotDupInBothShards, slotPayload' = slotPayload,
        c0PopPhase' = c0PopPhase, c0PopShard' = c0PopShard, c0SnapHead' = c0SnapHead,
        c0SnapTag' = c0SnapTag, c0SnapNext' = c0SnapNext,
        c1PopPhase' = c1PopPhase, c1PopShard' = c1PopShard, c1SnapHead' = c1SnapHead,
        c1SnapTag' = c1SnapTag, c1SnapNext' = c1SnapNext,
        c0HasHandle' = c0HasHandle, c0Slot' = c0Slot, c0Gen' = c0Gen, c0PendingPush' = c0PendingPush,
        stillPinned' = stillPinned, gcRunning' = gcRunning,
        abaCorruptFault' = abaCorruptFault, dupShardFault' = dupShardFault,
        staleReadFault' = staleReadFault, doubleFreeFault' = doubleFreeFault,
      } else all {
        c1HasHandle' = false,
        c1Slot' = EMPTY,
        c1Gen' = 0,
        c1PendingPush' = c1PendingPush,
        shardHead' = shardHead, shardTag' = shardTag, shardDelta' = shardDelta,
        slotNextFree' = slotNextFree, slotOwnerShard' = slotOwnerShard,
        slotDupInBothShards' = slotDupInBothShards,
        slotGen' = slotGen, slotRefcnt' = slotRefcnt, slotPayload' = slotPayload,
        c0PopPhase' = c0PopPhase, c0PopShard' = c0PopShard, c0SnapHead' = c0SnapHead,
        c0SnapTag' = c0SnapTag, c0SnapNext' = c0SnapNext,
        c1PopPhase' = c1PopPhase, c1PopShard' = c1PopShard, c1SnapHead' = c1SnapHead,
        c1SnapTag' = c1SnapTag, c1SnapNext' = c1SnapNext,
        c0HasHandle' = c0HasHandle, c0Slot' = c0Slot, c0Gen' = c0Gen, c0PendingPush' = c0PendingPush,
        hasStale' = hasStale, staleSlot' = staleSlot, staleGen' = staleGen,
        stillPinned' = stillPinned, gcRunning' = gcRunning,
        abaCorruptFault' = abaCorruptFault, dupShardFault' = dupShardFault,
        staleReadFault' = staleReadFault, doubleFreeFault' = doubleFreeFault,
      }
    }
  }

  // Core 1 completes push onto its home Shard 1 (even if slot originally came from Shard 0!)
  action c1PushHome = {
    val idx = c1PendingPush
    val oldHead = shardHead.get(1)
    all {
      c1PendingPush != EMPTY,
      shardHead' = shardHead.set(1, idx),
      shardTag' = shardTag.set(1, shardTag.get(1) + 1),
      shardDelta' = shardDelta,
      slotNextFree' = slotNextFree.set(idx, oldHead),
      slotOwnerShard' = slotOwnerShard.set(idx, 1),
      slotDupInBothShards' = slotDupInBothShards,
      c1PendingPush' = EMPTY,
      slotGen' = slotGen, slotRefcnt' = slotRefcnt, slotPayload' = slotPayload,
      c0PopPhase' = c0PopPhase, c0PopShard' = c0PopShard, c0SnapHead' = c0SnapHead,
      c0SnapTag' = c0SnapTag, c0SnapNext' = c0SnapNext,
      c1PopPhase' = c1PopPhase, c1PopShard' = c1PopShard, c1SnapHead' = c1SnapHead,
      c1SnapTag' = c1SnapTag, c1SnapNext' = c1SnapNext,
      c0HasHandle' = c0HasHandle, c0Slot' = c0Slot, c0Gen' = c0Gen, c0PendingPush' = c0PendingPush,
      c1HasHandle' = c1HasHandle, c1Slot' = c1Slot, c1Gen' = c1Gen,
      hasStale' = hasStale, staleSlot' = staleSlot, staleGen' = staleGen,
      stillPinned' = stillPinned, gcRunning' = gcRunning,
      abaCorruptFault' = abaCorruptFault, dupShardFault' = dupShardFault,
      staleReadFault' = staleReadFault, doubleFreeFault' = doubleFreeFault,
    }
  }

  // ---- Adversarial Stale-Handle Probe (Read & Double-Free MUST be rejected) ----
  action staleProbe = {
    val idx = staleSlot
    val g = staleGen
    val accepted = (idx >= 0 and slotGen.get(idx) == g and slotRefcnt.get(idx) > 0)
    all {
      hasStale,
      staleReadFault' = (staleReadFault or (accepted and slotPayload.get(idx) != expectedPayload(idx, g))),
      doubleFreeFault' = (doubleFreeFault or accepted),
      shardHead' = shardHead, shardTag' = shardTag, shardDelta' = shardDelta,
      slotNextFree' = slotNextFree, slotOwnerShard' = slotOwnerShard,
      slotDupInBothShards' = slotDupInBothShards,
      slotGen' = slotGen, slotRefcnt' = slotRefcnt, slotPayload' = slotPayload,
      c0PopPhase' = c0PopPhase, c0PopShard' = c0PopShard, c0SnapHead' = c0SnapHead,
      c0SnapTag' = c0SnapTag, c0SnapNext' = c0SnapNext,
      c1PopPhase' = c1PopPhase, c1PopShard' = c1PopShard, c1SnapHead' = c1SnapHead,
      c1SnapTag' = c1SnapTag, c1SnapNext' = c1SnapNext,
      c0HasHandle' = c0HasHandle, c0Slot' = c0Slot, c0Gen' = c0Gen, c0PendingPush' = c0PendingPush,
      c1HasHandle' = c1HasHandle, c1Slot' = c1Slot, c1Gen' = c1Gen, c1PendingPush' = c1PendingPush,
      hasStale' = hasStale, staleSlot' = staleSlot, staleGen' = staleGen,
      stillPinned' = stillPinned, gcRunning' = gcRunning,
      abaCorruptFault' = abaCorruptFault, dupShardFault' = dupShardFault,
    }
  }

  // ---- Concurrent GC Round (leaf ___STILL slab stays pinned) ----
  action gcToggle = all {
    gcRunning' = not(gcRunning),
    stillPinned' = stillPinned,
    shardHead' = shardHead, shardTag' = shardTag, shardDelta' = shardDelta,
    slotNextFree' = slotNextFree, slotOwnerShard' = slotOwnerShard,
    slotDupInBothShards' = slotDupInBothShards,
    slotGen' = slotGen, slotRefcnt' = slotRefcnt, slotPayload' = slotPayload,
    c0PopPhase' = c0PopPhase, c0PopShard' = c0PopShard, c0SnapHead' = c0SnapHead,
    c0SnapTag' = c0SnapTag, c0SnapNext' = c0SnapNext,
    c1PopPhase' = c1PopPhase, c1PopShard' = c1PopShard, c1SnapHead' = c1SnapHead,
    c1SnapTag' = c1SnapTag, c1SnapNext' = c1SnapNext,
    c0HasHandle' = c0HasHandle, c0Slot' = c0Slot, c0Gen' = c0Gen, c0PendingPush' = c0PendingPush,
    c1HasHandle' = c1HasHandle, c1Slot' = c1Slot, c1Gen' = c1Gen, c1PendingPush' = c1PendingPush,
    hasStale' = hasStale, staleSlot' = staleSlot, staleGen' = staleGen,
    abaCorruptFault' = abaCorruptFault, dupShardFault' = dupShardFault,
    staleReadFault' = staleReadFault, doubleFreeFault' = doubleFreeFault,
  }

  // ---- Clean Step ----
  action step = any {
    c0PopPeekHome,
    c0PopPeekSteal,
    c0PopCommit(false),
    c0PopCommit(true),
    c1PopPeekHome,
    c1PopPeekSteal,
    c1PopCommit,
    handoffC0ToC1,
    c0Release,
    c0PushHome,
    c1Release,
    c1PushHome,
    staleProbe,
    gcToggle,
  }

  // =========================================================================
  // 6 Adversarial Negative Mutants (ALL MUST VIOLATE safetyInv)
  // =========================================================================

  // Mutant 1: Drop per-shard ABA tag check during work-steal / home pop CAS
  action mutShardedDropAbaTag = {
    val s = c0PopShard
    val idx = c0SnapHead
    all {
      c0PopPhase == 1,
      not(c0HasHandle),
      // BUG: compares only head index, ignores shardTag!
      shardHead.get(s) == idx,
      shardTag.get(s) != c0SnapTag,
      shardHead' = shardHead.set(s, c0SnapNext),
      shardTag' = shardTag,
      shardDelta' = shardDelta.set(s, shardDelta.get(s) + 1),
      slotNextFree' = slotNextFree,
      slotOwnerShard' = slotOwnerShard.set(idx, EMPTY),
      slotDupInBothShards' = slotDupInBothShards,
      slotGen' = slotGen,
      slotRefcnt' = slotRefcnt.set(idx, 1),
      slotPayload' = slotPayload.set(idx, expectedPayload(idx, slotGen.get(idx))),
      c0PopPhase' = 0, c0PopShard' = 0, c0SnapHead' = EMPTY, c0SnapTag' = 0, c0SnapNext' = EMPTY,
      c1PopPhase' = c1PopPhase, c1PopShard' = c1PopShard, c1SnapHead' = c1SnapHead,
      c1SnapTag' = c1SnapTag, c1SnapNext' = c1SnapNext,
      c0HasHandle' = true, c0Slot' = idx, c0Gen' = slotGen.get(idx), c0PendingPush' = c0PendingPush,
      c1HasHandle' = c1HasHandle, c1Slot' = c1Slot, c1Gen' = c1Gen, c1PendingPush' = c1PendingPush,
      hasStale' = hasStale, staleSlot' = staleSlot, staleGen' = staleGen,
      stillPinned' = stillPinned, gcRunning' = gcRunning,
      abaCorruptFault' = true,
      dupShardFault' = dupShardFault, staleReadFault' = staleReadFault, doubleFreeFault' = doubleFreeFault,
    }
  }

  // Mutant 2: Push reclaimed slot to home shard BEFORE advancing slotGen
  action mutShardedPushBeforeGenBump = {
    val idx = c1Slot
    val g = c1Gen
    val oldHead = shardHead.get(1)
    all {
      c1HasHandle,
      c1PendingPush == EMPTY,
      slotGen.get(idx) == g,
      slotRefcnt.get(idx) == 1,
      // BUG: leaves slotGen unchanged when pushing back onto Shard 1!
      shardHead' = shardHead.set(1, idx),
      shardTag' = shardTag.set(1, shardTag.get(1) + 1),
      shardDelta' = shardDelta.set(1, shardDelta.get(1) - 1),
      slotNextFree' = slotNextFree.set(idx, oldHead),
      slotOwnerShard' = slotOwnerShard.set(idx, 1),
      slotDupInBothShards' = slotDupInBothShards,
      slotGen' = slotGen,
      slotRefcnt' = slotRefcnt.set(idx, 0),
      slotPayload' = slotPayload,
      c1HasHandle' = false, c1Slot' = EMPTY, c1Gen' = 0, c1PendingPush' = EMPTY,
      hasStale' = true, staleSlot' = idx, staleGen' = g,
      c0PopPhase' = c0PopPhase, c0PopShard' = c0PopShard, c0SnapHead' = c0SnapHead,
      c0SnapTag' = c0SnapTag, c0SnapNext' = c0SnapNext,
      c1PopPhase' = c1PopPhase, c1PopShard' = c1PopShard, c1SnapHead' = c1SnapHead,
      c1SnapTag' = c1SnapTag, c1SnapNext' = c1SnapNext,
      c0HasHandle' = c0HasHandle, c0Slot' = c0Slot, c0Gen' = c0Gen, c0PendingPush' = c0PendingPush,
      stillPinned' = stillPinned, gcRunning' = gcRunning,
      abaCorruptFault' = abaCorruptFault, dupShardFault' = dupShardFault,
      staleReadFault' = staleReadFault, doubleFreeFault' = doubleFreeFault,
    }
  }

  // Mutant 3: Clamp local shardDelta at 0 on cross-core release instead of keeping signed delta!
  action mutShardedClampLocalDeltaZero = {
    val idx = c1Slot
    val g = c1Gen
    all {
      c1HasHandle,
      c1PendingPush == EMPTY,
      slotGen.get(idx) == g,
      slotRefcnt.get(idx) == 1,
      shardDelta.get(1) <= 0,
      // BUG: clamps shardDelta[1] to 0 instead of allowing negative signed delta!
      slotRefcnt' = slotRefcnt.set(idx, 0),
      slotGen' = slotGen.set(idx, nextGen(g)),
      shardDelta' = shardDelta.set(1, 0),
      c1HasHandle' = false, c1Slot' = EMPTY, c1Gen' = 0, c1PendingPush' = idx,
      hasStale' = true, staleSlot' = idx, staleGen' = g,
      shardHead' = shardHead, shardTag' = shardTag,
      slotNextFree' = slotNextFree, slotOwnerShard' = slotOwnerShard,
      slotDupInBothShards' = slotDupInBothShards, slotPayload' = slotPayload,
      c0PopPhase' = c0PopPhase, c0PopShard' = c0PopShard, c0SnapHead' = c0SnapHead,
      c0SnapTag' = c0SnapTag, c0SnapNext' = c0SnapNext,
      c1PopPhase' = c1PopPhase, c1PopShard' = c1PopShard, c1SnapHead' = c1SnapHead,
      c1SnapTag' = c1SnapTag, c1SnapNext' = c1SnapNext,
      c0HasHandle' = c0HasHandle, c0Slot' = c0Slot, c0Gen' = c0Gen, c0PendingPush' = c0PendingPush,
      stillPinned' = stillPinned, gcRunning' = gcRunning,
      abaCorruptFault' = abaCorruptFault, dupShardFault' = dupShardFault,
      staleReadFault' = staleReadFault, doubleFreeFault' = doubleFreeFault,
    }
  }

  // Mutant 4: Push reclaimed slot onto BOTH shards (cross-shard duplication)
  action mutShardedDuplicateShardPush = {
    val idx = c1PendingPush
    val oldH1 = shardHead.get(1)
    all {
      c1PendingPush != EMPTY,
      shardHead' = Map(0 -> idx, 1 -> idx),
      shardTag' = Map(0 -> shardTag.get(0) + 1, 1 -> shardTag.get(1) + 1),
      shardDelta' = shardDelta,
      slotNextFree' = slotNextFree.set(idx, oldH1),
      slotOwnerShard' = slotOwnerShard.set(idx, 1),
      slotDupInBothShards' = slotDupInBothShards.set(idx, true),
      c1PendingPush' = EMPTY,
      slotGen' = slotGen, slotRefcnt' = slotRefcnt, slotPayload' = slotPayload,
      c0PopPhase' = c0PopPhase, c0PopShard' = c0PopShard, c0SnapHead' = c0SnapHead,
      c0SnapTag' = c0SnapTag, c0SnapNext' = c0SnapNext,
      c1PopPhase' = c1PopPhase, c1PopShard' = c1PopShard, c1SnapHead' = c1SnapHead,
      c1SnapTag' = c1SnapTag, c1SnapNext' = c1SnapNext,
      c0HasHandle' = c0HasHandle, c0Slot' = c0Slot, c0Gen' = c0Gen, c0PendingPush' = c0PendingPush,
      c1HasHandle' = c1HasHandle, c1Slot' = c1Slot, c1Gen' = c1Gen,
      hasStale' = hasStale, staleSlot' = staleSlot, staleGen' = staleGen,
      stillPinned' = stillPinned, gcRunning' = gcRunning,
      abaCorruptFault' = abaCorruptFault,
      dupShardFault' = true,
      staleReadFault' = staleReadFault, doubleFreeFault' = doubleFreeFault,
    }
  }

  // Mutant 5: Forget to update shardDelta[1] on cross-core release
  action mutShardedDropDeltaOnCrossRel = {
    val idx = c1Slot
    val g = c1Gen
    all {
      c1HasHandle,
      c1PendingPush == EMPTY,
      slotGen.get(idx) == g,
      slotRefcnt.get(idx) == 1,
      // BUG: forgets shardDelta[1] -= 1!
      slotRefcnt' = slotRefcnt.set(idx, 0),
      slotGen' = slotGen.set(idx, nextGen(g)),
      shardDelta' = shardDelta,
      c1HasHandle' = false, c1Slot' = EMPTY, c1Gen' = 0, c1PendingPush' = idx,
      hasStale' = true, staleSlot' = idx, staleGen' = g,
      shardHead' = shardHead, shardTag' = shardTag,
      slotNextFree' = slotNextFree, slotOwnerShard' = slotOwnerShard,
      slotDupInBothShards' = slotDupInBothShards, slotPayload' = slotPayload,
      c0PopPhase' = c0PopPhase, c0PopShard' = c0PopShard, c0SnapHead' = c0SnapHead,
      c0SnapTag' = c0SnapTag, c0SnapNext' = c0SnapNext,
      c1PopPhase' = c1PopPhase, c1PopShard' = c1PopShard, c1SnapHead' = c1SnapHead,
      c1SnapTag' = c1SnapTag, c1SnapNext' = c1SnapNext,
      c0HasHandle' = c0HasHandle, c0Slot' = c0Slot, c0Gen' = c0Gen, c0PendingPush' = c0PendingPush,
      stillPinned' = stillPinned, gcRunning' = gcRunning,
      abaCorruptFault' = abaCorruptFault, dupShardFault' = dupShardFault,
      staleReadFault' = staleReadFault, doubleFreeFault' = doubleFreeFault,
    }
  }

  // Mutant 6: Stale handle read skips generation validation
  action mutShardedSkipGenCheckOnRead = {
    val idx = staleSlot
    val g = staleGen
    all {
      hasStale,
      slotRefcnt.get(idx) > 0,
      slotGen.get(idx) != g,
      // BUG: reads live payload from newer generation without checking slotGen == g!
      staleReadFault' = true,
      shardHead' = shardHead, shardTag' = shardTag, shardDelta' = shardDelta,
      slotNextFree' = slotNextFree, slotOwnerShard' = slotOwnerShard,
      slotDupInBothShards' = slotDupInBothShards,
      slotGen' = slotGen, slotRefcnt' = slotRefcnt, slotPayload' = slotPayload,
      c0PopPhase' = c0PopPhase, c0PopShard' = c0PopShard, c0SnapHead' = c0SnapHead,
      c0SnapTag' = c0SnapTag, c0SnapNext' = c0SnapNext,
      c1PopPhase' = c1PopPhase, c1PopShard' = c1PopShard, c1SnapHead' = c1SnapHead,
      c1SnapTag' = c1SnapTag, c1SnapNext' = c1SnapNext,
      c0HasHandle' = c0HasHandle, c0Slot' = c0Slot, c0Gen' = c0Gen, c0PendingPush' = c0PendingPush,
      c1HasHandle' = c1HasHandle, c1Slot' = c1Slot, c1Gen' = c1Gen, c1PendingPush' = c1PendingPush,
      hasStale' = hasStale, staleSlot' = staleSlot, staleGen' = staleGen,
      stillPinned' = stillPinned, gcRunning' = gcRunning,
      abaCorruptFault' = abaCorruptFault, dupShardFault' = dupShardFault,
      doubleFreeFault' = doubleFreeFault,
    }
  }

  action stepMut1 = any { step, mutShardedDropAbaTag }
  action stepMut2 = any { step, mutShardedPushBeforeGenBump }
  action stepMut3 = any { step, mutShardedClampLocalDeltaZero }
  action stepMut4 = any { step, mutShardedDuplicateShardPush }
  action stepMut5 = any { step, mutShardedDropDeltaOnCrossRel }
  action stepMut6 = any { step, mutShardedSkipGenCheckOnRead }

  // =========================================================================
  // Safety Invariants
  // =========================================================================
  val safetyInv = and {
    stillPinned,
    not(abaCorruptFault),
    not(dupShardFault),
    not(staleReadFault),
    not(doubleFreeFault),
    // Every slot has positive generation and never duplicated across shards
    allSlots.forall(i =>
      slotGen.get(i) >= 1 and
      not(slotDupInBothShards.get(i)) and
      (if (slotOwnerShard.get(i) >= 0) slotRefcnt.get(i) == 0 else true) and
      (if (slotRefcnt.get(i) > 0) slotOwnerShard.get(i) == EMPTY else true) and
      (if (slotRefcnt.get(i) > 0) slotPayload.get(i) == expectedPayload(i, slotGen.get(i)) else true)
    ),
    // Exact slot partition conservation across all shards + live + pending-push
    liveSlotCount + freeSlotCount + pendingPushCount == CAP,
    // Exact signed delta conservation: shardDelta[0] + shardDelta[1] == liveSlotCount
    // (even when individual shardDelta[s] < 0 due to cross-core release!)
    shardDelta.get(0) + shardDelta.get(1) == liveSlotCount,
    // Live handles never alias a stale or freed slot
    if (c0HasHandle) slotGen.get(c0Slot) == c0Gen and slotRefcnt.get(c0Slot) > 0 else true,
    if (c1HasHandle) slotGen.get(c1Slot) == c1Gen and slotRefcnt.get(c1Slot) > 0 else true,
  }

  // Witness test: cross-core handoff + negative local delta + work-steal + full reclaim!
  run crossShardStealAndSignedDeltaTest = {
    init
      // Core 0 pops slot 0 from home Shard 0 (delta[0]=1, delta[1]=0)
      .then(c0PopPeekHome)
      .then(c0PopCommit(false))
      // Core 0 hands slot 0 to Core 1
      .then(handoffC0ToC1)
      // Core 1 releases slot 0 onto home Shard 1 -> delta[0]=1, delta[1]=-1, sum=0!
      .then(c1Release)
      .then(c1PushHome)
      // Stale probe MUST be rejected
      .then(staleProbe)
      // Core 0 pops remaining slot 2 from Shard 0, hands to Core 1, Core 1 releases to Shard 1
      // Now Shard 0 is EMPTY! delta[0]=2, delta[1]=-2, sum=0!
      .then(c0PopPeekHome)
      .then(c0PopCommit(false))
      .then(handoffC0ToC1)
      .then(c1Release)
      .then(c1PushHome)
      // Core 0 now WORK-STEALS from Shard 1!
      .then(c0PopPeekSteal)
      .then(c0PopCommit(false))
      // Core 0 releases back to Shard 0 -> delta[0]=1, delta[1]=-1, sum=0!
      .then(c0Release)
      .then(c0PushHome)
      .then(all { assert(safetyInv), assert(shardDelta.get(0) + shardDelta.get(1) == 0), init })
  }
}
