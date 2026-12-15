// -*- mode: quint -*-
// Deep Mechanism-Level Specification (Unified Multi-Word Bitmap + Epoch Parker):
// True Multi-Word Runqueue Bitmap (>64 cores, zero `hi_` counter drift) +
// Single-Atomic `vm->work_parker_word` (`___conc_work_park_*` Dekker epoch+waiters)
// Directly Wired Into Idle Processor Parking & Sync/Resize Wakeup!
//
// Eliminates ALL 3 architectural gaps identified in adversarial concurrency audit:
//   1. Replaces single-word `runq_nonempty_mask_` + fragile `runq_nonempty_hi_`
//      counter with uniform multi-word bitmap `runq_nonempty_bits_[id / W]`.
//   2. Replaces O(N) `##vm-enqueue-epoch-sum` scan over per-processor slot 15
//      with O(1) single-word `vm->work_parker_word` (`[epoch | waiters]`).
//   3. Wires `___conc_work_park_prepare` / `___conc_work_park_commit` /
//      `___conc_work_notify_one` / `___conc_work_notify_all` directly into the
//      pure-idle processor wait path (zero global `vm` spinlock contention!).

module unified_parker_bitmap {
  // Representative multi-word processors:
  //   proc 0 -> word 0, bit 0
  //   proc 1 -> word 0, bit 1
  //   proc 64 -> word 1, bit 0  (crosses 64-bit word boundary!)
  pure val P0: int = 0
  pure val P1: int = 1
  pure val P64: int = 64
  pure val PROCS: Set[int] = Set(0, 1, 64)

  pure def wordIdx(p: int): int = if (p >= 64) 1 else 0
  pure def bitMask(p: int): int = if (p == 0 or p == 64) 1 else 2

  // Per-processor unpinned runnable queue depth & bit-active cache
  var unpinnedQ: int -> int
  var bitActive: int -> bool
  // Uniform multi-word bitmap (word 0 covers 0..63, word 1 covers 64..127)
  var bitmapWords: int -> Set[int]

  // Single-word Dekker work parker: vm->work_parker_word = [epoch | waiters]
  var parkerEpoch: int
  var parkerWaiters: int

  // Idle thief P1 state: 0=AWAKE, 1=PREPARED(waiters+=1, snap), 2=PARKED_SLEEPING
  pure val P1_AWAKE: int = 0
  pure val P1_PREPARED: int = 1
  pure val P1_PARKED: int = 2
  var p1State: int
  var p1SnapEpoch: int
  var p1WakeDelivered: bool

  // Global sync / resize / interrupt request targeting all processors
  var syncPending: bool

  // Fault witness latches
  var lostWakeupFault: bool
  var syncStallFault: bool
  var bitmapFalseNegativeFault: bool

  action init = all {
    unpinnedQ' = Map(0 -> 0, 1 -> 0, 64 -> 0),
    bitActive' = Map(0 -> false, 1 -> false, 64 -> false),
    bitmapWords' = Map(0 -> Set(), 1 -> Set()),
    parkerEpoch' = 0,
    parkerWaiters' = 0,
    p1State' = P1_AWAKE,
    p1SnapEpoch' = 0,
    p1WakeDelivered' = false,
    syncPending' = false,
    lostWakeupFault' = false,
    syncStallFault' = false,
    bitmapFalseNegativeFault' = false,
  }

  pure def anyPeerNonEmpty(uq: int -> int): bool =
    uq.get(P0) > 0 or uq.get(P64) > 0

  pure def bitmapHasPeer(bw: int -> Set[int]): bool =
    bw.get(0).contains(P0) or bw.get(1).contains(P64)

  // Producer on processor 0 or 64 enqueues unpinned task -> sets multi-word bitmap bit
  // -> calls ___conc_work_notify_one(&vm->work_parker_word) [SeqCst epoch+=1]
  action enqueueUnpinned(p: int): bool = all {
    p == P0 or p == P64,
    unpinnedQ.get(p) < 2,
    parkerEpoch < 6,
    unpinnedQ' = unpinnedQ.set(p, unpinnedQ.get(p) + 1),
    bitActive' = bitActive.set(p, true),
    bitmapWords' = bitmapWords.set(wordIdx(p), bitmapWords.get(wordIdx(p)).union(Set(p))),
    parkerEpoch' = parkerEpoch + 1,
    p1WakeDelivered' = (p1WakeDelivered or (parkerWaiters > 0)),
    parkerWaiters' = parkerWaiters,
    p1State' = p1State,
    p1SnapEpoch' = p1SnapEpoch,
    syncPending' = syncPending,
    lostWakeupFault' = lostWakeupFault,
    syncStallFault' = syncStallFault,
    bitmapFalseNegativeFault' = bitmapFalseNegativeFault,
  }

  // Local dequeue on processor 0 or 64 (lazy bitmap clear)
  action localDequeue(p: int): bool = all {
    p == P0 or p == P64,
    unpinnedQ.get(p) > 0,
    unpinnedQ' = unpinnedQ.set(p, unpinnedQ.get(p) - 1),
    bitActive' = bitActive,
    bitmapWords' = bitmapWords,
    parkerEpoch' = parkerEpoch,
    parkerWaiters' = parkerWaiters,
    p1State' = p1State,
    p1SnapEpoch' = p1SnapEpoch,
    p1WakeDelivered' = p1WakeDelivered,
    syncPending' = syncPending,
    lostWakeupFault' = lostWakeupFault,
    syncStallFault' = syncStallFault,
    bitmapFalseNegativeFault' = bitmapFalseNegativeFault,
  }

  // Lazy clear of multi-word bitmap bit ONLY when queue is empty under lock(p)
  action lazyClearBitmapBit(p: int): bool = all {
    p == P0 or p == P64,
    unpinnedQ.get(p) == 0,
    bitActive.get(p),
    bitActive' = bitActive.set(p, false),
    bitmapWords' = bitmapWords.set(wordIdx(p), bitmapWords.get(wordIdx(p)).exclude(Set(p))),
    unpinnedQ' = unpinnedQ,
    parkerEpoch' = parkerEpoch,
    parkerWaiters' = parkerWaiters,
    p1State' = p1State,
    p1SnapEpoch' = p1SnapEpoch,
    p1WakeDelivered' = p1WakeDelivered,
    syncPending' = syncPending,
    lostWakeupFault' = lostWakeupFault,
    syncStallFault' = syncStallFault,
    bitmapFalseNegativeFault' = bitmapFalseNegativeFault,
  }

  // Step A of hardened idle park: P1 calls ___conc_work_park_prepare BEFORE final scan!
  action p1ParkPrepare = all {
    p1State == P1_AWAKE,
    p1State' = P1_PREPARED,
    parkerWaiters' = parkerWaiters + 1,
    p1SnapEpoch' = parkerEpoch,
    p1WakeDelivered' = false,
    unpinnedQ' = unpinnedQ,
    bitActive' = bitActive,
    bitmapWords' = bitmapWords,
    parkerEpoch' = parkerEpoch,
    syncPending' = syncPending,
    lostWakeupFault' = lostWakeupFault,
    syncStallFault' = syncStallFault,
    bitmapFalseNegativeFault' = bitmapFalseNegativeFault,
  }

  // Step B1: P1 scans multi-word bitmap + syncPending, finds work or interrupt -> cancel park!
  action p1ScanFindsWorkOrSyncCancel = all {
    p1State == P1_PREPARED,
    bitmapHasPeer(bitmapWords) or syncPending or (parkerEpoch != p1SnapEpoch),
    p1State' = P1_AWAKE,
    parkerWaiters' = parkerWaiters - 1,
    p1WakeDelivered' = false,
    unpinnedQ' = unpinnedQ,
    bitActive' = bitActive,
    bitmapWords' = bitmapWords,
    parkerEpoch' = parkerEpoch,
    p1SnapEpoch' = p1SnapEpoch,
    syncPending' = syncPending,
    lostWakeupFault' = lostWakeupFault,
    syncStallFault' = syncStallFault,
    bitmapFalseNegativeFault' = bitmapFalseNegativeFault,
  }

  // Step B2: P1 confirmed multi-word bitmap empty & no syncPending -> calls
  // ___conc_work_park_commit(&vm->work_parker_word, snap): sleeps iff epoch == snap!
  action p1ParkCommitSafe = all {
    p1State == P1_PREPARED,
    not(bitmapHasPeer(bitmapWords)),
    not(syncPending),
    if (parkerEpoch == p1SnapEpoch and not(p1WakeDelivered)) all {
      p1State' = P1_PARKED,
      parkerWaiters' = parkerWaiters,
      bitmapFalseNegativeFault' = (bitmapFalseNegativeFault or anyPeerNonEmpty(unpinnedQ)),
    } else all {
      // Epoch advanced concurrently -> commit returns immediately without sleeping!
      p1State' = P1_AWAKE,
      parkerWaiters' = parkerWaiters - 1,
      bitmapFalseNegativeFault' = bitmapFalseNegativeFault,
    },
    unpinnedQ' = unpinnedQ,
    bitActive' = bitActive,
    bitmapWords' = bitmapWords,
    parkerEpoch' = parkerEpoch,
    p1SnapEpoch' = p1SnapEpoch,
    p1WakeDelivered' = p1WakeDelivered,
    syncPending' = syncPending,
    lostWakeupFault' = lostWakeupFault,
    syncStallFault' = syncStallFault,
  }

  // Parked P1 wakes upon futex wake (epoch advanced or wake delivered)
  action p1WakeUp = all {
    p1State == P1_PARKED,
    p1WakeDelivered or (parkerEpoch != p1SnapEpoch),
    p1State' = P1_AWAKE,
    parkerWaiters' = parkerWaiters - 1,
    p1WakeDelivered' = false,
    unpinnedQ' = unpinnedQ,
    bitActive' = bitActive,
    bitmapWords' = bitmapWords,
    parkerEpoch' = parkerEpoch,
    p1SnapEpoch' = p1SnapEpoch,
    syncPending' = syncPending,
    lostWakeupFault' = lostWakeupFault,
    syncStallFault' = syncStallFault,
    bitmapFalseNegativeFault' = bitmapFalseNegativeFault,
  }

  // Sync / GC / Resize raises interrupt AND calls ___conc_work_notify_all(&vm->work_parker_word)!
  action raiseSyncOrResizeSafe = all {
    not(syncPending),
    parkerEpoch < 6,
    syncPending' = true,
    parkerEpoch' = parkerEpoch + 1,
    p1WakeDelivered' = (p1WakeDelivered or (parkerWaiters > 0)),
    unpinnedQ' = unpinnedQ,
    bitActive' = bitActive,
    bitmapWords' = bitmapWords,
    parkerWaiters' = parkerWaiters,
    p1State' = p1State,
    p1SnapEpoch' = p1SnapEpoch,
    lostWakeupFault' = lostWakeupFault,
    syncStallFault' = syncStallFault,
    bitmapFalseNegativeFault' = bitmapFalseNegativeFault,
  }

  action clearSync = all {
    syncPending,
    p1State == P1_AWAKE,
    syncPending' = false,
    unpinnedQ' = unpinnedQ,
    bitActive' = bitActive,
    bitmapWords' = bitmapWords,
    parkerEpoch' = parkerEpoch,
    parkerWaiters' = parkerWaiters,
    p1State' = p1State,
    p1SnapEpoch' = p1SnapEpoch,
    p1WakeDelivered' = p1WakeDelivered,
    lostWakeupFault' = lostWakeupFault,
    syncStallFault' = syncStallFault,
    bitmapFalseNegativeFault' = bitmapFalseNegativeFault,
  }

  // --- Negative Mutants ---

  // Mutant 1: commit sleeps WITHOUT checking parkerEpoch == p1SnapEpoch (lost wakeup!)
  action badParkCommitSkipEpoch = all {
    p1State == P1_PREPARED,
    p1State' = P1_PARKED,
    lostWakeupFault' = (lostWakeupFault or (anyPeerNonEmpty(unpinnedQ) and not(p1WakeDelivered))),
    unpinnedQ' = unpinnedQ,
    bitActive' = bitActive,
    bitmapWords' = bitmapWords,
    parkerEpoch' = parkerEpoch,
    parkerWaiters' = parkerWaiters,
    p1SnapEpoch' = p1SnapEpoch,
    p1WakeDelivered' = p1WakeDelivered,
    syncPending' = syncPending,
    syncStallFault' = syncStallFault,
    bitmapFalseNegativeFault' = bitmapFalseNegativeFault,
  }

  // Mutant 2: sync/resize forgets ___conc_work_notify_all (parked idle core hangs GC!)
  action badSyncForgetNotifyAll = all {
    not(syncPending),
    syncPending' = true,
    syncStallFault' = (syncStallFault or (p1State == P1_PARKED and not(p1WakeDelivered))),
    unpinnedQ' = unpinnedQ,
    bitActive' = bitActive,
    bitmapWords' = bitmapWords,
    parkerEpoch' = parkerEpoch,
    parkerWaiters' = parkerWaiters,
    p1State' = p1State,
    p1SnapEpoch' = p1SnapEpoch,
    p1WakeDelivered' = p1WakeDelivered,
    lostWakeupFault' = lostWakeupFault,
    bitmapFalseNegativeFault' = bitmapFalseNegativeFault,
  }

  action step = any {
    enqueueUnpinned(P0),
    enqueueUnpinned(P64),
    localDequeue(P0),
    localDequeue(P64),
    lazyClearBitmapBit(P0),
    lazyClearBitmapBit(P64),
    p1ParkPrepare,
    p1ScanFindsWorkOrSyncCancel,
    p1ParkCommitSafe,
    p1WakeUp,
    raiseSyncOrResizeSafe,
    clearSync,
  }

  // Core Safety Invariants
  // 1. Multi-word bitmap zero false negatives (for BOTH word 0 proc 0 AND word 1 proc 64!)
  val inv_multiword_bitmap_no_false_negative: bool =
    (unpinnedQ.get(P0) > 0 implies (bitActive.get(P0) and bitmapWords.get(0).contains(P0))) and
    (unpinnedQ.get(P64) > 0 implies (bitActive.get(P64) and bitmapWords.get(1).contains(P64)))

  // 2. Zero lost wakeup: if P1 is parked while peer work exists, a wake/epoch advance MUST be present!
  val inv_no_lost_wakeup: bool =
    not(lostWakeupFault) and
    not(bitmapFalseNegativeFault) and
    ((p1State == P1_PARKED and anyPeerNonEmpty(unpinnedQ))
      implies (p1WakeDelivered or parkerEpoch != p1SnapEpoch))

  // 3. Zero GC/resize stall: if P1 is parked while syncPending, a wake/epoch advance MUST be present!
  val inv_no_sync_stall: bool =
    not(syncStallFault) and
    ((p1State == P1_PARKED and syncPending)
      implies (p1WakeDelivered or parkerEpoch != p1SnapEpoch))

  // 4. Waiter count exactness
  val inv_waiters_exact: bool =
    parkerWaiters == (if (p1State == P1_AWAKE) 0 else 1)

  val invAll: bool = all {
    inv_multiword_bitmap_no_false_negative,
    inv_no_lost_wakeup,
    inv_no_sync_stall,
    inv_waiters_exact,
  }

  run positiveProc64EnqueueWakesParkedP1Test =
    init
      .then(p1ParkPrepare)
      .then(p1ParkCommitSafe)
      .then(enqueueUnpinned(P64))
      .expect(invAll and p1WakeDelivered)
      .then(p1WakeUp)
      .expect(invAll and p1State == P1_AWAKE)

  run mutantSyncForgetNotifyRefutesTest =
    init
      .then(p1ParkPrepare)
      .then(p1ParkCommitSafe)
      .then(badSyncForgetNotifyAll)
      .expect(not(inv_no_sync_stall))
}
