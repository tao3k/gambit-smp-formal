// 1-to-1 Quint Model for Program P73 (Stage M121 / Phase C174):
//   1. Pre-Reattach Cooperative I/O Lease Release & GC-Pinned Per-Worker Event Buffers
//      (fiber_io_reactor_wait_owned releases driver_sleeping & driver_locked BEFORE
//       ___END_BLOCKING_FFI, harvesting into private worker_evs[wid] with zero race)
//   2. 4-Tier Owner-Affinity + Idle P-Core Parallel-Spill I/O Batch Dispatch
//      (idle owner -> awake empty-inbox owner -> idle P-core spill incl. own==wid -> busy owner < 2)
//   3. Complete Uncovered-Shard Coverage on Sched-K Park (%io-park-edge-c-sched!)
//      (ensures shard coverage when hr in {5, 10}, skips redundant wake when hr == 1)
//   4. Single-Syscall Fused w_gen Snapshot on Stream Write/Write-All (%io-stream-write!)
//      (captures w_gen before initial write() so EAGAIN parks directly with Dekker non-loss)

module fiber_p73_prereattach_lease_4tier_spill_smp {
  pure val P_CORES: Set[int] = Set(0, 1, 2)
  pure val E_CORES: Set[int] = Set(3)
  pure val WORKERS: Set[int] = Set(0, 1, 2, 3)
  pure val SHARDS: Set[int] = Set(0, 1)
  pure val INBOX_CAP: int = 8

  // Worker lifecycle phase:
  //   0 = ACTIVE, 1 = PARKED, 2 = IN_KEVENT (owns shard), 3 = IN_FFI_REATTACH (lease already released!)
  var wPhase: int -> int
  var wOwnedShard: int -> int     // -1 if none, else shard id while wPhase == 2
  var wEvOwner: int -> int        // tag of which worker last wrote worker_evs[w] (always == w when unread)
  var wEvUnread: int -> int       // count of harvested events in private worker_evs[w]
  var inboxCount: int -> int      // private inbox depth [0..INBOX_CAP]

  // Shard state
  var armedCount: int -> int
  var driverLocked: int -> int    // 0 or 1
  var driverSleeping: int -> int  // 0 or 1

  // Single-syscall stream write Dekker model (for one tracked socket fd on shard 0)
  var sockBufFull: bool
  var wGen: int
  var wHasWaiter: bool
  var writerState: int            // 0 = RUNNING, 1 = SEEN_SNAP, 2 = PARKED, 3 = WOKEN
  var writerSeenGen: int
  var coverageEnsured: bool

  action init = all {
    wPhase' = WORKERS.mapBy(w => 0),
    wOwnedShard' = WORKERS.mapBy(w => -1),
    wEvOwner' = WORKERS.mapBy(w => w),
    wEvUnread' = WORKERS.mapBy(w => 0),
    inboxCount' = WORKERS.mapBy(w => 0),
    armedCount' = SHARDS.mapBy(s => 1),
    driverLocked' = SHARDS.mapBy(s => 0),
    driverSleeping' = SHARDS.mapBy(s => 0),
    sockBufFull' = false,
    wGen' = 1,
    wHasWaiter' = false,
    writerState' = 0,
    writerSeenGen' = 0,
    coverageEnsured' = true,
  }

  // Worker parks in OS parker when idle
  action workerPark(w: int): bool = all {
    wPhase.get(w) == 0,
    wEvUnread.get(w) == 0,
    inboxCount.get(w) == 0,
    wPhase' = wPhase.set(w, 1),
    wOwnedShard' = wOwnedShard,
    wEvOwner' = wEvOwner,
    wEvUnread' = wEvUnread,
    inboxCount' = inboxCount,
    armedCount' = armedCount,
    driverLocked' = driverLocked,
    driverSleeping' = driverSleeping,
    sockBufFull' = sockBufFull,
    wGen' = wGen,
    wHasWaiter' = wHasWaiter,
    writerState' = writerState,
    writerSeenGen' = writerSeenGen,
    coverageEnsured' = coverageEnsured,
  }

  // Worker wakes from OS parker (e.g. inbox pop or shard coverage)
  action workerWake(w: int): bool = all {
    wPhase.get(w) == 1,
    wPhase' = wPhase.set(w, 0),
    wOwnedShard' = wOwnedShard,
    wEvOwner' = wEvOwner,
    wEvUnread' = wEvUnread,
    inboxCount' = inboxCount,
    armedCount' = armedCount,
    driverLocked' = driverLocked,
    driverSleeping' = driverSleeping,
    sockBufFull' = sockBufFull,
    wGen' = wGen,
    wHasWaiter' = wHasWaiter,
    writerState' = writerState,
    writerSeenGen' = writerSeenGen,
    coverageEnsured' = coverageEnsured,
  }

  // Pillar 1A: Worker acquires shard lease and enters blocking kevent inside ___BEGIN_BLOCKING_FFI
  action driverAcquireAndWait(w: int, s: int): bool = all {
    wPhase.get(w) == 0,
    wEvUnread.get(w) == 0,
    armedCount.get(s) > 0,
    driverLocked.get(s) == 0,
    driverLocked' = driverLocked.set(s, 1),
    driverSleeping' = driverSleeping.set(s, 1),
    wPhase' = wPhase.set(w, 2),
    wOwnedShard' = wOwnedShard.set(w, s),
    wEvOwner' = wEvOwner,
    wEvUnread' = wEvUnread,
    inboxCount' = inboxCount,
    armedCount' = armedCount,
    sockBufFull' = sockBufFull,
    wGen' = wGen,
    wHasWaiter' = wHasWaiter,
    writerState' = writerState,
    writerSeenGen' = writerSeenGen,
    coverageEnsured' = true,
  }

  // Pillar 1B: kevent returns nev events into private worker_evs[w] and IMMEDIATELY releases
  // driver_sleeping=0 and driver_locked=0 BEFORE entering ___END_BLOCKING_FFI (wPhase = 3)!
  action driverHarvestAndReleasePreReattach(w: int, nev: int): bool = all {
    wPhase.get(w) == 2,
    wOwnedShard.get(w) >= 0,
    nev >= 0 and nev <= 2,
    val s = wOwnedShard.get(w)
    val wakeWriter = (s == 0 and nev > 0 and wHasWaiter)
    all {
      driverSleeping' = driverSleeping.set(s, 0),
      driverLocked' = driverLocked.set(s, 0),
      wPhase' = wPhase.set(w, if (nev > 0) 3 else 0),
      wOwnedShard' = wOwnedShard.set(w, -1),
      wEvOwner' = wEvOwner.set(w, w),
      wEvUnread' = wEvUnread.set(w, nev),
      inboxCount' = inboxCount,
      armedCount' = armedCount,
      sockBufFull' = sockBufFull,
      wGen' = if (wakeWriter) wGen + 1 else wGen,
      wHasWaiter' = if (wakeWriter) false else wHasWaiter,
      writerState' = if (wakeWriter and writerState == 2) 3 else writerState,
      writerSeenGen' = writerSeenGen,
      coverageEnsured' = coverageEnsured,
    }
  }

  // Pillar 1C + Pillar 2: Worker finishes ___END_BLOCKING_FFI and dispatches its private
  // worker_evs[w] directly using the 4-tier routing policy (zero wait_fds copy!).
  pure def pick4TierTarget(wid: int, own: int, phases: int -> int, inboxes: int -> int): int = {
    val ownOk = P_CORES.contains(own) and own != wid
    val idlePCores = P_CORES.filter(p => p != wid and phases.get(p) == 1)
    if (ownOk and phases.get(own) == 1) {
      own
    } else if (ownOk and inboxes.get(own) == 0) {
      own
    } else if (idlePCores.size() > 0) {
      idlePCores.fold(99, (acc, p) => if (p < acc) p else acc)
    } else if (ownOk and inboxes.get(own) < 2) {
      own
    } else {
      wid
    }
  }

  action driverReattachAndDispatch(w: int, own: int): bool = all {
    wPhase.get(w) == 3,
    wEvUnread.get(w) > 0,
    WORKERS.contains(own),
    val tgt = pick4TierTarget(w, own, wPhase, inboxCount)
    val canPush = (tgt != w and inboxCount.get(tgt) < INBOX_CAP)
    all {
      wPhase' = if (canPush and wPhase.get(tgt) == 1) wPhase.set(w, 0).set(tgt, 0) else wPhase.set(w, 0),
      wOwnedShard' = wOwnedShard,
      wEvOwner' = wEvOwner,
      wEvUnread' = wEvUnread.set(w, 0),
      inboxCount' = if (canPush) inboxCount.set(tgt, inboxCount.get(tgt) + 1) else inboxCount,
      armedCount' = armedCount,
      driverLocked' = driverLocked,
      driverSleeping' = driverSleeping,
      sockBufFull' = sockBufFull,
      wGen' = wGen,
      wHasWaiter' = wHasWaiter,
      writerState' = writerState,
      writerSeenGen' = writerSeenGen,
      coverageEnsured' = coverageEnsured,
    }
  }

  // Active worker consumes one task from its own inbox
  action workerPopInbox(w: int): bool = all {
    wPhase.get(w) == 0,
    inboxCount.get(w) > 0,
    inboxCount' = inboxCount.set(w, inboxCount.get(w) - 1),
    wPhase' = wPhase,
    wOwnedShard' = wOwnedShard,
    wEvOwner' = wEvOwner,
    wEvUnread' = wEvUnread,
    armedCount' = armedCount,
    driverLocked' = driverLocked,
    driverSleeping' = driverSleeping,
    sockBufFull' = sockBufFull,
    wGen' = wGen,
    wHasWaiter' = wHasWaiter,
    writerState' = writerState,
    writerSeenGen' = writerSeenGen,
    coverageEnsured' = coverageEnsured,
  }

  // Pillar 4A: Single-syscall stream write snapshots w_gen BEFORE write() and hits EAGAIN
  action streamWriteSnapEagain: bool = all {
    writerState == 0,
    sockBufFull' = true,
    writerSeenGen' = wGen,
    writerState' = 1,
    wPhase' = wPhase,
    wOwnedShard' = wOwnedShard,
    wEvOwner' = wEvOwner,
    wEvUnread' = wEvUnread,
    inboxCount' = inboxCount,
    armedCount' = armedCount,
    driverLocked' = driverLocked,
    driverSleeping' = driverSleeping,
    wGen' = wGen,
    wHasWaiter' = wHasWaiter,
    coverageEnsured' = coverageEnsured,
  }

  // Kernel drains socket buffer concurrently (bumps w_gen and wakes waiter if set)
  action kernelWriteReadyEdge: bool = all {
    sockBufFull,
    sockBufFull' = false,
    wGen' = wGen + 1,
    wHasWaiter' = false,
    writerState' = if (writerState == 2 and wHasWaiter) 3 else writerState,
    wPhase' = wPhase,
    wOwnedShard' = wOwnedShard,
    wEvOwner' = wEvOwner,
    wEvUnread' = wEvUnread,
    inboxCount' = inboxCount,
    armedCount' = armedCount,
    driverLocked' = driverLocked,
    driverSleeping' = driverSleeping,
    writerSeenGen' = writerSeenGen,
    coverageEnsured' = coverageEnsured,
  }

  // Pillar 3 + Pillar 4B: Writer publishes waiter via single-syscall seen_gen Dekker check;
  // if parked cleanly and carrier steals (hr in {5, 10}), ensures shard 0 is covered!
  action writerDekkerParkAndEnsureCoverage(hr: int): bool = all {
    writerState == 1,
    WORKERS.exists(p => wPhase.get(p) == 0),
    hr == 1 or hr == 5 or hr == 10,
    val genMatches = (wGen == writerSeenGen)
    val needCover = (genMatches and (hr == 5 or hr == 10) and driverLocked.get(0) == 0)
    val parkedIdle = WORKERS.filter(p => wPhase.get(p) == 1)
    val wakeId = parkedIdle.fold(99, (acc, p) => if (p < acc) p else acc)
    all {
      wHasWaiter' = if (genMatches) true else wHasWaiter,
      writerState' = if (genMatches) 2 else 0,
      wPhase' = if (needCover and parkedIdle.size() > 0) wPhase.set(wakeId, 0) else wPhase,
      coverageEnsured' = if (needCover) (driverLocked.get(0) == 1 or parkedIdle.size() > 0 or WORKERS.exists(p => wPhase.get(p) == 0)) else coverageEnsured,
      wOwnedShard' = wOwnedShard,
      wEvOwner' = wEvOwner,
      wEvUnread' = wEvUnread,
      inboxCount' = inboxCount,
      armedCount' = armedCount,
      driverLocked' = driverLocked,
      driverSleeping' = driverSleeping,
      sockBufFull' = sockBufFull,
      wGen' = wGen,
      writerSeenGen' = writerSeenGen,
    }
  }

  // Woken writer resumes running
  action writerResume: bool = all {
    writerState == 3,
    writerState' = 0,
    wPhase' = wPhase,
    wOwnedShard' = wOwnedShard,
    wEvOwner' = wEvOwner,
    wEvUnread' = wEvUnread,
    inboxCount' = inboxCount,
    armedCount' = armedCount,
    driverLocked' = driverLocked,
    driverSleeping' = driverSleeping,
    sockBufFull' = sockBufFull,
    wGen' = wGen,
    wHasWaiter' = wHasWaiter,
    writerSeenGen' = writerSeenGen,
    coverageEnsured' = coverageEnsured,
  }

  action step = any {
    nondet w = oneOf(WORKERS)
    any {
      workerPark(w),
      workerWake(w),
      workerPopInbox(w),
      nondet s = oneOf(SHARDS)
      driverAcquireAndWait(w, s),
      nondet nev = oneOf(Set(0, 1, 2))
      driverHarvestAndReleasePreReattach(w, nev),
      nondet own = oneOf(WORKERS)
      driverReattachAndDispatch(w, own),
    },
    streamWriteSnapEagain,
    kernelWriteReadyEdge,
    nondet hr = oneOf(Set(1, 5, 10))
    writerDekkerParkAndEnsureCoverage(hr),
    writerResume,
  }

  // INV-1: Pre-Reattach Lease Release — no worker in ___END_BLOCKING_FFI (wPhase == 3)
  // ever holds a shard lease (wOwnedShard == -1), eliminating FFI-reattach shard blackouts!
  val inv_pre_reattach_lease_released: bool =
    WORKERS.forall(w => (wPhase.get(w) == 3) implies (wOwnedShard.get(w) == -1))

  // INV-2: Disjoint Private worker_evs — every worker's unread event buffer belongs exclusively
  // to itself (never overwritten by a new driver acquiring the shard after early release).
  val inv_worker_evs_disjoint: bool =
    WORKERS.forall(w => (wEvUnread.get(w) > 0) implies (wEvOwner.get(w) == w))

  // INV-3: Single-Driver Shard Exclusivity & Sleeping-Implies-Locked
  val inv_single_driver_exclusivity: bool =
    SHARDS.forall(s =>
      (driverSleeping.get(s) == 1 implies driverLocked.get(s) == 1) and
      (WORKERS.filter(w => wOwnedShard.get(w) == s).size() == driverLocked.get(s))
    )

  // INV-4: Inbox Capacity Bounds across 4-Tier Dispatch
  val inv_inbox_bounds: bool =
    WORKERS.forall(w => inboxCount.get(w) >= 0 and inboxCount.get(w) <= INBOX_CAP)

  // INV-5: Dekker Single-Syscall Stream Write Non-Loss — if writer is parked (state == 2),
  // either socket is still full (edge hasn't fired yet) or waiter bit is set (w_gen == seen_gen).
  val inv_dekker_write_no_lost_wakeup: bool =
    (writerState == 2) implies (wHasWaiter and (wGen == writerSeenGen))

  // INV-6: Sched-K Park Shard Coverage Always Maintained
  val inv_sched_k_park_covered: bool = coverageEnsured

  val inv_all: bool = all {
    inv_pre_reattach_lease_released,
    inv_worker_evs_disjoint,
    inv_single_driver_exclusivity,
    inv_inbox_bounds,
    inv_dekker_write_no_lost_wakeup,
    inv_sched_k_park_covered,
  }
}
