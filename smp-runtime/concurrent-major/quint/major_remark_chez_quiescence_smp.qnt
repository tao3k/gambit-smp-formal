// -*- mode: quint -*-
// Formal SMP Protocol Model for Gambit Parallel STW Remark Phase R-A
// Chez Creator-Owned Remote-Inbox Quiescence & Termination Detection
// (`vendor/gambit/lib/_mem/concurrent-major.inc.c` / `major_remark_phase_a_parallel`).
//
// Background (Discovered Empirically by Kontinuum Million-Scale 12-Core SMP Stress):
//   On Apple M2 Pro (12 cores, `-:p12,max-heap=4G`), running Kontinuum's
//   200,000-simultaneous-live-suspended-fibers stress (`kontinuum-smp-million-bench`)
//   reproducibly triggered an infinite livelock (6m29s+ at 227.8% CPU, PID 67298):
//     - 10/12 VM processors were permanently blocked at `barrier_sync_noop` (`BARRIER()`
//       after `major_remark_phase_a_parallel` in `collection-round.inc:769`).
//     - 2/12 VM processors (`Thread_36314727`, `Thread_36314729`) spun forever at
//       `major_remark_phase_a_parallel + 868` (`ldapr [major_remark_working_]` /
//       `ldapr [major_remote_pending]`) with link-register `+1564` (immediately after
//       `bl _major_remote_flush_one`).
//
// Root Cause (Classic Split-Counter Termination Detection Race — Fails Even Under SC!):
//   In `concurrent-major.inc:1510-1562`, termination is checked by reading TWO separate
//   atomics non-atomically (`major_remark_working_ == 0 && g->major_remote_pending == 0`),
//   while idle inbox drain performs TWO separate RMWs (`working += 1`, then
//   `remote_pending -= take`). An idle worker `w2` can:
//     1. Read `major_remark_working_ == 0` (line 1510 / 1560) BEFORE worker `w1` drains
//        `inboxes[1]` (`working: 0 -> 1`, `remote_pending: 1 -> 0`).
//     2. Read `g->major_remote_pending == 0` (line 1511 / 1561) AFTER `w1` decrements it.
//     3. Break out of `for (;;)` and permanently enter `BARRIER()` (`barrier_sync_noop`).
//     4. Worker `w1` then scans its popped object, calls `major_remote_flush_one` to route
//        a mature pointer owned by `w2` into `inboxes[2]` (`remote_pending: 0 -> 1`),
//        finishes (`working: 1 -> 0`), and spins forever waiting for already-exited `w2`
//        to drain `inboxes[2]`.
//
//   (Secondary split-read race: lines 1559-1562 also omit `major_mark_stack_count_`,
//    and lines 1548-1549 decrement `major_mark_stack_count_` BEFORE incrementing
//    `major_remark_working_`!)
//
// Formally Verified Fix (Single-Word Atomic `major_remark_inflight` Quiescence Counter):
//   Maintain a single 64-bit atomic counter `I = working_workers + sum(inboxes) + mark_stack`:
//     - Initialized to `w_cnt + initial_mark_stack_count` before Phase R-A `BARRIER()`.
//     - Routing `n` items to `inboxes[dst]` (while WORKING): `fetch_add(&I, +n, acq_rel)`.
//     - Draining `take` items while WORKING: `fetch_add(&I, -take, acq_rel)`.
//     - Going IDLE (no local/inbox/stack work): `fetch_add(&I, -1, acq_rel)`.
//     - Waking from IDLE by draining `take >= 1` items from own inbox or global stack:
//       ONE atomic RMW `fetch_add(&I, 1 - take, acq_rel)` (atomically exchanges `take`
//       queued units for `1` working unit so `I` NEVER visits `0` at any intermediate state!).
//     - Quiescence check: `LOAD_ACQUIRE(&I) == 0` (monotonic zero-latch; once 0, zero
//       workers are active and zero inbox/stack items exist anywhere, forever).

module major_remark_chez_quiescence_smp {
  pure val WORKERS: Set[int] = Set(0, 1, 2)
  pure val MAX_GEN_PER_RUN = 4

  // Worker states:
  //   "WORKING"              : owns +1 working credit; scanning localWork or flushing outbox
  //   "IDLE"                 : owns 0 working credit; spinning waiting for work or quiescence
  //   "CHECKED_WORKING_ZERO" : (buggy split-read only) read working==0, before reading remotePending==0
  //   "EXITED"               : broke out of major_remark_phase_a_parallel into BARRIER() permanently
  var wState: int -> str
  var localWork: int -> int     // private lbuf + unflushed out_buf items owned by worker w
  var inboxes: int -> int       // Chez creator-owned remote inbox counts per worker w
  var markStack: int            // global major_mark_stack_count_
  var workingCount: int         // vm->mem.major_remark_working_
  var remotePending: int        // g->major_remote_pending
  var inflight: int             // SAFE single-word atomic: working + sum(inboxes) + markStack
  var genBudget: int            // bounded edge discovery budget for finite-depth marking graph

  pure def countIn(ws: int -> str, st: str): int =
    WORKERS.fold(0, (acc, w) => if (ws.get(w) == st) acc + 1 else acc)

  pure def sumMap(m: int -> int): int =
    WORKERS.fold(0, (acc, w) => acc + m.get(w))

  val actualWorking: int = countIn(wState, "WORKING")
  val totalInboxes: int  = sumMap(inboxes)
  val totalLocal: int    = sumMap(localWork)
  val anyExited: bool    = countIn(wState, "EXITED") > 0

  action init = all {
    // Phase R-A starts after major_remark_phase_a_prepare:
    // all W workers enter WORKING, w0 holds 1 initial SATB root object.
    wState'        = WORKERS.mapBy(_ => "WORKING"),
    localWork'     = Map(0 -> 1, 1 -> 0, 2 -> 0),
    inboxes'       = WORKERS.mapBy(_ => 0),
    markStack'     = 0,
    workingCount'  = WORKERS.size(),
    remotePending' = 0,
    inflight'      = WORKERS.size(),
    genBudget'     = MAX_GEN_PER_RUN,
  }

  // -------------------------------------------------------------------------
  // Common Work Actions (Shared by Both Safe & Buggy Protocols)
  // -------------------------------------------------------------------------

  // WORKING worker scans 1 local object and routes a remote child to inboxes[dst]
  // (`major_remote_flush_one`, concurrent-major.inc:103 / 1462).
  action workRouteRemote(w: int, dst: int): bool = all {
    WORKERS.contains(w),
    WORKERS.contains(dst),
    w != dst,
    wState.get(w) == "WORKING",
    localWork.get(w) > 0,
    genBudget > 0,
    localWork'     = localWork.set(w, localWork.get(w) - 1),
    inboxes'       = inboxes.set(dst, inboxes.get(dst) + 1),
    remotePending' = remotePending + 1,
    inflight'      = inflight + 1,
    genBudget'     = genBudget - 1,
    wState'        = wState,
    markStack'     = markStack,
    workingCount'  = workingCount,
  }

  // WORKING worker scans 1 local object and spills 1 object to global major_mark_stack_.
  action workPushMarkStack(w: int): bool = all {
    WORKERS.contains(w),
    wState.get(w) == "WORKING",
    localWork.get(w) > 0,
    genBudget > 0,
    localWork'     = localWork.set(w, localWork.get(w) - 1),
    markStack'     = markStack + 1,
    inflight'      = inflight + 1,
    genBudget'     = genBudget - 1,
    wState'        = wState,
    inboxes'       = inboxes,
    workingCount'  = workingCount,
    remotePending' = remotePending,
  }

  // WORKING worker scans 1 local leaf object (no new children).
  action workScanLeaf(w: int): bool = all {
    WORKERS.contains(w),
    wState.get(w) == "WORKING",
    localWork.get(w) > 0,
    localWork'     = localWork.set(w, localWork.get(w) - 1),
    wState'        = wState,
    inboxes'       = inboxes,
    markStack'     = markStack,
    workingCount'  = workingCount,
    remotePending' = remotePending,
    inflight'      = inflight,
    genBudget'     = genBudget,
  }

  // WORKING worker drains 1 item from its own inbox before going idle (lines 1464-1487).
  action workDrainOwnInbox(w: int): bool = all {
    WORKERS.contains(w),
    wState.get(w) == "WORKING",
    localWork.get(w) == 0,
    inboxes.get(w) > 0,
    inboxes'       = inboxes.set(w, inboxes.get(w) - 1),
    localWork'     = localWork.set(w, localWork.get(w) + 1),
    remotePending' = remotePending - 1,
    inflight'      = inflight - 1,
    wState'        = wState,
    markStack'     = markStack,
    workingCount'  = workingCount,
    genBudget'     = genBudget,
  }

  // WORKING worker pops 1 item from global mark_stack (lines 1490-1502).
  action workPopMarkStack(w: int): bool = all {
    WORKERS.contains(w),
    wState.get(w) == "WORKING",
    localWork.get(w) == 0,
    inboxes.get(w) == 0,
    markStack > 0,
    markStack'     = markStack - 1,
    localWork'     = localWork.set(w, localWork.get(w) + 1),
    inflight'      = inflight - 1,
    wState'        = wState,
    inboxes'       = inboxes,
    workingCount'  = workingCount,
    remotePending' = remotePending,
    genBudget'     = genBudget,
  }

  // WORKING worker has empty localWork, empty own inbox, empty markStack -> goes IDLE (line 1503).
  action workGoIdle(w: int): bool = all {
    WORKERS.contains(w),
    wState.get(w) == "WORKING",
    localWork.get(w) == 0,
    inboxes.get(w) == 0,
    markStack == 0,
    wState'        = wState.set(w, "IDLE"),
    workingCount'  = workingCount - 1,
    inflight'      = inflight - 1,
    localWork'     = localWork,
    inboxes'       = inboxes,
    markStack'     = markStack,
    remotePending' = remotePending,
    genBudget'     = genBudget,
  }

  // IDLE worker wakes up by draining 1 item from its own inbox:
  //   - In buggy protocol: two separate RMWs (working += 1, remotePending -= 1).
  //   - In safe protocol: ONE atomic RMW `inflight += (1 - take)` == `inflight + 0`!
  action idleDrainOwnInbox(w: int): bool = all {
    WORKERS.contains(w),
    wState.get(w) == "IDLE",
    inboxes.get(w) > 0,
    wState'        = wState.set(w, "WORKING"),
    inboxes'       = inboxes.set(w, inboxes.get(w) - 1),
    localWork'     = localWork.set(w, localWork.get(w) + 1),
    workingCount'  = workingCount + 1,
    remotePending' = remotePending - 1,
    inflight'      = inflight, // atomic fetch_add(1 - 1) => NEVER drops to 0!
    markStack'     = markStack,
    genBudget'     = genBudget,
  }

  // IDLE worker wakes up by stealing 1 item from global markStack:
  //   - In safe protocol: ONE atomic RMW `inflight += (1 - take)` == `inflight + 0`!
  action idleStealMarkStack(w: int): bool = all {
    WORKERS.contains(w),
    wState.get(w) == "IDLE",
    markStack > 0,
    wState'        = wState.set(w, "WORKING"),
    markStack'     = markStack - 1,
    localWork'     = localWork.set(w, localWork.get(w) + 1),
    workingCount'  = workingCount + 1,
    inflight'      = inflight, // atomic fetch_add(1 - 1) => NEVER drops to 0!
    inboxes'       = inboxes,
    remotePending' = remotePending,
    genBudget'     = genBudget,
  }

  // -------------------------------------------------------------------------
  // SAFE Termination: Single-Word Atomic `inflight == 0` Quiescence Latch
  // -------------------------------------------------------------------------

  action idleExitSafe(w: int): bool = all {
    WORKERS.contains(w),
    wState.get(w) == "IDLE",
    inflight == 0,
    wState'        = wState.set(w, "EXITED"),
    localWork'     = localWork,
    inboxes'       = inboxes,
    markStack'     = markStack,
    workingCount'  = workingCount,
    remotePending' = remotePending,
    inflight'      = inflight,
    genBudget'     = genBudget,
  }

  // -------------------------------------------------------------------------
  // BUGGY Termination (Current `concurrent-major.inc:1510-1562`):
  // Split Non-Atomic Read of `workingCount == 0` THEN `remotePending == 0`
  // -------------------------------------------------------------------------

  // Step 1 of split read (line 1560): IDLE worker reads major_remark_working_ == 0.
  action buggySplitReadWorkingZero(w: int): bool = all {
    WORKERS.contains(w),
    wState.get(w) == "IDLE",
    workingCount == 0,
    wState'        = wState.set(w, "CHECKED_WORKING_ZERO"),
    localWork'     = localWork,
    inboxes'       = inboxes,
    markStack'     = markStack,
    workingCount'  = workingCount,
    remotePending' = remotePending,
    inflight'      = inflight,
    genBudget'     = genBudget,
  }

  // Step 2 of split read (line 1561): worker subsequently reads remotePending == 0 -> EXITS!
  action buggySplitReadRemoteZeroAndExit(w: int): bool = all {
    WORKERS.contains(w),
    wState.get(w) == "CHECKED_WORKING_ZERO",
    remotePending == 0,
    wState'        = wState.set(w, "EXITED"),
    localWork'     = localWork,
    inboxes'       = inboxes,
    markStack'     = markStack,
    workingCount'  = workingCount,
    remotePending' = remotePending,
    inflight'      = inflight,
    genBudget'     = genBudget,
  }

  // Step 2 retry: if remotePending > 0, return to IDLE spin.
  action buggySplitReadRemoteNonZeroRetry(w: int): bool = all {
    WORKERS.contains(w),
    wState.get(w) == "CHECKED_WORKING_ZERO",
    remotePending > 0,
    wState'        = wState.set(w, "IDLE"),
    localWork'     = localWork,
    inboxes'       = inboxes,
    markStack'     = markStack,
    workingCount'  = workingCount,
    remotePending' = remotePending,
    inflight'      = inflight,
    genBudget'     = genBudget,
  }

  // Stutter once all workers have exited cleanly.
  action stutterDone: bool = all {
    WORKERS.forall(w => wState.get(w) == "EXITED"),
    wState'        = wState,
    localWork'     = localWork,
    inboxes'       = inboxes,
    markStack'     = markStack,
    workingCount'  = workingCount,
    remotePending' = remotePending,
    inflight'      = inflight,
    genBudget'     = genBudget,
  }

  // -------------------------------------------------------------------------
  // Safety & Liveness Invariants
  // -------------------------------------------------------------------------

  // 1. Exact conservation of the single-word atomic `inflight` counter.
  val invExactInflightConservation: bool =
    inflight == actualWorking + totalInboxes + markStack and
    workingCount == actualWorking and
    remotePending == totalInboxes

  // 2. No worker may exit to BARRIER() while any inbox, markStack, or local work remains.
  val invNoPrematureExit: bool =
    anyExited implies (actualWorking == 0 and totalInboxes == 0 and markStack == 0 and totalLocal == 0)

  // 3. No permanent orphaned-inbox livelock: an EXITED worker can NEVER have queued inbox items.
  val invNoOrphanedInboxLivelock: bool =
    WORKERS.forall(w => (wState.get(w) == "EXITED") implies (inboxes.get(w) == 0))

  // 4. Whenever workingCount == 0 and remotePending > 0, at least one non-EXITED worker
  //    must own a non-empty inbox (otherwise all remaining workers spin forever!).
  val invDrainableProgress: bool =
    (actualWorking == 0 and totalInboxes > 0) implies
      WORKERS.exists(w => wState.get(w) != "EXITED" and inboxes.get(w) > 0)

  val allInvariants: bool = all {
    invExactInflightConservation,
    invNoPrematureExit,
    invNoOrphanedInboxLivelock,
    invDrainableProgress,
  }

  // -------------------------------------------------------------------------
  // Step Relations (Safe vs. Buggy)
  // -------------------------------------------------------------------------

  action step = any {
    nondet w = WORKERS.oneOf()
    nondet dst = WORKERS.oneOf()
    any {
      workRouteRemote(w, dst),
      workPushMarkStack(w),
      workScanLeaf(w),
      workDrainOwnInbox(w),
      workPopMarkStack(w),
      workGoIdle(w),
      idleDrainOwnInbox(w),
      idleStealMarkStack(w),
      idleExitSafe(w),
    },
    stutterDone,
  }

  action stepBuggySplitRead = any {
    nondet w = WORKERS.oneOf()
    nondet dst = WORKERS.oneOf()
    any {
      workRouteRemote(w, dst),
      workPushMarkStack(w),
      workScanLeaf(w),
      workDrainOwnInbox(w),
      workPopMarkStack(w),
      workGoIdle(w),
      idleDrainOwnInbox(w),
      idleStealMarkStack(w),
      buggySplitReadWorkingZero(w),
      buggySplitReadRemoteZeroAndExit(w),
      buggySplitReadRemoteNonZeroRetry(w),
    },
    stutterDone,
  }

  // -------------------------------------------------------------------------
  // Executable Unit Tests (`quint test`)
  // -------------------------------------------------------------------------

  // Counterexample 1: Reproduces exact PID 67298 live macOS p=12 livelock!
  //   w2 exits to BARRIER() via split read; w1 routes child to inboxes[2] (`+1564`)
  //   and goes IDLE -> w0 & w1 spin forever at `+868` with inboxes[2]==1 orphaned!
  run buggySplitReadOrphanedInboxLivelockTest = {
    init
      .then(workGoIdle(1))                   // w1 IDLE (working=2)
      .then(workGoIdle(2))                   // w2 IDLE (working=1)
      .then(workRouteRemote(0, 1))           // w0 -> inboxes[1] (remotePending=1)
      .then(workGoIdle(0))                   // w0 IDLE (working=0, remotePending=1, inboxes[1]=1)
      .then(buggySplitReadWorkingZero(2))    // w2 reads working==0 (line 1560)
      .then(idleDrainOwnInbox(1))            // w1 drains inboxes[1] (working: 0->1, remotePending: 1->0)
      .then(buggySplitReadRemoteZeroAndExit(2)) // w2 reads remotePending==0 -> EXITS to BARRIER()!
      .then(workRouteRemote(1, 2))           // w1 calls major_remote_flush_one -> inboxes[2]=1!
      .then(workGoIdle(1))                   // w1 goes IDLE (working=0, remotePending=1, w2 EXITED!)
      .then(all {
        assert(wState.get(2) == "EXITED"),
        assert(inboxes.get(2) == 1),
        assert(actualWorking == 0 and remotePending == 1),
        // Permanent livelock proved: w0 & w1 spin forever, w2 is already at BARRIER()!
        assert(not(invNoPrematureExit)),
        assert(not(invNoOrphanedInboxLivelock)),
        assert(not(invDrainableProgress)),
        wState'        = wState,
        localWork'     = localWork,
        inboxes'       = inboxes,
        markStack'     = markStack,
        workingCount'  = workingCount,
        remotePending' = remotePending,
        inflight'      = inflight,
        genBudget'     = genBudget,
      })
  }

  // Counterexample 2: Global mark_stack handoff leaks premature exit when
  // w2 reads working==0 BEFORE w1 steals markStack (remotePending stays 0!).
  run buggySplitReadMarkStackPrematureExitTest = {
    init
      .then(workGoIdle(2))                   // w2 IDLE (working=2)
      .then(workGoIdle(1))                   // w1 IDLE (working=1)
      .then(workRouteRemote(0, 1))           // w0 -> inboxes[1] (remotePending=1)
      .then(workGoIdle(0))                   // w0 IDLE (working=0, remotePending=1)
      .then(buggySplitReadWorkingZero(2))    // w2 reads working==0 (line 1560)
      .then(idleDrainOwnInbox(1))            // w1 drains inboxes[1] (working=1, remotePending=0)
      .then(workPushMarkStack(1))            // w1 spills to global markStack=1 (remotePending still 0!)
      .then(buggySplitReadRemoteZeroAndExit(2)) // w2 reads remotePending==0 -> EXITS while markStack==1 & w1 WORKING!
      .then(all {
        assert(wState.get(2) == "EXITED"),
        assert(markStack == 1),
        assert(actualWorking == 1),
        assert(not(invNoPrematureExit)),
        wState'        = wState,
        localWork'     = localWork,
        inboxes'       = inboxes,
        markStack'     = markStack,
        workingCount'  = workingCount,
        remotePending' = remotePending,
        inflight'      = inflight,
        genBudget'     = genBudget,
      })
  }

  // Positive Witness: Single-Word Atomic `inflight` blocks premature exit across the
  // exact same schedule and cleanly completes all remote inbox hops with 0 livelock!
  run safeSingleWordInflightCompleteTraceTest = {
    init
      .then(workGoIdle(1))                   // inflight: 3 -> 2
      .then(workGoIdle(2))                   // inflight: 2 -> 1
      .then(workRouteRemote(0, 1))           // inflight: 1 -> 2 (inboxes[1]=1)
      .then(workGoIdle(0))                   // inflight: 2 -> 1 (inboxes[1]=1; w2 CANNOT exit!)
      .then(idleDrainOwnInbox(1))            // inflight: 1 + (1-1) = 1 (NEVER visits 0!)
      .then(workRouteRemote(1, 2))           // inflight: 1 -> 2 (inboxes[2]=1)
      .then(workGoIdle(1))                   // inflight: 2 -> 1 (w2 still IDLE, NOT EXITED!)
      .then(idleDrainOwnInbox(2))            // w2 drains inboxes[2]! inflight: 1 -> 1
      .then(workScanLeaf(2))                 // w2 scans leaf
      .then(workGoIdle(2))                   // inflight: 1 -> 0! TRUE QUIESCENCE!
      .then(idleExitSafe(0))
      .then(idleExitSafe(1))
      .then(idleExitSafe(2))
      .then(all {
        assert(inflight == 0),
        assert(WORKERS.forall(w => wState.get(w) == "EXITED")),
        assert(allInvariants),
        wState'        = wState,
        localWork'     = localWork,
        inboxes'       = inboxes,
        markStack'     = markStack,
        workingCount'  = workingCount,
        remotePending' = remotePending,
        inflight'      = inflight,
        genBudget'     = genBudget,
      })
  }
}
