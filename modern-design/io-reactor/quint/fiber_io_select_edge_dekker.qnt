// -*- mode: quint -*-
// // Zero-Syscall Multi-FD Edge-Epoch Dekker `fiber-select` Protocol
//
// Models:
//   - Two persistent EV_CLEAR / EPOLLET sockets (fd0, fd1) with monotonic C-slab
//     readiness epochs (rGen0, rGen1) and atomic has_waiter bits (hasW0, hasW1).
//   - Selector fiber: snapshots seenGen0/seenGen1 before EAGAIN poll, registers
//     zero-syscall under per-FD stripe locks (publish hasW -> re-read rGen ->
//     abort if rGen != seenGen else link entry), then CAS entry 0(REG)->1(PARKED).
//   - Concurrent independent Waiter B parked on fd0 (proves Selector abort on fd0
//     never clobbers hasW0 while Waiter B remains parked).
//   - C Poller: harvests kernel edge -> rGen++ (seq_cst) -> reads hasW (seq_cst)
//     -> if hasW != 0 dispatches under stripe lock (wakes r_sels via 4-state CAS
//     0->3 / 1->2 and wakes Waiter B, clearing hasW).
//   - Peer writers posting readiness edges to fd0 / fd1.

module fiber_io_select_edge_dekker_smp {
  // Entry states: 0=INIT, 1=REGISTERING, 2=PARKED, 3=CLAIMED, 4=EARLY_SIGNAL
  var entryState: int
  var selPhase: str  // "IDLE", "POLLED", "REG0", "REG1", "PARKED", "WOKEN", "DONE"
  var seenGen0: int
  var seenGen1: int
  var reg0: bool
  var reg1: bool
  var wakeCount: int

  // FD 0 state (shared with independent Waiter B)
  var data0: bool       // kernel data arrived
  var edge0: bool       // pending kqueue EV_CLEAR edge
  var rGen0: int        // C slab monotonic readiness epoch
  var hasW0: bool       // C slab has_waiter bit
  var selLinked0: bool  // Selector entry linked in slot0.r_sels
  var waiterB: str      // "IDLE", "PARKED", "WOKEN"

  // FD 1 state
  var data1: bool
  var edge1: bool
  var rGen1: int
  var hasW1: bool
  var selLinked1: bool

  action init = all {
    entryState' = 0,
    selPhase' = "IDLE",
    seenGen0' = 0,
    seenGen1' = 0,
    reg0' = false,
    reg1' = false,
    wakeCount' = 0,
    data0' = false,
    edge0' = false,
    rGen0' = 0,
    hasW0' = false,
    selLinked0' = false,
    waiterB' = "IDLE",
    data1' = false,
    edge1' = false,
    rGen1' = 0,
    hasW1' = false,
    selLinked1' = false,
  }

  // Independent Waiter B parks on fd0 (sets hasW0 = true under stripe_lock0)
  action waiterBPark = all {
    waiterB == "IDLE",
    not(data0),
    waiterB' = "PARKED",
    hasW0' = true,
    entryState' = entryState, selPhase' = selPhase,
    seenGen0' = seenGen0, seenGen1' = seenGen1,
    reg0' = reg0, reg1' = reg1, wakeCount' = wakeCount,
    data0' = data0, edge0' = edge0, rGen0' = rGen0, selLinked0' = selLinked0,
    data1' = data1, edge1' = edge1, rGen1' = rGen1, hasW1' = hasW1, selLinked1' = selLinked1,
  }

  // Peer writes to fd0 -> sets data0 and posts kqueue EV_CLEAR edge0
  action peerWrite0 = all {
    not(data0),
    data0' = true,
    edge0' = true,
    entryState' = entryState, selPhase' = selPhase,
    seenGen0' = seenGen0, seenGen1' = seenGen1,
    reg0' = reg0, reg1' = reg1, wakeCount' = wakeCount,
    rGen0' = rGen0, hasW0' = hasW0, selLinked0' = selLinked0, waiterB' = waiterB,
    data1' = data1, edge1' = edge1, rGen1' = rGen1, hasW1' = hasW1, selLinked1' = selLinked1,
  }

  // Peer writes to fd1 -> sets data1 and posts kqueue EV_CLEAR edge1
  action peerWrite1 = all {
    not(data1),
    data1' = true,
    edge1' = true,
    entryState' = entryState, selPhase' = selPhase,
    seenGen0' = seenGen0, seenGen1' = seenGen1,
    reg0' = reg0, reg1' = reg1, wakeCount' = wakeCount,
    data0' = data0, edge0' = edge0, rGen0' = rGen0, hasW0' = hasW0, selLinked0' = selLinked0, waiterB' = waiterB,
    rGen1' = rGen1, hasW1' = hasW1, selLinked1' = selLinked1,
  }

  // C Poller harvests edge0: rGen0++ (seq_cst), check hasW0 (seq_cst).
  // If hasW0 == false, filtered in pure C (0 locks). Else dispatch under stripe_lock0.
  action pollerHarvest0 = all {
    edge0,
    edge0' = false,
    rGen0' = rGen0 + 1,
    if (not(hasW0)) all {
      hasW0' = false,
      selLinked0' = selLinked0,
      waiterB' = waiterB,
      entryState' = entryState,
      selPhase' = selPhase,
      wakeCount' = wakeCount,
    } else all {
      hasW0' = false,
      selLinked0' = false,
      waiterB' = if (waiterB == "PARKED") "WOKEN" else waiterB,
      entryState' = if (selLinked0 and entryState == 1) 4
                    else if (selLinked0 and entryState == 2) 3
                    else entryState,
      selPhase' = if (selLinked0 and entryState == 2) "WOKEN" else selPhase,
      wakeCount' = if (selLinked0 and entryState == 2) wakeCount + 1 else wakeCount,
    },
    seenGen0' = seenGen0, seenGen1' = seenGen1,
    reg0' = reg0, reg1' = reg1, data0' = data0,
    data1' = data1, edge1' = edge1, rGen1' = rGen1, hasW1' = hasW1, selLinked1' = selLinked1,
  }

  // C Poller harvests edge1: rGen1++ (seq_cst), check hasW1 (seq_cst).
  action pollerHarvest1 = all {
    edge1,
    edge1' = false,
    rGen1' = rGen1 + 1,
    if (not(hasW1)) all {
      hasW1' = false,
      selLinked1' = selLinked1,
      entryState' = entryState,
      selPhase' = selPhase,
      wakeCount' = wakeCount,
    } else all {
      hasW1' = false,
      selLinked1' = false,
      entryState' = if (selLinked1 and entryState == 1) 4
                    else if (selLinked1 and entryState == 2) 3
                    else entryState,
      selPhase' = if (selLinked1 and entryState == 2) "WOKEN" else selPhase,
      wakeCount' = if (selLinked1 and entryState == 2) wakeCount + 1 else wakeCount,
    },
    seenGen0' = seenGen0, seenGen1' = seenGen1,
    reg0' = reg0, reg1' = reg1,
    data0' = data0, edge0' = edge0, rGen0' = rGen0, hasW0' = hasW0, selLinked0' = selLinked0, waiterB' = waiterB,
    data1' = data1,
  }

  // Selector Step 1: Snapshot seenGen0/seenGen1 BEFORE EAGAIN poll.
  // If data0 or data1 is already present, fast-path succeeds immediately ("DONE").
  action selPollAndSnapshot = all {
    selPhase == "IDLE",
    seenGen0' = rGen0,
    seenGen1' = rGen1,
    if (data0 or data1) all {
      selPhase' = "DONE",
      entryState' = 0,
    } else all {
      selPhase' = "POLLED",
      entryState' = 1, // REGISTERING
    },
    reg0' = false, reg1' = false, wakeCount' = wakeCount,
    data0' = data0, edge0' = edge0, rGen0' = rGen0, hasW0' = hasW0, selLinked0' = selLinked0, waiterB' = waiterB,
    data1' = data1, edge1' = edge1, rGen1' = rGen1, hasW1' = hasW1, selLinked1' = selLinked1,
  }

  // Selector Step 2a: Zero-syscall Dekker register on fd0 under stripe_lock0.
  action selRegister0 = all {
    selPhase == "POLLED",
    if (rGen0 != seenGen0) all {
      // Abort! Preserve hasW0 if Waiter B is parked!
      hasW0' = (waiterB == "PARKED"),
      selLinked0' = false,
      reg0' = false,
      entryState' = 4, // EARLY_SIGNAL
      selPhase' = "IDLE", // re-poll immediately
    } else all {
      hasW0' = true,
      selLinked0' = true,
      reg0' = true,
      entryState' = entryState,
      selPhase' = "REG0",
    },
    seenGen0' = seenGen0, seenGen1' = seenGen1, reg1' = reg1, wakeCount' = wakeCount,
    data0' = data0, edge0' = edge0, rGen0' = rGen0, waiterB' = waiterB,
    data1' = data1, edge1' = edge1, rGen1' = rGen1, hasW1' = hasW1, selLinked1' = selLinked1,
  }

  // Selector Step 2b: Zero-syscall Dekker register on fd1 under stripe_lock1.
  action selRegister1 = all {
    selPhase == "REG0",
    if (rGen1 != seenGen1) all {
      // Abort on fd1! Unregister fd0 preserving Waiter B!
      hasW1' = false,
      selLinked1' = false,
      reg1' = false,
      selLinked0' = false,
      hasW0' = (waiterB == "PARKED"),
      reg0' = false,
      entryState' = 4,
      selPhase' = "IDLE",
    } else all {
      hasW1' = true,
      selLinked1' = true,
      reg1' = true,
      entryState' = entryState,
      selPhase' = "REG1",
      hasW0' = hasW0,
      selLinked0' = selLinked0,
      reg0' = reg0,
    },
    seenGen0' = seenGen0, seenGen1' = seenGen1, wakeCount' = wakeCount,
    data0' = data0, edge0' = edge0, rGen0' = rGen0, waiterB' = waiterB,
    data1' = data1, edge1' = edge1, rGen1' = rGen1,
  }

  // Selector Step 3: Commit park CAS(entryState: 1->2). If already 4 (EARLY_SIGNAL),
  // unregister cleanly (preserving Waiter B) and re-poll!
  action selCommitPark = all {
    selPhase == "REG1",
    if (entryState == 1) all {
      entryState' = 2, // PARKED
      selPhase' = "PARKED",
      selLinked0' = selLinked0, selLinked1' = selLinked1,
      hasW0' = hasW0, hasW1' = hasW1,
      reg0' = reg0, reg1' = reg1,
    } else all {
      // EARLY_SIGNAL (4): abort & unregister preserving Waiter B
      entryState' = 4,
      selPhase' = "IDLE",
      selLinked0' = false, selLinked1' = false,
      hasW0' = (waiterB == "PARKED"),
      hasW1' = false,
      reg0' = false, reg1' = false,
    },
    seenGen0' = seenGen0, seenGen1' = seenGen1, wakeCount' = wakeCount,
    data0' = data0, edge0' = edge0, rGen0' = rGen0, waiterB' = waiterB,
    data1' = data1, edge1' = edge1, rGen1' = rGen1,
  }

  // Selector Step 4: Woken selector unregisters remaining FD & completes poll
  action selResumeAndComplete = all {
    selPhase == "WOKEN",
    selLinked0' = false,
    selLinked1' = false,
    hasW0' = (waiterB == "PARKED"),
    hasW1' = false,
    reg0' = false,
    reg1' = false,
    selPhase' = if (data0 or data1) "DONE" else "IDLE",
    entryState' = entryState,
    seenGen0' = seenGen0, seenGen1' = seenGen1, wakeCount' = wakeCount,
    data0' = data0, edge0' = edge0, rGen0' = rGen0, waiterB' = waiterB,
    data1' = data1, edge1' = edge1, rGen1' = rGen1,
  }

  action step = any {
    waiterBPark,
    peerWrite0,
    peerWrite1,
    pollerHarvest0,
    pollerHarvest1,
    selPollAndSnapshot,
    selRegister0,
    selRegister1,
    selCommitPark,
    selResumeAndComplete,
  }

  // Invariant 1: Single-wake guarantee (at most one wake per select cycle)
  val singleWakeInv = wakeCount <= 1

  // Invariant 2: Waiter B soundness — whenever Waiter B is parked, hasW0 MUST be true!
  val waiterBSoundInv = (waiterB == "PARKED") implies hasW0

  // Invariant 3: Selector linkage soundness — whenever linked, hasW MUST be true!
  val selHasWaiterSoundInv = and(
    selLinked0 implies hasW0,
    selLinked1 implies hasW1
  )

  // Invariant 4: Zero lost wakeup — if Selector is PARKED and data arrived on fd0 or fd1,
  // then at least one of edge0 (with hasW0) or edge1 (with hasW1) is still pending to wake it!
  val zeroLostWakeupInv =
    (selPhase == "PARKED" and (data0 or data1)) implies (
      (data0 and edge0 and hasW0 and selLinked0) or
      (data1 and edge1 and hasW1 and selLinked1)
    )

  // Invariant 5: Waiter B zero lost wakeup — if Waiter B is PARKED and data0 arrived,
  // edge0 must still be pending with hasW0 true!
  val waiterBZeroLostWakeupInv =
    (waiterB == "PARKED" and data0) implies (edge0 and hasW0)

  val allInv = and(
    singleWakeInv,
    waiterBSoundInv,
    selHasWaiterSoundInv,
    zeroLostWakeupInv,
    waiterBZeroLostWakeupInv
  )

  // Deterministic Test 1: Data arrives on fd0 AFTER poll/snapshot and poller harvests
  // BEFORE selRegister0 -> Dekker check catches rGen0 != seenGen0, aborts & preserves Waiter B!
  run dekkerAbortPreservesWaiterBTest = {
    init
      .then(waiterBPark)
      .then(selPollAndSnapshot)
      .then(peerWrite0)
      .then(pollerHarvest0)
      .then(selRegister0)
      .then(all {
        assert(selPhase == "IDLE"),
        assert(waiterB == "WOKEN"),
        assert(allInv),
        init
      })
  }

  // Deterministic Test 2: Selector aborts on fd1 while Waiter B is parked on fd0 ->
  // unregistering fd0 preserves hasW0 = true so Waiter B still wakes when data0 arrives!
  run fd1AbortPreservesWaiterBOnFd0Test = {
    init
      .then(waiterBPark)
      .then(selPollAndSnapshot)
      .then(selRegister0)
      .then(peerWrite1)
      .then(pollerHarvest1)
      .then(selRegister1)
      .then(all {
        assert(selPhase == "IDLE"),
        assert(waiterB == "PARKED"),
        assert(hasW0),
        peerWrite0
      })
      .then(pollerHarvest0)
      .then(all {
        assert(waiterB == "WOKEN"),
        assert(allInv),
        init
      })
  }

  // Deterministic Test 3: Simultaneous edges on fd0 & fd1 while Selector is PARKED ->
  // Selector woken EXACTLY ONCE (wakeCount == 1) and completes cleanly!
  run simultaneousDualFdSingleWakeTest = {
    init
      .then(selPollAndSnapshot)
      .then(selRegister0)
      .then(selRegister1)
      .then(selCommitPark)
      .then(peerWrite0)
      .then(peerWrite1)
      .then(pollerHarvest0)
      .then(pollerHarvest1)
      .then(all {
        assert(wakeCount == 1),
        assert(selPhase == "WOKEN"),
        assert(allInv),
        selResumeAndComplete
      })
      .then(all {
        assert(selPhase == "DONE"),
        assert(allInv),
        init
      })
  }
}
