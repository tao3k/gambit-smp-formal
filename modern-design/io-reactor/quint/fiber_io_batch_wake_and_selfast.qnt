// -*- mode: quint -*-
// Protocol / Protocol / Protocol:
// Batch Multi-Carrier Wakeup (`%parker-wake-n!`), Deferred-Block Single-Lease
// I/O Driver & Zero-Cons `r-sel-fast` Single-Source Waiter-Bit Invariant.
//
// Models:
//   - 3 carriers (c0, c1, c2) with spin-before-block I/O driver lease
//     (driverLocked, 3-state driverSleeping 0/1/2), OS parker (waiters, seq),
//     and parallel `wakeN(k)` waking min(k, waiters) parked carriers at once.
//   - Shared FD slot with BOTH `r-fast` (direct reader) and `r-sel-fast`
//     (zero-cons select waiter) + unified `%io-slot-has-waiters?` predicate
//     guarding C-slab `has_waiter`.

module fiber_io_batch_wake_and_selfast {
  // Carrier states: "RUN", "SPIN", "IO_WAIT", "PARKED"
  var c0: str
  var c1: str
  var c2: str
  var driverOwner: int   // -1=free, 0/1/2=carrier id
  var driverSleep: int   // 0=AWAKE, 1=SLEEPING, 2=WOKEN_BY_PIPE
  var wakePipeByte: bool
  var parkSeq: int
  var pendingWork: int   // runnable tasks in deques/global queue
  var ioEvents: int      // pending kernel I/O events (0..2)

  // FD slot state: rFast (direct reader) + rSelFast (select waiter) + C slab hasW
  var rFast: bool
  var rSelFast: bool
  var hasW: bool
  var fdClosed: bool
  var rFastWoken: bool
  var rSelFastWoken: bool

  action init = all {
    c0' = "RUN",
    c1' = "RUN",
    c2' = "RUN",
    driverOwner' = -1,
    driverSleep' = 0,
    wakePipeByte' = false,
    parkSeq' = 0,
    pendingWork' = 0,
    ioEvents' = 0,
    rFast' = false,
    rSelFast' = false,
    hasW' = false,
    fdClosed' = false,
    rFastWoken' = false,
    rSelFastWoken' = false,
  }

  pure def countParked(a: str, b: str, c: str): int =
    (if (a == "PARKED") 1 else 0) +
    (if (b == "PARKED") 1 else 0) +
    (if (c == "PARKED") 1 else 0)

  // Direct reader parks in rFast -> sets hasW = true
  action parkRFast = all {
    not(fdClosed), not(rFast), not(rFastWoken),
    rFast' = true,
    hasW' = true,
    c0' = c0, c1' = c1, c2' = c2, driverOwner' = driverOwner,
    driverSleep' = driverSleep, wakePipeByte' = wakePipeByte,
    parkSeq' = parkSeq, pendingWork' = pendingWork, ioEvents' = ioEvents,
    rSelFast' = rSelFast, fdClosed' = fdClosed,
    rFastWoken' = rFastWoken, rSelFastWoken' = rSelFastWoken,
  }

  // Select waiter parks in zero-cons rSelFast -> sets hasW = true
  action parkRSelFast = all {
    not(fdClosed), not(rSelFast), not(rSelFastWoken),
    rSelFast' = true,
    hasW' = true,
    c0' = c0, c1' = c1, c2' = c2, driverOwner' = driverOwner,
    driverSleep' = driverSleep, wakePipeByte' = wakePipeByte,
    parkSeq' = parkSeq, pendingWork' = pendingWork, ioEvents' = ioEvents,
    rFast' = rFast, fdClosed' = fdClosed,
    rFastWoken' = rFastWoken, rSelFastWoken' = rSelFastWoken,
  }

  // Select waiter unregisters rSelFast -> unified %io-slot-has-waiters? preserves hasW iff rFast!
  action unregRSelFast = all {
    rSelFast,
    rSelFast' = false,
    hasW' = rFast,
    c0' = c0, c1' = c1, c2' = c2, driverOwner' = driverOwner,
    driverSleep' = driverSleep, wakePipeByte' = wakePipeByte,
    parkSeq' = parkSeq, pendingWork' = pendingWork, ioEvents' = ioEvents,
    rFast' = rFast, fdClosed' = fdClosed,
    rFastWoken' = rFastWoken, rSelFastWoken' = rSelFastWoken,
  }

  // Direct reader aborts rFast -> unified %io-slot-has-waiters? preserves hasW iff rSelFast!
  action abortRFast = all {
    rFast,
    rFast' = false,
    hasW' = rSelFast,
    c0' = c0, c1' = c1, c2' = c2, driverOwner' = driverOwner,
    driverSleep' = driverSleep, wakePipeByte' = wakePipeByte,
    parkSeq' = parkSeq, pendingWork' = pendingWork, ioEvents' = ioEvents,
    rSelFast' = rSelFast, fdClosed' = fdClosed,
    rFastWoken' = rFastWoken, rSelFastWoken' = rSelFastWoken,
  }

  // FD close drains BOTH rFast and rSelFast atomically and clears hasW
  action closeFd = all {
    not(fdClosed),
    fdClosed' = true,
    rFast' = false,
    rSelFast' = false,
    hasW' = false,
    rFastWoken' = if (rFast) true else rFastWoken,
    rSelFastWoken' = if (rSelFast) true else rSelFastWoken,
    c0' = c0, c1' = c1, c2' = c2, driverOwner' = driverOwner,
    driverSleep' = driverSleep, wakePipeByte' = wakePipeByte,
    parkSeq' = parkSeq, pendingWork' = pendingWork, ioEvents' = ioEvents,
  }

  // Kernel posts 2 simultaneous I/O events
  action postDualIoEvents = all {
    ioEvents == 0,
    ioEvents' = 2,
    c0' = c0, c1' = c1, c2' = c2, driverOwner' = driverOwner,
    driverSleep' = driverSleep, wakePipeByte' = wakePipeByte,
    parkSeq' = parkSeq, pendingWork' = pendingWork,
    rFast' = rFast, rSelFast' = rSelFast, hasW' = hasW, fdClosed' = fdClosed,
    rFastWoken' = rFastWoken, rSelFastWoken' = rSelFastWoken,
  }

  // Carrier 0 goes idle -> reaches spin limit -> acquires blocking IO driver OR parks
  action c0GoIdle = all {
    c0 == "RUN",
    pendingWork == 0,
    ioEvents == 0,
    if (driverOwner == -1) all {
      c0' = "IO_WAIT",
      driverOwner' = 0,
      driverSleep' = 1,
    } else all {
      c0' = "PARKED",
      driverOwner' = driverOwner,
      driverSleep' = driverSleep,
    },
    c1' = c1, c2' = c2, wakePipeByte' = wakePipeByte,
    parkSeq' = parkSeq, pendingWork' = pendingWork, ioEvents' = ioEvents,
    rFast' = rFast, rSelFast' = rSelFast, hasW' = hasW, fdClosed' = fdClosed,
    rFastWoken' = rFastWoken, rSelFastWoken' = rSelFastWoken,
  }

  action c1GoIdle = all {
    c1 == "RUN",
    pendingWork == 0,
    ioEvents == 0,
    if (driverOwner == -1) all {
      c1' = "IO_WAIT",
      driverOwner' = 1,
      driverSleep' = 1,
    } else all {
      c1' = "PARKED",
      driverOwner' = driverOwner,
      driverSleep' = driverSleep,
    },
    c0' = c0, c2' = c2, wakePipeByte' = wakePipeByte,
    parkSeq' = parkSeq, pendingWork' = pendingWork, ioEvents' = ioEvents,
    rFast' = rFast, rSelFast' = rSelFast, hasW' = hasW, fdClosed' = fdClosed,
    rFastWoken' = rFastWoken, rSelFastWoken' = rSelFastWoken,
  }

  action c2GoIdle = all {
    c2 == "RUN",
    pendingWork == 0,
    ioEvents == 0,
    if (driverOwner == -1) all {
      c2' = "IO_WAIT",
      driverOwner' = 2,
      driverSleep' = 1,
    } else all {
      c2' = "PARKED",
      driverOwner' = driverOwner,
      driverSleep' = driverSleep,
    },
    c0' = c0, c1' = c1, wakePipeByte' = wakePipeByte,
    parkSeq' = parkSeq, pendingWork' = pendingWork, ioEvents' = ioEvents,
    rFast' = rFast, rSelFast' = rSelFast, hasW' = hasW, fdClosed' = fdClosed,
    rFastWoken' = rFastWoken, rSelFastWoken' = rSelFastWoken,
  }

  // IO driver carrier wakes from blocking kevent with nev == ioEvents > 0,
  // releases driver lease, runs 1 task locally, pushes (nev - 1) to deque,
  // and calls %parker-wake-n!(nev - 1) waking min(nev - 1, parked) carriers in parallel!
  action driverHarvestAndWakeN = all {
    driverOwner != -1,
    ioEvents > 0,
    driverOwner' = -1,
    driverSleep' = 0,
    wakePipeByte' = false,
    ioEvents' = 0,
    pendingWork' = pendingWork + (ioEvents - 1),
    parkSeq' = if (ioEvents > 1 and countParked(c0, c1, c2) > 0) parkSeq + 1 else parkSeq,
    // Wake owner + up to (ioEvents - 1) parked peers
    c0' = if (driverOwner == 0) "RUN"
          else if (c0 == "PARKED" and ioEvents > 1) "RUN"
          else c0,
    c1' = if (driverOwner == 1) "RUN"
          else if (c1 == "PARKED" and ioEvents > 1 and (driverOwner == 0 or c0 != "PARKED" or ioEvents > 2)) "RUN"
          else c1,
    c2' = if (driverOwner == 2) "RUN"
          else if (c2 == "PARKED" and (ioEvents > 2 or (ioEvents == 2 and ((driverOwner == 0 and c1 != "PARKED") or (driverOwner == 1 and c0 != "PARKED"))))) "RUN"
          else c2,
    rFast' = rFast, rSelFast' = rSelFast, hasW' = hasW, fdClosed' = fdClosed,
    rFastWoken' = rFastWoken, rSelFastWoken' = rSelFastWoken,
  }

  // External work enqueued -> wakeN(1): wakes 1 parked carrier OR wakes IO driver via pipe!
  action externalEnqueue = all {
    pendingWork < 3,
    pendingWork' = pendingWork + 1,
    if (countParked(c0, c1, c2) > 0) all {
      parkSeq' = parkSeq + 1,
      driverSleep' = driverSleep,
      wakePipeByte' = wakePipeByte,
      driverOwner' = driverOwner,
      c0' = if (c0 == "PARKED") "RUN" else c0,
      c1' = if (c0 != "PARKED" and c1 == "PARKED") "RUN" else c1,
      c2' = if (c0 != "PARKED" and c1 != "PARKED" and c2 == "PARKED") "RUN" else c2,
    } else if (driverSleep == 1) all {
      parkSeq' = parkSeq,
      driverSleep' = 2,
      wakePipeByte' = true,
      driverOwner' = -1,
      c0' = if (c0 == "IO_WAIT") "RUN" else c0,
      c1' = if (c1 == "IO_WAIT") "RUN" else c1,
      c2' = if (c2 == "IO_WAIT") "RUN" else c2,
    } else all {
      parkSeq' = parkSeq,
      driverSleep' = driverSleep,
      wakePipeByte' = wakePipeByte,
      driverOwner' = driverOwner,
      c0' = c0, c1' = c1, c2' = c2,
    },
    ioEvents' = ioEvents,
    rFast' = rFast, rSelFast' = rSelFast, hasW' = hasW, fdClosed' = fdClosed,
    rFastWoken' = rFastWoken, rSelFastWoken' = rSelFastWoken,
  }

  // Running carrier consumes 1 unit of pendingWork
  action consumeWork = all {
    pendingWork > 0,
    (c0 == "RUN" or c1 == "RUN" or c2 == "RUN"),
    pendingWork' = pendingWork - 1,
    c0' = c0, c1' = c1, c2' = c2, driverOwner' = driverOwner,
    driverSleep' = driverSleep, wakePipeByte' = wakePipeByte,
    parkSeq' = parkSeq, ioEvents' = ioEvents,
    rFast' = rFast, rSelFast' = rSelFast, hasW' = hasW, fdClosed' = fdClosed,
    rFastWoken' = rFastWoken, rSelFastWoken' = rSelFastWoken,
  }

  action step = any {
    parkRFast,
    parkRSelFast,
    unregRSelFast,
    abortRFast,
    closeFd,
    postDualIoEvents,
    c0GoIdle,
    c1GoIdle,
    c2GoIdle,
    driverHarvestAndWakeN,
    externalEnqueue,
    consumeWork,
  }

  // Invariant 1: Single-lease driver mutual exclusion (at most one carrier in IO_WAIT)
  val singleLeaseInv =
    ((if (c0 == "IO_WAIT") 1 else 0) +
     (if (c1 == "IO_WAIT") 1 else 0) +
     (if (c2 == "IO_WAIT") 1 else 0)) <= 1

  // Invariant 2: Zero lost work wakeup — if pendingWork > 0, at least one carrier is RUN!
  val workLivenessInv =
    (pendingWork > 0) implies (c0 == "RUN" or c1 == "RUN" or c2 == "RUN")

  // Invariant 3: Zero lost I/O wakeup — if ioEvents > 0, either a carrier is RUN or one owns IO_WAIT!
  val ioLivenessInv =
    (ioEvents > 0) implies (c0 == "RUN" or c1 == "RUN" or c2 == "RUN" or driverOwner != -1)

  // Invariant 4: Single-source-of-truth has_waiter invariant across rFast & rSelFast!
  val hasWaiterExactInv = hasW == (rFast or rSelFast)

  // Invariant 5: Closed FD has zero orphaned waiters in rFast or rSelFast
  val closeDrainsAllInv = fdClosed implies (not(rFast) and not(rSelFast) and not(hasW))

  val allInv = and(
    singleLeaseInv,
    workLivenessInv,
    ioLivenessInv,
    hasWaiterExactInv,
    closeDrainsAllInv
  )

  // Deterministic Test 1: All 3 carriers go idle (1 IO_WAIT, 2 PARKED), then 2 IO events arrive ->
  // driver wakes + wakeN(1) wakes a 2nd carrier in parallel!
  run batchWakeParallelCarriersTest = {
    init
      .then(c0GoIdle)
      .then(c1GoIdle)
      .then(c2GoIdle)
      .then(postDualIoEvents)
      .then(driverHarvestAndWakeN)
      .then(all {
        assert(c0 == "RUN"),
        assert(c1 == "RUN"),
        assert(c2 == "PARKED"),
        assert(allInv),
        init
      })
  }

  // Deterministic Test 2: Both rFast and rSelFast park on same FD -> unregistering rSelFast
  // keeps hasW == true for rFast, then closeFd drains rFast cleanly!
  run rSelFastUnregPreservesRFastTest = {
    init
      .then(parkRFast)
      .then(parkRSelFast)
      .then(unregRSelFast)
      .then(all {
        assert(rFast and not(rSelFast) and hasW),
        closeFd
      })
      .then(all {
        assert(rFastWoken and not(hasW)),
        assert(allInv),
        init
      })
  }

  // Deterministic Test 3: All 3 carriers idle (0 RUN, 1 IO_WAIT, 2 PARKED), external enqueue
  // wakes parked peer immediately without starving work!
  run externalEnqueueWakesIdleClusterTest = {
    init
      .then(c0GoIdle)
      .then(c1GoIdle)
      .then(c2GoIdle)
      .then(externalEnqueue)
      .then(all {
        assert(c1 == "RUN"),
        assert(allInv),
        consumeWork
      })
      .then(all {
        assert(pendingWork == 0),
        assert(allInv),
        init
      })
  }
}
