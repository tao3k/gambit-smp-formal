// ============================================================================
// Quint Formal Model: Cooperative In-Band kevent(0) + Background kevent(NULL)
// Dual-Poller, 64-Way Striped FD Locks, and Direct r-fast + Overflow Waiters (P7)
// ============================================================================

module fiber_coop_inband_io_reactor_smp {
  // Kernel + dual-poller state for a single FD on its lock stripe
  var closed: bool
  var armed: bool
  var readable: bool
  var kernelEdge: bool        // pending EV_CLEAR edge inside kernel kqueue/epoll
  var bgRingEdge: bool        // edge harvested by background pthread, queued in ready ring
  var rGen: int               // monotonic readiness epoch updated under stripe lock
  var rFastWaiter: int        // 0 = empty, 1 = fiber A, 2 = fiber B
  var rListWaiter: int        // 0 = empty, 1 = fiber A, 2 = fiber B (overflow when 2nd parks)

  // Two concurrent reader fibers A (id=1) and B (id=2):
  //   pc: 0=IDLE, 1=GEN_SNAPSHOT, 2=EAGAIN, 3=PARKED, 4=DONE
  var pcA: int
  var seenGenA: int
  var wakesA: int
  var pcB: int
  var seenGenB: int
  var wakesB: int

  action init = all {
    closed' = false,
    armed' = true,
    readable' = false,
    kernelEdge' = false,
    bgRingEdge' = false,
    rGen' = 0,
    rFastWaiter' = 0,
    rListWaiter' = 0,
    pcA' = 0,
    seenGenA' = -1,
    wakesA' = 0,
    pcB' = 0,
    seenGenB' = -1,
    wakesB' = 0,
  }

  // Peer writes data: empty -> readable generates a single EV_CLEAR edge in kernel
  action peerWrite = all {
    not(closed),
    not(readable),
    readable' = true,
    kernelEdge' = if (armed) true else kernelEdge,
    closed' = closed, armed' = armed, bgRingEdge' = bgRingEdge,
    rGen' = rGen, rFastWaiter' = rFastWaiter, rListWaiter' = rListWaiter,
    pcA' = pcA, seenGenA' = seenGenA, wakesA' = wakesA,
    pcB' = pcB, seenGenB' = seenGenB, wakesB' = wakesB,
  }

  // Background pthread kevent(NULL) harvests kernelEdge into ready ring
  action bgHarvestEdge = all {
    kernelEdge,
    kernelEdge' = false,
    bgRingEdge' = true,
    closed' = closed, armed' = armed, readable' = readable,
    rGen' = rGen, rFastWaiter' = rFastWaiter, rListWaiter' = rListWaiter,
    pcA' = pcA, seenGenA' = seenGenA, wakesA' = wakesA,
    pcB' = pcB, seenGenB' = seenGenB, wakesB' = wakesB,
  }

  // Carrier cooperatively drains bgRingEdge under stripe lock (inc rGen + wake rFast & rList)
  action carrierDrainBgRing = all {
    bgRingEdge,
    bgRingEdge' = false,
    rGen' = rGen + 1,
    rFastWaiter' = 0,
    rListWaiter' = 0,
    pcA' = if (pcA == 3) 0 else pcA,
    wakesA' = if (pcA == 3) wakesA + 1 else wakesA,
    pcB' = if (pcB == 3) 0 else pcB,
    wakesB' = if (pcB == 3) wakesB + 1 else wakesB,
    closed' = closed, armed' = armed, readable' = readable, kernelEdge' = kernelEdge,
    seenGenA' = seenGenA, seenGenB' = seenGenB,
  }

  // Carrier cooperative in-band kevent(0) directly harvests kernelEdge and drains stripe!
  action carrierInBandPoll = all {
    kernelEdge,
    kernelEdge' = false,
    rGen' = rGen + 1,
    rFastWaiter' = 0,
    rListWaiter' = 0,
    pcA' = if (pcA == 3) 0 else pcA,
    wakesA' = if (pcA == 3) wakesA + 1 else wakesA,
    pcB' = if (pcB == 3) 0 else pcB,
    wakesB' = if (pcB == 3) wakesB + 1 else wakesB,
    closed' = closed, armed' = armed, readable' = readable, bgRingEdge' = bgRingEdge,
    seenGenA' = seenGenA, seenGenB' = seenGenB,
  }

  // Fiber A lifecycle: snapshot -> read/EAGAIN -> park under stripe lock
  action aSnapshot = all {
    pcA == 0,
    seenGenA' = rGen,
    pcA' = 1,
    closed' = closed, armed' = armed, readable' = readable,
    kernelEdge' = kernelEdge, bgRingEdge' = bgRingEdge, rGen' = rGen,
    rFastWaiter' = rFastWaiter, rListWaiter' = rListWaiter,
    wakesA' = wakesA, pcB' = pcB, seenGenB' = seenGenB, wakesB' = wakesB,
  }

  action aReadSuccess = all {
    pcA == 1,
    readable or closed,
    readable' = false,
    pcA' = 4,
    closed' = closed, armed' = armed, kernelEdge' = kernelEdge, bgRingEdge' = bgRingEdge,
    rGen' = rGen, rFastWaiter' = rFastWaiter, rListWaiter' = rListWaiter,
    seenGenA' = seenGenA, wakesA' = wakesA, pcB' = pcB, seenGenB' = seenGenB, wakesB' = wakesB,
  }

  action aReadEagain = all {
    pcA == 1,
    not(readable),
    not(closed),
    pcA' = 2,
    closed' = closed, armed' = armed, readable' = readable,
    kernelEdge' = kernelEdge, bgRingEdge' = bgRingEdge, rGen' = rGen,
    rFastWaiter' = rFastWaiter, rListWaiter' = rListWaiter,
    seenGenA' = seenGenA, wakesA' = wakesA, pcB' = pcB, seenGenB' = seenGenB, wakesB' = wakesB,
  }

  action aParkStripe = all {
    pcA == 2,
    if (closed) all {
      pcA' = 4,
      rFastWaiter' = rFastWaiter,
      rListWaiter' = rListWaiter,
    } else if (rGen != seenGenA) all {
      pcA' = 0,
      rFastWaiter' = rFastWaiter,
      rListWaiter' = rListWaiter,
    } else if (rFastWaiter == 0) all {
      pcA' = 3,
      rFastWaiter' = 1,
      rListWaiter' = rListWaiter,
    } else all {
      pcA' = 3,
      rFastWaiter' = rFastWaiter,
      rListWaiter' = 1,
    },
    closed' = closed, armed' = armed, readable' = readable,
    kernelEdge' = kernelEdge, bgRingEdge' = bgRingEdge, rGen' = rGen,
    seenGenA' = seenGenA, wakesA' = wakesA, pcB' = pcB, seenGenB' = seenGenB, wakesB' = wakesB,
  }

  // Fiber B lifecycle (concurrent 2nd reader testing rFast + rList overflow)
  action bSnapshot = all {
    pcB == 0,
    seenGenB' = rGen,
    pcB' = 1,
    closed' = closed, armed' = armed, readable' = readable,
    kernelEdge' = kernelEdge, bgRingEdge' = bgRingEdge, rGen' = rGen,
    rFastWaiter' = rFastWaiter, rListWaiter' = rListWaiter,
    pcA' = pcA, seenGenA' = seenGenA, wakesA' = wakesA, wakesB' = wakesB,
  }

  action bReadSuccess = all {
    pcB == 1,
    readable or closed,
    readable' = false,
    pcB' = 4,
    closed' = closed, armed' = armed, kernelEdge' = kernelEdge, bgRingEdge' = bgRingEdge,
    rGen' = rGen, rFastWaiter' = rFastWaiter, rListWaiter' = rListWaiter,
    pcA' = pcA, seenGenA' = seenGenA, wakesA' = wakesA, seenGenB' = seenGenB, wakesB' = wakesB,
  }

  action bReadEagain = all {
    pcB == 1,
    not(readable),
    not(closed),
    pcB' = 2,
    closed' = closed, armed' = armed, readable' = readable,
    kernelEdge' = kernelEdge, bgRingEdge' = bgRingEdge, rGen' = rGen,
    rFastWaiter' = rFastWaiter, rListWaiter' = rListWaiter,
    pcA' = pcA, seenGenA' = seenGenA, wakesA' = wakesA, seenGenB' = seenGenB, wakesB' = wakesB,
  }

  action bParkStripe = all {
    pcB == 2,
    if (closed) all {
      pcB' = 4,
      rFastWaiter' = rFastWaiter,
      rListWaiter' = rListWaiter,
    } else if (rGen != seenGenB) all {
      pcB' = 0,
      rFastWaiter' = rFastWaiter,
      rListWaiter' = rListWaiter,
    } else if (rFastWaiter == 0) all {
      pcB' = 3,
      rFastWaiter' = 2,
      rListWaiter' = rListWaiter,
    } else all {
      pcB' = 3,
      rFastWaiter' = rFastWaiter,
      rListWaiter' = 2,
    },
    closed' = closed, armed' = armed, readable' = readable,
    kernelEdge' = kernelEdge, bgRingEdge' = bgRingEdge, rGen' = rGen,
    pcA' = pcA, seenGenA' = seenGenA, wakesA' = wakesA, seenGenB' = seenGenB, wakesB' = wakesB,
  }

  // Close FD under stripe lock: drains BOTH rFastWaiter and rListWaiter
  action closeFd = all {
    not(closed),
    closed' = true,
    armed' = false,
    kernelEdge' = false,
    bgRingEdge' = false,
    rFastWaiter' = 0,
    rListWaiter' = 0,
    pcA' = if (pcA == 3) 4 else pcA,
    wakesA' = if (pcA == 3) wakesA + 1 else wakesA,
    pcB' = if (pcB == 3) 4 else pcB,
    wakesB' = if (pcB == 3) wakesB + 1 else wakesB,
    readable' = readable, rGen' = rGen, seenGenA' = seenGenA, seenGenB' = seenGenB,
  }

  action step = any {
    peerWrite,
    bgHarvestEdge,
    carrierDrainBgRing,
    carrierInBandPoll,
    aSnapshot, aReadSuccess, aReadEagain, aParkStripe,
    bSnapshot, bReadSuccess, bReadEagain, bParkStripe,
    closeFd,
  }

  // --------------------------------------------------------------------------
  // Safety Invariants
  // --------------------------------------------------------------------------

  // 1. Dual-Poller Zero-Lost-Wakeup:
  //    Whenever ANY fiber is parked (pc == 3) and data is readable, an edge
  //    MUST exist in EITHER kernelEdge OR bgRingEdge!
  val zeroLostWakeupInv =
    ((pcA == 3 or pcB == 3) implies (not(readable) or kernelEdge or bgRingEdge))

  // 2. Exact Waiter Slot Accounting (rFast + rList bijectively tracks parked fibers):
  val waiterSlotInv =
    ((pcA == 3) == (rFastWaiter == 1 or rListWaiter == 1)) and
    ((pcB == 3) == (rFastWaiter == 2 or rListWaiter == 2)) and
    not(rFastWaiter == 1 and rListWaiter == 1) and
    not(rFastWaiter == 2 and rListWaiter == 2)

  // 3. Closed FD Retains Zero Parked Waiters:
  val closedDrainedInv =
    closed implies (rFastWaiter == 0 and rListWaiter == 0 and pcA != 3 and pcB != 3)

  val allInv = zeroLostWakeupInv and waiterSlotInv and closedDrainedInv

  // --------------------------------------------------------------------------
  // Deterministic Witness Tests (6/6)
  // --------------------------------------------------------------------------

  // Test 1: In-band kevent(0) directly wakes single rFast waiter (0 bg thread hops!)
  run inBandDirectWakeRFastTest = {
    init
      .then(aSnapshot).then(aReadEagain).then(aParkStripe)
      .then(peerWrite)
      .then(carrierInBandPoll)
      .then(all { assert(pcA == 0 and rFastWaiter == 0 and rGen == 1 and wakesA == 1 and allInv), init })
  }

  // Test 2: Background pthread harvests edge -> carrier drains bgRing -> wakes rFast waiter
  run bgHarvestAndDrainWakeTest = {
    init
      .then(aSnapshot).then(aReadEagain).then(aParkStripe)
      .then(peerWrite)
      .then(bgHarvestEdge)
      .then(carrierDrainBgRing)
      .then(all { assert(pcA == 0 and rFastWaiter == 0 and rGen == 1 and wakesA == 1 and allInv), init })
  }

  // Test 3: Race — peerWrite + in-band kevent(0) before aParkStripe caught by rGen mismatch!
  run inBandEpochAbortParkTest = {
    init
      .then(aSnapshot).then(aReadEagain)
      .then(peerWrite)
      .then(carrierInBandPoll)    // rGen becomes 1
      .then(aParkStripe)          // sees rGen(1) != seenGenA(0) -> retries without parking!
      .then(all { assert(pcA == 0 and rFastWaiter == 0 and allInv), init })
  }

  // Test 4: Two concurrent readers fill rFast + rList; in-band poll wakes BOTH exactly once
  run dualWaiterRFastAndOverflowWakeTest = {
    init
      .then(aSnapshot).then(aReadEagain).then(aParkStripe) // rFast = 1
      .then(bSnapshot).then(bReadEagain).then(bParkStripe) // rList = 2
      .then(peerWrite)
      .then(carrierInBandPoll)
      .then(all { assert(pcA == 0 and pcB == 0 and rFastWaiter == 0 and rListWaiter == 0 and wakesA == 1 and wakesB == 1 and allInv), init })
  }

  // Test 5: Close drains BOTH rFast and rList waiters cleanly
  run closeDrainsBothWaitersTest = {
    init
      .then(aSnapshot).then(aReadEagain).then(aParkStripe)
      .then(bSnapshot).then(bReadEagain).then(bParkStripe)
      .then(closeFd)
      .then(all { assert(closed and pcA == 4 and pcB == 4 and rFastWaiter == 0 and rListWaiter == 0 and allInv), init })
  }

  // Test 6: Background harvest + fiber B parks while bgRingEdge pending -> drain wakes B
  run parkWhileBgRingPendingWakesTest = {
    init
      .then(aSnapshot).then(aReadEagain)
      .then(peerWrite)
      .then(bgHarvestEdge)        // edge moved to bgRingEdge, rGen still 0
      .then(aParkStripe)          // parks with bgRingEdge == true
      .then(all { assert(pcA == 3 and bgRingEdge and allInv), carrierDrainBgRing })
      .then(all { assert(pcA == 0 and wakesA == 1 and allInv), init })
  }
}
