// -*- mode: quint -*-
// Protocol / Protocol / Protocol:
// Async UDP (`io/udp.scm`) & Unix Domain Socket (`io/unix.scm`) Lifecycle,
// Single-Winner CAS Path-Unlink ABA Immunity & Zero-Byte Datagram Non-EOF Semantics.

module fiber_io_udp_unix_lifecycle {
  // Unix Listener 1 (original) & Listener 2 (rebound at same filesystem path)
  var u1Closed: bool
  var u1FdOpen: bool
  var u1WaiterParked: bool
  var u1WaiterWoken: bool
  var u1CloserA: str     // "IDLE", "WON_CAS", "DONE"
  var u1CloserB: str     // "IDLE", "WON_CAS", "DONE"
  var pathOwner: int     // 0=unlinked, 1=owned by Listener 1, 2=rebound by Listener 2
  var u2Alive: bool

  // UDP Socket: distinguishes 0-byte valid datagram from closed #!eof
  var udpClosed: bool
  var udpZeroPktPending: bool
  var udpSelectOutcome: str  // "NONE", "ZERO_DGRAM", "EOF"
  var udpWaiterParked: bool
  var udpWaiterWoken: bool

  action init = all {
    u1Closed' = false,
    u1FdOpen' = true,
    u1WaiterParked' = true,
    u1WaiterWoken' = false,
    u1CloserA' = "IDLE",
    u1CloserB' = "IDLE",
    pathOwner' = 1,
    u2Alive' = false,
    udpClosed' = false,
    udpZeroPktPending' = false,
    udpSelectOutcome' = "NONE",
    udpWaiterParked' = true,
    udpWaiterWoken' = false,
  }

  // Closer A attempts single-winner CAS(u1Closed: false -> true)
  action closerACas = all {
    u1CloserA == "IDLE",
    if (not(u1Closed)) all {
      u1Closed' = true,
      u1CloserA' = "WON_CAS",
    } else all {
      u1Closed' = u1Closed,
      u1CloserA' = "DONE",
    },
    u1FdOpen' = u1FdOpen, u1WaiterParked' = u1WaiterParked, u1WaiterWoken' = u1WaiterWoken,
    u1CloserB' = u1CloserB, pathOwner' = pathOwner, u2Alive' = u2Alive,
    udpClosed' = udpClosed, udpZeroPktPending' = udpZeroPktPending,
    udpSelectOutcome' = udpSelectOutcome, udpWaiterParked' = udpWaiterParked, udpWaiterWoken' = udpWaiterWoken,
  }

  // Closer B attempts single-winner CAS(u1Closed: false -> true)
  action closerBCas = all {
    u1CloserB == "IDLE",
    if (not(u1Closed)) all {
      u1Closed' = true,
      u1CloserB' = "WON_CAS",
    } else all {
      u1Closed' = u1Closed,
      u1CloserB' = "DONE",
    },
    u1FdOpen' = u1FdOpen, u1WaiterParked' = u1WaiterParked, u1WaiterWoken' = u1WaiterWoken,
    u1CloserA' = u1CloserA, pathOwner' = pathOwner, u2Alive' = u2Alive,
    udpClosed' = udpClosed, udpZeroPktPending' = udpZeroPktPending,
    udpSelectOutcome' = udpSelectOutcome, udpWaiterParked' = udpWaiterParked, udpWaiterWoken' = udpWaiterWoken,
  }

  // Winner A drains waiters, closes fd, and unlinks path ONCE (never after Listener 2 binds!)
  action closerAFinish = all {
    u1CloserA == "WON_CAS",
    u1FdOpen' = false,
    u1WaiterParked' = false,
    u1WaiterWoken' = true,
    pathOwner' = 0,
    u1CloserA' = "DONE",
    u1Closed' = u1Closed, u1CloserB' = u1CloserB, u2Alive' = u2Alive,
    udpClosed' = udpClosed, udpZeroPktPending' = udpZeroPktPending,
    udpSelectOutcome' = udpSelectOutcome, udpWaiterParked' = udpWaiterParked, udpWaiterWoken' = udpWaiterWoken,
  }

  // Winner B drains waiters, closes fd, and unlinks path ONCE
  action closerBFinish = all {
    u1CloserB == "WON_CAS",
    u1FdOpen' = false,
    u1WaiterParked' = false,
    u1WaiterWoken' = true,
    pathOwner' = 0,
    u1CloserB' = "DONE",
    u1Closed' = u1Closed, u1CloserA' = u1CloserA, u2Alive' = u2Alive,
    udpClosed' = udpClosed, udpZeroPktPending' = udpZeroPktPending,
    udpSelectOutcome' = udpSelectOutcome, udpWaiterParked' = udpWaiterParked, udpWaiterWoken' = udpWaiterWoken,
  }

  // Once path is unlinked (pathOwner == 0), Listener 2 binds the same filesystem path!
  action u2BindSamePath = all {
    pathOwner == 0,
    not(u2Alive),
    pathOwner' = 2,
    u2Alive' = true,
    u1Closed' = u1Closed, u1FdOpen' = u1FdOpen,
    u1WaiterParked' = u1WaiterParked, u1WaiterWoken' = u1WaiterWoken,
    u1CloserA' = u1CloserA, u1CloserB' = u1CloserB,
    udpClosed' = udpClosed, udpZeroPktPending' = udpZeroPktPending,
    udpSelectOutcome' = udpSelectOutcome, udpWaiterParked' = udpWaiterParked, udpWaiterWoken' = udpWaiterWoken,
  }

  // Peer sends a valid 0-byte UDP datagram while UDP socket is open
  action udpSendZeroDgram = all {
    not(udpClosed),
    not(udpZeroPktPending),
    udpZeroPktPending' = true,
    u1Closed' = u1Closed, u1FdOpen' = u1FdOpen,
    u1WaiterParked' = u1WaiterParked, u1WaiterWoken' = u1WaiterWoken,
    u1CloserA' = u1CloserA, u1CloserB' = u1CloserB, pathOwner' = pathOwner, u2Alive' = u2Alive,
    udpClosed' = udpClosed, udpSelectOutcome' = udpSelectOutcome,
    udpWaiterParked' = udpWaiterParked, udpWaiterWoken' = udpWaiterWoken,
  }

  // UDP fiber-select / recv-from receives the 0-byte datagram -> ZERO_DGRAM (NEVER EOF!)
  action udpRecvZeroDgram = all {
    not(udpClosed),
    udpZeroPktPending,
    udpZeroPktPending' = false,
    udpSelectOutcome' = "ZERO_DGRAM",
    udpWaiterParked' = false,
    udpWaiterWoken' = true,
    u1Closed' = u1Closed, u1FdOpen' = u1FdOpen,
    u1WaiterParked' = u1WaiterParked, u1WaiterWoken' = u1WaiterWoken,
    u1CloserA' = u1CloserA, u1CloserB' = u1CloserB, pathOwner' = pathOwner, u2Alive' = u2Alive,
    udpClosed' = udpClosed,
  }

  // UDP socket closes -> drains waiter & delivers EOF
  action udpClose = all {
    not(udpClosed),
    udpClosed' = true,
    udpZeroPktPending' = false,
    udpWaiterParked' = false,
    udpWaiterWoken' = true,
    udpSelectOutcome' = if (udpSelectOutcome == "NONE") "EOF" else udpSelectOutcome,
    u1Closed' = u1Closed, u1FdOpen' = u1FdOpen,
    u1WaiterParked' = u1WaiterParked, u1WaiterWoken' = u1WaiterWoken,
    u1CloserA' = u1CloserA, u1CloserB' = u1CloserB, pathOwner' = pathOwner, u2Alive' = u2Alive,
  }

  action step = any {
    closerACas,
    closerBCas,
    closerAFinish,
    closerBFinish,
    u2BindSamePath,
    udpSendZeroDgram,
    udpRecvZeroDgram,
    udpClose,
  }

  // Invariant 1: Single-winner CAS — A and B can NEVER both be in WON_CAS!
  val singleWinnerCloseInv = not(u1CloserA == "WON_CAS" and u1CloserB == "WON_CAS")

  // Invariant 2: Path-unlink ABA immunity — once Listener 2 binds path, pathOwner stays 2!
  val pathUnlinkAbaInv = u2Alive implies (pathOwner == 2)

  // Invariant 3: Close drains all waiters — closed & fd-closed Unix listener has 0 parked waiters
  val unixCloseDrainInv = (not(u1FdOpen)) implies (not(u1WaiterParked) and u1WaiterWoken)

  // Invariant 4: UDP zero-byte datagram is NEVER mistaken for EOF while socket is open!
  val udpZeroDgramNotEofInv = (not(udpClosed)) implies (udpSelectOutcome != "EOF")

  // Invariant 5: Closed UDP socket has 0 orphaned parked waiters
  val udpCloseDrainInv = udpClosed implies (not(udpWaiterParked) and udpWaiterWoken)

  val allInv = and(
    singleWinnerCloseInv,
    pathUnlinkAbaInv,
    unixCloseDrainInv,
    udpZeroDgramNotEofInv,
    udpCloseDrainInv
  )

  // Test 1: Closer A wins CAS, closes & unlinks, Listener 2 rebinds same path,
  // then delayed Closer B runs CAS -> loses and does NOT unlink Listener 2's path!
  run unixRebindPathAbaImmuneTest = {
    init
      .then(closerACas)
      .then(closerAFinish)
      .then(u2BindSamePath)
      .then(closerBCas)
      .then(all {
        assert(u2Alive and pathOwner == 2),
        assert(u1WaiterWoken and not(u1WaiterParked)),
        assert(allInv),
        init
      })
  }

  // Test 2: Zero-byte UDP datagram returns ZERO_DGRAM (not EOF), then close drains cleanly
  run udpZeroDgramNotEofTest = {
    init
      .then(udpSendZeroDgram)
      .then(udpRecvZeroDgram)
      .then(all {
        assert(udpSelectOutcome == "ZERO_DGRAM"),
        assert(allInv),
        udpClose
      })
      .then(all {
        assert(udpClosed and udpWaiterWoken),
        assert(allInv),
        init
      })
  }

  // Test 3: Closing UDP socket while waiter parked wakes waiter with EOF (zero orphans)
  run udpCloseDrainsWaiterTest = {
    init
      .then(udpClose)
      .then(all {
        assert(udpSelectOutcome == "EOF"),
        assert(udpWaiterWoken and not(udpWaiterParked)),
        assert(allInv),
        init
      })
  }
}
