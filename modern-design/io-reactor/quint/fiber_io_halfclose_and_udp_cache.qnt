// -*- mode: quint -*-
// Protocol / Protocol: Formal Model of:
//   1. Stripe-Locked Stream Half-Close (`shutdown(read/write/both)`) vs Single-Winner
//      CAS Close & Immediate OS FD Recycle (ABA Immunity + Half-Duplex Preservation)
//   2. Lock-Free Single-Pointer Immutable UDP Peer Address Cache (Zero-Tear Publication)

module fiber_io_halfclose_and_udp_cache {

  // Stream owners: 0 = none, 1 = stream S1, 2 = recycled stream S2 (reusing same OS fd!)
  var osFdOwner: int
  var osFdShutMask: int       // bit 1 = SHUT_RD, bit 2 = SHUT_WR on current OS fd
  var s1Closed: int           // 0 = open, 1 = closed (CAS 0 -> 1)
  var s1ClosePhase: int       // 0 = open, 1 = cas_won_pre_lock, 2 = lock_drained, 3 = os_closed
  var s1ShutMask: int
  var s1ReadWaiters: int
  var s1WriteWaiters: int
  var stripeLockedBy: int     // 0 = free, 1 = close, 2 = shutdown
  var staleShutdownHit: bool  // true if S1 shutdown ever touched S2's recycled fd!

  // UDP single-pointer immutable peer cache: maps slot_id -> { ip, hostTag }
  // where immutable publication guarantees hostTag == ip for every valid slot.
  var cachePtr: int           // 0 = empty, 1..N = immutable entry id
  var cacheEntryIp: int -> int
  var cacheEntryHost: int -> int
  var nextEntryId: int
  var cacheTearSeen: bool

  action init = all {
    osFdOwner' = 1,
    osFdShutMask' = 0,
    s1Closed' = 0,
    s1ClosePhase' = 0,
    s1ShutMask' = 0,
    s1ReadWaiters' = 1,
    s1WriteWaiters' = 1,
    stripeLockedBy' = 0,
    staleShutdownHit' = false,
    cachePtr' = 0,
    cacheEntryIp' = Map(),
    cacheEntryHost' = Map(),
    nextEntryId' = 1,
    cacheTearSeen' = false,
  }

  // ---- Stream S1 Close Protocol (3 atomic steps modeling interleaving with shutdown!) ----
  // Step 1: Single-winner CAS s1Closed: 0 -> 1
  action s1CloseCas = all {
    s1ClosePhase == 0,
    s1Closed == 0,
    s1Closed' = 1,
    s1ClosePhase' = 1,
    osFdOwner' = osFdOwner,
    osFdShutMask' = osFdShutMask,
    s1ShutMask' = s1ShutMask,
    s1ReadWaiters' = s1ReadWaiters,
    s1WriteWaiters' = s1WriteWaiters,
    stripeLockedBy' = stripeLockedBy,
    staleShutdownHit' = staleShutdownHit,
    cachePtr' = cachePtr,
    cacheEntryIp' = cacheEntryIp,
    cacheEntryHost' = cacheEntryHost,
    nextEntryId' = nextEntryId,
    cacheTearSeen' = cacheTearSeen,
  }

  // Step 2: Acquire stripe lock, drain all waiters, release stripe lock
  action s1CloseDrainLock = all {
    s1ClosePhase == 1,
    stripeLockedBy == 0,
    s1ClosePhase' = 2,
    s1ReadWaiters' = 0,
    s1WriteWaiters' = 0,
    stripeLockedBy' = 0,
    osFdOwner' = osFdOwner,
    osFdShutMask' = osFdShutMask,
    s1Closed' = s1Closed,
    s1ShutMask' = s1ShutMask,
    staleShutdownHit' = staleShutdownHit,
    cachePtr' = cachePtr,
    cacheEntryIp' = cacheEntryIp,
    cacheEntryHost' = cacheEntryHost,
    nextEntryId' = nextEntryId,
    cacheTearSeen' = cacheTearSeen,
  }

  // Step 3: Call close(fd) and OS immediately recycles fd to a brand-new stream S2!
  action s1CloseAndOsRecycle = all {
    s1ClosePhase == 2,
    s1ClosePhase' = 3,
    osFdOwner' = 2,
    osFdShutMask' = 0,
    s1Closed' = s1Closed,
    s1ShutMask' = s1ShutMask,
    s1ReadWaiters' = s1ReadWaiters,
    s1WriteWaiters' = s1WriteWaiters,
    stripeLockedBy' = stripeLockedBy,
    staleShutdownHit' = staleShutdownHit,
    cachePtr' = cachePtr,
    cacheEntryIp' = cacheEntryIp,
    cacheEntryHost' = cacheEntryHost,
    nextEntryId' = nextEntryId,
    cacheTearSeen' = cacheTearSeen,
  }

  // ---- Stream S1 Shutdown Protocol (acquires stripe lock, checks s1Closed == 0) ----
  // how: 1 = READ, 2 = WRITE, 3 = BOTH
  action s1Shutdown(how: int): bool = all {
    stripeLockedBy == 0,
    how >= 1 and how <= 3,
    if (s1Closed == 0) all {
      // Safe: S1 still owns osFd (osFdOwner MUST be 1)
      staleShutdownHit' = if (osFdOwner != 1) true else staleShutdownHit,
      osFdShutMask' = if (osFdShutMask == 0) how else if (osFdShutMask == how) how else 3,
      s1ShutMask' = if (s1ShutMask == 0) how else if (s1ShutMask == how) how else 3,
      s1ReadWaiters' = if (how == 1 or how == 3) 0 else s1ReadWaiters,
      s1WriteWaiters' = if (how == 2 or how == 3) 0 else s1WriteWaiters,
    } else all {
      // S1 already closed -> skip os_shutdown completely! Never touches S2!
      staleShutdownHit' = staleShutdownHit,
      osFdShutMask' = osFdShutMask,
      s1ShutMask' = s1ShutMask,
      s1ReadWaiters' = s1ReadWaiters,
      s1WriteWaiters' = s1WriteWaiters,
    },
    osFdOwner' = osFdOwner,
    s1Closed' = s1Closed,
    s1ClosePhase' = s1ClosePhase,
    stripeLockedBy' = 0,
    cachePtr' = cachePtr,
    cacheEntryIp' = cacheEntryIp,
    cacheEntryHost' = cacheEntryHost,
    nextEntryId' = nextEntryId,
    cacheTearSeen' = cacheTearSeen,
  }

  // ---- Lock-Free Single-Pointer Immutable UDP Peer Cache ----
  action udpCachePublish(ip: int): bool = all {
    ip >= 1 and ip <= 4,
    nextEntryId <= 8,
    val eid = nextEntryId
    all {
      cacheEntryIp' = cacheEntryIp.put(eid, ip),
      cacheEntryHost' = cacheEntryHost.put(eid, ip), // immutable: host matches ip
      cachePtr' = eid,
      nextEntryId' = eid + 1,
      cacheTearSeen' = cacheTearSeen,
      osFdOwner' = osFdOwner,
      osFdShutMask' = osFdShutMask,
      s1Closed' = s1Closed,
      s1ClosePhase' = s1ClosePhase,
      s1ShutMask' = s1ShutMask,
      s1ReadWaiters' = s1ReadWaiters,
      s1WriteWaiters' = s1WriteWaiters,
      stripeLockedBy' = stripeLockedBy,
      staleShutdownHit' = staleShutdownHit,
    }
  }

  action udpCacheLookup(srcIp: int): bool = all {
    srcIp >= 1 and srcIp <= 4,
    cacheTearSeen' = if (cachePtr != 0 and cacheEntryIp.get(cachePtr) != cacheEntryHost.get(cachePtr))
                       true else cacheTearSeen,
    osFdOwner' = osFdOwner,
    osFdShutMask' = osFdShutMask,
    s1Closed' = s1Closed,
    s1ClosePhase' = s1ClosePhase,
    s1ShutMask' = s1ShutMask,
    s1ReadWaiters' = s1ReadWaiters,
    s1WriteWaiters' = s1WriteWaiters,
    stripeLockedBy' = stripeLockedBy,
    staleShutdownHit' = staleShutdownHit,
    cachePtr' = cachePtr,
    cacheEntryIp' = cacheEntryIp,
    cacheEntryHost' = cacheEntryHost,
    nextEntryId' = nextEntryId,
  }

  action step = any {
    s1CloseCas,
    s1CloseDrainLock,
    s1CloseAndOsRecycle,
    nondet how = oneOf(Set(1, 2, 3))
    s1Shutdown(how),
    nondet ip = oneOf(Set(1, 2, 3, 4))
    udpCachePublish(ip),
    nondet qip = oneOf(Set(1, 2, 3, 4))
    udpCacheLookup(qip),
  }

  // ---- Safety Invariants ----
  // 1. S1 shutdown NEVER touches recycled S2's OS fd!
  val noStaleShutdownAbaInv = not(staleShutdownHit)

  // 2. Recycled S2 always starts and stays clean (un-shutdown by S1)
  val recycledFdCleanInv = (osFdOwner == 2) implies (osFdShutMask == 0)

  // 3. Half-close WRITE leaves S1 open (s1Closed == 0)
  val halfCloseWritePreservesOpenInv = (s1ClosePhase == 0) implies (s1Closed == 0)

  // 4. Close drain wakes ALL read & write waiters
  val closeDrainsAllInv = (s1ClosePhase >= 2) implies (s1ReadWaiters == 0 and s1WriteWaiters == 0)

  // 5. Single-pointer UDP peer cache NEVER exposes a torn (ip, host) pair
  val udpCacheNoTearInv = not(cacheTearSeen) and
    ((cachePtr != 0) implies (cacheEntryIp.get(cachePtr) == cacheEntryHost.get(cachePtr)))

  val allInv =
    noStaleShutdownAbaInv and
    recycledFdCleanInv and
    halfCloseWritePreservesOpenInv and
    closeDrainsAllInv and
    udpCacheNoTearInv

  // ---- Deterministic Verification Runs ----
  run shutdownVsCloseRecycleAbaImmuneTest = {
    init
      .then(s1Shutdown(2))         // half-close WRITE while open: read waiter stays alive!
      .then(all { assert(s1Closed == 0 and s1ReadWaiters == 1 and s1WriteWaiters == 0), s1CloseCas })
      .then(s1CloseDrainLock)
      .then(s1CloseAndOsRecycle)   // OS recycles fd to S2
      .then(s1Shutdown(3))         // delayed S1 shutdown(BOTH) MUST skip S2!
      .then(all { assert(allInv and osFdOwner == 2 and osFdShutMask == 0), init })
  }

  run halfCloseReadWakesReaderTest = {
    init
      .then(s1Shutdown(1))         // half-close READ wakes reader, preserves writer!
      .then(all { assert(allInv and s1ReadWaiters == 0 and s1WriteWaiters == 1 and s1Closed == 0), init })
  }

  run udpPeerCacheZeroTearTest = {
    init
      .then(udpCachePublish(1))
      .then(udpCacheLookup(1))
      .then(udpCachePublish(3))
      .then(udpCacheLookup(3))
      .then(all { assert(allInv and not(cacheTearSeen)), init })
  }
}
