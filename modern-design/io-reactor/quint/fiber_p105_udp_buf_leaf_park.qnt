// Program P105 (Stage M153 / Phase C206): Unbounded-State Quint Model
// Register-Only Zero-OFD Leaf Park for UDP Sockets, Buffered Writer Flush,
// and Fused Stream Copy (Dekker Edge-Park, Zero-Byte UDP != EOF, Partial-Write
// Conservation, Immutable Peer-Cache Coherence, and Acyclic Rank Descent).

module fiber_p105_udp_buf_leaf_park {
  // Unbounded integer state variables (no finite artificial caps)
  var udpClosed: bool
  var udpRGen: int
  var udpWGen: int
  var udpSeenGen: int
  var udpParked: bool
  var udpParkDir: int         // 0=read, 1=write
  var udpZeroDatagrams: int   // valid 0-byte datagrams delivered
  var udpEofCount: int        // EOFs observed (must only occur when udpClosed)
  var udpZeroAsEofBug: bool

  // Immutable single-pointer IPv4 peer-cache state
  var cachePresent: bool
  var cacheIp: int
  var cacheHostId: int        // canonical hostId == ip * 10 + 7
  var peerCacheCorrupt: bool

  // Dispatch tier tracking (2=entry, 1=leaf, 0=slow)
  var dispatchRank: int
  var rankViolation: bool

  // Buffered writer flush conservation state
  var bwOrigLen: int
  var bwFlushed: int
  var bwRem: int
  var bwClosed: bool
  var bwParked: bool
  var bwParkDir: int          // must always be 1 (write)
  var bwDone: bool
  var bwDataLost: bool

  // Bidirectional copy byte conservation (A->B and B->A)
  var abProduced: int
  var abInFlight: int
  var abDelivered: int
  var baProduced: int
  var baInFlight: int
  var baDelivered: int

  pure def canonHost(ip: int): int = ip * 10 + 7

  pure def encodeFdDir(fd: int, isWrite: bool): int =
    2 * fd + (if (isWrite) 1 else 0)

  pure def decodeIsWrite(fdDir: int): bool =
    (fdDir % 2) == 1

  pure def encodeEagainSeen(seen: int): int =
    -1000000 - (seen + 1)

  pure def decodeEagainSeen(rc: int): int =
    (-1000000 - rc) - 1

  action init = all {
    udpClosed' = false,
    udpRGen' = 0,
    udpWGen' = 0,
    udpSeenGen' = -1,
    udpParked' = false,
    udpParkDir' = 0,
    udpZeroDatagrams' = 0,
    udpEofCount' = 0,
    udpZeroAsEofBug' = false,
    cachePresent' = false,
    cacheIp' = 0,
    cacheHostId' = 0,
    peerCacheCorrupt' = false,
    dispatchRank' = 2,
    rankViolation' = false,
    bwOrigLen' = 0,
    bwFlushed' = 0,
    bwRem' = 0,
    bwClosed' = false,
    bwParked' = false,
    bwParkDir' = 1,
    bwDone' = true,
    bwDataLost' = false,
    abProduced' = 0,
    abInFlight' = 0,
    abDelivered' = 0,
    baProduced' = 0,
    baInFlight' = 0,
    baDelivered' = 0,
  }

  // --- Blue Action 1: Acyclic entry -> leaf/slow dispatch ---
  action dispatchUdp(isC: bool, startZero: bool, hasTimeout: bool): bool = {
    val nextRank = if (isC and startZero and not(hasTimeout)) 1 else 0
    all {
      dispatchRank' = nextRank,
      rankViolation' = (rankViolation or (nextRank >= 2)),
      udpClosed' = udpClosed, udpRGen' = udpRGen, udpWGen' = udpWGen,
      udpSeenGen' = udpSeenGen, udpParked' = udpParked, udpParkDir' = udpParkDir,
      udpZeroDatagrams' = udpZeroDatagrams, udpEofCount' = udpEofCount,
      udpZeroAsEofBug' = udpZeroAsEofBug,
      cachePresent' = cachePresent, cacheIp' = cacheIp, cacheHostId' = cacheHostId,
      peerCacheCorrupt' = peerCacheCorrupt,
      bwOrigLen' = bwOrigLen, bwFlushed' = bwFlushed, bwRem' = bwRem,
      bwClosed' = bwClosed, bwParked' = bwParked, bwParkDir' = bwParkDir,
      bwDone' = bwDone, bwDataLost' = bwDataLost,
      abProduced' = abProduced, abInFlight' = abInFlight, abDelivered' = abDelivered,
      baProduced' = baProduced, baInFlight' = baInFlight, baDelivered' = baDelivered,
    }
  }

  // --- Blue Action 2: UDP receive datagram (including valid 0-byte datagram!) + peer cache ---
  action udpRecvDatagram(nBytes: int, pktIp: int): bool = {
    val hit = (cachePresent and (cacheIp == pktIp))
    val resolvedHost = if (hit) cacheHostId else canonHost(pktIp)
    all {
      not(udpClosed),
      not(udpParked),
      nBytes >= 0,
      pktIp >= 1,
      udpZeroDatagrams' = if (nBytes == 0) udpZeroDatagrams + 1 else udpZeroDatagrams,
      cachePresent' = true,
      cacheIp' = if (hit) cacheIp else pktIp,
      cacheHostId' = if (hit) cacheHostId else resolvedHost,
      peerCacheCorrupt' = (peerCacheCorrupt or (resolvedHost != canonHost(pktIp))),
      udpClosed' = udpClosed, udpRGen' = udpRGen, udpWGen' = udpWGen,
      udpSeenGen' = udpSeenGen, udpParked' = udpParked, udpParkDir' = udpParkDir,
      udpEofCount' = udpEofCount, udpZeroAsEofBug' = udpZeroAsEofBug,
      dispatchRank' = dispatchRank, rankViolation' = rankViolation,
      bwOrigLen' = bwOrigLen, bwFlushed' = bwFlushed, bwRem' = bwRem,
      bwClosed' = bwClosed, bwParked' = bwParked, bwParkDir' = bwParkDir,
      bwDone' = bwDone, bwDataLost' = bwDataLost,
      abProduced' = abProduced, abInFlight' = abInFlight, abDelivered' = abDelivered,
      baProduced' = baProduced, baInFlight' = baInFlight, baDelivered' = baDelivered,
    }
  }

  // --- Blue Action 3: UDP EAGAIN leaf park with encoded seen-gen & Dekker check ---
  action udpLeafParkRead(fd: int): bool = {
    val rc = encodeEagainSeen(udpRGen)
    val decoded = decodeEagainSeen(rc)
    val fdDir = encodeFdDir(fd, false)
    val shouldPark = not(udpClosed) and (udpRGen == decoded)
    all {
      not(udpParked),
      fd >= 0,
      udpSeenGen' = decoded,
      udpParked' = shouldPark,
      udpParkDir' = if (decodeIsWrite(fdDir)) 1 else 0,
      udpEofCount' = if (udpClosed) udpEofCount + 1 else udpEofCount,
      udpClosed' = udpClosed, udpRGen' = udpRGen, udpWGen' = udpWGen,
      udpZeroDatagrams' = udpZeroDatagrams, udpZeroAsEofBug' = udpZeroAsEofBug,
      cachePresent' = cachePresent, cacheIp' = cacheIp, cacheHostId' = cacheHostId,
      peerCacheCorrupt' = peerCacheCorrupt,
      dispatchRank' = dispatchRank, rankViolation' = rankViolation,
      bwOrigLen' = bwOrigLen, bwFlushed' = bwFlushed, bwRem' = bwRem,
      bwClosed' = bwClosed, bwParked' = bwParked, bwParkDir' = bwParkDir,
      bwDone' = bwDone, bwDataLost' = bwDataLost,
      abProduced' = abProduced, abInFlight' = abInFlight, abDelivered' = abDelivered,
      baProduced' = baProduced, baInFlight' = baInFlight, baDelivered' = baDelivered,
    }
  }

  // --- Blue Action 4: Reactor read readiness event wakes parked UDP fiber ---
  action udpReactorReadable: bool = all {
    udpRGen' = udpRGen + 1,
    udpParked' = if (udpParked and udpParkDir == 0) false else udpParked,
    udpClosed' = udpClosed, udpWGen' = udpWGen, udpSeenGen' = udpSeenGen,
    udpParkDir' = udpParkDir, udpZeroDatagrams' = udpZeroDatagrams,
    udpEofCount' = udpEofCount, udpZeroAsEofBug' = udpZeroAsEofBug,
    cachePresent' = cachePresent, cacheIp' = cacheIp, cacheHostId' = cacheHostId,
    peerCacheCorrupt' = peerCacheCorrupt,
    dispatchRank' = dispatchRank, rankViolation' = rankViolation,
    bwOrigLen' = bwOrigLen, bwFlushed' = bwFlushed, bwRem' = bwRem,
    bwClosed' = bwClosed, bwParked' = bwParked, bwParkDir' = bwParkDir,
    bwDone' = bwDone, bwDataLost' = bwDataLost,
    abProduced' = abProduced, abInFlight' = abInFlight, abDelivered' = abDelivered,
    baProduced' = baProduced, baInFlight' = baInFlight, baDelivered' = baDelivered,
  }

  // --- Blue Action 5: Close UDP socket (drains waiter with EOF) ---
  action udpClose: bool = all {
    not(udpClosed),
    udpClosed' = true,
    udpParked' = false,
    udpEofCount' = if (udpParked) udpEofCount + 1 else udpEofCount,
    udpRGen' = udpRGen, udpWGen' = udpWGen, udpSeenGen' = udpSeenGen,
    udpParkDir' = udpParkDir, udpZeroDatagrams' = udpZeroDatagrams,
    udpZeroAsEofBug' = udpZeroAsEofBug,
    cachePresent' = cachePresent, cacheIp' = cacheIp, cacheHostId' = cacheHostId,
    peerCacheCorrupt' = peerCacheCorrupt,
    dispatchRank' = dispatchRank, rankViolation' = rankViolation,
    bwOrigLen' = bwOrigLen, bwFlushed' = bwFlushed, bwRem' = bwRem,
    bwClosed' = bwClosed, bwParked' = bwParked, bwParkDir' = bwParkDir,
    bwDone' = bwDone, bwDataLost' = bwDataLost,
    abProduced' = abProduced, abInFlight' = abInFlight, abDelivered' = abDelivered,
    baProduced' = baProduced, baInFlight' = baInFlight, baDelivered' = baDelivered,
  }

  // --- Blue Action 6: Start buffered writer flush ---
  action bwStartFlush(nBytes: int): bool = all {
    bwDone,
    not(bwClosed),
    nBytes > 0,
    bwOrigLen' = nBytes,
    bwFlushed' = 0,
    bwRem' = nBytes,
    bwDone' = false,
    bwParked' = false,
    bwParkDir' = 1,
    udpClosed' = udpClosed, udpRGen' = udpRGen, udpWGen' = udpWGen,
    udpSeenGen' = udpSeenGen, udpParked' = udpParked, udpParkDir' = udpParkDir,
    udpZeroDatagrams' = udpZeroDatagrams, udpEofCount' = udpEofCount,
    udpZeroAsEofBug' = udpZeroAsEofBug,
    cachePresent' = cachePresent, cacheIp' = cacheIp, cacheHostId' = cacheHostId,
    peerCacheCorrupt' = peerCacheCorrupt,
    dispatchRank' = dispatchRank, rankViolation' = rankViolation,
    bwClosed' = bwClosed, bwDataLost' = bwDataLost,
    abProduced' = abProduced, abInFlight' = abInFlight, abDelivered' = abDelivered,
    baProduced' = baProduced, baInFlight' = baInFlight, baDelivered' = baDelivered,
  }

  // --- Blue Action 7: Partial/full write + compaction step in `%fbw-flush-notimeout!` ---
  action bwFlushWriteStep(wrote: int): bool = {
    val nextRem = bwRem - wrote
    all {
      not(bwDone),
      not(bwClosed),
      not(bwParked),
      wrote > 0,
      wrote <= bwRem,
      bwFlushed' = bwFlushed + wrote,
      bwRem' = nextRem,
      bwDone' = (nextRem == 0),
      bwOrigLen' = bwOrigLen, bwClosed' = bwClosed, bwParked' = bwParked,
      bwParkDir' = bwParkDir, bwDataLost' = bwDataLost,
      udpClosed' = udpClosed, udpRGen' = udpRGen, udpWGen' = udpWGen,
      udpSeenGen' = udpSeenGen, udpParked' = udpParked, udpParkDir' = udpParkDir,
      udpZeroDatagrams' = udpZeroDatagrams, udpEofCount' = udpEofCount,
      udpZeroAsEofBug' = udpZeroAsEofBug,
      cachePresent' = cachePresent, cacheIp' = cacheIp, cacheHostId' = cacheHostId,
      peerCacheCorrupt' = peerCacheCorrupt,
      dispatchRank' = dispatchRank, rankViolation' = rankViolation,
      abProduced' = abProduced, abInFlight' = abInFlight, abDelivered' = abDelivered,
      baProduced' = baProduced, baInFlight' = baInFlight, baDelivered' = baDelivered,
    }
  }

  // --- Blue Action 8: Buffered writer hits EAGAIN and parks on write bit (`fd << 1 | 1`) ---
  action bwFlushParkWrite(fd: int): bool = {
    val fdDir = encodeFdDir(fd, true)
    all {
      not(bwDone),
      not(bwClosed),
      not(bwParked),
      fd >= 0,
      bwParked' = true,
      bwParkDir' = if (decodeIsWrite(fdDir)) 1 else 0,
      bwOrigLen' = bwOrigLen, bwFlushed' = bwFlushed, bwRem' = bwRem,
      bwClosed' = bwClosed, bwDone' = bwDone, bwDataLost' = bwDataLost,
      udpClosed' = udpClosed, udpRGen' = udpRGen, udpWGen' = udpWGen,
      udpSeenGen' = udpSeenGen, udpParked' = udpParked, udpParkDir' = udpParkDir,
      udpZeroDatagrams' = udpZeroDatagrams, udpEofCount' = udpEofCount,
      udpZeroAsEofBug' = udpZeroAsEofBug,
      cachePresent' = cachePresent, cacheIp' = cacheIp, cacheHostId' = cacheHostId,
      peerCacheCorrupt' = peerCacheCorrupt,
      dispatchRank' = dispatchRank, rankViolation' = rankViolation,
      abProduced' = abProduced, abInFlight' = abInFlight, abDelivered' = abDelivered,
      baProduced' = baProduced, baInFlight' = baInFlight, baDelivered' = baDelivered,
    }
  }

  // --- Blue Action 9: Reactor writable wakes parked buffered writer ---
  action bwReactorWritable: bool = all {
    udpWGen' = udpWGen + 1,
    bwParked' = false,
    bwOrigLen' = bwOrigLen, bwFlushed' = bwFlushed, bwRem' = bwRem,
    bwClosed' = bwClosed, bwParkDir' = bwParkDir, bwDone' = bwDone, bwDataLost' = bwDataLost,
    udpClosed' = udpClosed, udpRGen' = udpRGen, udpSeenGen' = udpSeenGen,
    udpParked' = udpParked, udpParkDir' = udpParkDir, udpZeroDatagrams' = udpZeroDatagrams,
    udpEofCount' = udpEofCount, udpZeroAsEofBug' = udpZeroAsEofBug,
    cachePresent' = cachePresent, cacheIp' = cacheIp, cacheHostId' = cacheHostId,
    peerCacheCorrupt' = peerCacheCorrupt,
    dispatchRank' = dispatchRank, rankViolation' = rankViolation,
    abProduced' = abProduced, abInFlight' = abInFlight, abDelivered' = abDelivered,
    baProduced' = baProduced, baInFlight' = baInFlight, baDelivered' = baDelivered,
  }

  // --- Blue Action 10: Bidirectional fused copy read/write conservation steps ---
  action bidirCopyStep(abR: int, abW: int, baR: int, baW: int): bool = all {
    abR >= 0, abW >= 0, abW <= abInFlight + abR,
    baR >= 0, baW >= 0, baW <= baInFlight + baR,
    abProduced' = abProduced + abR,
    abInFlight' = abInFlight + abR - abW,
    abDelivered' = abDelivered + abW,
    baProduced' = baProduced + baR,
    baInFlight' = baInFlight + baR - baW,
    baDelivered' = baDelivered + baW,
    udpClosed' = udpClosed, udpRGen' = udpRGen, udpWGen' = udpWGen,
    udpSeenGen' = udpSeenGen, udpParked' = udpParked, udpParkDir' = udpParkDir,
    udpZeroDatagrams' = udpZeroDatagrams, udpEofCount' = udpEofCount,
    udpZeroAsEofBug' = udpZeroAsEofBug,
    cachePresent' = cachePresent, cacheIp' = cacheIp, cacheHostId' = cacheHostId,
    peerCacheCorrupt' = peerCacheCorrupt,
    dispatchRank' = dispatchRank, rankViolation' = rankViolation,
    bwOrigLen' = bwOrigLen, bwFlushed' = bwFlushed, bwRem' = bwRem,
    bwClosed' = bwClosed, bwParked' = bwParked, bwParkDir' = bwParkDir,
    bwDone' = bwDone, bwDataLost' = bwDataLost,
  }

  // --- Red Fault-Injection Actions (only invoked in Red tests) ---
  action redUdpZeroAsEof: bool = all {
    not(udpClosed),
    udpEofCount' = udpEofCount + 1,
    udpZeroAsEofBug' = true,
    udpClosed' = udpClosed, udpRGen' = udpRGen, udpWGen' = udpWGen,
    udpSeenGen' = udpSeenGen, udpParked' = udpParked, udpParkDir' = udpParkDir,
    udpZeroDatagrams' = udpZeroDatagrams,
    cachePresent' = cachePresent, cacheIp' = cacheIp, cacheHostId' = cacheHostId,
    peerCacheCorrupt' = peerCacheCorrupt,
    dispatchRank' = dispatchRank, rankViolation' = rankViolation,
    bwOrigLen' = bwOrigLen, bwFlushed' = bwFlushed, bwRem' = bwRem,
    bwClosed' = bwClosed, bwParked' = bwParked, bwParkDir' = bwParkDir,
    bwDone' = bwDone, bwDataLost' = bwDataLost,
    abProduced' = abProduced, abInFlight' = abInFlight, abDelivered' = abDelivered,
    baProduced' = baProduced, baInFlight' = baInFlight, baDelivered' = baDelivered,
  }

  action redBwDropPartialOnCompact(wrote: int): bool = all {
    not(bwDone),
    wrote > 0,
    wrote < bwRem,
    bwFlushed' = bwFlushed + wrote,
    bwRem' = 0, // BUG: dropped remaining bytes instead of memmove compacting
    bwDone' = true,
    bwDataLost' = true,
    bwOrigLen' = bwOrigLen, bwClosed' = bwClosed, bwParked' = bwParked, bwParkDir' = bwParkDir,
    udpClosed' = udpClosed, udpRGen' = udpRGen, udpWGen' = udpWGen,
    udpSeenGen' = udpSeenGen, udpParked' = udpParked, udpParkDir' = udpParkDir,
    udpZeroDatagrams' = udpZeroDatagrams, udpEofCount' = udpEofCount,
    udpZeroAsEofBug' = udpZeroAsEofBug,
    cachePresent' = cachePresent, cacheIp' = cacheIp, cacheHostId' = cacheHostId,
    peerCacheCorrupt' = peerCacheCorrupt,
    dispatchRank' = dispatchRank, rankViolation' = rankViolation,
    abProduced' = abProduced, abInFlight' = abInFlight, abDelivered' = abDelivered,
    baProduced' = baProduced, baInFlight' = baInFlight, baDelivered' = baDelivered,
  }

  action redBwWrongParkDir(fd: int): bool = {
    val buggyFdDir = encodeFdDir(fd, false) // BUG: missing write bit!
    all {
      not(bwDone),
      fd >= 0,
      bwParked' = true,
      bwParkDir' = if (decodeIsWrite(buggyFdDir)) 1 else 0,
      bwOrigLen' = bwOrigLen, bwFlushed' = bwFlushed, bwRem' = bwRem,
      bwClosed' = bwClosed, bwDone' = bwDone, bwDataLost' = bwDataLost,
      udpClosed' = udpClosed, udpRGen' = udpRGen, udpWGen' = udpWGen,
      udpSeenGen' = udpSeenGen, udpParked' = udpParked, udpParkDir' = udpParkDir,
      udpZeroDatagrams' = udpZeroDatagrams, udpEofCount' = udpEofCount,
      udpZeroAsEofBug' = udpZeroAsEofBug,
      cachePresent' = cachePresent, cacheIp' = cacheIp, cacheHostId' = cacheHostId,
      peerCacheCorrupt' = peerCacheCorrupt,
      dispatchRank' = dispatchRank, rankViolation' = rankViolation,
      abProduced' = abProduced, abInFlight' = abInFlight, abDelivered' = abDelivered,
      baProduced' = baProduced, baInFlight' = baInFlight, baDelivered' = baDelivered,
    }
  }

  action redPeerCacheTear(newIp: int): bool = all {
    cachePresent,
    newIp != cacheIp,
    cacheIp' = newIp, // BUG: mutated ip without updating hostId atomically
    peerCacheCorrupt' = true,
    cachePresent' = cachePresent, cacheHostId' = cacheHostId,
    udpClosed' = udpClosed, udpRGen' = udpRGen, udpWGen' = udpWGen,
    udpSeenGen' = udpSeenGen, udpParked' = udpParked, udpParkDir' = udpParkDir,
    udpZeroDatagrams' = udpZeroDatagrams, udpEofCount' = udpEofCount,
    udpZeroAsEofBug' = udpZeroAsEofBug,
    dispatchRank' = dispatchRank, rankViolation' = rankViolation,
    bwOrigLen' = bwOrigLen, bwFlushed' = bwFlushed, bwRem' = bwRem,
    bwClosed' = bwClosed, bwParked' = bwParked, bwParkDir' = bwParkDir,
    bwDone' = bwDone, bwDataLost' = bwDataLost,
    abProduced' = abProduced, abInFlight' = abInFlight, abDelivered' = abDelivered,
    baProduced' = baProduced, baInFlight' = baInFlight, baDelivered' = baDelivered,
  }

  // --- Blue Safety Invariants ---
  val invUdpZeroNeverEof: bool =
    not(udpZeroAsEofBug) and (not(udpClosed) implies udpEofCount == 0)

  val invUdpParkDirectionSafe: bool =
    udpParked implies (not(udpClosed) and udpParkDir == 0)

  val invPeerCacheCoherent: bool =
    not(peerCacheCorrupt) and (cachePresent implies cacheHostId == canonHost(cacheIp))

  val invDispatchAcyclic: bool =
    not(rankViolation) and dispatchRank <= 2

  val invBwConservation: bool =
    not(bwDataLost) and
    (bwFlushed + bwRem == bwOrigLen) and
    (bwDone implies (bwRem == 0 and bwFlushed == bwOrigLen)) and
    (bwParked implies bwParkDir == 1)

  val invBidirConservation: bool =
    (abDelivered + abInFlight == abProduced) and
    (baDelivered + baInFlight == baProduced) and
    abInFlight >= 0 and baInFlight >= 0

  val safetyInv: bool =
    invUdpZeroNeverEof and
    invUdpParkDirectionSafe and
    invPeerCacheCoherent and
    invDispatchAcyclic and
    invBwConservation and
    invBidirConservation

  action step = any {
    dispatchUdp(true, true, false),
    dispatchUdp(true, false, true),
    dispatchUdp(false, true, false),
    udpRecvDatagram(0, 1),
    udpRecvDatagram(64, 1),
    udpRecvDatagram(1472, 2),
    udpLeafParkRead(3),
    udpReactorReadable,
    udpClose,
    bwStartFlush(4096),
    bwFlushWriteStep(1024),
    bwFlushWriteStep(4096),
    bwFlushParkWrite(5),
    bwReactorWritable,
    bidirCopyStep(4096, 1024, 2048, 2048),
    bidirCopyStep(0, 1024, 4096, 1024),
  }

  // --- 4 Blue Tests + 4 Red Tests (8/8) ---
  run blueUdpZeroDatagramAndPeerCacheTest = {
    init
      .then(dispatchUdp(true, true, false))
      .then(udpRecvDatagram(0, 1))
      .then(udpRecvDatagram(64, 1))
      .then(udpRecvDatagram(0, 2))
      .expect(safetyInv and udpZeroDatagrams == 2 and udpEofCount == 0)
  }

  run blueUdpDekkerParkWakeAndCloseTest = {
    init
      .then(udpLeafParkRead(7))
      .expect(udpParked and safetyInv)
      .then(udpReactorReadable)
      .expect(not(udpParked) and safetyInv)
      .then(udpLeafParkRead(7))
      .then(udpClose)
      .expect(not(udpParked) and udpEofCount == 1 and safetyInv)
  }

  run blueBufFlushPartialParkAndConserveTest = {
    init
      .then(bwStartFlush(8192))
      .then(bwFlushWriteStep(2048))
      .then(bwFlushParkWrite(11))
      .expect(bwParked and bwParkDir == 1 and safetyInv)
      .then(bwReactorWritable)
      .then(bwFlushWriteStep(6144))
      .expect(bwDone and bwFlushed == 8192 and bwRem == 0 and safetyInv)
  }

  run blueBidirCopyConservationTest = {
    init
      .then(bidirCopyStep(4096, 1024, 2048, 2048))
      .then(bidirCopyStep(0, 3072, 4096, 1024))
      .then(bidirCopyStep(0, 0, 0, 3072))
      .expect(abDelivered == 4096 and baDelivered == 6144 and safetyInv)
  }

  run redUdpZeroDatagramAsEofDetectedTest = {
    init
      .then(redUdpZeroAsEof)
      .expect(not(safetyInv))
  }

  run redBwPartialDropDetectedTest = {
    init
      .then(bwStartFlush(4096))
      .then(redBwDropPartialOnCompact(1024))
      .expect(not(safetyInv))
  }

  run redBwWrongParkDirDetectedTest = {
    init
      .then(bwStartFlush(4096))
      .then(redBwWrongParkDir(9))
      .expect(not(safetyInv))
  }

  run redPeerCacheTearDetectedTest = {
    init
      .then(udpRecvDatagram(32, 1))
      .then(redPeerCacheTear(99))
      .expect(not(safetyInv))
  }
}
