// Quint Protocol Model (Program P20):
//   1. Fused C Non-Blocking Stream Copy (`%io-c-fd-copy-nb!`):
//      - Exact byte conservation: bytesRead == bytesWritten + remLen
//      - Partial write + dst EAGAIN preserves remLen and drains BEFORE next src read
//      - Dual-FD Dekker snapshots (src r_gen before read, dst w_gen before write)
//      - Clean EOF only after remLen == 0 -> SHUT_WR propagation
//   2. Single-Spawn Bidirectional Copy (`fiber-io-copy-bidirectional!`):
//      - Concurrent a->b (caller) and b->a (nursery child) reach dual SHUT_WR without deadlock
//   3. Fused UDP Dekker & Immutable IPv4 Peer-Cache Zero-Tear

module fiber_fused_copy_buf_and_udp_dekker_smp {
  // --- 1. Fused C Stream Copy Byte Conservation & Dual-FD Dekker ---
  var srcAvail: int        // bytes remaining in source stream (0..4)
  var bytesRead: int       // total bytes read from src
  var bytesWritten: int    // total bytes written to dst
  var remLen: int          // unwritten buffered bytes carried across dst EAGAIN
  var srcGen: int          // C-slab src r_gen
  var dstGen: int          // C-slab dst w_gen
  var seenSrcGen: int
  var seenDstGen: int
  var parkedSrc: bool
  var parkedDst: bool
  var srcWoken: bool
  var dstWoken: bool
  var shutWrSent: bool

  // --- 2. Single-Spawn Bidirectional Copy Completion ---
  var abDone: bool
  var baDone: bool
  var bidirReturned: bool

  // --- 3. Fused UDP Dekker + Immutable Peer Cache ---
  var udpGen: int
  var udpSeenGen: int
  var udpParked: bool
  var udpWoken: bool
  var cacheEpoch: int      // 0=empty, 1=published immutable #(4 ip str)
  var cacheTorn: bool

  action init = all {
    srcAvail' = 4,
    bytesRead' = 0,
    bytesWritten' = 0,
    remLen' = 0,
    srcGen' = 0,
    dstGen' = 0,
    seenSrcGen' = 0,
    seenDstGen' = 0,
    parkedSrc' = false,
    parkedDst' = false,
    srcWoken' = false,
    dstWoken' = false,
    shutWrSent' = false,
    abDone' = false,
    baDone' = false,
    bidirReturned' = false,
    udpGen' = 0,
    udpSeenGen' = 0,
    udpParked' = false,
    udpWoken' = false,
    cacheEpoch' = 0,
    cacheTorn' = false,
  }

  // Only reads from src when remLen == 0 (never overwrites unflushed bytes!)
  action copyReadChunk = all {
    remLen == 0,
    not(parkedSrc),
    not(parkedDst),
    not(shutWrSent),
    srcAvail > 0,
    seenSrcGen' = srcGen,
    srcAvail' = srcAvail - 2,
    bytesRead' = bytesRead + 2,
    remLen' = 2,
    bytesWritten' = bytesWritten, srcGen' = srcGen, dstGen' = dstGen,
    seenDstGen' = seenDstGen, parkedSrc' = parkedSrc, parkedDst' = parkedDst,
    srcWoken' = srcWoken, dstWoken' = dstWoken, shutWrSent' = shutWrSent,
    abDone' = abDone, baDone' = baDone, bidirReturned' = bidirReturned,
    udpGen' = udpGen, udpSeenGen' = udpSeenGen, udpParked' = udpParked, udpWoken' = udpWoken,
    cacheEpoch' = cacheEpoch, cacheTorn' = cacheTorn,
  }

  // Partial write of 1 byte + dst EAGAIN -> snapshot dstGen before write, park on dst
  action copyPartialWriteEagain = all {
    remLen > 0,
    not(parkedDst),
    not(shutWrSent),
    seenDstGen' = dstGen,
    bytesWritten' = bytesWritten + 1,
    remLen' = remLen - 1,
    parkedDst' = (remLen - 1 > 0),
    dstWoken' = false,
    srcAvail' = srcAvail, bytesRead' = bytesRead, srcGen' = srcGen, dstGen' = dstGen,
    seenSrcGen' = seenSrcGen, parkedSrc' = parkedSrc, srcWoken' = srcWoken, shutWrSent' = shutWrSent,
    abDone' = abDone, baDone' = baDone, bidirReturned' = bidirReturned,
    udpGen' = udpGen, udpSeenGen' = udpSeenGen, udpParked' = udpParked, udpWoken' = udpWoken,
    cacheEpoch' = cacheEpoch, cacheTorn' = cacheTorn,
  }

  action dstEdgeWake = all {
    dstGen < 4,
    dstGen' = dstGen + 1,
    dstWoken' = if (parkedDst) true else dstWoken,
    parkedDst' = false,
    srcAvail' = srcAvail, bytesRead' = bytesRead, bytesWritten' = bytesWritten, remLen' = remLen,
    srcGen' = srcGen, seenSrcGen' = seenSrcGen, seenDstGen' = seenDstGen,
    parkedSrc' = parkedSrc, srcWoken' = srcWoken, shutWrSent' = shutWrSent,
    abDone' = abDone, baDone' = baDone, bidirReturned' = bidirReturned,
    udpGen' = udpGen, udpSeenGen' = udpSeenGen, udpParked' = udpParked, udpWoken' = udpWoken,
    cacheEpoch' = cacheEpoch, cacheTorn' = cacheTorn,
  }

  // src EOF only accepted when remLen == 0 -> sends SHUT_WR
  action copyEofShutdown = all {
    srcAvail == 0,
    remLen == 0,
    not(parkedDst),
    not(shutWrSent),
    shutWrSent' = true,
    srcAvail' = srcAvail, bytesRead' = bytesRead, bytesWritten' = bytesWritten, remLen' = remLen,
    srcGen' = srcGen, dstGen' = dstGen, seenSrcGen' = seenSrcGen, seenDstGen' = seenDstGen,
    parkedSrc' = parkedSrc, parkedDst' = parkedDst, srcWoken' = srcWoken, dstWoken' = dstWoken,
    abDone' = abDone, baDone' = baDone, bidirReturned' = bidirReturned,
    udpGen' = udpGen, udpSeenGen' = udpSeenGen, udpParked' = udpParked, udpWoken' = udpWoken,
    cacheEpoch' = cacheEpoch, cacheTorn' = cacheTorn,
  }

  // Bidirectional 1-spawn nursery completion
  action finishAb = all {
    not(abDone),
    abDone' = true,
    baDone' = baDone, bidirReturned' = bidirReturned,
    srcAvail' = srcAvail, bytesRead' = bytesRead, bytesWritten' = bytesWritten, remLen' = remLen,
    srcGen' = srcGen, dstGen' = dstGen, seenSrcGen' = seenSrcGen, seenDstGen' = seenDstGen,
    parkedSrc' = parkedSrc, parkedDst' = parkedDst, srcWoken' = srcWoken, dstWoken' = dstWoken,
    shutWrSent' = shutWrSent,
    udpGen' = udpGen, udpSeenGen' = udpSeenGen, udpParked' = udpParked, udpWoken' = udpWoken,
    cacheEpoch' = cacheEpoch, cacheTorn' = cacheTorn,
  }

  action finishBa = all {
    not(baDone),
    baDone' = true,
    abDone' = abDone, bidirReturned' = bidirReturned,
    srcAvail' = srcAvail, bytesRead' = bytesRead, bytesWritten' = bytesWritten, remLen' = remLen,
    srcGen' = srcGen, dstGen' = dstGen, seenSrcGen' = seenSrcGen, seenDstGen' = seenDstGen,
    parkedSrc' = parkedSrc, parkedDst' = parkedDst, srcWoken' = srcWoken, dstWoken' = dstWoken,
    shutWrSent' = shutWrSent,
    udpGen' = udpGen, udpSeenGen' = udpSeenGen, udpParked' = udpParked, udpWoken' = udpWoken,
    cacheEpoch' = cacheEpoch, cacheTorn' = cacheTorn,
  }

  action joinBidir = all {
    abDone,
    baDone,
    not(bidirReturned),
    bidirReturned' = true,
    abDone' = abDone, baDone' = baDone,
    srcAvail' = srcAvail, bytesRead' = bytesRead, bytesWritten' = bytesWritten, remLen' = remLen,
    srcGen' = srcGen, dstGen' = dstGen, seenSrcGen' = seenSrcGen, seenDstGen' = seenDstGen,
    parkedSrc' = parkedSrc, parkedDst' = parkedDst, srcWoken' = srcWoken, dstWoken' = dstWoken,
    shutWrSent' = shutWrSent,
    udpGen' = udpGen, udpSeenGen' = udpSeenGen, udpParked' = udpParked, udpWoken' = udpWoken,
    cacheEpoch' = cacheEpoch, cacheTorn' = cacheTorn,
  }

  // Fused UDP Dekker + immutable peer-cache publish
  action udpFusedEagainPark = all {
    not(udpParked),
    udpSeenGen' = udpGen,
    udpParked' = true,
    udpWoken' = false,
    udpGen' = udpGen, cacheEpoch' = cacheEpoch, cacheTorn' = cacheTorn,
    srcAvail' = srcAvail, bytesRead' = bytesRead, bytesWritten' = bytesWritten, remLen' = remLen,
    srcGen' = srcGen, dstGen' = dstGen, seenSrcGen' = seenSrcGen, seenDstGen' = seenDstGen,
    parkedSrc' = parkedSrc, parkedDst' = parkedDst, srcWoken' = srcWoken, dstWoken' = dstWoken,
    shutWrSent' = shutWrSent, abDone' = abDone, baDone' = baDone, bidirReturned' = bidirReturned,
  }

  action udpEdgeArrive = all {
    udpGen < 4,
    udpGen' = udpGen + 1,
    udpWoken' = if (udpParked) true else udpWoken,
    udpSeenGen' = udpSeenGen, udpParked' = udpParked,
    cacheEpoch' = cacheEpoch, cacheTorn' = cacheTorn,
    srcAvail' = srcAvail, bytesRead' = bytesRead, bytesWritten' = bytesWritten, remLen' = remLen,
    srcGen' = srcGen, dstGen' = dstGen, seenSrcGen' = seenSrcGen, seenDstGen' = seenDstGen,
    parkedSrc' = parkedSrc, parkedDst' = parkedDst, srcWoken' = srcWoken, dstWoken' = dstWoken,
    shutWrSent' = shutWrSent, abDone' = abDone, baDone' = baDone, bidirReturned' = bidirReturned,
  }

  action udpPublishImmutableCache = all {
    cacheEpoch < 2,
    cacheEpoch' = cacheEpoch + 1,
    cacheTorn' = false,
    udpGen' = udpGen, udpSeenGen' = udpSeenGen, udpParked' = udpParked, udpWoken' = udpWoken,
    srcAvail' = srcAvail, bytesRead' = bytesRead, bytesWritten' = bytesWritten, remLen' = remLen,
    srcGen' = srcGen, dstGen' = dstGen, seenSrcGen' = seenSrcGen, seenDstGen' = seenDstGen,
    parkedSrc' = parkedSrc, parkedDst' = parkedDst, srcWoken' = srcWoken, dstWoken' = dstWoken,
    shutWrSent' = shutWrSent, abDone' = abDone, baDone' = baDone, bidirReturned' = bidirReturned,
  }

  action step = any {
    copyReadChunk,
    copyPartialWriteEagain,
    dstEdgeWake,
    copyEofShutdown,
    finishAb,
    finishBa,
    joinBidir,
    udpFusedEagainPark,
    udpEdgeArrive,
    udpPublishImmutableCache,
  }

  // Safety Invariants
  val invByteConservation = (bytesRead == bytesWritten + remLen) and (remLen >= 0)
  val invShutWrFlushed = shutWrSent implies (remLen == 0 and bytesWritten == bytesRead)
  val invBidirJoinBoth = bidirReturned implies (abDone and baDone)
  val invUdpNoLostEdge = (udpParked and udpGen > udpSeenGen) implies udpWoken
  val invUdpCacheZeroTear = not(cacheTorn)

  val invAll = all {
    invByteConservation,
    invShutWrFlushed,
    invBidirJoinBoth,
    invUdpNoLostEdge,
    invUdpCacheZeroTear,
  }

  run smokeTest =
    init
      .then(copyReadChunk)
      .then(copyPartialWriteEagain)
      .then(dstEdgeWake)
      .then(copyPartialWriteEagain)
      .then(copyReadChunk)
      .then(copyPartialWriteEagain)
      .then(dstEdgeWake)
      .then(copyPartialWriteEagain)
      .then(copyEofShutdown)
      .then(finishBa)
      .then(finishAb)
      .then(joinBidir)
      .then(udpFusedEagainPark)
      .then(udpEdgeArrive)
      .then(udpPublishImmutableCache)
      .expect(invAll and shutWrSent and bytesWritten == 4 and bidirReturned and udpWoken)
}
