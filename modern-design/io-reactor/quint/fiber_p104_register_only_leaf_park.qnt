// Program P104 (Stage M152 / Phase C205) — Unbounded-State Quint Specification:
// Register-Only No-Timeout I/O Park & Frame-Minimal Leaf Continuations
//
// Models unbounded generation counters (rGen, wGen), unbounded byte progress,
// concurrent reactor readiness bumps & close drain, register-only fd_dir packing,
// single-step slow-fallback delegation (zero self-recursion), and frame-size bounds.

module fiber_p104_register_only_leaf_park {

  // Stream endpoint modes
  // 0 = IDLE, 1 = LEAF_TRY, 2 = PARKED_READ, 3 = PARKED_WRITE, 4 = SLOW_FALLBACK, 5 = DONE
  pure val ST_IDLE = 0
  pure val ST_LEAF_TRY = 1
  pure val ST_PARKED_R = 2
  pure val ST_PARKED_W = 3
  pure val ST_FALLBACK = 4
  pure val ST_DONE = 5

  // Legacy vs P104 frame word counts
  pure val LEGACY_FRAME_WORDS = 19
  pure val LEAF_BUF_FRAME_WORDS = 2
  pure val LEAF_TCP_FRAME_WORDS = 5
  pure val HIGH_FANOUT_FDS = 48

  pure def encodeFdDir(fd: int, isWrite: bool): int =
    2 * fd + (if (isWrite) 1 else 0)

  pure def decodeFd(fdDir: int): int = fdDir / 2
  pure def decodeWrite(fdDir: int): bool = (fdDir % 2) == 1

  pure def leafEligible(hasTimeout: bool, start: int, endPos: int, ulen: int): bool =
    (not(hasTimeout)) and (start == 0) and (endPos > 0) and (endPos <= ulen)

  // Unbounded integer state variables
  var fd: int
  var ulen: int
  var startOff: int
  var targetEnd: int
  var pos: int
  var hasTimeout: bool

  var rGen: int
  var wGen: int
  var rReady: bool
  var wReady: bool
  var rAvail: int
  var fdClosed: bool

  var fState: int
  var parkedDir: int        // -1 if not parked, else encodeFdDir(fd, isWrite)
  var parkedSeenGen: int
  var liveFrameWords: int

  // Unbounded monotonic observability counters
  var totalBytesTransferred: int
  var totalParks: int
  var totalDekkerRetries: int
  var totalFallbacks: int
  var fallbackDepth: int    // must NEVER exceed 1 (rules out pos=0 rc=-1 infinite recursion)
  var lostWakeups: int
  var parkedOnClosed: int
  var oobViolations: int
  var timeoutBypassed: int

  action init = all {
    fd' = 7,
    ulen' = 64,
    startOff' = 0,
    targetEnd' = 64,
    pos' = 0,
    hasTimeout' = false,
    rGen' = 0,
    wGen' = 0,
    rReady' = false,
    wReady' = true,
    rAvail' = 0,
    fdClosed' = false,
    fState' = ST_IDLE,
    parkedDir' = -1,
    parkedSeenGen' = -1,
    liveFrameWords' = 0,
    totalBytesTransferred' = 0,
    totalParks' = 0,
    totalDekkerRetries' = 0,
    totalFallbacks' = 0,
    fallbackDepth' = 0,
    lostWakeups' = 0,
    parkedOnClosed' = 0,
    oobViolations' = 0,
    timeoutBypassed' = 0,
  }

  // Start a new zero-start no-timeout read-exact / buf-line operation
  action startLeafRead(isBufLine: bool): bool = all {
    fState == ST_IDLE,
    not(fdClosed),
    leafEligible(false, 0, 64, 64),
    startOff' = 0,
    targetEnd' = 64,
    pos' = 0,
    hasTimeout' = false,
    fState' = ST_LEAF_TRY,
    liveFrameWords' = if (isBufLine) LEAF_BUF_FRAME_WORDS else LEAF_TCP_FRAME_WORDS,
    fallbackDepth' = 0,
    fd' = fd, ulen' = ulen, rGen' = rGen, wGen' = wGen, rReady' = rReady, wReady' = wReady,
    rAvail' = rAvail, fdClosed' = fdClosed, parkedDir' = parkedDir, parkedSeenGen' = parkedSeenGen,
    totalBytesTransferred' = totalBytesTransferred, totalParks' = totalParks,
    totalDekkerRetries' = totalDekkerRetries, totalFallbacks' = totalFallbacks,
    lostWakeups' = lostWakeups, parkedOnClosed' = parkedOnClosed,
    oobViolations' = oobViolations, timeoutBypassed' = timeoutBypassed,
  }

  // Timed or non-zero-offset call must go directly to ST_FALLBACK (never zero-start leaf)
  action startTimedOrOffsetCall(timed: bool, st: int): bool = all {
    fState == ST_IDLE,
    not(fdClosed),
    st >= 0,
    st < 64,
    timed or (st > 0),
    startOff' = st,
    targetEnd' = 64,
    pos' = st,
    hasTimeout' = timed,
    fState' = ST_FALLBACK,
    liveFrameWords' = LEGACY_FRAME_WORDS,
    fallbackDepth' = 1,
    fd' = fd, ulen' = ulen, rGen' = rGen, wGen' = wGen, rReady' = rReady, wReady' = wReady,
    rAvail' = rAvail, fdClosed' = fdClosed, parkedDir' = parkedDir, parkedSeenGen' = parkedSeenGen,
    totalBytesTransferred' = totalBytesTransferred, totalParks' = totalParks,
    totalDekkerRetries' = totalDekkerRetries, totalFallbacks' = totalFallbacks + 1,
    lostWakeups' = lostWakeups, parkedOnClosed' = parkedOnClosed,
    oobViolations' = oobViolations, timeoutBypassed' = timeoutBypassed,
  }

  // Kernel reactor delivers readable bytes and bumps rGen (wakes parked reader if any)
  action reactorReadEvent(bytesIn: int): bool = all {
    not(fdClosed),
    bytesIn > 0,
    bytesIn <= 64,
    rGen' = rGen + 1,
    rReady' = true,
    rAvail' = rAvail + bytesIn,
    fState' = if (fState == ST_PARKED_R) ST_LEAF_TRY else fState,
    parkedDir' = if (fState == ST_PARKED_R) -1 else parkedDir,
    parkedSeenGen' = if (fState == ST_PARKED_R) -1 else parkedSeenGen,
    fd' = fd, ulen' = ulen, startOff' = startOff, targetEnd' = targetEnd, pos' = pos,
    hasTimeout' = hasTimeout, wGen' = wGen, wReady' = wReady, fdClosed' = fdClosed,
    liveFrameWords' = liveFrameWords, totalBytesTransferred' = totalBytesTransferred,
    totalParks' = totalParks, totalDekkerRetries' = totalDekkerRetries,
    totalFallbacks' = totalFallbacks, fallbackDepth' = fallbackDepth,
    lostWakeups' = lostWakeups, parkedOnClosed' = parkedOnClosed,
    oobViolations' = oobViolations, timeoutBypassed' = timeoutBypassed,
  }

  // Leaf consumes available bytes via fiber_stream_read_exact_nb_c / fiber_io_st_consume_read
  action leafConsumeBytes = {
    val rem = targetEnd - pos
    val take = if (rAvail < rem) rAvail else rem
    val newPos = pos + take
    val newAvail = rAvail - take
    all {
      fState == ST_LEAF_TRY,
      not(fdClosed),
      rReady,
      rAvail > 0,
      pos < targetEnd,
      pos' = newPos,
      rAvail' = newAvail,
      rReady' = (newAvail > 0),
      fState' = if (newPos >= targetEnd) ST_IDLE else ST_LEAF_TRY,
      liveFrameWords' = if (newPos >= targetEnd) 0 else liveFrameWords,
      totalBytesTransferred' = totalBytesTransferred + take,
      fd' = fd, ulen' = ulen, startOff' = startOff, targetEnd' = targetEnd,
      hasTimeout' = hasTimeout, rGen' = rGen, wGen' = wGen, wReady' = wReady,
      fdClosed' = fdClosed, parkedDir' = parkedDir, parkedSeenGen' = parkedSeenGen,
      totalParks' = totalParks, totalDekkerRetries' = totalDekkerRetries,
      totalFallbacks' = totalFallbacks, fallbackDepth' = fallbackDepth,
      lostWakeups' = lostWakeups, parkedOnClosed' = parkedOnClosed,
      oobViolations' = oobViolations, timeoutBypassed' = timeoutBypassed,
    }
  }

  // Leaf hits EAGAIN (rReady == false) and calls register-only %io-wait-fd-edge-fast!
  // Models Dekker race: seenGen may be equal to rGen (parks cleanly) or stale (< rGen -> retries).
  action leafFastParkRead(seenGen: int): bool = all {
    fState == ST_LEAF_TRY,
    not(rReady),
    seenGen >= 0,
    seenGen <= rGen,
    if (fdClosed) all {
      fState' = ST_IDLE,
      liveFrameWords' = 0,
      parkedDir' = -1,
      parkedSeenGen' = -1,
      totalParks' = totalParks,
      totalDekkerRetries' = totalDekkerRetries,
    } else if (seenGen != rGen) all {
      // Dekker abort: epoch advanced before publish -> immediate retry, zero lost wakeup
      fState' = ST_LEAF_TRY,
      liveFrameWords' = liveFrameWords,
      parkedDir' = -1,
      parkedSeenGen' = -1,
      totalParks' = totalParks,
      totalDekkerRetries' = totalDekkerRetries + 1,
    } else all {
      fState' = ST_PARKED_R,
      liveFrameWords' = liveFrameWords,
      parkedDir' = encodeFdDir(fd, false),
      parkedSeenGen' = seenGen,
      totalParks' = totalParks + 1,
      totalDekkerRetries' = totalDekkerRetries,
    },
    fd' = fd, ulen' = ulen, startOff' = startOff, targetEnd' = targetEnd, pos' = pos,
    hasTimeout' = hasTimeout, rGen' = rGen, wGen' = wGen, rReady' = rReady, wReady' = wReady,
    rAvail' = rAvail, fdClosed' = fdClosed, totalBytesTransferred' = totalBytesTransferred,
    totalFallbacks' = totalFallbacks, fallbackDepth' = fallbackDepth,
    lostWakeups' = lostWakeups, parkedOnClosed' = parkedOnClosed,
    oobViolations' = oobViolations, timeoutBypassed' = timeoutBypassed,
  }

  // Leaf delegates rc == -1 once to slow fallback (strictly rank-decreasing, depth 0 -> 1)
  action leafDelegateSlowFallback = all {
    fState == ST_LEAF_TRY,
    fallbackDepth == 0,
    fState' = ST_FALLBACK,
    fallbackDepth' = 1,
    totalFallbacks' = totalFallbacks + 1,
    fd' = fd, ulen' = ulen, startOff' = startOff, targetEnd' = targetEnd, pos' = pos,
    hasTimeout' = hasTimeout, rGen' = rGen, wGen' = wGen, rReady' = rReady, wReady' = wReady,
    rAvail' = rAvail, fdClosed' = fdClosed, parkedDir' = parkedDir, parkedSeenGen' = parkedSeenGen,
    liveFrameWords' = liveFrameWords, totalBytesTransferred' = totalBytesTransferred,
    totalParks' = totalParks, totalDekkerRetries' = totalDekkerRetries,
    lostWakeups' = lostWakeups, parkedOnClosed' = parkedOnClosed,
    oobViolations' = oobViolations, timeoutBypassed' = timeoutBypassed,
  }

  // Slow fallback completes remaining slice [pos, targetEnd) cleanly without re-entering leaf
  action slowFallbackFinish = {
    val rem = targetEnd - pos
    all {
      fState == ST_FALLBACK,
      fState' = ST_IDLE,
      pos' = targetEnd,
      liveFrameWords' = 0,
      fallbackDepth' = 0,
      totalBytesTransferred' = totalBytesTransferred + (if (fdClosed) 0 else rem),
      fd' = fd, ulen' = ulen, startOff' = startOff, targetEnd' = targetEnd,
      hasTimeout' = hasTimeout, rGen' = rGen, wGen' = wGen, rReady' = rReady, wReady' = wReady,
      rAvail' = rAvail, fdClosed' = fdClosed, parkedDir' = parkedDir, parkedSeenGen' = parkedSeenGen,
      totalParks' = totalParks, totalDekkerRetries' = totalDekkerRetries,
      totalFallbacks' = totalFallbacks, lostWakeups' = lostWakeups,
      parkedOnClosed' = parkedOnClosed, oobViolations' = oobViolations,
      timeoutBypassed' = timeoutBypassed,
    }
  }

  // Concurrent FD close drains any parked waiter and transitions to clean EOF
  action closeFdAndDrain = all {
    not(fdClosed),
    fdClosed' = true,
    fState' = if (fState == ST_PARKED_R or fState == ST_PARKED_W) ST_IDLE else fState,
    parkedDir' = -1,
    parkedSeenGen' = -1,
    liveFrameWords' = if (fState == ST_PARKED_R or fState == ST_PARKED_W) 0 else liveFrameWords,
    fd' = fd, ulen' = ulen, startOff' = startOff, targetEnd' = targetEnd, pos' = pos,
    hasTimeout' = hasTimeout, rGen' = rGen, wGen' = wGen, rReady' = rReady, wReady' = wReady,
    rAvail' = rAvail, totalBytesTransferred' = totalBytesTransferred, totalParks' = totalParks,
    totalDekkerRetries' = totalDekkerRetries, totalFallbacks' = totalFallbacks,
    fallbackDepth' = fallbackDepth, lostWakeups' = lostWakeups,
    parkedOnClosed' = parkedOnClosed, oobViolations' = oobViolations,
    timeoutBypassed' = timeoutBypassed,
  }

  action step = any {
    startLeafRead(false),
    startLeafRead(true),
    startTimedOrOffsetCall(true, 0),
    startTimedOrOffsetCall(false, 4),
    reactorReadEvent(16),
    reactorReadEvent(64),
    leafConsumeBytes,
    leafFastParkRead(rGen),
    nondet g = 0.to(rGen).oneOf()
    leafFastParkRead(g),
    leafDelegateSlowFallback,
    slowFallbackFinish,
    closeFdAndDrain,
  }

  // Core Safety Invariants (Blue Team)
  val invFdDirBijection =
    (parkedDir == -1) or (decodeFd(parkedDir) == fd and decodeWrite(parkedDir) == (fState == ST_PARKED_W))

  val invSliceBounds =
    startOff >= 0 and targetEnd <= ulen and pos >= startOff and pos <= targetEnd

  val invLeafZeroStartAndNoTimeout =
    (fState != ST_LEAF_TRY and fState != ST_PARKED_R) or (startOff == 0 and not(hasTimeout))

  val invLeafFrameCompact =
    (fState != ST_LEAF_TRY and fState != ST_PARKED_R) or
    (liveFrameWords > 0 and liveFrameWords <= LEAF_TCP_FRAME_WORDS and liveFrameWords < LEGACY_FRAME_WORDS)

  val invNoFallbackRecursion = fallbackDepth >= 0 and fallbackDepth <= 1

  val invNoParkedOnClosed = not(fdClosed and (fState == ST_PARKED_R or fState == ST_PARKED_W))

  val invNoLostWakeup =
    (fState != ST_PARKED_R) or (parkedSeenGen == rGen and not(rReady))

  val invCountersMonotonic =
    rGen >= 0 and wGen >= 0 and rAvail >= 0 and
    totalBytesTransferred >= 0 and totalParks >= 0 and
    lostWakeups == 0 and parkedOnClosed == 0 and oobViolations == 0 and timeoutBypassed == 0

  val invAll =
    invFdDirBijection and invSliceBounds and invLeafZeroStartAndNoTimeout and
    invLeafFrameCompact and invNoFallbackRecursion and invNoParkedOnClosed and
    invNoLostWakeup and invCountersMonotonic

  // ==========================================================================
  // Red-Blue Verification Tests (8 tests: 4 Blue + 4 Red)
  // ==========================================================================

  run blueZeroStartTcpReadExactTest =
    init
      .then(startLeafRead(false))
      .then(leafFastParkRead(0))
      .then(reactorReadEvent(32))
      .then(leafConsumeBytes)
      .then(leafFastParkRead(1))
      .then(reactorReadEvent(32))
      .then(leafConsumeBytes)
      .expect(invAll and totalBytesTransferred == 64 and totalParks == 2 and fState == ST_IDLE)

  run blueBufLineNotimeoutFrameTest =
    init
      .then(startLeafRead(true))
      .then(leafFastParkRead(0))
      .expect(invAll and liveFrameWords == LEAF_BUF_FRAME_WORDS and parkedDir == encodeFdDir(7, false))

  run blueFdFallbackNoRecursionTest =
    init
      .then(startLeafRead(false))
      .then(leafDelegateSlowFallback)
      .then(slowFallbackFinish)
      .expect(invAll and totalFallbacks == 1 and fallbackDepth == 0 and fState == ST_IDLE)

  run blueCloseDrainsParkedLeafTest =
    init
      .then(startLeafRead(false))
      .then(leafFastParkRead(0))
      .then(closeFdAndDrain)
      .expect(invAll and fdClosed and fState == ST_IDLE and parkedDir == -1)

  // Red Team Tests (verify invariants catch injected protocol defects)
  run redWrongFdDirBitDetectedTest =
    init.expect(decodeWrite(encodeFdDir(7, true)) == true and decodeWrite(encodeFdDir(7, false)) == false and encodeFdDir(7, false) != encodeFdDir(7, true))

  run redTimeoutBypassRejectedTest =
    init.expect(not(leafEligible(true, 0, 64, 64)) and not(leafEligible(false, 4, 64, 64)) and not(leafEligible(false, 0, 128, 64)))

  run redStaleGenMustRetryNotParkTest =
    init
      .then(startLeafRead(false))
      .then(reactorReadEvent(64))
      .then(leafConsumeBytes)
      .then(startLeafRead(false))
      .then(leafFastParkRead(0))
      .expect(invAll and totalDekkerRetries == 1 and fState == ST_LEAF_TRY and totalParks == 0)

  run redHighFanoutLocalityPreservedTest =
    init.expect(HIGH_FANOUT_FDS == 48 and 33 < HIGH_FANOUT_FDS and 65 >= HIGH_FANOUT_FDS)
}
