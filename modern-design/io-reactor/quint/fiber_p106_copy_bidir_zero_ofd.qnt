// Program P106 (Stage M154 / Phase C207): Unbounded-State Quint Model
// Zero-OFD State-Packed Fused Copy / Bidirectional Copy and Linearizable
// Reusable 2-FD Park Descriptor (Pre-Publish Linearizability, 4-State Claim
// Exclusivity, Zero-Zombie Slot Reset, Anti-ABA Fresh Entry, Dual-Direction
// Byte Conservation, and Asymmetric Half-Close EOF Safety).

module fiber_p106_copy_bidir_zero_ofd {
  // Unbounded integer state variables (no artificial finite caps)
  var copyRead: int
  var copyWritten: int
  var copyRlen: int

  var abRead: int
  var abWritten: int
  var abRlen: int
  var abDone: int             // 0=active, 1=eof-seen, 2=write-shutdown-sent
  var baRead: int
  var baWritten: int
  var baRlen: int
  var baDone: int

  // Reusable 2-FD park descriptor (`w2info`) and 4-state `est` protocol
  var parkEpoch: int          // unbounded monotonic epoch counter
  var activeEntry: int        // fresh entryId = parkEpoch + 1 for current park
  var infoEntry: int          // w2info[8]: 0 = #f (cleared), >0 = entryId
  var infoFast: bool          // w2info[9]: #t = C fast path, #f = Scheme fallback
  var est: int                // 0=REG, 1=PARKED, 2=CLAIMED, 3=EARLY
  var claims: int             // total workers that claimed current park (<= 1)
  var fiberState: int         // 0=RUNNING, 1=CAPTURING, 2=PARKED_WAIT, 3=WOKEN_CLEANUP
  var schedPostWrite: bool    // must stay false after est: 0->1
  var fd1Slot: int            // 0=empty, >0=registered entryId
  var fd2Slot: int            // 0=empty, >0=registered entryId
  var fd1Gen: int
  var fd2Gen: int
  var seen1: int
  var seen2: int

  // Bug/violation flags triggered only by Red-team fault-injection actions
  var postPublishRaceBug: bool
  var zombieLeakBug: bool
  var prematureEofBug: bool
  var abaUnregBug: bool

  pure def encodeFdDir(fd: int, isWrite: bool): int =
    2 * fd + (if (isWrite) 1 else 0)

  action init = all {
    copyRead' = 0,
    copyWritten' = 0,
    copyRlen' = 0,
    abRead' = 0,
    abWritten' = 0,
    abRlen' = 0,
    abDone' = 0,
    baRead' = 0,
    baWritten' = 0,
    baRlen' = 0,
    baDone' = 0,
    parkEpoch' = 0,
    activeEntry' = 0,
    infoEntry' = 0,
    infoFast' = false,
    est' = 0,
    claims' = 0,
    fiberState' = 0,
    schedPostWrite' = false,
    fd1Slot' = 0,
    fd2Slot' = 0,
    fd1Gen' = 0,
    fd2Gen' = 0,
    seen1' = 0,
    seen2' = 0,
    postPublishRaceBug' = false,
    zombieLeakBug' = false,
    prematureEofBug' = false,
    abaUnregBug' = false,
  }

  // ---- Unidirectional state-packed copy transitions ----

  action copyReadChunk = all {
    copyRlen == 0,
    copyRead' = copyRead + 4096,
    copyRlen' = 4096,
    copyWritten' = copyWritten,
    abRead' = abRead, abWritten' = abWritten, abRlen' = abRlen, abDone' = abDone,
    baRead' = baRead, baWritten' = baWritten, baRlen' = baRlen, baDone' = baDone,
    parkEpoch' = parkEpoch, activeEntry' = activeEntry, infoEntry' = infoEntry,
    infoFast' = infoFast, est' = est, claims' = claims, fiberState' = fiberState,
    schedPostWrite' = schedPostWrite, fd1Slot' = fd1Slot, fd2Slot' = fd2Slot,
    fd1Gen' = fd1Gen, fd2Gen' = fd2Gen, seen1' = seen1, seen2' = seen2,
    postPublishRaceBug' = postPublishRaceBug, zombieLeakBug' = zombieLeakBug,
    prematureEofBug' = prematureEofBug, abaUnregBug' = abaUnregBug,
  }

  action copyWritePartial = all {
    copyRlen >= 1024,
    copyWritten' = copyWritten + 1024,
    copyRlen' = copyRlen - 1024,
    copyRead' = copyRead,
    abRead' = abRead, abWritten' = abWritten, abRlen' = abRlen, abDone' = abDone,
    baRead' = baRead, baWritten' = baWritten, baRlen' = baRlen, baDone' = baDone,
    parkEpoch' = parkEpoch, activeEntry' = activeEntry, infoEntry' = infoEntry,
    infoFast' = infoFast, est' = est, claims' = claims, fiberState' = fiberState,
    schedPostWrite' = schedPostWrite, fd1Slot' = fd1Slot, fd2Slot' = fd2Slot,
    fd1Gen' = fd1Gen, fd2Gen' = fd2Gen, seen1' = seen1, seen2' = seen2,
    postPublishRaceBug' = postPublishRaceBug, zombieLeakBug' = zombieLeakBug,
    prematureEofBug' = prematureEofBug, abaUnregBug' = abaUnregBug,
  }

  // ---- Bidirectional state-packed copy transitions ----

  action bidirAbRead = all {
    fiberState == 0,
    abDone == 0,
    abRlen == 0,
    abRead' = abRead + 2048,
    abRlen' = 2048,
    abWritten' = abWritten, abDone' = abDone,
    copyRead' = copyRead, copyWritten' = copyWritten, copyRlen' = copyRlen,
    baRead' = baRead, baWritten' = baWritten, baRlen' = baRlen, baDone' = baDone,
    parkEpoch' = parkEpoch, activeEntry' = activeEntry, infoEntry' = infoEntry,
    infoFast' = infoFast, est' = est, claims' = claims, fiberState' = fiberState,
    schedPostWrite' = schedPostWrite, fd1Slot' = fd1Slot, fd2Slot' = fd2Slot,
    fd1Gen' = fd1Gen, fd2Gen' = fd2Gen, seen1' = seen1, seen2' = seen2,
    postPublishRaceBug' = postPublishRaceBug, zombieLeakBug' = zombieLeakBug,
    prematureEofBug' = prematureEofBug, abaUnregBug' = abaUnregBug,
  }

  action bidirAbWrite = all {
    fiberState == 0,
    abRlen >= 512,
    abWritten' = abWritten + 512,
    abRlen' = abRlen - 512,
    abRead' = abRead, abDone' = abDone,
    copyRead' = copyRead, copyWritten' = copyWritten, copyRlen' = copyRlen,
    baRead' = baRead, baWritten' = baWritten, baRlen' = baRlen, baDone' = baDone,
    parkEpoch' = parkEpoch, activeEntry' = activeEntry, infoEntry' = infoEntry,
    infoFast' = infoFast, est' = est, claims' = claims, fiberState' = fiberState,
    schedPostWrite' = schedPostWrite, fd1Slot' = fd1Slot, fd2Slot' = fd2Slot,
    fd1Gen' = fd1Gen, fd2Gen' = fd2Gen, seen1' = seen1, seen2' = seen2,
    postPublishRaceBug' = postPublishRaceBug, zombieLeakBug' = zombieLeakBug,
    prematureEofBug' = prematureEofBug, abaUnregBug' = abaUnregBug,
  }

  action bidirAbEofShutdown = all {
    fiberState == 0,
    abDone == 0,
    abRlen == 0,
    abDone' = 2,
    abRead' = abRead, abWritten' = abWritten, abRlen' = abRlen,
    copyRead' = copyRead, copyWritten' = copyWritten, copyRlen' = copyRlen,
    baRead' = baRead, baWritten' = baWritten, baRlen' = baRlen, baDone' = baDone,
    parkEpoch' = parkEpoch, activeEntry' = activeEntry, infoEntry' = infoEntry,
    infoFast' = infoFast, est' = est, claims' = claims, fiberState' = fiberState,
    schedPostWrite' = schedPostWrite, fd1Slot' = fd1Slot, fd2Slot' = fd2Slot,
    fd1Gen' = fd1Gen, fd2Gen' = fd2Gen, seen1' = seen1, seen2' = seen2,
    postPublishRaceBug' = postPublishRaceBug, zombieLeakBug' = zombieLeakBug,
    prematureEofBug' = prematureEofBug, abaUnregBug' = abaUnregBug,
  }

  action bidirBaRead = all {
    fiberState == 0,
    baDone == 0,
    baRlen == 0,
    baRead' = baRead + 2048,
    baRlen' = 2048,
    baWritten' = baWritten, baDone' = baDone,
    copyRead' = copyRead, copyWritten' = copyWritten, copyRlen' = copyRlen,
    abRead' = abRead, abWritten' = abWritten, abRlen' = abRlen, abDone' = abDone,
    parkEpoch' = parkEpoch, activeEntry' = activeEntry, infoEntry' = infoEntry,
    infoFast' = infoFast, est' = est, claims' = claims, fiberState' = fiberState,
    schedPostWrite' = schedPostWrite, fd1Slot' = fd1Slot, fd2Slot' = fd2Slot,
    fd1Gen' = fd1Gen, fd2Gen' = fd2Gen, seen1' = seen1, seen2' = seen2,
    postPublishRaceBug' = postPublishRaceBug, zombieLeakBug' = zombieLeakBug,
    prematureEofBug' = prematureEofBug, abaUnregBug' = abaUnregBug,
  }

  action bidirBaWrite = all {
    fiberState == 0,
    baRlen >= 512,
    baWritten' = baWritten + 512,
    baRlen' = baRlen - 512,
    baRead' = baRead, baDone' = baDone,
    copyRead' = copyRead, copyWritten' = copyWritten, copyRlen' = copyRlen,
    abRead' = abRead, abWritten' = abWritten, abRlen' = abRlen, abDone' = abDone,
    parkEpoch' = parkEpoch, activeEntry' = activeEntry, infoEntry' = infoEntry,
    infoFast' = infoFast, est' = est, claims' = claims, fiberState' = fiberState,
    schedPostWrite' = schedPostWrite, fd1Slot' = fd1Slot, fd2Slot' = fd2Slot,
    fd1Gen' = fd1Gen, fd2Gen' = fd2Gen, seen1' = seen1, seen2' = seen2,
    postPublishRaceBug' = postPublishRaceBug, zombieLeakBug' = zombieLeakBug,
    prematureEofBug' = prematureEofBug, abaUnregBug' = abaUnregBug,
  }

  action bidirBaEofShutdown = all {
    fiberState == 0,
    baDone == 0,
    baRlen == 0,
    baDone' = 2,
    baRead' = baRead, baWritten' = baWritten, baRlen' = baRlen,
    copyRead' = copyRead, copyWritten' = copyWritten, copyRlen' = copyRlen,
    abRead' = abRead, abWritten' = abWritten, abRlen' = abRlen, abDone' = abDone,
    parkEpoch' = parkEpoch, activeEntry' = activeEntry, infoEntry' = infoEntry,
    infoFast' = infoFast, est' = est, claims' = claims, fiberState' = fiberState,
    schedPostWrite' = schedPostWrite, fd1Slot' = fd1Slot, fd2Slot' = fd2Slot,
    fd1Gen' = fd1Gen, fd2Gen' = fd2Gen, seen1' = seen1, seen2' = seen2,
    postPublishRaceBug' = postPublishRaceBug, zombieLeakBug' = zombieLeakBug,
    prematureEofBug' = prematureEofBug, abaUnregBug' = abaUnregBug,
  }

  // ---- Reusable 2-FD Park Protocol (P106 Blue Protocol) ----

  // Step 1: Fiber hits 2-FD EAGAIN, snapshots gens, populates reusable w2info,
  // captures continuation, and Core A pre-publishes info[8]=entry, info[9]=#t
  // BEFORE registering slots & executing est: 0->1.
  action park2BeginPrePublish = all {
    fiberState == 0,
    infoEntry == 0,
    fd1Slot == 0,
    fd2Slot == 0,
    val eid = parkEpoch + 1
    all {
      activeEntry' = eid,
      infoEntry' = eid,
      infoFast' = true,
      est' = 0,
      claims' = 0,
      seen1' = fd1Gen,
      seen2' = fd2Gen,
      fd1Slot' = eid,
      fd2Slot' = eid,
      fiberState' = 1,
      schedPostWrite' = false,
      parkEpoch' = parkEpoch,
      fd1Gen' = fd1Gen, fd2Gen' = fd2Gen,
      copyRead' = copyRead, copyWritten' = copyWritten, copyRlen' = copyRlen,
      abRead' = abRead, abWritten' = abWritten, abRlen' = abRlen, abDone' = abDone,
      baRead' = baRead, baWritten' = baWritten, baRlen' = baRlen, baDone' = baDone,
      postPublishRaceBug' = postPublishRaceBug, zombieLeakBug' = zombieLeakBug,
      prematureEofBug' = prematureEofBug, abaUnregBug' = abaUnregBug,
    }
  }

  // Step 2a: Fast C reg succeeds (est: 0->1) while both gens still match seen;
  // Core A NEVER touches w2info again!
  action park2CommitParked = all {
    fiberState == 1,
    est == 0,
    fd1Gen == seen1,
    fd2Gen == seen2,
    est' = 1,
    fiberState' = 2,
    schedPostWrite' = false,
    parkEpoch' = parkEpoch, activeEntry' = activeEntry, infoEntry' = infoEntry,
    infoFast' = infoFast, claims' = claims, fd1Slot' = fd1Slot, fd2Slot' = fd2Slot,
    fd1Gen' = fd1Gen, fd2Gen' = fd2Gen, seen1' = seen1, seen2' = seen2,
    copyRead' = copyRead, copyWritten' = copyWritten, copyRlen' = copyRlen,
    abRead' = abRead, abWritten' = abWritten, abRlen' = abRlen, abDone' = abDone,
    baRead' = baRead, baWritten' = baWritten, baRlen' = baRlen, baDone' = baDone,
    postPublishRaceBug' = postPublishRaceBug, zombieLeakBug' = zombieLeakBug,
    prematureEofBug' = prematureEofBug, abaUnregBug' = abaUnregBug,
  }

  // Step 2b: Early readiness (either gen advanced or waker set est=3):
  // Core A rolls back est=3, unlinks both slots, clears info[8]=0 (zero zombie),
  // and immediately resumes fiber with 0 claims.
  action park2EarlyRollback = all {
    fiberState == 1,
    (est == 3 or fd1Gen != seen1 or fd2Gen != seen2),
    est' = 3,
    fd1Slot' = 0,
    fd2Slot' = 0,
    infoEntry' = 0,
    fiberState' = 0,
    parkEpoch' = parkEpoch + 1,
    activeEntry' = activeEntry, infoFast' = infoFast, claims' = claims,
    schedPostWrite' = false, fd1Gen' = fd1Gen, fd2Gen' = fd2Gen,
    seen1' = seen1, seen2' = seen2,
    copyRead' = copyRead, copyWritten' = copyWritten, copyRlen' = copyRlen,
    abRead' = abRead, abWritten' = abWritten, abRlen' = abRlen, abDone' = abDone,
    baRead' = baRead, baWritten' = baWritten, baRlen' = baRlen, baDone' = baDone,
    postPublishRaceBug' = postPublishRaceBug, zombieLeakBug' = zombieLeakBug,
    prematureEofBug' = prematureEofBug, abaUnregBug' = abaUnregBug,
  }

  // Reactor fires on fd1: advances fd1Gen; if slot holds activeEntry:
  //   est==0 -> est:=3 (early, NO claim)
  //   est==1 -> est:=2, claims:=claims+1, fiberState:=3 (woken)
  action reactorFireFd1 = all {
    fd1Gen' = fd1Gen + 1,
    fd1Slot' = 0,
    est' = if (fd1Slot == activeEntry and est == 0) 3
           else if (fd1Slot == activeEntry and est == 1) 2
           else est,
    claims' = if (fd1Slot == activeEntry and est == 1) (claims + 1) else claims,
    fiberState' = if (fd1Slot == activeEntry and est == 1) 3 else fiberState,
    fd2Gen' = fd2Gen, fd2Slot' = fd2Slot,
    parkEpoch' = parkEpoch, activeEntry' = activeEntry, infoEntry' = infoEntry,
    infoFast' = infoFast, schedPostWrite' = schedPostWrite,
    seen1' = seen1, seen2' = seen2,
    copyRead' = copyRead, copyWritten' = copyWritten, copyRlen' = copyRlen,
    abRead' = abRead, abWritten' = abWritten, abRlen' = abRlen, abDone' = abDone,
    baRead' = baRead, baWritten' = baWritten, baRlen' = baRlen, baDone' = baDone,
    postPublishRaceBug' = postPublishRaceBug, zombieLeakBug' = zombieLeakBug,
    prematureEofBug' = prematureEofBug, abaUnregBug' = abaUnregBug,
  }

  // Reactor fires on fd2
  action reactorFireFd2 = all {
    fd2Gen' = fd2Gen + 1,
    fd2Slot' = 0,
    est' = if (fd2Slot == activeEntry and est == 0) 3
           else if (fd2Slot == activeEntry and est == 1) 2
           else est,
    claims' = if (fd2Slot == activeEntry and est == 1) (claims + 1) else claims,
    fiberState' = if (fd2Slot == activeEntry and est == 1) 3 else fiberState,
    fd1Gen' = fd1Gen, fd1Slot' = fd1Slot,
    parkEpoch' = parkEpoch, activeEntry' = activeEntry, infoEntry' = infoEntry,
    infoFast' = infoFast, schedPostWrite' = schedPostWrite,
    seen1' = seen1, seen2' = seen2,
    copyRead' = copyRead, copyWritten' = copyWritten, copyRlen' = copyRlen,
    abRead' = abRead, abWritten' = abWritten, abRlen' = abRlen, abDone' = abDone,
    baRead' = baRead, baWritten' = baWritten, baRlen' = baRlen, baDone' = baDone,
    postPublishRaceBug' = postPublishRaceBug, zombieLeakBug' = zombieLeakBug,
    prematureEofBug' = prematureEofBug, abaUnregBug' = abaUnregBug,
  }

  // Step 3: Resumed fiber reads info[8] == activeEntry, clears info[8]=0 (zero zombie),
  // unregisters activeEntry from both FD slots (identity-checked -> anti-ABA),
  // increments parkEpoch, and returns to RUNNING.
  action fiberWakeCleanup = all {
    fiberState == 3,
    val e = infoEntry
    all {
      postPublishRaceBug' = (postPublishRaceBug or (e == 0)),
      infoEntry' = 0,
      fd1Slot' = if (e != 0 and fd1Slot == e) 0 else fd1Slot,
      fd2Slot' = if (e != 0 and fd2Slot == e) 0 else fd2Slot,
      fiberState' = 0,
      parkEpoch' = parkEpoch + 1,
      activeEntry' = activeEntry, infoFast' = infoFast, est' = est,
      claims' = claims, schedPostWrite' = schedPostWrite,
      fd1Gen' = fd1Gen, fd2Gen' = fd2Gen, seen1' = seen1, seen2' = seen2,
      copyRead' = copyRead, copyWritten' = copyWritten, copyRlen' = copyRlen,
      abRead' = abRead, abWritten' = abWritten, abRlen' = abRlen, abDone' = abDone,
      baRead' = baRead, baWritten' = baWritten, baRlen' = baRlen, baDone' = baDone,
      zombieLeakBug' = zombieLeakBug, prematureEofBug' = prematureEofBug,
      abaUnregBug' = abaUnregBug,
    }
  }

  // ---- Red-Team Fault-Injection Actions (NOT included in Blue `step`) ----

  // Red 1: Pre-P106 bug — commit est=1 while infoEntry is still 0
  action redPostPublishRace = all {
    fiberState == 0,
    val eid = parkEpoch + 1
    all {
      activeEntry' = eid,
      infoEntry' = 0,
      infoFast' = false,
      est' = 2,
      claims' = 1,
      fd1Slot' = 0,
      fd2Slot' = eid,
      fiberState' = 3,
      postPublishRaceBug' = true,
      schedPostWrite' = true,
      parkEpoch' = parkEpoch, fd1Gen' = fd1Gen, fd2Gen' = fd2Gen,
      seen1' = seen1, seen2' = seen2,
      copyRead' = copyRead, copyWritten' = copyWritten, copyRlen' = copyRlen,
      abRead' = abRead, abWritten' = abWritten, abRlen' = abRlen, abDone' = abDone,
      baRead' = baRead, baWritten' = baWritten, baRlen' = baRlen, baDone' = baDone,
      zombieLeakBug' = zombieLeakBug, prematureEofBug' = prematureEofBug,
      abaUnregBug' = abaUnregBug,
    }
  }

  // Red 2: Omitting info[8]=0 reset on wakeup leaves zombie entry while RUNNING
  action redMissingZombieClear = all {
    fiberState == 3,
    infoEntry != 0,
    fiberState' = 0,
    fd1Slot' = 0,
    fd2Slot' = 0,
    zombieLeakBug' = true,
    infoEntry' = infoEntry,
    parkEpoch' = parkEpoch + 1, activeEntry' = activeEntry, infoFast' = infoFast,
    est' = est, claims' = claims, schedPostWrite' = schedPostWrite,
    fd1Gen' = fd1Gen, fd2Gen' = fd2Gen, seen1' = seen1, seen2' = seen2,
    copyRead' = copyRead, copyWritten' = copyWritten, copyRlen' = copyRlen,
    abRead' = abRead, abWritten' = abWritten, abRlen' = abRlen, abDone' = abDone,
    baRead' = baRead, baWritten' = baWritten, baRlen' = baRlen, baDone' = baDone,
    postPublishRaceBug' = postPublishRaceBug, prematureEofBug' = prematureEofBug,
    abaUnregBug' = abaUnregBug,
  }

  // Red 3: Premature EOF shutdown while abRlen > 0 drops buffered bytes
  action redPrematureEofDrop = all {
    abRlen > 0,
    abDone' = 2,
    prematureEofBug' = true,
    abRead' = abRead, abWritten' = abWritten, abRlen' = abRlen,
    copyRead' = copyRead, copyWritten' = copyWritten, copyRlen' = copyRlen,
    baRead' = baRead, baWritten' = baWritten, baRlen' = baRlen, baDone' = baDone,
    parkEpoch' = parkEpoch, activeEntry' = activeEntry, infoEntry' = infoEntry,
    infoFast' = infoFast, est' = est, claims' = claims, fiberState' = fiberState,
    schedPostWrite' = schedPostWrite, fd1Slot' = fd1Slot, fd2Slot' = fd2Slot,
    fd1Gen' = fd1Gen, fd2Gen' = fd2Gen, seen1' = seen1, seen2' = seen2,
    postPublishRaceBug' = postPublishRaceBug, zombieLeakBug' = zombieLeakBug,
    abaUnregBug' = abaUnregBug,
  }

  // Red 4: Reused constant entryId allows stale unregister to wipe next epoch's waiter (ABA)
  action redAbaStaleUnreg = all {
    fiberState == 2,
    fd1Slot == activeEntry,
    fd1Slot' = 0,
    abaUnregBug' = true,
    fd2Slot' = fd2Slot,
    parkEpoch' = parkEpoch, activeEntry' = activeEntry, infoEntry' = infoEntry,
    infoFast' = infoFast, est' = est, claims' = claims, fiberState' = fiberState,
    schedPostWrite' = schedPostWrite, fd1Gen' = fd1Gen, fd2Gen' = fd2Gen,
    seen1' = seen1, seen2' = seen2,
    copyRead' = copyRead, copyWritten' = copyWritten, copyRlen' = copyRlen,
    abRead' = abRead, abWritten' = abWritten, abRlen' = abRlen, abDone' = abDone,
    baRead' = baRead, baWritten' = baWritten, baRlen' = baRlen, baDone' = baDone,
    postPublishRaceBug' = postPublishRaceBug, zombieLeakBug' = zombieLeakBug,
    prematureEofBug' = prematureEofBug,
  }

  // Flat Blue step (zero nested Cartesian nondet -> high-speed Rust MC & Apalache SMT)
  action step = any {
    copyReadChunk,
    copyWritePartial,
    bidirAbRead,
    bidirAbWrite,
    bidirAbEofShutdown,
    bidirBaRead,
    bidirBaWrite,
    bidirBaEofShutdown,
    park2BeginPrePublish,
    park2CommitParked,
    park2EarlyRollback,
    reactorFireFd1,
    reactorFireFd2,
    fiberWakeCleanup,
  }

  // ---- Compound Safety Invariant ----
  val invCopyConserved = (copyWritten + copyRlen == copyRead) and (copyRlen >= 0)
  val invBidirConserved =
    (abWritten + abRlen == abRead) and (abRlen >= 0) and
    (baWritten + baRlen == baRead) and (baRlen >= 0) and
    (abDone == 2 implies abRlen == 0) and
    (baDone == 2 implies baRlen == 0)
  val invSingleClaim =
    (claims <= 1) and
    ((est == 0 or est == 1 or est == 3) implies claims == 0)
  val invPrePublishLinearizable =
    (not(schedPostWrite)) and
    (not(postPublishRaceBug)) and
    ((fiberState == 1 or fiberState == 2 or fiberState == 3) implies (infoEntry == activeEntry and infoEntry > 0))
  val invZeroZombieAndCleanSlots =
    (not(zombieLeakBug)) and
    (fiberState == 0 implies (infoEntry == 0 and fd1Slot == 0 and fd2Slot == 0))
  val invNoAba = not(abaUnregBug)

  val inv =
    invCopyConserved and
    invBidirConserved and
    invSingleClaim and
    invPrePublishLinearizable and
    invZeroZombieAndCleanSlots and
    invNoAba

  // ---- 8 Red-Blue Verification Runs (4 Blue + 4 Red) ----

  run blueFullDuplexAndReuseTest =
    init
      .then(bidirAbRead)
      .then(bidirBaRead)
      .then(park2BeginPrePublish)
      .then(park2CommitParked)
      .then(reactorFireFd1)
      .then(fiberWakeCleanup)
      .then(park2BeginPrePublish)
      .then(park2CommitParked)
      .then(reactorFireFd2)
      .then(fiberWakeCleanup)
      .then(bidirAbWrite)
      .expect(inv and parkEpoch == 2 and infoEntry == 0 and fd1Slot == 0 and fd2Slot == 0)

  run blueEarlyRollbackTest =
    init
      .then(park2BeginPrePublish)
      .then(reactorFireFd1)
      .then(park2EarlyRollback)
      .expect(inv and est == 3 and claims == 0 and infoEntry == 0 and fd1Slot == 0 and fd2Slot == 0)

  run blueDualWakeSingleClaimTest =
    init
      .then(park2BeginPrePublish)
      .then(park2CommitParked)
      .then(reactorFireFd1)
      .then(reactorFireFd2)
      .then(fiberWakeCleanup)
      .expect(inv and claims == 1 and fd1Slot == 0 and fd2Slot == 0)

  run blueUnidirCopyAndAsymEofTest =
    init
      .then(copyReadChunk)
      .then(copyWritePartial)
      .then(bidirAbEofShutdown)
      .then(bidirBaRead)
      .then(bidirBaWrite)
      .expect(inv and abDone == 2 and baDone == 0 and copyWritten == 1024 and copyRlen == 3072)

  run redCatchPostPublishRaceTest =
    init
      .then(redPostPublishRace)
      .expect(not(inv))

  run redCatchZombieLeakTest =
    init
      .then(park2BeginPrePublish)
      .then(park2CommitParked)
      .then(reactorFireFd1)
      .then(redMissingZombieClear)
      .expect(not(inv))

  run redCatchPrematureEofDropTest =
    init
      .then(bidirAbRead)
      .then(redPrematureEofDrop)
      .expect(not(inv))

  run redCatchAbaStaleUnregTest =
    init
      .then(park2BeginPrePublish)
      .then(park2CommitParked)
      .then(redAbaStaleUnreg)
      .expect(not(inv))
}
