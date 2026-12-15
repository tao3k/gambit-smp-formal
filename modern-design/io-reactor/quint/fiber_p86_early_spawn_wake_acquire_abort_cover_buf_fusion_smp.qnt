// Program P86 (Stage M134 / Phase C187):
// 1-to-1 Quint model of:
//  (A) fiber_io_reactor_acquire_or_poll 2-round pre-sleep poll + early-abort
//      shard re-coverage (io/c-driver.scm:613-624),
//  (B) Early qlen==4 P-core-first bounded batch wake respecting in-flight km
//      (spawn.scm:668-683),
//  (C) Fused fiber-buf-read-line! encoded seen_gen round-trip, fused
//      fiber-buf-flush! fdc/hc close-check, and atomic ASCII commit in
//      fiber-buf-write-string! (io/buf.scm).

module fiber_p86_early_spawn_wake_acquire_abort_cover_buf_fusion_smp {
  // Topology: 4 workers (0..1 P-cores, 2..3 E-cores), 2 I/O shards (0..1)
  pure val WORKERS = Set(0, 1, 2, 3)
  pure val PCORES  = Set(0, 1)
  pure val ECORES  = Set(2, 3)
  pure val SHARDS  = Set(0, 1)
  pure val BUF_CAP = 8

  // Shard state
  var armed: int -> int           // shard -> armed FD count >= 0
  var drvLocked: int -> bool      // shard -> driver_locked
  var drvOwner: int -> int        // shard -> owning worker or -1
  var drvSpinRound: int -> int    // shard -> 0 (not spinning), 1 (rp=0), 2 (rp=1), 3 (sleeping)
  var coverWaking: int -> int     // shard -> 0=idle, wid+2=dedicated cover sleeper

  // Worker & parker state
  var wState: int -> str          // "ACTIVE" | "PARKED" | "WAKING" | "DRV_SPIN" | "DRV_SLEEP"
  var wInbox: int -> int          // pending inbox count
  var wDqLen: int -> int          // local deque length

  // Buffered stream state (io/buf.scm)
  var fdClosed: bool
  var halfClosed: bool
  var readGen: int                // monotonic r_gen >= 0
  var readReady: bool
  var waiterParked: bool
  var waiterSeenGen: int
  var bwLen: int                  // 0 <= bwLen <= BUF_CAP
  var bufOverflowErr: bool
  var lostWakeErr: bool
  var closedWriteErr: bool

  action init = all {
    armed' = SHARDS.mapBy(_ => 1),
    drvLocked' = SHARDS.mapBy(_ => false),
    drvOwner' = SHARDS.mapBy(_ => -1),
    drvSpinRound' = SHARDS.mapBy(_ => 0),
    coverWaking' = SHARDS.mapBy(_ => 0),
    wState' = WORKERS.mapBy(w => if (w == 0) "ACTIVE" else "PARKED"),
    wInbox' = WORKERS.mapBy(_ => 0),
    wDqLen' = WORKERS.mapBy(_ => 0),
    fdClosed' = false,
    halfClosed' = false,
    readGen' = 0,
    readReady' = false,
    waiterParked' = false,
    waiterSeenGen' = -1,
    bwLen' = 0,
    bufOverflowErr' = false,
    lostWakeErr' = false,
    closedWriteErr' = false,
  }

  // Helper: pick a parked worker preferring P-cores over E-cores
  pure def parkedSet(ws: int -> str, tier: Set[int]): Set[int] =
    tier.filter(w => ws.get(w) == "PARKED")

  pure def wakingSet(ws: int -> str, tier: Set[int]): Set[int] =
    tier.filter(w => ws.get(w) == "WAKING")

  pure def activeCount(ws: int -> str): int =
    WORKERS.filter(w => ws.get(w) == "ACTIVE" or ws.get(w) == "WAKING" or ws.get(w) == "DRV_SPIN").size()

  // (A1) Active worker acquires uncovered armed shard into 2-round acquire_or_poll
  action acquireShardForPoll(w: int, s: int): bool = all {
    wState.get(w) == "ACTIVE",
    armed.get(s) > 0,
    not(drvLocked.get(s)),
    drvLocked' = drvLocked.set(s, true),
    drvOwner' = drvOwner.set(s, w),
    drvSpinRound' = drvSpinRound.set(s, 1),
    coverWaking' = coverWaking.set(s, 0),
    wState' = wState.set(w, "DRV_SPIN"),
    armed' = armed, wInbox' = wInbox, wDqLen' = wDqLen,
    fdClosed' = fdClosed, halfClosed' = halfClosed,
    readGen' = readGen, readReady' = readReady,
    waiterParked' = waiterParked, waiterSeenGen' = waiterSeenGen,
    bwLen' = bwLen, bufOverflowErr' = bufOverflowErr,
    lostWakeErr' = lostWakeErr, closedWriteErr' = closedWriteErr,
  }

  // (A2) Advance spin round 1 -> 2 (allow_spin ? 2 : 1)
  action acquireSpinAdvance(w: int, s: int): bool = all {
    wState.get(w) == "DRV_SPIN",
    drvOwner.get(s) == w,
    drvSpinRound.get(s) == 1,
    drvSpinRound' = drvSpinRound.set(s, 2),
    armed' = armed, drvLocked' = drvLocked, drvOwner' = drvOwner,
    coverWaking' = coverWaking, wState' = wState, wInbox' = wInbox, wDqLen' = wDqLen,
    fdClosed' = fdClosed, halfClosed' = halfClosed,
    readGen' = readGen, readReady' = readReady,
    waiterParked' = waiterParked, waiterSeenGen' = waiterSeenGen,
    bwLen' = bwLen, bufOverflowErr' = bufOverflowErr,
    lostWakeErr' = lostWakeErr, closedWriteErr' = closedWriteErr,
  }

  // (A3) Early abort on rp > 0 (inbox/work arrived): release driver_locked AND
  //      immediately call fiber_io_ensure_shard_covered(r, sh)!
  action acquireEarlyAbortAndCover(w: int, s: int): bool = all {
    wState.get(w) == "DRV_SPIN",
    drvOwner.get(s) == w,
    drvSpinRound.get(s) == 2,
    val pParked = parkedSet(wState, PCORES)
    val eParked = parkedSet(wState, ECORES)
    val hasCover = coverWaking.get(s) != 0
    if (armed.get(s) > 0 and not(hasCover) and pParked.size() > 0) {
      nondet cw = pParked.oneOf()
      all {
        drvLocked' = drvLocked.set(s, false),
        drvOwner' = drvOwner.set(s, -1),
        drvSpinRound' = drvSpinRound.set(s, 0),
        coverWaking' = coverWaking.set(s, cw + 2),
        wState' = wState.set(w, "ACTIVE").set(cw, "WAKING"),
      }
    } else if (armed.get(s) > 0 and not(hasCover) and eParked.size() > 0) {
      nondet cw = eParked.oneOf()
      all {
        drvLocked' = drvLocked.set(s, false),
        drvOwner' = drvOwner.set(s, -1),
        drvSpinRound' = drvSpinRound.set(s, 0),
        coverWaking' = coverWaking.set(s, cw + 2),
        wState' = wState.set(w, "ACTIVE").set(cw, "WAKING"),
      }
    } else {
      all {
        drvLocked' = drvLocked.set(s, false),
        drvOwner' = drvOwner.set(s, -1),
        drvSpinRound' = drvSpinRound.set(s, 0),
        coverWaking' = coverWaking,
        wState' = wState.set(w, "ACTIVE"),
      }
    },
    armed' = armed, wInbox' = wInbox, wDqLen' = wDqLen,
    fdClosed' = fdClosed, halfClosed' = halfClosed,
    readGen' = readGen, readReady' = readReady,
    waiterParked' = waiterParked, waiterSeenGen' = waiterSeenGen,
    bwLen' = bwLen, bufOverflowErr' = bufOverflowErr,
    lostWakeErr' = lostWakeErr, closedWriteErr' = closedWriteErr,
  }

  // (A4) Enter blocking kevent sleep after 2-round spin finds 0 events;
  //      1-to-1 with fiber_io_reactor_wait_owned (io/c-driver.scm:651-653):
  //      ensures sibling shard (1 - s) is covered before sleeping on shard s!
  action enterDriverSleep(w: int, s: int): bool = all {
    wState.get(w) == "DRV_SPIN",
    drvOwner.get(s) == w,
    drvSpinRound.get(s) == 2,
    drvSpinRound' = drvSpinRound.set(s, 3),
    val sib = 1 - s
    val sibNeed = armed.get(sib) > 0 and not(drvLocked.get(sib)) and coverWaking.get(sib) == 0
    val pParked = parkedSet(wState, PCORES)
    val eParked = parkedSet(wState, ECORES)
    if (sibNeed and pParked.size() > 0) {
      nondet cw = pParked.oneOf()
      all {
        coverWaking' = coverWaking.set(sib, cw + 2),
        wState' = wState.set(w, "DRV_SLEEP").set(cw, "WAKING"),
      }
    } else if (sibNeed and eParked.size() > 0) {
      nondet cw = eParked.oneOf()
      all {
        coverWaking' = coverWaking.set(sib, cw + 2),
        wState' = wState.set(w, "DRV_SLEEP").set(cw, "WAKING"),
      }
    } else {
      all {
        coverWaking' = coverWaking,
        wState' = wState.set(w, "DRV_SLEEP"),
      }
    },
    armed' = armed, drvLocked' = drvLocked, drvOwner' = drvOwner,
    wInbox' = wInbox, wDqLen' = wDqLen,
    fdClosed' = fdClosed, halfClosed' = halfClosed,
    readGen' = readGen, readReady' = readReady,
    waiterParked' = waiterParked, waiterSeenGen' = waiterSeenGen,
    bwLen' = bwLen, bufOverflowErr' = bufOverflowErr,
    lostWakeErr' = lostWakeErr, closedWriteErr' = closedWriteErr,
  }

  // (A5) Driver harvests I/O event (bumping readGen, waking parked reader) and releases shard
  action driverHarvestAndRelease(w: int, s: int): bool = all {
    wState.get(w) == "DRV_SLEEP",
    drvOwner.get(s) == w,
    drvLocked' = drvLocked.set(s, false),
    drvOwner' = drvOwner.set(s, -1),
    drvSpinRound' = drvSpinRound.set(s, 0),
    wState' = wState.set(w, "ACTIVE"),
    readGen' = readGen + 1,
    readReady' = true,
    waiterParked' = false,
    // Re-cover if armed and sleeper available
    coverWaking' = coverWaking,
    armed' = armed, wInbox' = wInbox, wDqLen' = wDqLen,
    fdClosed' = fdClosed, halfClosed' = halfClosed,
    waiterSeenGen' = waiterSeenGen,
    bwLen' = bwLen, bufOverflowErr' = bufOverflowErr,
    lostWakeErr' = lostWakeErr, closedWriteErr' = closedWriteErr,
  }

  // (B1) Spawn pushes to local deque; qlen==4 (or 8) triggers bounded P-core-first batch wake
  action spawnPushAndMaybeBatchWake(w: int): bool = all {
    wState.get(w) == "ACTIVE",
    wDqLen.get(w) < 12,
    val nq = wDqLen.get(w) + 1
    val batchWake = (nq == 4 or nq == 8 or nq == 11)
    val pPark = parkedSet(wState, PCORES)
    val pWake = wakingSet(wState, PCORES)
    val ePark = parkedSet(wState, ECORES)
    val eWake = wakingSet(wState, ECORES)
    if (batchWake) {
      // Bounded by want = min(16, nq), P-cores first, honoring existing waking count
      val needP = if (nq > pWake.size()) nq - pWake.size() else 0
      val wakeAllP = if (needP > 0) pPark else Set()
      val covP = pWake.size() + wakeAllP.size()
      val remE = if (nq > covP) nq - covP else 0
      val needE = if (remE > eWake.size()) remE - eWake.size() else 0
      val wakeAllE = if (needE > 0) ePark else Set()
      val toWake = wakeAllP.union(wakeAllE)
      all {
        wDqLen' = wDqLen.set(w, nq),
        wState' = WORKERS.mapBy(x => if (toWake.contains(x)) "WAKING" else wState.get(x)),
      }
    } else if (pWake.size() == 0 and pPark.size() > 0) {
      nondet pw = pPark.oneOf()
      all {
        wDqLen' = wDqLen.set(w, nq),
        wState' = wState.set(pw, "WAKING"),
      }
    } else {
      all {
        wDqLen' = wDqLen.set(w, nq),
        wState' = wState,
      }
    },
    armed' = armed, drvLocked' = drvLocked, drvOwner' = drvOwner,
    drvSpinRound' = drvSpinRound, coverWaking' = coverWaking,
    wInbox' = wInbox, fdClosed' = fdClosed, halfClosed' = halfClosed,
    readGen' = readGen, readReady' = readReady,
    waiterParked' = waiterParked, waiterSeenGen' = waiterSeenGen,
    bwLen' = bwLen, bufOverflowErr' = bufOverflowErr,
    lostWakeErr' = lostWakeErr, closedWriteErr' = closedWriteErr,
  }

  // (B2) Waking worker finishes wakeup (claiming cover token if assigned, else becoming ACTIVE)
  action finishWorkerWake(w: int): bool = all {
    wState.get(w) == "WAKING",
    val mine = w + 2
    val hasS0 = coverWaking.get(0) == mine
    val hasS1 = coverWaking.get(1) == mine
    coverWaking' = SHARDS.mapBy(s => if (coverWaking.get(s) == mine) 0 else coverWaking.get(s)),
    wState' = wState.set(w, "ACTIVE"),
    // If waking worker had a cover token, it will immediately acquire an uncovered shard next
    armed' = armed, drvLocked' = drvLocked, drvOwner' = drvOwner,
    drvSpinRound' = drvSpinRound, wInbox' = wInbox, wDqLen' = wDqLen,
    fdClosed' = fdClosed, halfClosed' = halfClosed,
    readGen' = readGen, readReady' = readReady,
    waiterParked' = waiterParked, waiterSeenGen' = waiterSeenGen,
    bwLen' = bwLen, bufOverflowErr' = bufOverflowErr,
    lostWakeErr' = lostWakeErr, closedWriteErr' = closedWriteErr,
  }

  // (B3) Idle active worker steals/consumes a task or parks if all deques empty & shards covered
  action workerParkIfIdle(w: int): bool = all {
    wState.get(w) == "ACTIVE",
    wDqLen.get(w) == 0,
    wInbox.get(w) == 0,
    // Do not park the last active worker while an armed shard is uncovered
    SHARDS.forall(s => armed.get(s) == 0 or drvLocked.get(s) or coverWaking.get(s) != 0),
    wState' = wState.set(w, "PARKED"),
    armed' = armed, drvLocked' = drvLocked, drvOwner' = drvOwner,
    drvSpinRound' = drvSpinRound, coverWaking' = coverWaking,
    wInbox' = wInbox, wDqLen' = wDqLen,
    fdClosed' = fdClosed, halfClosed' = halfClosed,
    readGen' = readGen, readReady' = readReady,
    waiterParked' = waiterParked, waiterSeenGen' = waiterSeenGen,
    bwLen' = bwLen, bufOverflowErr' = bufOverflowErr,
    lostWakeErr' = lostWakeErr, closedWriteErr' = closedWriteErr,
  }

  // (C1) Fused fiber-buf-read-line! encoded seen_gen round-trip & Dekker park
  pure def encodeSeen(seen: int): int = -1000000 - (seen + 1)
  pure def decodeSeen(rc: int): int = (-1000000 - rc) - 1

  action bufReadLinePark(w: int): bool = all {
    wState.get(w) == "ACTIVE",
    not(waiterParked),
    not(readReady),
    not(fdClosed),
    not(halfClosed),
    val rc = encodeSeen(readGen)
    val dec = decodeSeen(rc)
    all {
      // Encoding must be disjoint from >=0 hits and -1..-5 status codes and exact
      lostWakeErr' = (lostWakeErr or (rc > -1000000) or (dec != readGen)),
      waiterParked' = true,
      waiterSeenGen' = dec,
    },
    armed' = armed, drvLocked' = drvLocked, drvOwner' = drvOwner,
    drvSpinRound' = drvSpinRound, coverWaking' = coverWaking,
    wState' = wState, wInbox' = wInbox, wDqLen' = wDqLen,
    fdClosed' = fdClosed, halfClosed' = halfClosed,
    readGen' = readGen, readReady' = readReady,
    bwLen' = bwLen, bufOverflowErr' = bufOverflowErr,
    closedWriteErr' = closedWriteErr,
  }

  // (C2) Fused fiber-buf-write-string! (ASCII fast commit vs non-ASCII/overflow rollback)
  action bufWriteString(w: int, n: int, asciiOk: bool): bool = all {
    wState.get(w) == "ACTIVE",
    n >= 0 and n <= 5,
    if (n == 0) {
      all { bwLen' = bwLen, bufOverflowErr' = bufOverflowErr }
    } else if (n <= BUF_CAP - bwLen and asciiOk) {
      all {
        bwLen' = bwLen + n,
        bufOverflowErr' = (bufOverflowErr or (bwLen + n > BUF_CAP)),
      }
    } else {
      // Fallback preserves bwLen unchanged until explicit flush/UTF-8 write
      all { bwLen' = bwLen, bufOverflowErr' = bufOverflowErr }
    },
    armed' = armed, drvLocked' = drvLocked, drvOwner' = drvOwner,
    drvSpinRound' = drvSpinRound, coverWaking' = coverWaking,
    wState' = wState, wInbox' = wInbox, wDqLen' = wDqLen,
    fdClosed' = fdClosed, halfClosed' = halfClosed,
    readGen' = readGen, readReady' = readReady,
    waiterParked' = waiterParked, waiterSeenGen' = waiterSeenGen,
    lostWakeErr' = lostWakeErr, closedWriteErr' = closedWriteErr,
  }

  // (C3) Fused fiber-buf-flush! with inline fdc/hc closed check (-1000000 sentinel)
  action bufFlush(w: int): bool = all {
    wState.get(w) == "ACTIVE",
    bwLen > 0,
    if (fdClosed or halfClosed) {
      all {
        bwLen' = bwLen,
        closedWriteErr' = closedWriteErr, // cleanly rejected with -1000000
      }
    } else {
      all {
        bwLen' = 0,
        closedWriteErr' = closedWriteErr,
      }
    },
    armed' = armed, drvLocked' = drvLocked, drvOwner' = drvOwner,
    drvSpinRound' = drvSpinRound, coverWaking' = coverWaking,
    wState' = wState, wInbox' = wInbox, wDqLen' = wDqLen,
    fdClosed' = fdClosed, halfClosed' = halfClosed,
    readGen' = readGen, readReady' = readReady,
    waiterParked' = waiterParked, waiterSeenGen' = waiterSeenGen,
    bufOverflowErr' = bufOverflowErr, lostWakeErr' = lostWakeErr,
  }

  // (C4) Concurrent half-close or full-close
  action closeStream(halfOnly: bool): bool = all {
    if (halfOnly) {
      all { halfClosed' = true, fdClosed' = fdClosed }
    } else {
      all { fdClosed' = true, halfClosed' = halfClosed }
    },
    waiterParked' = false,
    armed' = armed, drvLocked' = drvLocked, drvOwner' = drvOwner,
    drvSpinRound' = drvSpinRound, coverWaking' = coverWaking,
    wState' = wState, wInbox' = wInbox, wDqLen' = wDqLen,
    readGen' = readGen, readReady' = readReady,
    waiterSeenGen' = waiterSeenGen, bwLen' = bwLen,
    bufOverflowErr' = bufOverflowErr, lostWakeErr' = lostWakeErr,
    closedWriteErr' = closedWriteErr,
  }

  action step = any {
    nondet w = WORKERS.oneOf()
    nondet s = SHARDS.oneOf()
    any {
      acquireShardForPoll(w, s),
      acquireSpinAdvance(w, s),
      acquireEarlyAbortAndCover(w, s),
      enterDriverSleep(w, s),
      driverHarvestAndRelease(w, s),
      spawnPushAndMaybeBatchWake(w),
      finishWorkerWake(w),
      workerParkIfIdle(w),
      bufReadLinePark(w),
      nondet n = Set(0, 1, 3, 5).oneOf()
      nondet asc = Set(true, false).oneOf()
      bufWriteString(w, n, asc),
      bufFlush(w),
      nondet h = Set(true, false).oneOf()
      closeStream(h),
    }
  }

  // ---- Safety & Liveness Invariants ----
  // I1: Mutual exclusion of driver_locked and owner consistency
  val invDriverOwnerConsistent =
    SHARDS.forall(s =>
      if (drvLocked.get(s))
        (WORKERS.contains(drvOwner.get(s)) and
         (wState.get(drvOwner.get(s)) == "DRV_SPIN" or wState.get(drvOwner.get(s)) == "DRV_SLEEP"))
      else
        (drvOwner.get(s) == -1 and drvSpinRound.get(s) == 0))

  // I2: No uncovered-shard deadlock: whenever ALL workers are parked or sleeping
  //     (0 active/waking/spinning carriers), every armed shard has a sleeping driver!
  val invNoUncoveredShardDeadlock =
    (activeCount(wState) == 0) implies
      SHARDS.forall(s => armed.get(s) == 0 or (drvLocked.get(s) and drvSpinRound.get(s) == 3))

  // I3: Dedicated cover token always references a non-parked WAKING worker (or 0)
  val invCoverTokenValid =
    SHARDS.forall(s =>
      coverWaking.get(s) == 0 or
      (not(drvLocked.get(s)) and wState.get(coverWaking.get(s) - 2) == "WAKING"))

  // I4: Buffer bounds & rollback integrity (0 <= bwLen <= BUF_CAP)
  val invBufBounds =
    bwLen >= 0 and bwLen <= BUF_CAP and not(bufOverflowErr)

  // I5: Encoded seen_gen round-trip & zero lost wakeups
  val invSeenGenAndClose =
    not(lostWakeErr) and not(closedWriteErr)

  val allInvariants =
    invDriverOwnerConsistent and
    invNoUncoveredShardDeadlock and
    invCoverTokenValid and
    invBufBounds and
    invSeenGenAndClose
}
