// Program P87 (Stage M135 / Phase C188):
// 1-to-1 Quint model of:
//  (A) fiber_io_reactor_wait_owned saw_wake zero-event shard re-coverage
//      (io/c-driver.scm:647-665) and timer-hijack shard re-coverage in
//      %io-park-and-poll-driver! (io/reactor.scm:939-944),
//  (B) Fused acquire closed-atom check, disjoint return-code encoding, Dekker
//      seen_gen handoff, and partial-progress continuation in %io-stream-read!,
//      %io-stream-write!, %io-stream-read-exact!, %io-stream-write-all!,
//      fiber-fd-read!, and fiber-fd-read-exact! (io/stream.scm, io/fd.scm),
//  (C) Single-argument fused fiber-buf-flush! acquire close-check and in-C
//      full-flush len reset vs partial-flush compaction (io/buf.scm:609-642).

module fiber_p87_wait_wake_timer_cover_stream_fd_buf_fusion_smp {
  pure val WORKERS = Set(0, 1, 2, 3)
  pure val PCORES  = Set(0, 1)
  pure val ECORES  = Set(2, 3)
  pure val SHARDS  = Set(0, 1)
  pure val MAX_REQ = 4
  pure val MAX_BUF = 6

  // Shard coverage state
  var armed: int -> int            // shard -> armed FD count >= 0
  var drvLocked: int -> bool       // shard -> driver_locked
  var drvSleeping: int -> bool     // shard -> driver_sleeping
  var drvOwner: int -> int         // shard -> owning worker wid or -1
  var coverWaking: int -> int      // shard -> 0=idle, wid+2=dedicated sleeper
  var stopFlag: bool               // reactor stop

  // Worker state
  var wState: int -> str           // "ACTIVE" | "PARKED" | "WAKING" | "DRV_SLEEP"
  var wLifo: int -> bool           // non-empty ctx.lifo (e.g. from timer poll)
  var wInbox: int -> int           // pending inbox count
  var spuriousIdleWakeErr: bool

  // Stream / FD read-exact + Dekker state
  var fdClosed: bool
  var halfClosed: bool
  var readGen: int                 // monotonic r_gen >= 0
  var readReady: bool
  var availBytes: int              // bytes queued in kernel socket/pipe buffer
  var rxWant: int                  // target bytes for read-exact!
  var rxPos: int                   // bytes already read into caller buffer
  var rxWaiting: bool              // waiter parked in Dekker edge wait
  var rxSeenGen: int               // seen_gen carried across negative-fixnum handoff
  var rxCompletedBytes: int
  var rxErr: bool

  // Buffered writer flush state (io/buf.scm)
  var bwLen: int                   // pending bytes in buf[0..bwLen)
  var bwFlushedTotal: int          // total bytes written to kernel
  var bwSubmittedTotal: int        // total bytes buffered by caller
  var closedWriteErr: bool
  var byteConservErr: bool

  action init = all {
    armed' = SHARDS.mapBy(_ => 1),
    drvLocked' = SHARDS.mapBy(_ => false),
    drvSleeping' = SHARDS.mapBy(_ => false),
    drvOwner' = SHARDS.mapBy(_ => -1),
    coverWaking' = SHARDS.mapBy(_ => 0),
    stopFlag' = false,
    wState' = WORKERS.mapBy(w => if (w == 0) "ACTIVE" else "PARKED"),
    wLifo' = WORKERS.mapBy(_ => false),
    wInbox' = WORKERS.mapBy(_ => 0),
    spuriousIdleWakeErr' = false,
    fdClosed' = false,
    halfClosed' = false,
    readGen' = 0,
    readReady' = false,
    availBytes' = 0,
    rxWant' = 0,
    rxPos' = 0,
    rxWaiting' = false,
    rxSeenGen' = -1,
    rxCompletedBytes' = 0,
    rxErr' = false,
    bwLen' = 0,
    bwFlushedTotal' = 0,
    bwSubmittedTotal' = 0,
    closedWriteErr' = false,
    byteConservErr' = false,
  }

  pure def parkedIn(ws: int -> str, tier: Set[int]): Set[int] =
    tier.filter(w => ws.get(w) == "PARKED")

  pure def pickCoverSleeper(ws: int -> str): int =
    if (parkedIn(ws, PCORES).size() > 0)
      if (ws.get(0) == "PARKED") 0 else 1
    else if (parkedIn(ws, ECORES).size() > 0)
      if (ws.get(2) == "PARKED") 2 else 3
    else -1

  pure def encSeenGen(g: int): int = -1000000 - (g + 1)
  pure def decSeenGen(rc: int): int = (-1000000 - rc) - 1
  pure def encPartial(k: int): int = 100000000 + k
  pure def decPartial(rc: int): int = rc - 100000000

  // Action 1: Active worker acquires shard `s` and enters blocking wait_owned,
  // ensuring sibling shards are covered (io/c-driver.scm:653-655).
  action enterWaitOwned(w: int, s: int): bool = all {
    not(stopFlag),
    wState.get(w) == "ACTIVE",
    not(wLifo.get(w)),
    armed.get(s) > 0,
    not(drvLocked.get(s)),
    val sib = 1 - s
    val ws1 = wState.set(w, "DRV_SLEEP")
    val needSib = armed.get(sib) > 0 and not(drvLocked.get(sib)) and coverWaking.get(sib) == 0
    val covW = if (needSib) pickCoverSleeper(ws1) else -1
    all {
      drvLocked' = drvLocked.set(s, true),
      drvSleeping' = drvSleeping.set(s, true),
      drvOwner' = drvOwner.set(s, w),
      coverWaking' =
        if (covW >= 0) coverWaking.set(s, 0).set(sib, covW + 2)
        else coverWaking.set(s, 0),
      wState' = if (covW >= 0) ws1.set(covW, "WAKING") else ws1,
      armed' = armed,
      stopFlag' = stopFlag,
      wLifo' = wLifo,
      wInbox' = wInbox,
      spuriousIdleWakeErr' = spuriousIdleWakeErr,
      fdClosed' = fdClosed,
      halfClosed' = halfClosed,
      readGen' = readGen,
      readReady' = readReady,
      availBytes' = availBytes,
      rxWant' = rxWant,
      rxPos' = rxPos,
      rxWaiting' = rxWaiting,
      rxSeenGen' = rxSeenGen,
      rxCompletedBytes' = rxCompletedBytes,
      rxErr' = rxErr,
      bwLen' = bwLen,
      bwFlushedTotal' = bwFlushedTotal,
      bwSubmittedTotal' = bwSubmittedTotal,
      closedWriteErr' = closedWriteErr,
      byteConservErr' = byteConservErr,
    }
  }

  // Action 2: Driver in wait_owned exits with n==0 and saw_wake==1 (EVFILT_USER
  // interrupt from inbox/shutdown). Clears driver_sleeping + driver_locked (SC)
  // and immediately calls fiber_io_ensure_shard_covered(r, sh) when stop==0.
  action exitWaitOwnedSawWake(s: int): bool = all {
    drvLocked.get(s),
    drvSleeping.get(s),
    val w = drvOwner.get(s)
    val ws1 = wState.set(w, "ACTIVE")
    val needCov = not(stopFlag) and armed.get(s) > 0 and coverWaking.get(s) == 0
    val covW = if (needCov) pickCoverSleeper(ws1) else -1
    all {
      drvLocked' = drvLocked.set(s, false),
      drvSleeping' = drvSleeping.set(s, false),
      drvOwner' = drvOwner.set(s, -1),
      coverWaking' = if (covW >= 0) coverWaking.set(s, covW + 2) else coverWaking,
      wState' = if (covW >= 0) ws1.set(covW, "WAKING") else ws1,
      wInbox' = wInbox.set(w, wInbox.get(w) + 1),
      armed' = armed,
      stopFlag' = stopFlag,
      wLifo' = wLifo,
      spuriousIdleWakeErr' = spuriousIdleWakeErr,
      fdClosed' = fdClosed,
      halfClosed' = halfClosed,
      readGen' = readGen,
      readReady' = readReady,
      availBytes' = availBytes,
      rxWant' = rxWant,
      rxPos' = rxPos,
      rxWaiting' = rxWaiting,
      rxSeenGen' = rxSeenGen,
      rxCompletedBytes' = rxCompletedBytes,
      rxErr' = rxErr,
      bwLen' = bwLen,
      bwFlushedTotal' = bwFlushedTotal,
      bwSubmittedTotal' = bwSubmittedTotal,
      closedWriteErr' = closedWriteErr,
      byteConservErr' = byteConservErr,
    }
  }

  // Action 3: Driver in wait_owned exits with n==0, saw_wake==0 (wait_us timeout).
  // If timer_poll_all_due! wakes a timer fiber into ctx.lifo, immediately calls
  // %io-c-ensure-covered!; if no timer fired (quiet idle), issues ZERO cover wakes.
  action exitWaitOwnedTimeout(s: int, timerFired: bool): bool = all {
    drvLocked.get(s),
    drvSleeping.get(s),
    val w = drvOwner.get(s)
    val ws1 = wState.set(w, "ACTIVE")
    val needCov = timerFired and not(stopFlag) and armed.get(s) > 0 and coverWaking.get(s) == 0
    val covW = if (needCov) pickCoverSleeper(ws1) else -1
    all {
      drvLocked' = drvLocked.set(s, false),
      drvSleeping' = drvSleeping.set(s, false),
      drvOwner' = drvOwner.set(s, -1),
      wLifo' = if (timerFired) wLifo.set(w, true) else wLifo,
      coverWaking' = if (covW >= 0) coverWaking.set(s, covW + 2) else coverWaking,
      wState' = if (covW >= 0) ws1.set(covW, "WAKING") else ws1,
      spuriousIdleWakeErr' =
        (spuriousIdleWakeErr or (not(timerFired) and covW >= 0)),
      armed' = armed,
      stopFlag' = stopFlag,
      wInbox' = wInbox,
      fdClosed' = fdClosed,
      halfClosed' = halfClosed,
      readGen' = readGen,
      readReady' = readReady,
      availBytes' = availBytes,
      rxWant' = rxWant,
      rxPos' = rxPos,
      rxWaiting' = rxWaiting,
      rxSeenGen' = rxSeenGen,
      rxCompletedBytes' = rxCompletedBytes,
      rxErr' = rxErr,
      bwLen' = bwLen,
      bwFlushedTotal' = bwFlushedTotal,
      bwSubmittedTotal' = bwSubmittedTotal,
      closedWriteErr' = closedWriteErr,
      byteConservErr' = byteConservErr,
    }
  }

  // Action 4: Waking worker completes wake into ACTIVE (clearing any stale coverWaking).
  action finishWake(w: int): bool = all {
    wState.get(w) == "WAKING",
    val cw0 = if (coverWaking.get(0) == w + 2) 0 else coverWaking.get(0)
    val cw1 = if (coverWaking.get(1) == w + 2) 0 else coverWaking.get(1)
    all {
      wState' = wState.set(w, "ACTIVE"),
      coverWaking' = coverWaking.set(0, cw0).set(1, cw1),
      armed' = armed,
      drvLocked' = drvLocked,
      drvSleeping' = drvSleeping,
      drvOwner' = drvOwner,
      stopFlag' = stopFlag,
      wLifo' = wLifo,
      wInbox' = wInbox,
      spuriousIdleWakeErr' = spuriousIdleWakeErr,
      fdClosed' = fdClosed,
      halfClosed' = halfClosed,
      readGen' = readGen,
      readReady' = readReady,
      availBytes' = availBytes,
      rxWant' = rxWant,
      rxPos' = rxPos,
      rxWaiting' = rxWaiting,
      rxSeenGen' = rxSeenGen,
      rxCompletedBytes' = rxCompletedBytes,
      rxErr' = rxErr,
      bwLen' = bwLen,
      bwFlushedTotal' = bwFlushedTotal,
      bwSubmittedTotal' = bwSubmittedTotal,
      closedWriteErr' = closedWriteErr,
      byteConservErr' = byteConservErr,
    }
  }

  // Action 5: Active worker finishes its LIFO/inbox task or parks when all work empty
  // (keeping at least one active or driver-covering worker when shards are armed).
  action workerRunOrPark(w: int): bool = all {
    wState.get(w) == "ACTIVE",
    if (wLifo.get(w)) all {
      wLifo' = wLifo.set(w, false),
      wState' = wState,
      wInbox' = wInbox,
      armed' = armed,
      drvLocked' = drvLocked,
      drvSleeping' = drvSleeping,
      drvOwner' = drvOwner,
      coverWaking' = coverWaking,
      stopFlag' = stopFlag,
      spuriousIdleWakeErr' = spuriousIdleWakeErr,
      fdClosed' = fdClosed,
      halfClosed' = halfClosed,
      readGen' = readGen,
      readReady' = readReady,
      availBytes' = availBytes,
      rxWant' = rxWant,
      rxPos' = rxPos,
      rxWaiting' = rxWaiting,
      rxSeenGen' = rxSeenGen,
      rxCompletedBytes' = rxCompletedBytes,
      rxErr' = rxErr,
      bwLen' = bwLen,
      bwFlushedTotal' = bwFlushedTotal,
      bwSubmittedTotal' = bwSubmittedTotal,
      closedWriteErr' = closedWriteErr,
      byteConservErr' = byteConservErr,
    } else if (wInbox.get(w) > 0) all {
      wInbox' = wInbox.set(w, wInbox.get(w) - 1),
      wState' = wState,
      wLifo' = wLifo,
      armed' = armed,
      drvLocked' = drvLocked,
      drvSleeping' = drvSleeping,
      drvOwner' = drvOwner,
      coverWaking' = coverWaking,
      stopFlag' = stopFlag,
      spuriousIdleWakeErr' = spuriousIdleWakeErr,
      fdClosed' = fdClosed,
      halfClosed' = halfClosed,
      readGen' = readGen,
      readReady' = readReady,
      availBytes' = availBytes,
      rxWant' = rxWant,
      rxPos' = rxPos,
      rxWaiting' = rxWaiting,
      rxSeenGen' = rxSeenGen,
      rxCompletedBytes' = rxCompletedBytes,
      rxErr' = rxErr,
      bwLen' = bwLen,
      bwFlushedTotal' = bwFlushedTotal,
      bwSubmittedTotal' = bwSubmittedTotal,
      closedWriteErr' = closedWriteErr,
      byteConservErr' = byteConservErr,
    } else all {
      // Only park if no uncovered armed shard needs this worker as driver
      (armed.get(0) == 0 or drvLocked.get(0) or coverWaking.get(0) > 0),
      (armed.get(1) == 0 or drvLocked.get(1) or coverWaking.get(1) > 0),
      wState' = wState.set(w, "PARKED"),
      wLifo' = wLifo,
      wInbox' = wInbox,
      armed' = armed,
      drvLocked' = drvLocked,
      drvSleeping' = drvSleeping,
      drvOwner' = drvOwner,
      coverWaking' = coverWaking,
      stopFlag' = stopFlag,
      spuriousIdleWakeErr' = spuriousIdleWakeErr,
      fdClosed' = fdClosed,
      halfClosed' = halfClosed,
      readGen' = readGen,
      readReady' = readReady,
      availBytes' = availBytes,
      rxWant' = rxWant,
      rxPos' = rxPos,
      rxWaiting' = rxWaiting,
      rxSeenGen' = rxSeenGen,
      rxCompletedBytes' = rxCompletedBytes,
      rxErr' = rxErr,
      bwLen' = bwLen,
      bwFlushedTotal' = bwFlushedTotal,
      bwSubmittedTotal' = bwSubmittedTotal,
      closedWriteErr' = closedWriteErr,
      byteConservErr' = byteConservErr,
    }
  }

  // Action 6: Kernel delivers bytes onto FD, bumping r_gen and setting ready=true,
  // waking any parked read-exact waiter.
  action kernelDeliverBytes(n: int): bool = all {
    not(fdClosed),
    n >= 1, n <= 3,
    availBytes + n <= 8,
    availBytes' = availBytes + n,
    readGen' = readGen + 1,
    readReady' = true,
    rxWaiting' = false,
    armed' = armed,
    drvLocked' = drvLocked,
    drvSleeping' = drvSleeping,
    drvOwner' = drvOwner,
    coverWaking' = coverWaking,
    stopFlag' = stopFlag,
    wState' = wState,
    wLifo' = wLifo,
    wInbox' = wInbox,
    spuriousIdleWakeErr' = spuriousIdleWakeErr,
    fdClosed' = fdClosed,
    halfClosed' = halfClosed,
    rxWant' = rxWant,
    rxPos' = rxPos,
    rxSeenGen' = rxSeenGen,
    rxCompletedBytes' = rxCompletedBytes,
    rxErr' = rxErr,
    bwLen' = bwLen,
    bwFlushedTotal' = bwFlushedTotal,
    bwSubmittedTotal' = bwSubmittedTotal,
    closedWriteErr' = closedWriteErr,
    byteConservErr' = byteConservErr,
  }

  // Action 7: Fused %io-stream-read-exact! / fiber-fd-read-exact! first-try:
  // checks closed (acquire), drains available bytes, returns exact count,
  // partial-EAGAIN sentinel (100000000 + got), or zero-progress seen_gen
  // sentinel (-1000000 - (seen + 1)).
  action streamReadExactFirstTry(want: int): bool = all {
    want >= 1, want <= MAX_REQ,
    rxWant == 0,
    not(rxWaiting),
    if (fdClosed or halfClosed) all {
      rxCompletedBytes' = rxCompletedBytes,
      rxWant' = 0,
      rxPos' = 0,
      rxWaiting' = false,
      rxSeenGen' = -1,
      rxErr' = rxErr,
      availBytes' = availBytes,
      readReady' = readReady,
      armed' = armed, drvLocked' = drvLocked, drvSleeping' = drvSleeping,
      drvOwner' = drvOwner, coverWaking' = coverWaking, stopFlag' = stopFlag,
      wState' = wState, wLifo' = wLifo, wInbox' = wInbox,
      spuriousIdleWakeErr' = spuriousIdleWakeErr,
      fdClosed' = fdClosed, halfClosed' = halfClosed, readGen' = readGen,
      bwLen' = bwLen, bwFlushedTotal' = bwFlushedTotal,
      bwSubmittedTotal' = bwSubmittedTotal,
      closedWriteErr' = closedWriteErr, byteConservErr' = byteConservErr,
    } else if (not(readReady)) all {
      val rc = encSeenGen(readGen)
      val decoded = decSeenGen(rc)
      all {
        rxWant' = want,
        rxPos' = 0,
        rxWaiting' = true,
        rxSeenGen' = decoded,
        rxErr' = (rxErr or (decoded != readGen) or (rc > -1000000)),
        availBytes' = availBytes,
        readReady' = readReady,
        rxCompletedBytes' = rxCompletedBytes,
        armed' = armed, drvLocked' = drvLocked, drvSleeping' = drvSleeping,
        drvOwner' = drvOwner, coverWaking' = coverWaking, stopFlag' = stopFlag,
        wState' = wState, wLifo' = wLifo, wInbox' = wInbox,
        spuriousIdleWakeErr' = spuriousIdleWakeErr,
        fdClosed' = fdClosed, halfClosed' = halfClosed, readGen' = readGen,
        bwLen' = bwLen, bwFlushedTotal' = bwFlushedTotal,
        bwSubmittedTotal' = bwSubmittedTotal,
        closedWriteErr' = closedWriteErr, byteConservErr' = byteConservErr,
      }
    } else if (availBytes >= want) all {
      availBytes' = availBytes - want,
      readReady' = (availBytes - want > 0),
      rxCompletedBytes' = rxCompletedBytes + want,
      rxWant' = 0,
      rxPos' = 0,
      rxWaiting' = false,
      rxSeenGen' = -1,
      rxErr' = rxErr,
      armed' = armed, drvLocked' = drvLocked, drvSleeping' = drvSleeping,
      drvOwner' = drvOwner, coverWaking' = coverWaking, stopFlag' = stopFlag,
      wState' = wState, wLifo' = wLifo, wInbox' = wInbox,
      spuriousIdleWakeErr' = spuriousIdleWakeErr,
      fdClosed' = fdClosed, halfClosed' = halfClosed, readGen' = readGen,
      bwLen' = bwLen, bwFlushedTotal' = bwFlushedTotal,
      bwSubmittedTotal' = bwSubmittedTotal,
      closedWriteErr' = closedWriteErr, byteConservErr' = byteConservErr,
    } else if (availBytes > 0) all {
      val got = availBytes
      val rc = encPartial(got)
      val start2 = decPartial(rc)
      all {
        availBytes' = 0,
        readReady' = false,
        rxWant' = want,
        rxPos' = start2,
        rxWaiting' = true,
        rxSeenGen' = readGen,
        rxErr' = (rxErr or (start2 != got) or (rc < 100000000)),
        rxCompletedBytes' = rxCompletedBytes,
        armed' = armed, drvLocked' = drvLocked, drvSleeping' = drvSleeping,
        drvOwner' = drvOwner, coverWaking' = coverWaking, stopFlag' = stopFlag,
        wState' = wState, wLifo' = wLifo, wInbox' = wInbox,
        spuriousIdleWakeErr' = spuriousIdleWakeErr,
        fdClosed' = fdClosed, halfClosed' = halfClosed, readGen' = readGen,
        bwLen' = bwLen, bwFlushedTotal' = bwFlushedTotal,
        bwSubmittedTotal' = bwSubmittedTotal,
        closedWriteErr' = closedWriteErr, byteConservErr' = byteConservErr,
      }
    } else all {
      val rc = encSeenGen(readGen)
      val decoded = decSeenGen(rc)
      all {
        readReady' = false,
        rxWant' = want,
        rxPos' = 0,
        rxWaiting' = true,
        rxSeenGen' = decoded,
        rxErr' = (rxErr or (decoded != readGen)),
        availBytes' = availBytes,
        rxCompletedBytes' = rxCompletedBytes,
        armed' = armed, drvLocked' = drvLocked, drvSleeping' = drvSleeping,
        drvOwner' = drvOwner, coverWaking' = coverWaking, stopFlag' = stopFlag,
        wState' = wState, wLifo' = wLifo, wInbox' = wInbox,
        spuriousIdleWakeErr' = spuriousIdleWakeErr,
        fdClosed' = fdClosed, halfClosed' = halfClosed, readGen' = readGen,
        bwLen' = bwLen, bwFlushedTotal' = bwFlushedTotal,
        bwSubmittedTotal' = bwSubmittedTotal,
        closedWriteErr' = closedWriteErr, byteConservErr' = byteConservErr,
      }
    }
  }

  // Action 8: Continuation loop after wake completes read-exact! without losing rxPos.
  action streamReadExactResume: bool = all {
    rxWant > 0,
    not(rxWaiting),
    val need = rxWant - rxPos
    if (fdClosed or halfClosed) all {
      rxCompletedBytes' = rxCompletedBytes + rxPos,
      rxWant' = 0,
      rxPos' = 0,
      rxSeenGen' = -1,
      rxWaiting' = false,
      rxErr' = rxErr,
      availBytes' = availBytes,
      readReady' = readReady,
      armed' = armed, drvLocked' = drvLocked, drvSleeping' = drvSleeping,
      drvOwner' = drvOwner, coverWaking' = coverWaking, stopFlag' = stopFlag,
      wState' = wState, wLifo' = wLifo, wInbox' = wInbox,
      spuriousIdleWakeErr' = spuriousIdleWakeErr,
      fdClosed' = fdClosed, halfClosed' = halfClosed, readGen' = readGen,
      bwLen' = bwLen, bwFlushedTotal' = bwFlushedTotal,
      bwSubmittedTotal' = bwSubmittedTotal,
      closedWriteErr' = closedWriteErr, byteConservErr' = byteConservErr,
    } else if (availBytes >= need) all {
      availBytes' = availBytes - need,
      readReady' = (availBytes - need > 0),
      rxCompletedBytes' = rxCompletedBytes + rxWant,
      rxWant' = 0,
      rxPos' = 0,
      rxSeenGen' = -1,
      rxWaiting' = false,
      rxErr' = rxErr,
      armed' = armed, drvLocked' = drvLocked, drvSleeping' = drvSleeping,
      drvOwner' = drvOwner, coverWaking' = coverWaking, stopFlag' = stopFlag,
      wState' = wState, wLifo' = wLifo, wInbox' = wInbox,
      spuriousIdleWakeErr' = spuriousIdleWakeErr,
      fdClosed' = fdClosed, halfClosed' = halfClosed, readGen' = readGen,
      bwLen' = bwLen, bwFlushedTotal' = bwFlushedTotal,
      bwSubmittedTotal' = bwSubmittedTotal,
      closedWriteErr' = closedWriteErr, byteConservErr' = byteConservErr,
    } else if (availBytes > 0) all {
      rxPos' = rxPos + availBytes,
      availBytes' = 0,
      readReady' = false,
      rxWaiting' = true,
      rxSeenGen' = readGen,
      rxWant' = rxWant,
      rxCompletedBytes' = rxCompletedBytes,
      rxErr' = rxErr,
      armed' = armed, drvLocked' = drvLocked, drvSleeping' = drvSleeping,
      drvOwner' = drvOwner, coverWaking' = coverWaking, stopFlag' = stopFlag,
      wState' = wState, wLifo' = wLifo, wInbox' = wInbox,
      spuriousIdleWakeErr' = spuriousIdleWakeErr,
      fdClosed' = fdClosed, halfClosed' = halfClosed, readGen' = readGen,
      bwLen' = bwLen, bwFlushedTotal' = bwFlushedTotal,
      bwSubmittedTotal' = bwSubmittedTotal,
      closedWriteErr' = closedWriteErr, byteConservErr' = byteConservErr,
    } else all {
      readReady' = false,
      rxWaiting' = true,
      rxSeenGen' = readGen,
      rxWant' = rxWant,
      rxPos' = rxPos,
      availBytes' = availBytes,
      rxCompletedBytes' = rxCompletedBytes,
      rxErr' = rxErr,
      armed' = armed, drvLocked' = drvLocked, drvSleeping' = drvSleeping,
      drvOwner' = drvOwner, coverWaking' = coverWaking, stopFlag' = stopFlag,
      wState' = wState, wLifo' = wLifo, wInbox' = wInbox,
      spuriousIdleWakeErr' = spuriousIdleWakeErr,
      fdClosed' = fdClosed, halfClosed' = halfClosed, readGen' = readGen,
      bwLen' = bwLen, bwFlushedTotal' = bwFlushedTotal,
      bwSubmittedTotal' = bwSubmittedTotal,
      closedWriteErr' = closedWriteErr, byteConservErr' = byteConservErr,
    }
  }

  // Action 9: Buffer bytes into fiber-buf-writer and flush via single-arg C-fused
  // fiber-buf-flush! (full flush clears bwLen=0 in C; partial flush compacts rem).
  action bufWriteAndFlush(n: int, wrote: int): bool = all {
    n >= 1, n <= 3,
    bwLen + n <= MAX_BUF,
    wrote >= 0, wrote <= bwLen + n,
    val newLen = bwLen + n
    val newSub = bwSubmittedTotal + n
    if (fdClosed or halfClosed) all {
      // Closed sentinel -1000000 aborts flush with zero kernel write
      bwLen' = newLen,
      bwSubmittedTotal' = newSub,
      bwFlushedTotal' = bwFlushedTotal,
      closedWriteErr' = closedWriteErr,
      byteConservErr' = byteConservErr,
      armed' = armed, drvLocked' = drvLocked, drvSleeping' = drvSleeping,
      drvOwner' = drvOwner, coverWaking' = coverWaking, stopFlag' = stopFlag,
      wState' = wState, wLifo' = wLifo, wInbox' = wInbox,
      spuriousIdleWakeErr' = spuriousIdleWakeErr,
      fdClosed' = fdClosed, halfClosed' = halfClosed, readGen' = readGen,
      readReady' = readReady, availBytes' = availBytes, rxWant' = rxWant,
      rxPos' = rxPos, rxWaiting' = rxWaiting, rxSeenGen' = rxSeenGen,
      rxCompletedBytes' = rxCompletedBytes, rxErr' = rxErr,
    } else all {
      // Full flush (wrote == newLen) resets bwLen = 0 in C; partial compacts rem = newLen - wrote
      val rem = newLen - wrote
      all {
        bwLen' = rem,
        bwSubmittedTotal' = newSub,
        bwFlushedTotal' = bwFlushedTotal + wrote,
        closedWriteErr' = (closedWriteErr or ((fdClosed or halfClosed) and wrote > 0)),
        byteConservErr' = (byteConservErr or ((bwFlushedTotal + wrote + rem) != newSub)),
        armed' = armed, drvLocked' = drvLocked, drvSleeping' = drvSleeping,
        drvOwner' = drvOwner, coverWaking' = coverWaking, stopFlag' = stopFlag,
        wState' = wState, wLifo' = wLifo, wInbox' = wInbox,
        spuriousIdleWakeErr' = spuriousIdleWakeErr,
        fdClosed' = fdClosed, halfClosed' = halfClosed, readGen' = readGen,
        readReady' = readReady, availBytes' = availBytes, rxWant' = rxWant,
        rxPos' = rxPos, rxWaiting' = rxWaiting, rxSeenGen' = rxSeenGen,
        rxCompletedBytes' = rxCompletedBytes, rxErr' = rxErr,
      }
    }
  }

  // Action 10: Close or half-close FD (waking parked waiter cleanly).
  action closeOrHalfClose(full: bool): bool = all {
    not(fdClosed),
    fdClosed' = if (full) true else fdClosed,
    halfClosed' = if (not(full)) true else halfClosed,
    rxWaiting' = false,
    armed' = armed, drvLocked' = drvLocked, drvSleeping' = drvSleeping,
    drvOwner' = drvOwner, coverWaking' = coverWaking, stopFlag' = stopFlag,
    wState' = wState, wLifo' = wLifo, wInbox' = wInbox,
    spuriousIdleWakeErr' = spuriousIdleWakeErr,
    readGen' = readGen, readReady' = readReady, availBytes' = availBytes,
    rxWant' = rxWant, rxPos' = rxPos, rxSeenGen' = rxSeenGen,
    rxCompletedBytes' = rxCompletedBytes, rxErr' = rxErr,
    bwLen' = bwLen, bwFlushedTotal' = bwFlushedTotal,
    bwSubmittedTotal' = bwSubmittedTotal,
    closedWriteErr' = closedWriteErr, byteConservErr' = byteConservErr,
  }

  action step = any {
    nondet w = oneOf(WORKERS)
    nondet s = oneOf(SHARDS)
    enterWaitOwned(w, s),
    nondet s = oneOf(SHARDS)
    exitWaitOwnedSawWake(s),
    nondet s = oneOf(SHARDS)
    nondet tf = oneOf(Set(true, false))
    exitWaitOwnedTimeout(s, tf),
    nondet w = oneOf(WORKERS)
    finishWake(w),
    nondet w = oneOf(WORKERS)
    workerRunOrPark(w),
    nondet n = oneOf(Set(1, 2, 3))
    kernelDeliverBytes(n),
    nondet want = oneOf(Set(1, 2, 3, 4))
    streamReadExactFirstTry(want),
    streamReadExactResume,
    nondet n = oneOf(Set(1, 2, 3))
    nondet wrote = oneOf(Set(0, 1, 2, 3, 4, 5, 6))
    bufWriteAndFlush(n, wrote),
    nondet full = oneOf(Set(true, false))
    closeOrHalfClose(full),
  }

  // Invariants
  val invNoSpuriousIdleWake = not(spuriousIdleWakeErr)
  val invNoRxEncodingOrDekkerErr = not(rxErr)
  val invNoClosedWrite = not(closedWriteErr)
  val invBufByteConservation = not(byteConservErr) and (bwFlushedTotal + bwLen == bwSubmittedTotal)
  val invRxBounds = rxPos >= 0 and (rxWant == 0 implies rxPos == 0) and (rxWant > 0 implies rxPos < rxWant)
  val invDriverExclusive =
    SHARDS.forall(s =>
      (drvLocked.get(s) implies (drvOwner.get(s) >= 0 and wState.get(drvOwner.get(s)) == "DRV_SLEEP"))
      and (not(drvLocked.get(s)) implies drvOwner.get(s) == -1))
  val invArmedShardProgress =
    not(stopFlag) implies SHARDS.forall(s =>
      armed.get(s) == 0
      or drvLocked.get(s)
      or coverWaking.get(s) > 0
      or WORKERS.exists(w => wState.get(w) == "ACTIVE" or wState.get(w) == "WAKING"))
  val invCoverBounded =
    SHARDS.forall(s => coverWaking.get(s) == 0 or (coverWaking.get(s) >= 2 and coverWaking.get(s) <= 5))

  val invAll =
    invNoSpuriousIdleWake
    and invNoRxEncodingOrDekkerErr
    and invNoClosedWrite
    and invBufByteConservation
    and invRxBounds
    and invDriverExclusive
    and invArmedShardProgress
    and invCoverBounded
}
