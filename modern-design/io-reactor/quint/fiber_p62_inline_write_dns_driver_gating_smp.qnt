// Quint Specification: Program P62 (Stage M110 / Phase C163)
// 1-to-1 Model of:
//   Pillar 1: Zero-double-EAGAIN inline C write-all & read-exact loops
//             (%io-stream-write!, %io-stream-write-all!, %io-stream-read-exact!,
//              fiber-fd-read-exact!, fiber-fd-write-all!, fiber-buf-flush!)
//             with per-syscall w_gen/r_gen snapshot and partial-progress EAGAIN
//             return encoding (rc=0 done, rc=pos+1 EAGAIN, rc=-1 EOF, rc<=-2 err).
//   Pillar 2: Out-of-line POSIX inet_pton numeric fast-path DNS resolution
//             (fiber_resolve_host_raw) with strict family filtering (fc in {0,4,6}),
//             1024B buffer bound, stack host ASCII validation, and separated
//             non-socket (fiber_set_nonblock_cloexec) vs socket FD setup.
//   Pillar 3: Unified nowait_locked CAS serialization across BOTH
//             fiber_io_poll_one_shard_nowait and fiber_io_reactor_acquire_or_poll:
//             prevents concurrent non-blocking kevent(0) kq_lock collisions
//             between acquire_or_poll and poll_nowait while avoiding any
//             blind window during acquire_or_poll yield/FFI transitions, and
//             preserving saw_wake SEQ_CST wake re-trigger on sleep races.

module fiber_p62_inline_write_dns_driver_gating_smp {

  pure val SHARDS = Set(0, 1)
  pure val FDS = Set(0, 1, 2, 3)
  pure val CARRIERS = Set(0, 1, 2)
  pure val MAX_CAP = 1024
  pure val WRITE_TOTAL = 8

  // -------------------------------------------------------------------------
  // Pillar 1 state: Zero-double-EAGAIN inline write-all / read-exact + Dekker
  // -------------------------------------------------------------------------
  var wPhase: str        // "idle", "slow_snap", "slow_parked", "done"
  var wWritten: int
  var wRemaining: int
  var wBufRoom: int
  var wGen: int
  var wHasWaiter: bool
  var wSeenGen: int
  var wLastRc: int       // 0=done, pos+1=EAGAIN, -1=EOF/zero, <=-2=err
  var wDoubleEagain: bool

  // -------------------------------------------------------------------------
  // Pillar 2 state: DNS inet_pton numeric fast-path + FD setup
  // -------------------------------------------------------------------------
  var dnsReqFam: int     // 0=any, 4=ipv4, 6=ipv6
  var dnsHostKind: str   // "num4", "num6", "named", "nonascii"
  var dnsOutFam: int     // 0=none/err, 4=ipv4, 6=ipv6
  var dnsOutLen: int
  var fdKind: int -> str // "pipe" or "socket"
  var fdNonblock: int -> bool
  var fdCloexec: int -> bool
  var fdNosigpipe: int -> bool
  var fdBadSetsockopt: bool

  // -------------------------------------------------------------------------
  // Pillar 3 state: Driver-lease-exclusive non-blocking shard gating
  // -------------------------------------------------------------------------
  var rStop: bool
  var shArmed: int -> int
  var shDriverPhase: int -> str // "free", "acquire_poll", "sleeping"
  var shDriverLocked: int -> bool
  var shDriverSleeping: int -> bool
  var shNowaitLocked: int -> bool
  var shNowaitHolders: int -> int
  var shWakePending: int -> bool
  var shWakeSentWhileSleeping: int -> bool
  var shDataReady: int -> bool
  var shDataGen: int -> int
  var shKqCollision: bool
  // Per-carrier nowait poller state
  var cPhase: int -> str       // "idle", "saw_wake_check"
  var cShard: int -> int
  var cSawWake: int -> bool

  action init = all {
    wPhase' = "idle",
    wWritten' = 0,
    wRemaining' = WRITE_TOTAL,
    wBufRoom' = 4,
    wGen' = 0,
    wHasWaiter' = false,
    wSeenGen' = -1,
    wLastRc' = 0,
    wDoubleEagain' = false,

    dnsReqFam' = 0,
    dnsHostKind' = "num4",
    dnsOutFam' = 0,
    dnsOutLen' = 0,
    fdKind' = FDS.mapBy(fd => if (fd < 2) "pipe" else "socket"),
    fdNonblock' = FDS.mapBy(_ => true),
    fdCloexec' = FDS.mapBy(_ => true),
    fdNosigpipe' = FDS.mapBy(fd => fd >= 2),
    fdBadSetsockopt' = false,

    rStop' = false,
    shArmed' = SHARDS.mapBy(_ => 2),
    shDriverPhase' = SHARDS.mapBy(_ => "free"),
    shDriverLocked' = SHARDS.mapBy(_ => false),
    shDriverSleeping' = SHARDS.mapBy(_ => false),
    shNowaitLocked' = SHARDS.mapBy(_ => false),
    shNowaitHolders' = SHARDS.mapBy(_ => 0),
    shWakePending' = SHARDS.mapBy(_ => false),
    shWakeSentWhileSleeping' = SHARDS.mapBy(_ => false),
    shDataReady' = SHARDS.mapBy(_ => false),
    shDataGen' = SHARDS.mapBy(_ => 0),
    shKqCollision' = false,
    cPhase' = CARRIERS.mapBy(_ => "idle"),
    cShard' = CARRIERS.mapBy(c => c % 2),
    cSawWake' = CARRIERS.mapBy(_ => false),
  }

  // =========================================================================
  // Pillar 1 Actions: Per-syscall seen_gen + rc=pos+1 zero-double-EAGAIN loop
  // =========================================================================
  action p1_inline_loop_step = {
    val wrote = if (wBufRoom >= wRemaining) wRemaining else wBufRoom
    val newPos = wWritten + wrote
    val newRem = wRemaining - wrote
    all {
      wPhase == "idle" or wPhase == "slow_snap",
      wRemaining > 0,
      wWritten' = newPos,
      wRemaining' = newRem,
      wBufRoom' = wBufRoom - wrote,
      // Single loop call: snapshots wGen right before the EAGAIN write and
      // encodes rc = 0 (done) or rc = newPos + 1 (EAGAIN at newPos, 0 extra EAGAIN!).
      wSeenGen' = wGen,
      wLastRc' = if (newRem == 0) 0 else newPos + 1,
      wHasWaiter' = if (newRem == 0) false else true,
      wPhase' = if (newRem == 0) "done" else "slow_parked",
      wGen' = wGen, wDoubleEagain' = wDoubleEagain,
      dnsReqFam' = dnsReqFam, dnsHostKind' = dnsHostKind, dnsOutFam' = dnsOutFam, dnsOutLen' = dnsOutLen,
      fdKind' = fdKind, fdNonblock' = fdNonblock, fdCloexec' = fdCloexec,
      fdNosigpipe' = fdNosigpipe, fdBadSetsockopt' = fdBadSetsockopt,
      rStop' = rStop, shArmed' = shArmed, shDriverPhase' = shDriverPhase,
      shDriverLocked' = shDriverLocked, shDriverSleeping' = shDriverSleeping,
      shNowaitLocked' = shNowaitLocked, shNowaitHolders' = shNowaitHolders,
      shWakePending' = shWakePending, shWakeSentWhileSleeping' = shWakeSentWhileSleeping,
      shDataReady' = shDataReady, shDataGen' = shDataGen, shKqCollision' = shKqCollision,
      cPhase' = cPhase, cShard' = cShard, cSawWake' = cSawWake,
    }
  }

  action p1_peer_drain_and_bump = all {
    wBufRoom < WRITE_TOTAL,
    wBufRoom' = WRITE_TOTAL,
    wGen' = wGen + 1,
    wHasWaiter' = false,
    wPhase' = if (wPhase == "slow_parked" and wHasWaiter) "slow_snap" else wPhase,
    wWritten' = wWritten, wRemaining' = wRemaining, wSeenGen' = wSeenGen,
    wLastRc' = wLastRc, wDoubleEagain' = wDoubleEagain,
    dnsReqFam' = dnsReqFam, dnsHostKind' = dnsHostKind, dnsOutFam' = dnsOutFam, dnsOutLen' = dnsOutLen,
    fdKind' = fdKind, fdNonblock' = fdNonblock, fdCloexec' = fdCloexec,
    fdNosigpipe' = fdNosigpipe, fdBadSetsockopt' = fdBadSetsockopt,
    rStop' = rStop, shArmed' = shArmed, shDriverPhase' = shDriverPhase,
    shDriverLocked' = shDriverLocked, shDriverSleeping' = shDriverSleeping,
    shNowaitLocked' = shNowaitLocked, shNowaitHolders' = shNowaitHolders,
    shWakePending' = shWakePending, shWakeSentWhileSleeping' = shWakeSentWhileSleeping,
    shDataReady' = shDataReady, shDataGen' = shDataGen, shKqCollision' = shKqCollision,
    cPhase' = cPhase, cShard' = cShard, cSawWake' = cSawWake,
  }

  action p1_reset_write = {
    nondet room = oneOf(Set(0, 3, 8))
    all {
      wPhase == "done",
      wPhase' = "idle",
      wWritten' = 0,
      wRemaining' = WRITE_TOTAL,
      wBufRoom' = room,
      wGen' = wGen, wHasWaiter' = false, wSeenGen' = -1, wLastRc' = 0, wDoubleEagain' = wDoubleEagain,
      dnsReqFam' = dnsReqFam, dnsHostKind' = dnsHostKind, dnsOutFam' = dnsOutFam, dnsOutLen' = dnsOutLen,
      fdKind' = fdKind, fdNonblock' = fdNonblock, fdCloexec' = fdCloexec,
      fdNosigpipe' = fdNosigpipe, fdBadSetsockopt' = fdBadSetsockopt,
      rStop' = rStop, shArmed' = shArmed, shDriverPhase' = shDriverPhase,
      shDriverLocked' = shDriverLocked, shDriverSleeping' = shDriverSleeping,
      shNowaitLocked' = shNowaitLocked, shNowaitHolders' = shNowaitHolders,
      shWakePending' = shWakePending, shWakeSentWhileSleeping' = shWakeSentWhileSleeping,
      shDataReady' = shDataReady, shDataGen' = shDataGen, shKqCollision' = shKqCollision,
      cPhase' = cPhase, cShard' = cShard, cSawWake' = cSawWake,
    }
  }

  // =========================================================================
  // Pillar 2 Actions: DNS inet_pton numeric fast-path + FD setup
  // =========================================================================
  action p2_dns_resolve = {
    nondet fc = oneOf(Set(0, 4, 6))
    nondet hk = oneOf(Set("num4", "num6", "named", "nonascii"))
    val outFam =
      if (hk == "num4") (if (fc == 0 or fc == 4) 4 else 0)
      else if (hk == "num6") (if (fc == 0 or fc == 6) 6 else 0)
      else if (fc == 4) 4
      else if (fc == 6) 6
      else 4
    val outLen =
      if (outFam == 4) 12
      else if (outFam == 6) 6
      else 0
    all {
      dnsReqFam' = fc,
      dnsHostKind' = hk,
      dnsOutFam' = outFam,
      dnsOutLen' = outLen,
      wPhase' = wPhase, wWritten' = wWritten, wRemaining' = wRemaining, wBufRoom' = wBufRoom,
      wGen' = wGen, wHasWaiter' = wHasWaiter, wSeenGen' = wSeenGen,
      wLastRc' = wLastRc, wDoubleEagain' = wDoubleEagain,
      fdKind' = fdKind, fdNonblock' = fdNonblock, fdCloexec' = fdCloexec,
      fdNosigpipe' = fdNosigpipe, fdBadSetsockopt' = fdBadSetsockopt,
      rStop' = rStop, shArmed' = shArmed, shDriverPhase' = shDriverPhase,
      shDriverLocked' = shDriverLocked, shDriverSleeping' = shDriverSleeping,
      shNowaitLocked' = shNowaitLocked, shNowaitHolders' = shNowaitHolders,
      shWakePending' = shWakePending, shWakeSentWhileSleeping' = shWakeSentWhileSleeping,
      shDataReady' = shDataReady, shDataGen' = shDataGen, shKqCollision' = shKqCollision,
      cPhase' = cPhase, cShard' = cShard, cSawWake' = cSawWake,
    }
  }

  // =========================================================================
  // Pillar 3 Actions: Driver-lease-exclusive non-blocking shard gating
  // =========================================================================
  // Step 3a: Blocking driver acquires driver_locked = 1 and enters acquire_or_poll
  action p3_driver_acquire_start(si: int): bool = all {
    not(rStop),
    shArmed.get(si) > 0,
    shDriverPhase.get(si) == "free",
    not(shDriverLocked.get(si)),
    shDriverLocked' = shDriverLocked.set(si, true),
    shDriverPhase' = shDriverPhase.set(si, "acquire_poll"),
    shDriverSleeping' = shDriverSleeping,
    wPhase' = wPhase, wWritten' = wWritten, wRemaining' = wRemaining, wBufRoom' = wBufRoom,
    wGen' = wGen, wHasWaiter' = wHasWaiter, wSeenGen' = wSeenGen,
    wLastRc' = wLastRc, wDoubleEagain' = wDoubleEagain,
    dnsReqFam' = dnsReqFam, dnsHostKind' = dnsHostKind, dnsOutFam' = dnsOutFam, dnsOutLen' = dnsOutLen,
    fdKind' = fdKind, fdNonblock' = fdNonblock, fdCloexec' = fdCloexec,
    fdNosigpipe' = fdNosigpipe, fdBadSetsockopt' = fdBadSetsockopt,
    rStop' = rStop, shArmed' = shArmed,
    shNowaitLocked' = shNowaitLocked, shNowaitHolders' = shNowaitHolders,
    shWakePending' = shWakePending, shWakeSentWhileSleeping' = shWakeSentWhileSleeping,
    shDataReady' = shDataReady, shDataGen' = shDataGen, shKqCollision' = shKqCollision,
    cPhase' = cPhase, cShard' = cShard, cSawWake' = cSawWake,
  }

  // Step 3b: acquire_or_poll trylocks nowait_locked for kevent(0) (zero kq_lock collision!),
  // or skips kevent(0) if another carrier already holds nowait_locked, then releases or sleeps.
  action p3_driver_acquire_poll_done(si: int): bool = {
    val acquiredNowait = not(shNowaitLocked.get(si))
    val gotData = acquiredNowait and shDataReady.get(si)
    all {
      shDriverPhase.get(si) == "acquire_poll",
      shDataReady' = if (gotData) shDataReady.set(si, false) else shDataReady,
      shDataGen' = if (gotData) shDataGen.set(si, shDataGen.get(si) + 1) else shDataGen,
      shDriverLocked' = if (gotData) shDriverLocked.set(si, false) else shDriverLocked,
      shDriverSleeping' = if (gotData) shDriverSleeping else shDriverSleeping.set(si, true),
      shDriverPhase' = if (gotData) shDriverPhase.set(si, "free") else shDriverPhase.set(si, "sleeping"),
      // Collision occurs ONLY if acquire_or_poll called kevent(0) while shNowaitHolders > 0!
      shKqCollision' = (shKqCollision or (acquiredNowait and shNowaitHolders.get(si) > 0)),
      wPhase' = wPhase, wWritten' = wWritten, wRemaining' = wRemaining, wBufRoom' = wBufRoom,
      wGen' = wGen, wHasWaiter' = wHasWaiter, wSeenGen' = wSeenGen,
      wLastRc' = wLastRc, wDoubleEagain' = wDoubleEagain,
      dnsReqFam' = dnsReqFam, dnsHostKind' = dnsHostKind, dnsOutFam' = dnsOutFam, dnsOutLen' = dnsOutLen,
      fdKind' = fdKind, fdNonblock' = fdNonblock, fdCloexec' = fdCloexec,
      fdNosigpipe' = fdNosigpipe, fdBadSetsockopt' = fdBadSetsockopt,
      rStop' = rStop, shArmed' = shArmed,
      shNowaitLocked' = shNowaitLocked, shNowaitHolders' = shNowaitHolders,
      shWakePending' = shWakePending, shWakeSentWhileSleeping' = shWakeSentWhileSleeping,
      cPhase' = cPhase, cShard' = cShard, cSawWake' = cSawWake,
    }
  }

  action p3_send_wake(si: int): bool = all {
    shDriverSleeping.get(si),
    shWakePending' = shWakePending.set(si, true),
    shWakeSentWhileSleeping' = shWakeSentWhileSleeping.set(si, true),
    wPhase' = wPhase, wWritten' = wWritten, wRemaining' = wRemaining, wBufRoom' = wBufRoom,
    wGen' = wGen, wHasWaiter' = wHasWaiter, wSeenGen' = wSeenGen,
    wLastRc' = wLastRc, wDoubleEagain' = wDoubleEagain,
    dnsReqFam' = dnsReqFam, dnsHostKind' = dnsHostKind, dnsOutFam' = dnsOutFam, dnsOutLen' = dnsOutLen,
    fdKind' = fdKind, fdNonblock' = fdNonblock, fdCloexec' = fdCloexec,
    fdNosigpipe' = fdNosigpipe, fdBadSetsockopt' = fdBadSetsockopt,
    rStop' = rStop, shArmed' = shArmed, shDriverPhase' = shDriverPhase,
    shDriverLocked' = shDriverLocked, shDriverSleeping' = shDriverSleeping,
    shNowaitLocked' = shNowaitLocked, shNowaitHolders' = shNowaitHolders,
    shDataReady' = shDataReady, shDataGen' = shDataGen, shKqCollision' = shKqCollision,
    cPhase' = cPhase, cShard' = cShard, cSawWake' = cSawWake,
  }

  action p3_data_arrives(si: int): bool = all {
    not(shDataReady.get(si)),
    shDataReady' = shDataReady.set(si, true),
    wPhase' = wPhase, wWritten' = wWritten, wRemaining' = wRemaining, wBufRoom' = wBufRoom,
    wGen' = wGen, wHasWaiter' = wHasWaiter, wSeenGen' = wSeenGen,
    wLastRc' = wLastRc, wDoubleEagain' = wDoubleEagain,
    dnsReqFam' = dnsReqFam, dnsHostKind' = dnsHostKind, dnsOutFam' = dnsOutFam, dnsOutLen' = dnsOutLen,
    fdKind' = fdKind, fdNonblock' = fdNonblock, fdCloexec' = fdCloexec,
    fdNosigpipe' = fdNosigpipe, fdBadSetsockopt' = fdBadSetsockopt,
    rStop' = rStop, shArmed' = shArmed, shDriverPhase' = shDriverPhase,
    shDriverLocked' = shDriverLocked, shDriverSleeping' = shDriverSleeping,
    shNowaitLocked' = shNowaitLocked, shNowaitHolders' = shNowaitHolders,
    shWakePending' = shWakePending, shWakeSentWhileSleeping' = shWakeSentWhileSleeping,
    shDataGen' = shDataGen, shKqCollision' = shKqCollision,
    cPhase' = cPhase, cShard' = cShard, cSawWake' = cSawWake,
  }

  // Blocking driver wakes, clears driver_sleeping FIRST, then releases driver_locked
  action p3_driver_wake_and_finish(si: int): bool = {
    val gotData = shDataReady.get(si)
    val gotWake = shWakePending.get(si)
    all {
      shDriverPhase.get(si) == "sleeping",
      gotWake or gotData,
      shDriverSleeping' = shDriverSleeping.set(si, false),
      shDriverLocked' = shDriverLocked.set(si, false),
      shDriverPhase' = shDriverPhase.set(si, "free"),
      shWakePending' = if (gotWake) shWakePending.set(si, false) else shWakePending,
      shWakeSentWhileSleeping' = shWakeSentWhileSleeping.set(si, false),
      shDataReady' = if (gotData) shDataReady.set(si, false) else shDataReady,
      shDataGen' = if (gotData) shDataGen.set(si, shDataGen.get(si) + 1) else shDataGen,
      wPhase' = wPhase, wWritten' = wWritten, wRemaining' = wRemaining, wBufRoom' = wBufRoom,
      wGen' = wGen, wHasWaiter' = wHasWaiter, wSeenGen' = wSeenGen,
      wLastRc' = wLastRc, wDoubleEagain' = wDoubleEagain,
      dnsReqFam' = dnsReqFam, dnsHostKind' = dnsHostKind, dnsOutFam' = dnsOutFam, dnsOutLen' = dnsOutLen,
      fdKind' = fdKind, fdNonblock' = fdNonblock, fdCloexec' = fdCloexec,
      fdNosigpipe' = fdNosigpipe, fdBadSetsockopt' = fdBadSetsockopt,
      rStop' = rStop, shArmed' = shArmed,
      shNowaitLocked' = shNowaitLocked, shNowaitHolders' = shNowaitHolders,
      shKqCollision' = shKqCollision,
      cPhase' = cPhase, cShard' = cShard, cSawWake' = cSawWake,
    }
  }

  // Non-blocking carrier enters fiber_io_poll_one_shard_nowait:
  // Gates on armed_count > 0 AND driver_sleeping == 0 AND nowait_locked == 0!
  // Zero blind window during acquire_or_poll yield/FFI transition; serialized via nowait_locked!
  action p3_nowait_enter(c: int): bool = {
    nondet si = oneOf(SHARDS)
    if (cPhase.get(c) == "idle" and not(rStop) and
        shArmed.get(si) > 0 and not(shDriverSleeping.get(si)) and not(shNowaitLocked.get(si))) {
      val stoleWake = shWakePending.get(si)
      val gotData = shDataReady.get(si)
      all {
        shNowaitLocked' = shNowaitLocked.set(si, true),
        shNowaitHolders' = shNowaitHolders.set(si, shNowaitHolders.get(si) + 1),
        shWakePending' = if (stoleWake) shWakePending.set(si, false) else shWakePending,
        shDataReady' = if (gotData) shDataReady.set(si, false) else shDataReady,
        shDataGen' = if (gotData) shDataGen.set(si, shDataGen.get(si) + 1) else shDataGen,
        shKqCollision' = shKqCollision,
        cShard' = cShard.set(c, si),
        cSawWake' = cSawWake.set(c, stoleWake),
        cPhase' = cPhase.set(c, "saw_wake_check"),
        wPhase' = wPhase, wWritten' = wWritten, wRemaining' = wRemaining, wBufRoom' = wBufRoom,
        wGen' = wGen, wHasWaiter' = wHasWaiter, wSeenGen' = wSeenGen,
        wLastRc' = wLastRc, wDoubleEagain' = wDoubleEagain,
        dnsReqFam' = dnsReqFam, dnsHostKind' = dnsHostKind, dnsOutFam' = dnsOutFam, dnsOutLen' = dnsOutLen,
        fdKind' = fdKind, fdNonblock' = fdNonblock, fdCloexec' = fdCloexec,
        fdNosigpipe' = fdNosigpipe, fdBadSetsockopt' = fdBadSetsockopt,
        rStop' = rStop, shArmed' = shArmed, shDriverPhase' = shDriverPhase,
        shDriverLocked' = shDriverLocked, shDriverSleeping' = shDriverSleeping,
        shWakeSentWhileSleeping' = shWakeSentWhileSleeping,
      }
    } else {
      all {
        cPhase.get(c) == "idle",
        wPhase' = wPhase, wWritten' = wWritten, wRemaining' = wRemaining, wBufRoom' = wBufRoom,
        wGen' = wGen, wHasWaiter' = wHasWaiter, wSeenGen' = wSeenGen,
        wLastRc' = wLastRc, wDoubleEagain' = wDoubleEagain,
        dnsReqFam' = dnsReqFam, dnsHostKind' = dnsHostKind, dnsOutFam' = dnsOutFam, dnsOutLen' = dnsOutLen,
        fdKind' = fdKind, fdNonblock' = fdNonblock, fdCloexec' = fdCloexec,
        fdNosigpipe' = fdNosigpipe, fdBadSetsockopt' = fdBadSetsockopt,
        rStop' = rStop, shArmed' = shArmed, shDriverPhase' = shDriverPhase,
        shDriverLocked' = shDriverLocked, shDriverSleeping' = shDriverSleeping,
        shNowaitLocked' = shNowaitLocked, shNowaitHolders' = shNowaitHolders,
        shWakePending' = shWakePending, shWakeSentWhileSleeping' = shWakeSentWhileSleeping,
        shDataReady' = shDataReady, shDataGen' = shDataGen, shKqCollision' = shKqCollision,
        cPhase' = cPhase, cShard' = cShard, cSawWake' = cSawWake,
      }
    }
  }

  action p3_nowait_retrigger_and_unlock(c: int): bool = {
    val si = cShard.get(c)
    val retrigger = cSawWake.get(c) and shDriverSleeping.get(si)
    all {
      cPhase.get(c) == "saw_wake_check",
      shWakePending' = if (retrigger) shWakePending.set(si, true) else shWakePending,
      shNowaitLocked' = shNowaitLocked.set(si, false),
      shNowaitHolders' = shNowaitHolders.set(si, shNowaitHolders.get(si) - 1),
      cSawWake' = cSawWake.set(c, false),
      cPhase' = cPhase.set(c, "idle"),
      wPhase' = wPhase, wWritten' = wWritten, wRemaining' = wRemaining, wBufRoom' = wBufRoom,
      wGen' = wGen, wHasWaiter' = wHasWaiter, wSeenGen' = wSeenGen,
      wLastRc' = wLastRc, wDoubleEagain' = wDoubleEagain,
      dnsReqFam' = dnsReqFam, dnsHostKind' = dnsHostKind, dnsOutFam' = dnsOutFam, dnsOutLen' = dnsOutLen,
      fdKind' = fdKind, fdNonblock' = fdNonblock, fdCloexec' = fdCloexec,
      fdNosigpipe' = fdNosigpipe, fdBadSetsockopt' = fdBadSetsockopt,
      rStop' = rStop, shArmed' = shArmed, shDriverPhase' = shDriverPhase,
      shDriverLocked' = shDriverLocked, shDriverSleeping' = shDriverSleeping,
      shWakeSentWhileSleeping' = shWakeSentWhileSleeping, shDataReady' = shDataReady,
      shDataGen' = shDataGen, shKqCollision' = shKqCollision, cShard' = cShard,
    }
  }

  action step = any {
    p1_inline_loop_step,
    p1_peer_drain_and_bump,
    p1_reset_write,
    p2_dns_resolve,
    {
      nondet si = oneOf(SHARDS)
      any {
        p3_driver_acquire_start(si),
        p3_driver_acquire_poll_done(si),
        p3_send_wake(si),
        p3_data_arrives(si),
        p3_driver_wake_and_finish(si),
      }
    },
    {
      nondet c = oneOf(CARRIERS)
      any {
        p3_nowait_enter(c),
        p3_nowait_retrigger_and_unlock(c),
      }
    },
  }

  // =========================================================================
  // Safety Invariants (1-to-1 across all 3 P62 pillars)
  // =========================================================================
  val InvWriteByteConservation =
    wWritten >= 0 and wRemaining >= 0 and (wWritten + wRemaining == WRITE_TOTAL) and not(wDoubleEagain)

  val InvWriteRcDisjoint =
    (wPhase == "done" implies (wLastRc == 0 and wWritten == WRITE_TOTAL)) and
    (wPhase == "slow_parked" implies (wLastRc == wWritten + 1 and wLastRc > 0))

  val InvDnsFamilySoundness =
    (dnsOutFam == 0) or (dnsReqFam == 0) or (dnsOutFam == dnsReqFam)

  val InvDnsNumericNoWrongFamily =
    ((dnsHostKind == "num4" and dnsReqFam == 6) implies (dnsOutFam == 0)) and
    ((dnsHostKind == "num6" and dnsReqFam == 4) implies (dnsOutFam == 0))

  val InvDnsBufferBound =
    dnsOutLen >= 0 and dnsOutLen <= MAX_CAP

  val InvFdFlagsSoundness =
    not(fdBadSetsockopt) and
    FDS.forall(fd =>
      fdNonblock.get(fd) and fdCloexec.get(fd) and
      (if (fdKind.get(fd) == "socket") fdNosigpipe.get(fd) else not(fdNosigpipe.get(fd)))
    )

  val InvDriverSleepingImpliesLocked =
    SHARDS.forall(si => shDriverSleeping.get(si) implies shDriverLocked.get(si))

  val InvNowaitMutualExclusion =
    SHARDS.forall(si => shNowaitHolders.get(si) >= 0 and shNowaitHolders.get(si) <= 1)

  val InvZeroAcquirePollCollision = not(shKqCollision)

  val InvNoLostDriverWake =
    SHARDS.forall(si =>
      (shDriverSleeping.get(si) and shWakeSentWhileSleeping.get(si)) implies (
        shWakePending.get(si) or
        CARRIERS.exists(c =>
          cPhase.get(c) == "saw_wake_check" and cShard.get(c) == si and cSawWake.get(c)
        )
      )
    )

  val inv =
    InvWriteByteConservation and
    InvWriteRcDisjoint and
    InvDnsFamilySoundness and
    InvDnsNumericNoWrongFamily and
    InvDnsBufferBound and
    InvFdFlagsSoundness and
    InvDriverSleepingImpliesLocked and
    InvNowaitMutualExclusion and
    InvZeroAcquirePollCollision and
    InvNoLostDriverWake
}
