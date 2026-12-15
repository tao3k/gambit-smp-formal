// -*- mode: Bluespec; -*-
// Program P88 (Stage M136 / Phase C189):
// 1-to-1 Quint SMP concurrency & codec verification model for:
//   1. Exact-shard targeted I/O driver wake via io_driver_wid_arr and
//      fiber_parker_wake_io_drivers_for_mask (atomics.scm, io/c-driver.scm,
//      io/reactor.scm:506, context.scm:604),
//   2. force-cover? private-inbox Dekker abort check in %io-park-and-poll-driver!
//      (io/reactor.scm:922-924) paired with driver_wid/driver_sleeping/io_driver_bits
//      publication & teardown ordering (io/c-driver.scm),
//   3. Unified zero-%current-wctx, zero-ctx.picked-n, fused-acquire-closed retry loops
//      in io/stream.scm, io/fd.scm, and io/udp.scm (disjoint return-code bands & exact
//      multi-iteration partial-progress byte conservation).

module fiber_p88_targeted_shard_wake_inbox_dekker_stream_fd_udp_fusion_smp {
  // Two I/O shards (0 and 1), two workers (w0 on shard 0, w1 on shard 1), and
  // a sender routing a ready fiber into w1's private unstealable inbox.
  //
  // Worker 1 lifecycle:
  //   0 = IDLE
  //   1 = MARK_WID        (driver_wid[1] := 1)
  //   2 = MARK_SLEEPING   (driver_sleeping[1] := 1)
  //   3 = MARK_BITS       (io_driver_bits[1] := true)
  //   4 = FORCE_COVER_CHK (check own_inbox[1] > 0; abort if > 0 else enter kevent)
  //   5 = IN_KEVENT       (sleeping in kevent on shard 1)
  //   6 = CLR_SLEEPING    (driver_sleeping[1] := 0)
  //   7 = CLR_BITS        (io_driver_bits[1] := false)
  //   8 = CLR_WID         (driver_wid[1] := -1)
  //   9 = DRAIN_INBOX     (observed inbox item or woken from kevent -> done)
  //
  // Sender lifecycle (targeting w1):
  //   0 = READY
  //   1 = PUSHED_INBOX    (inbox_count[1] += 1)
  //   2 = READ_BITS       (observed io_driver_bits[1])
  //   3 = DONE

  var driver_wid_0: int
  var driver_wid_1: int
  var driver_sleeping_0: int   // 0=awake, 1=sleeping, 2=woken
  var driver_sleeping_1: int
  var io_driver_bit_0: bool
  var io_driver_bit_1: bool
  var shard_wake_0: bool
  var shard_wake_1: bool
  var inbox_1: int
  var w1_pc: int
  var snd_pc: int
  var snd_saw_bit: bool
  var wrong_shard_wake: bool

  // Unified stream/fd/udp codec & partial-progress byte conservation state
  var stream_pos: int
  var stream_end: int
  var stream_closed: bool
  var stream_reported: int
  var stream_done: bool
  var codec_err: bool

  // Return-code band helpers matching io/stream.scm, io/fd.scm, io/udp.scm:
  //   [0, 100000000)         : exact completion / EOF / UDP bytes
  //   [100000000, 200000000) : partial progress + EAGAIN delta
  //   (-999998, -1)          : -2 - errno (1 <= errno <= 999995)
  //   -999998                : UDP IPv4 peer-cache miss fallback
  //   -999999                : closed write / UDP closed sentinel
  //   <= -1000000            : encoded seen_gen = -1000000 - (seen + 1)
  pure def encodeSeenGen(seen: int): int = -1000000 - (seen + 1)
  pure def decodeSeenGen(rc: int): int = (-1000000 - rc) - 1
  pure def encodePartial(delta: int): int = 100000000 + delta
  pure def decodePartial(rc: int): int = rc - 100000000
  pure def encodeErrno(err: int): int = -2 - err

  action init = all {
    // Worker 0 is ALREADY sleeping on shard 0 (exercises the exact 2-shard
    // trap where legacy wake_io_driver_once woke shard 0 and stranded w1).
    driver_wid_0' = 0,
    driver_wid_1' = -1,
    driver_sleeping_0' = 1,
    driver_sleeping_1' = 0,
    io_driver_bit_0' = true,
    io_driver_bit_1' = false,
    shard_wake_0' = false,
    shard_wake_1' = false,
    inbox_1' = 0,
    w1_pc' = 0,
    snd_pc' = 0,
    snd_saw_bit' = false,
    wrong_shard_wake' = false,

    stream_pos' = 0,
    stream_end' = 64,
    stream_closed' = false,
    stream_reported' = -1,
    stream_done' = false,
    codec_err' = false,
  }

  // Worker 1 acquires shard 1 and executes fiber_io_driver_mark_sleeping:
  //   (1) driver_wid := 1  ->  (2) driver_sleeping := 1  ->  (3) io_driver_bits |= (1<<1)
  action w1MarkWid = all {
    w1_pc == 0,
    driver_wid_1' = 1,
    w1_pc' = 1,
    driver_wid_0' = driver_wid_0,
    driver_sleeping_0' = driver_sleeping_0,
    driver_sleeping_1' = driver_sleeping_1,
    io_driver_bit_0' = io_driver_bit_0,
    io_driver_bit_1' = io_driver_bit_1,
    shard_wake_0' = shard_wake_0,
    shard_wake_1' = shard_wake_1,
    inbox_1' = inbox_1,
    snd_pc' = snd_pc,
    snd_saw_bit' = snd_saw_bit,
    wrong_shard_wake' = wrong_shard_wake,
    stream_pos' = stream_pos, stream_end' = stream_end,
    stream_closed' = stream_closed, stream_reported' = stream_reported,
    stream_done' = stream_done, codec_err' = codec_err,
  }

  action w1MarkSleeping = all {
    w1_pc == 1,
    driver_sleeping_1' = 1,
    w1_pc' = 2,
    driver_wid_0' = driver_wid_0,
    driver_wid_1' = driver_wid_1,
    driver_sleeping_0' = driver_sleeping_0,
    io_driver_bit_0' = io_driver_bit_0,
    io_driver_bit_1' = io_driver_bit_1,
    shard_wake_0' = shard_wake_0,
    shard_wake_1' = shard_wake_1,
    inbox_1' = inbox_1,
    snd_pc' = snd_pc,
    snd_saw_bit' = snd_saw_bit,
    wrong_shard_wake' = wrong_shard_wake,
    stream_pos' = stream_pos, stream_end' = stream_end,
    stream_closed' = stream_closed, stream_reported' = stream_reported,
    stream_done' = stream_done, codec_err' = codec_err,
  }

  action w1MarkBits = all {
    w1_pc == 2,
    io_driver_bit_1' = true,
    w1_pc' = 3,
    driver_wid_0' = driver_wid_0,
    driver_wid_1' = driver_wid_1,
    driver_sleeping_0' = driver_sleeping_0,
    driver_sleeping_1' = driver_sleeping_1,
    io_driver_bit_0' = io_driver_bit_0,
    shard_wake_0' = shard_wake_0,
    shard_wake_1' = shard_wake_1,
    inbox_1' = inbox_1,
    snd_pc' = snd_pc,
    snd_saw_bit' = snd_saw_bit,
    wrong_shard_wake' = wrong_shard_wake,
    stream_pos' = stream_pos, stream_end' = stream_end,
    stream_closed' = stream_closed, stream_reported' = stream_reported,
    stream_done' = stream_done, codec_err' = codec_err,
  }

  // force-cover? Dekker check in %io-park-and-poll-driver! (io/reactor.scm:923):
  // checks (%parker-own-inbox? parker wid) BEFORE entering kevent!
  action w1ForceCoverInboxCheck = all {
    w1_pc == 3,
    w1_pc' = if (inbox_1 > 0) 6 else 5,
    driver_wid_0' = driver_wid_0,
    driver_wid_1' = driver_wid_1,
    driver_sleeping_0' = driver_sleeping_0,
    driver_sleeping_1' = driver_sleeping_1,
    io_driver_bit_0' = io_driver_bit_0,
    io_driver_bit_1' = io_driver_bit_1,
    shard_wake_0' = shard_wake_0,
    shard_wake_1' = shard_wake_1,
    inbox_1' = inbox_1,
    snd_pc' = snd_pc,
    snd_saw_bit' = snd_saw_bit,
    wrong_shard_wake' = wrong_shard_wake,
    stream_pos' = stream_pos, stream_end' = stream_end,
    stream_closed' = stream_closed, stream_reported' = stream_reported,
    stream_done' = stream_done, codec_err' = codec_err,
  }

  // Worker 1 wakes from kevent once shard_wake_1 is triggered
  action w1ExitKevent = all {
    w1_pc == 5,
    shard_wake_1 == true,
    w1_pc' = 6,
    driver_wid_0' = driver_wid_0,
    driver_wid_1' = driver_wid_1,
    driver_sleeping_0' = driver_sleeping_0,
    driver_sleeping_1' = driver_sleeping_1,
    io_driver_bit_0' = io_driver_bit_0,
    io_driver_bit_1' = io_driver_bit_1,
    shard_wake_0' = shard_wake_0,
    shard_wake_1' = shard_wake_1,
    inbox_1' = inbox_1,
    snd_pc' = snd_pc,
    snd_saw_bit' = snd_saw_bit,
    wrong_shard_wake' = wrong_shard_wake,
    stream_pos' = stream_pos, stream_end' = stream_end,
    stream_closed' = stream_closed, stream_reported' = stream_reported,
    stream_done' = stream_done, codec_err' = codec_err,
  }

  // fiber_io_driver_clear_sleeping strict teardown order:
  //   (1) driver_sleeping := 0 -> (2) io_driver_bits &= ~bit -> (3) driver_wid := -1
  action w1ClearSleeping = all {
    w1_pc == 6,
    driver_sleeping_1' = 0,
    w1_pc' = 7,
    driver_wid_0' = driver_wid_0,
    driver_wid_1' = driver_wid_1,
    driver_sleeping_0' = driver_sleeping_0,
    io_driver_bit_0' = io_driver_bit_0,
    io_driver_bit_1' = io_driver_bit_1,
    shard_wake_0' = shard_wake_0,
    shard_wake_1' = shard_wake_1,
    inbox_1' = inbox_1,
    snd_pc' = snd_pc,
    snd_saw_bit' = snd_saw_bit,
    wrong_shard_wake' = wrong_shard_wake,
    stream_pos' = stream_pos, stream_end' = stream_end,
    stream_closed' = stream_closed, stream_reported' = stream_reported,
    stream_done' = stream_done, codec_err' = codec_err,
  }

  action w1ClearBits = all {
    w1_pc == 7,
    io_driver_bit_1' = false,
    w1_pc' = 8,
    driver_wid_0' = driver_wid_0,
    driver_wid_1' = driver_wid_1,
    driver_sleeping_0' = driver_sleeping_0,
    driver_sleeping_1' = driver_sleeping_1,
    io_driver_bit_0' = io_driver_bit_0,
    shard_wake_0' = shard_wake_0,
    shard_wake_1' = shard_wake_1,
    inbox_1' = inbox_1,
    snd_pc' = snd_pc,
    snd_saw_bit' = snd_saw_bit,
    wrong_shard_wake' = wrong_shard_wake,
    stream_pos' = stream_pos, stream_end' = stream_end,
    stream_closed' = stream_closed, stream_reported' = stream_reported,
    stream_done' = stream_done, codec_err' = codec_err,
  }

  action w1ClearWidAndDrain = all {
    w1_pc == 8,
    driver_wid_1' = -1,
    inbox_1' = 0,
    w1_pc' = 9,
    driver_wid_0' = driver_wid_0,
    driver_sleeping_0' = driver_sleeping_0,
    driver_sleeping_1' = driver_sleeping_1,
    io_driver_bit_0' = io_driver_bit_0,
    io_driver_bit_1' = io_driver_bit_1,
    shard_wake_0' = shard_wake_0,
    shard_wake_1' = shard_wake_1,
    snd_pc' = snd_pc,
    snd_saw_bit' = snd_saw_bit,
    wrong_shard_wake' = wrong_shard_wake,
    stream_pos' = stream_pos, stream_end' = stream_end,
    stream_closed' = stream_closed, stream_reported' = stream_reported,
    stream_done' = stream_done, codec_err' = codec_err,
  }

  // Sender pushes to w1's private inbox, then checks io_driver_bits[1]
  action sndPushInbox = all {
    snd_pc == 0,
    inbox_1' = inbox_1 + 1,
    snd_pc' = 1,
    driver_wid_0' = driver_wid_0,
    driver_wid_1' = driver_wid_1,
    driver_sleeping_0' = driver_sleeping_0,
    driver_sleeping_1' = driver_sleeping_1,
    io_driver_bit_0' = io_driver_bit_0,
    io_driver_bit_1' = io_driver_bit_1,
    shard_wake_0' = shard_wake_0,
    shard_wake_1' = shard_wake_1,
    w1_pc' = w1_pc,
    snd_saw_bit' = snd_saw_bit,
    wrong_shard_wake' = wrong_shard_wake,
    stream_pos' = stream_pos, stream_end' = stream_end,
    stream_closed' = stream_closed, stream_reported' = stream_reported,
    stream_done' = stream_done, codec_err' = codec_err,
  }

  action sndLoadDriverBits = all {
    snd_pc == 1,
    snd_saw_bit' = io_driver_bit_1,
    snd_pc' = 2,
    driver_wid_0' = driver_wid_0,
    driver_wid_1' = driver_wid_1,
    driver_sleeping_0' = driver_sleeping_0,
    driver_sleeping_1' = driver_sleeping_1,
    io_driver_bit_0' = io_driver_bit_0,
    io_driver_bit_1' = io_driver_bit_1,
    shard_wake_0' = shard_wake_0,
    shard_wake_1' = shard_wake_1,
    inbox_1' = inbox_1,
    w1_pc' = w1_pc,
    wrong_shard_wake' = wrong_shard_wake,
    stream_pos' = stream_pos, stream_end' = stream_end,
    stream_closed' = stream_closed, stream_reported' = stream_reported,
    stream_done' = stream_done, codec_err' = codec_err,
  }

  // fiber_parker_wake_io_drivers_for_mask(p, (1 << 1)):
  // checks shard 0 (driver_wid_0 == 0 != 1 -> SKIP) and shard 1 (driver_wid_1 == 1 -> CAS 1->2 & trigger!)
  action sndTargetedWake = all {
    snd_pc == 2,
    val wake0 = (snd_saw_bit and (driver_wid_0 == 1) and (driver_sleeping_0 == 1))
    val wake1 = (snd_saw_bit and (driver_wid_1 == 1) and (driver_sleeping_1 == 1))
    all {
      driver_sleeping_0' = if (wake0) 2 else driver_sleeping_0,
      shard_wake_0' = (shard_wake_0 or wake0),
      driver_sleeping_1' = if (wake1) 2 else driver_sleeping_1,
      shard_wake_1' = (shard_wake_1 or wake1),
      wrong_shard_wake' = (wrong_shard_wake or wake0),
      snd_pc' = 3,
      driver_wid_0' = driver_wid_0,
      driver_wid_1' = driver_wid_1,
      io_driver_bit_0' = io_driver_bit_0,
      io_driver_bit_1' = io_driver_bit_1,
      inbox_1' = inbox_1,
      w1_pc' = w1_pc,
      snd_saw_bit' = snd_saw_bit,
      stream_pos' = stream_pos, stream_end' = stream_end,
      stream_closed' = stream_closed, stream_reported' = stream_reported,
      stream_done' = stream_done, codec_err' = codec_err,
    }
  }

  // Unified stream/fd/udp codec & partial-progress retry actions
  action streamPartialEagain = {
    nondet delta = oneOf(Set(1, 7, 16))
    all {
      not(stream_done),
      not(stream_closed),
      stream_pos + delta < stream_end,
      val rc = encodePartial(delta)
      val dec = decodePartial(rc)
      all {
        codec_err' = (codec_err or (rc < 100000000) or (rc >= 200000000) or (dec != delta)),
        stream_pos' = stream_pos + dec,
        stream_end' = stream_end,
        stream_closed' = stream_closed,
        stream_reported' = stream_reported,
        stream_done' = stream_done,
        driver_wid_0' = driver_wid_0, driver_wid_1' = driver_wid_1,
        driver_sleeping_0' = driver_sleeping_0, driver_sleeping_1' = driver_sleeping_1,
        io_driver_bit_0' = io_driver_bit_0, io_driver_bit_1' = io_driver_bit_1,
        shard_wake_0' = shard_wake_0, shard_wake_1' = shard_wake_1,
        inbox_1' = inbox_1, w1_pc' = w1_pc, snd_pc' = snd_pc,
        snd_saw_bit' = snd_saw_bit, wrong_shard_wake' = wrong_shard_wake,
      }
    }
  }

  action streamEagainSeenGen = {
    nondet seen = oneOf(Set(-1, 0, 42, 99999999))
    all {
      not(stream_done),
      val rc = encodeSeenGen(seen)
      val dec = decodeSeenGen(rc)
      all {
        codec_err' = (codec_err or (rc > -1000000) or (rc == -999999) or (rc == -999998) or (dec != seen)),
        stream_pos' = stream_pos, stream_end' = stream_end,
        stream_closed' = stream_closed, stream_reported' = stream_reported,
        stream_done' = stream_done,
        driver_wid_0' = driver_wid_0, driver_wid_1' = driver_wid_1,
        driver_sleeping_0' = driver_sleeping_0, driver_sleeping_1' = driver_sleeping_1,
        io_driver_bit_0' = io_driver_bit_0, io_driver_bit_1' = io_driver_bit_1,
        shard_wake_0' = shard_wake_0, shard_wake_1' = shard_wake_1,
        inbox_1' = inbox_1, w1_pc' = w1_pc, snd_pc' = snd_pc,
        snd_saw_bit' = snd_saw_bit, wrong_shard_wake' = wrong_shard_wake,
      }
    }
  }

  action streamCompleteOrEof = {
    nondet eof = oneOf(Set(false, true))
    all {
      not(stream_done),
      val rem = stream_end - stream_pos
      val rc = if (stream_closed) 0 else (if (eof) 0 else rem)
      all {
        codec_err' = (codec_err or (rc < 0) or (rc >= 100000000)),
        stream_pos' = stream_pos + rc,
        stream_reported' = stream_pos + rc,
        stream_done' = true,
        stream_end' = stream_end,
        stream_closed' = stream_closed,
        driver_wid_0' = driver_wid_0, driver_wid_1' = driver_wid_1,
        driver_sleeping_0' = driver_sleeping_0, driver_sleeping_1' = driver_sleeping_1,
        io_driver_bit_0' = io_driver_bit_0, io_driver_bit_1' = io_driver_bit_1,
        shard_wake_0' = shard_wake_0, shard_wake_1' = shard_wake_1,
        inbox_1' = inbox_1, w1_pc' = w1_pc, snd_pc' = snd_pc,
        snd_saw_bit' = snd_saw_bit, wrong_shard_wake' = wrong_shard_wake,
      }
    }
  }

  action checkErrnoAndUdpSentinels = {
    nondet err = oneOf(Set(1, 9, 32, 54, 104))
    all {
      val rc = encodeErrno(err)
      all {
        codec_err' = (codec_err or (rc >= -1) or (rc <= -999998) or (-2 - rc != err)),
        stream_pos' = stream_pos, stream_end' = stream_end,
        stream_closed' = stream_closed, stream_reported' = stream_reported,
        stream_done' = stream_done,
        driver_wid_0' = driver_wid_0, driver_wid_1' = driver_wid_1,
        driver_sleeping_0' = driver_sleeping_0, driver_sleeping_1' = driver_sleeping_1,
        io_driver_bit_0' = io_driver_bit_0, io_driver_bit_1' = io_driver_bit_1,
        shard_wake_0' = shard_wake_0, shard_wake_1' = shard_wake_1,
        inbox_1' = inbox_1, w1_pc' = w1_pc, snd_pc' = snd_pc,
        snd_saw_bit' = snd_saw_bit, wrong_shard_wake' = wrong_shard_wake,
      }
    }
  }

  action step = any {
    w1MarkWid,
    w1MarkSleeping,
    w1MarkBits,
    w1ForceCoverInboxCheck,
    w1ExitKevent,
    w1ClearSleeping,
    w1ClearBits,
    w1ClearWidAndDrain,
    sndPushInbox,
    sndLoadDriverBits,
    sndTargetedWake,
    streamPartialEagain,
    streamEagainSeenGen,
    streamCompleteOrEof,
    checkErrnoAndUdpSentinels,
  }

  // Invariant 1: Whenever driver_sleeping_1 == 1 or io_driver_bit_1 is set,
  // driver_wid_1 MUST equal 1 (strict publication/teardown ordering).
  val invWidPublishedWhileSleeping =
    ((driver_sleeping_1 == 1 or io_driver_bit_1) implies (driver_wid_1 == 1))

  // Invariant 2: Zero lost inbox wake — if sender finished (snd_pc == 3) and
  // Worker 1 is sleeping in kevent (w1_pc == 5) with inbox_1 > 0, then shard 1
  // MUST have been woken (driver_sleeping_1 == 2 and shard_wake_1 == true).
  val invNoLostInboxWake =
    ((snd_pc == 3 and w1_pc == 5 and inbox_1 > 0) implies (driver_sleeping_1 == 2 and shard_wake_1))

  // Invariant 3: Targeted wake NEVER spuriously wakes shard 0 (held by Worker 0).
  val invNoWrongShardWake =
    (not(wrong_shard_wake) and not(shard_wake_0) and driver_sleeping_0 == 1)

  // Invariant 4: Unified stream/fd/udp codec bands are strictly disjoint and lossless.
  val invCodecDisjoint = not(codec_err)

  // Invariant 5: Multi-iteration byte conservation across partial+EAGAIN retries.
  val invByteConservation =
    (stream_pos <= stream_end) and
    (stream_done implies (stream_reported == stream_pos and stream_reported <= stream_end))

  val invAll =
    invWidPublishedWhileSleeping and
    invNoLostInboxWake and
    invNoWrongShardWake and
    invCodecDisjoint and
    invByteConservation
}
