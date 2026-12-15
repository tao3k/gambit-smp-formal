// ============================================================================
// Program P81 (Stage M129 / Phase C182): Epoch-Guarded Global Timer Min-Deadline,
// Pure-C Tick-Gate Predicate & Zero-Graft Direct-Switch `fiber-sleep!`
// ============================================================================
// Models 1-to-1 with:
//   - atomics.scm (fiber_os_parker_t: timer_min_dl_us, timer_sched_epoch,
//                  io_armed_arr, io_nowait_arr)
//   - context.scm (fiber_timer_tighten_global_min, fiber_timer_republish_global_min,
//                  fiber_tick_needs_sched)
//   - timer.scm   (%timer-republish-global-min-c!, %timer-poll-all-due!,
//                  %timer-earliest-wait-us, %timer-enqueue-cell!,
//                  %sleep-park-and-pop-c!)
//   - spawn.scm, io/park.scm, channel-recv.scm, scheduler.scm (tick-gate callers)
// ============================================================================

module fiber_p81_timer_min_tick_gate_smp {

  // Two timer shards (0 and 1), monotonic microsecond clock `now_us`
  var now_us: int

  // Per-shard earliest pending deadline (`tw[i].next_dl_us`, 0 = none)
  var shard0_dl: int
  var shard1_dl: int

  // Published live timers on each shard (ground truth for safety invariants)
  var live0_dl: int
  var live1_dl: int

  // Global parker state (`fiber_os_parker_t`)
  var timer_min_dl: int
  var timer_sched_epoch: int
  var wake_count: int
  var parked_horizon_dl: int // 0 = no sleeper, else earliest wake time of sleeping carrier

  // Producer state machine (multi-step interleaving on shard 1 or shard 0):
  //   0 = idle
  //   1 = shard_dl updated, awaiting epoch++
  //   2 = epoch++ done, awaiting CAS-tighten timer_min_dl
  var p_state: int
  var p_shard: int
  var p_dl: int
  var p_alive: bool

  // Drainer state machine (`%timer-poll-all-due!` -> `%timer-republish-global-min-c!`):
  //   0 = idle
  //   1 = e0 & old_min captured, awaiting shard0 scan
  //   2 = shard0 scanned, awaiting shard1 scan
  //   3 = both shards scanned, awaiting epoch check + CAS republish
  var d_state: int
  var d_e0: int
  var d_old_min: int
  var d_scan_min: int

  // Zero-graft `fiber-sleep!` pre-check & publication discipline
  var sleep_published_unsafe: bool

  // Home I/O shard observability for `fiber_tick_needs_sched`
  var io_armed: int
  var io_sleeping: int
  var io_nowait: int
  var tick_gate_missed_due: bool
  var tick_gate_missed_io: bool

  pure def minNonZero(a: int, b: int): int =
    if (a == 0) b
    else if (b == 0) a
    else if (a < b) a
    else b

  pure def tickGateNeedsSched(
    ticks: int,
    mdl: int,
    now: int,
    armed: int,
    sleeping: int,
    nowait: int
  ): bool =
    if (ticks % 16 == 15) (
      (mdl > 0 and mdl <= now)
      or ((ticks % 64 == 63) and armed > 0 and sleeping == 0 and nowait == 0)
    ) else false

  action init = all {
    now_us' = 100,
    shard0_dl' = 0,
    shard1_dl' = 0,
    live0_dl' = 0,
    live1_dl' = 0,
    timer_min_dl' = 0,
    timer_sched_epoch' = 0,
    wake_count' = 0,
    parked_horizon_dl' = 0,
    p_state' = 0,
    p_shard' = 0,
    p_dl' = 0,
    p_alive' = false,
    d_state' = 0,
    d_e0' = 0,
    d_old_min' = 0,
    d_scan_min' = 0,
    sleep_published_unsafe' = false,
    io_armed' = 0,
    io_sleeping' = 0,
    io_nowait' = 0,
    tick_gate_missed_due' = false,
    tick_gate_missed_io' = false,
  }

  // Advance monotonic clock by 100..500 us
  action advanceClock = {
    nondet delta = oneOf(Set(100, 300, 500))
    all {
      now_us' = now_us + delta,
      shard0_dl' = shard0_dl,
      shard1_dl' = shard1_dl,
      live0_dl' = live0_dl,
      live1_dl' = live1_dl,
      timer_min_dl' = timer_min_dl,
      timer_sched_epoch' = timer_sched_epoch,
      wake_count' = wake_count,
      parked_horizon_dl' = parked_horizon_dl,
      p_state' = p_state,
      p_shard' = p_shard,
      p_dl' = p_dl,
      p_alive' = p_alive,
      d_state' = d_state,
      d_e0' = d_e0,
      d_old_min' = d_old_min,
      d_scan_min' = d_scan_min,
      sleep_published_unsafe' = sleep_published_unsafe,
      io_armed' = io_armed,
      io_sleeping' = io_sleeping,
      io_nowait' = io_nowait,
      tick_gate_missed_due' = tick_gate_missed_due,
      tick_gate_missed_io' = tick_gate_missed_io,
    }
  }

  // Producer Step 1: enqueue into tw[s].inbox + tighten tw[s].next_dl_us (SEQ_CST)
  action prodStartSchedule = {
    nondet s = oneOf(Set(0, 1))
    nondet rem = oneOf(Set(100, 500, 1500, 3000))
    val dl = now_us + rem
    all {
      p_state == 0,
      p_state' = 1,
      p_shard' = s,
      p_dl' = dl,
      p_alive' = true,
      shard0_dl' = if (s == 0) minNonZero(shard0_dl, dl) else shard0_dl,
      shard1_dl' = if (s == 1) minNonZero(shard1_dl, dl) else shard1_dl,
      now_us' = now_us,
      live0_dl' = live0_dl,
      live1_dl' = live1_dl,
      timer_min_dl' = timer_min_dl,
      timer_sched_epoch' = timer_sched_epoch,
      wake_count' = wake_count,
      parked_horizon_dl' = parked_horizon_dl,
      d_state' = d_state,
      d_e0' = d_e0,
      d_old_min' = d_old_min,
      d_scan_min' = d_scan_min,
      sleep_published_unsafe' = sleep_published_unsafe,
      io_armed' = io_armed,
      io_sleeping' = io_sleeping,
      io_nowait' = io_nowait,
      tick_gate_missed_due' = tick_gate_missed_due,
      tick_gate_missed_io' = tick_gate_missed_io,
    }
  }

  // Producer Step 2 (atomic single-word packed 64-bit CAS on timer_state):
  // atomically increments epoch AND CAS-tightens min_dl in one operation!
  action prodFinishTighten = {
    val tightened = (timer_min_dl == 0 or p_dl < timer_min_dl)
    val new_min = if (tightened) p_dl else timer_min_dl
    val sub2ms = (p_dl - now_us) < 2000
    val did_wake = tightened and sub2ms
    all {
      p_state == 1,
      p_state' = 0,
      p_alive' = false,
      timer_sched_epoch' = timer_sched_epoch + 1,
      timer_min_dl' = new_min,
      live0_dl' = if (p_alive and p_shard == 0) minNonZero(live0_dl, p_dl) else live0_dl,
      live1_dl' = if (p_alive and p_shard == 1) minNonZero(live1_dl, p_dl) else live1_dl,
      wake_count' = if (did_wake) wake_count + 1 else wake_count,
      parked_horizon_dl' = if (did_wake) 0 else parked_horizon_dl,
      now_us' = now_us,
      shard0_dl' = shard0_dl,
      shard1_dl' = shard1_dl,
      p_shard' = p_shard,
      p_dl' = p_dl,
      d_state' = d_state,
      d_e0' = d_e0,
      d_old_min' = d_old_min,
      d_scan_min' = d_scan_min,
      sleep_published_unsafe' = sleep_published_unsafe,
      io_armed' = io_armed,
      io_sleeping' = io_sleeping,
      io_nowait' = io_nowait,
      tick_gate_missed_due' = tick_gate_missed_due,
      tick_gate_missed_io' = tick_gate_missed_io,
    }
  }

  // Drain expired timers on shard 0 or shard 1 (`%timer-poll-shard!` under heap_lock/in_lock)
  action drainExpiredShard = {
    nondet s = oneOf(Set(0, 1))
    val s_dl = if (s == 0) shard0_dl else shard1_dl
    val rem0 = minNonZero(if (live0_dl > now_us) live0_dl else 0, if (p_state == 1 and p_shard == 0 and p_dl > now_us) p_dl else 0)
    val rem1 = minNonZero(if (live1_dl > now_us) live1_dl else 0, if (p_state == 1 and p_shard == 1 and p_dl > now_us) p_dl else 0)
    all {
      // Only drains timers whose deadline <= now_us
      s_dl > 0,
      s_dl <= now_us,
      shard0_dl' = if (s == 0) rem0 else shard0_dl,
      shard1_dl' = if (s == 1) rem1 else shard1_dl,
      live0_dl' = if (s == 0 and live0_dl > 0 and live0_dl <= now_us) 0 else live0_dl,
      live1_dl' = if (s == 1 and live1_dl > 0 and live1_dl <= now_us) 0 else live1_dl,
      now_us' = now_us,
      timer_min_dl' = timer_min_dl,
      timer_sched_epoch' = timer_sched_epoch,
      wake_count' = wake_count,
      parked_horizon_dl' = parked_horizon_dl,
      p_state' = p_state,
      p_shard' = p_shard,
      p_dl' = p_dl,
      p_alive' = if (p_state == 1 and p_shard == s and p_dl <= now_us) false else p_alive,
      d_state' = d_state,
      d_e0' = d_e0,
      d_old_min' = d_old_min,
      d_scan_min' = d_scan_min,
      sleep_published_unsafe' = sleep_published_unsafe,
      io_armed' = io_armed,
      io_sleeping' = io_sleeping,
      io_nowait' = io_nowait,
      tick_gate_missed_due' = tick_gate_missed_due,
      tick_gate_missed_io' = tick_gate_missed_io,
    }
  }

  // Drainer Republish Step 1: only entered after `%timer-global-due-c?` sees
  // `timer_min_dl > 0 and timer_min_dl <= now_us`; captures packed (e0, old_min).
  action drainerStartRepublish = all {
    d_state == 0,
    timer_min_dl > 0,
    timer_min_dl <= now_us,
    d_state' = 1,
    d_e0' = timer_sched_epoch,
    d_old_min' = timer_min_dl,
    d_scan_min' = 0,
    now_us' = now_us,
    shard0_dl' = shard0_dl,
    shard1_dl' = shard1_dl,
    live0_dl' = live0_dl,
    live1_dl' = live1_dl,
    timer_min_dl' = timer_min_dl,
    timer_sched_epoch' = timer_sched_epoch,
    wake_count' = wake_count,
    parked_horizon_dl' = parked_horizon_dl,
    p_state' = p_state,
    p_shard' = p_shard,
    p_dl' = p_dl,
    p_alive' = p_alive,
    sleep_published_unsafe' = sleep_published_unsafe,
    io_armed' = io_armed,
    io_sleeping' = io_sleeping,
    io_nowait' = io_nowait,
    tick_gate_missed_due' = tick_gate_missed_due,
    tick_gate_missed_io' = tick_gate_missed_io,
  }

  // Drainer Republish Step 2: scan shard 0 (SEQ_CST)
  action drainerScanShard0 = all {
    d_state == 1,
    d_state' = 2,
    d_scan_min' = minNonZero(d_scan_min, shard0_dl),
    now_us' = now_us,
    shard0_dl' = shard0_dl,
    shard1_dl' = shard1_dl,
    live0_dl' = live0_dl,
    live1_dl' = live1_dl,
    timer_min_dl' = timer_min_dl,
    timer_sched_epoch' = timer_sched_epoch,
    wake_count' = wake_count,
    parked_horizon_dl' = parked_horizon_dl,
    p_state' = p_state,
    p_shard' = p_shard,
    p_dl' = p_dl,
    p_alive' = p_alive,
    d_e0' = d_e0,
    d_old_min' = d_old_min,
    sleep_published_unsafe' = sleep_published_unsafe,
    io_armed' = io_armed,
    io_sleeping' = io_sleeping,
    io_nowait' = io_nowait,
    tick_gate_missed_due' = tick_gate_missed_due,
    tick_gate_missed_io' = tick_gate_missed_io,
  }

  // Drainer Republish Step 3: scan shard 1 (SEQ_CST)
  action drainerScanShard1 = all {
    d_state == 2,
    d_state' = 3,
    d_scan_min' = minNonZero(d_scan_min, shard1_dl),
    now_us' = now_us,
    shard0_dl' = shard0_dl,
    shard1_dl' = shard1_dl,
    live0_dl' = live0_dl,
    live1_dl' = live1_dl,
    timer_min_dl' = timer_min_dl,
    timer_sched_epoch' = timer_sched_epoch,
    wake_count' = wake_count,
    parked_horizon_dl' = parked_horizon_dl,
    p_state' = p_state,
    p_shard' = p_shard,
    p_dl' = p_dl,
    p_alive' = p_alive,
    d_e0' = d_e0,
    d_old_min' = d_old_min,
    sleep_published_unsafe' = sleep_published_unsafe,
    io_armed' = io_armed,
    io_sleeping' = io_sleeping,
    io_nowait' = io_nowait,
    tick_gate_missed_due' = tick_gate_missed_due,
    tick_gate_missed_io' = tick_gate_missed_io,
  }

  // Drainer Republish Step 4: validate e1 == e0 AND CAS(timer_min_dl, old_min -> scan_min).
  // If republish absorbs a concurrently enqueued tighter shard deadline before the producer's
  // own CAS-tighten executes, it must also discharge the sub-2ms parker wake obligation so a
  // parked carrier cannot oversleep the newly visible deadline.
  action drainerFinishRepublish = {
    val can_commit = (timer_sched_epoch == d_e0 and timer_min_dl == d_old_min)
    val tightened = can_commit and d_scan_min > 0 and (d_old_min == 0 or d_scan_min < d_old_min)
    val did_wake = tightened and ((d_scan_min - now_us) < 2000)
    all {
      d_state == 3,
      d_state' = 0,
      timer_min_dl' = if (can_commit) d_scan_min else timer_min_dl,
      now_us' = now_us,
      shard0_dl' = shard0_dl,
      shard1_dl' = shard1_dl,
      live0_dl' = live0_dl,
      live1_dl' = live1_dl,
      timer_sched_epoch' = timer_sched_epoch,
      wake_count' = if (did_wake) wake_count + 1 else wake_count,
      parked_horizon_dl' = if (did_wake) 0 else parked_horizon_dl,
      p_state' = p_state,
      p_shard' = p_shard,
      p_dl' = p_dl,
      p_alive' = p_alive,
      d_e0' = d_e0,
      d_old_min' = d_old_min,
      d_scan_min' = d_scan_min,
      sleep_published_unsafe' = sleep_published_unsafe,
      io_armed' = io_armed,
      io_sleeping' = io_sleeping,
      io_nowait' = io_nowait,
      tick_gate_missed_due' = tick_gate_missed_due,
      tick_gate_missed_io' = tick_gate_missed_io,
    }
  }

  // Carrier enters park using O(1) `%timer-earliest-wait-us(2000)`
  action carrierParkWithTimerMin = {
    val wait_us =
      if (timer_min_dl == 0) 2000
      else if (timer_min_dl <= now_us) 0
      else if (timer_min_dl - now_us >= 2000) 2000
      else timer_min_dl - now_us
    all {
      wait_us > 0,
      parked_horizon_dl' = now_us + wait_us,
      now_us' = now_us,
      shard0_dl' = shard0_dl,
      shard1_dl' = shard1_dl,
      live0_dl' = live0_dl,
      live1_dl' = live1_dl,
      timer_min_dl' = timer_min_dl,
      timer_sched_epoch' = timer_sched_epoch,
      wake_count' = wake_count,
      p_state' = p_state,
      p_shard' = p_shard,
      p_dl' = p_dl,
      p_alive' = p_alive,
      d_state' = d_state,
      d_e0' = d_e0,
      d_old_min' = d_old_min,
      d_scan_min' = d_scan_min,
      sleep_published_unsafe' = sleep_published_unsafe,
      io_armed' = io_armed,
      io_sleeping' = io_sleeping,
      io_nowait' = io_nowait,
      tick_gate_missed_due' = tick_gate_missed_due,
      tick_gate_missed_io' = tick_gate_missed_io,
    }
  }

  // Zero-graft `fiber-sleep!` pre-check & tick-gate verification step
  action checkSleepAndTickGate = {
    nondet stack_ok = oneOf(Set(true, false))
    nondet pool_ok = oneOf(Set(true, false))
    nondet next_ok = oneOf(Set(true, false))
    nondet lock_ok = oneOf(Set(true, false))
    nondet ticks = oneOf(Set(14, 15, 31, 63))
    nondet n_armed = oneOf(Set(0, 1))
    nondet n_sleep = oneOf(Set(0, 1))
    nondet n_nowait = oneOf(Set(0, 1))
    val gate = tickGateNeedsSched(ticks, timer_min_dl, now_us, n_armed, n_sleep, n_nowait)
    val allowed_inline = stack_ok and pool_ok and next_ok and lock_ok and (not(gate))
    val live_due = (live0_dl > 0 and live0_dl <= now_us) or (live1_dl > 0 and live1_dl <= now_us)
    val missed_due = (ticks % 16 == 15) and live_due and (not(gate))
    val missed_io = (ticks % 64 == 63) and n_armed > 0 and n_sleep == 0 and n_nowait == 0 and (not(gate))
    all {
      io_armed' = n_armed,
      io_sleeping' = n_sleep,
      io_nowait' = n_nowait,
      sleep_published_unsafe' = (sleep_published_unsafe or (allowed_inline and not(stack_ok and pool_ok and next_ok))),
      tick_gate_missed_due' = (tick_gate_missed_due or missed_due),
      tick_gate_missed_io' = (tick_gate_missed_io or missed_io),
      now_us' = now_us,
      shard0_dl' = shard0_dl,
      shard1_dl' = shard1_dl,
      live0_dl' = live0_dl,
      live1_dl' = live1_dl,
      timer_min_dl' = timer_min_dl,
      timer_sched_epoch' = timer_sched_epoch,
      wake_count' = wake_count,
      parked_horizon_dl' = parked_horizon_dl,
      p_state' = p_state,
      p_shard' = p_shard,
      p_dl' = p_dl,
      p_alive' = p_alive,
      d_state' = d_state,
      d_e0' = d_e0,
      d_old_min' = d_old_min,
      d_scan_min' = d_scan_min,
    }
  }

  action step = any {
    advanceClock,
    prodStartSchedule,
    prodFinishTighten,
    drainExpiredShard,
    drainerStartRepublish,
    drainerScanShard0,
    drainerScanShard1,
    drainerFinishRepublish,
    carrierParkWithTimerMin,
    checkSleepAndTickGate,
  }

  // ==========================================================================
  // SAFETY INVARIANTS
  // ==========================================================================

  // 1. Global lower bound: for every published live timer on shard 0 or 1,
  //    timer_min_dl is non-zero and <= that deadline (never overwritten by stale drainer).
  val Inv_GlobalMinLowerBound =
    (live0_dl == 0 or (timer_min_dl > 0 and timer_min_dl <= live0_dl))
    and (live1_dl == 0 or (timer_min_dl > 0 and timer_min_dl <= live1_dl))

  // 2. Zero lost due timer: whenever any published live timer is expired (<= now_us),
  //    timer_min_dl is positive and <= now_us (forces tick-gate & 0-wait park).
  val Inv_ZeroLostDueTimer =
    ((live0_dl == 0 or live0_dl > now_us) and (live1_dl == 0 or live1_dl > now_us))
    or (timer_min_dl > 0 and timer_min_dl <= now_us)

  // 3. Parked carrier wake horizon never oversleeps a published sub-2ms live timer
  //    (either woken -> horizon cleared to 0, or horizon <= live_dl).
  val Inv_ParkedHorizonBounded =
    (parked_horizon_dl == 0)
    or ((live0_dl == 0 or parked_horizon_dl <= live0_dl)
        and (live1_dl == 0 or parked_horizon_dl <= live1_dl))

  // 4. Zero-graft fiber-sleep! never publishes raw-k without valid stack/pool/next pre-check.
  val Inv_NoUnsafeSleepPublish = not(sleep_published_unsafe)

  // 5. Tick-gate predicate never misses a published due timer or uncovered home I/O shard.
  val Inv_TickGateSound = not(tick_gate_missed_due) and not(tick_gate_missed_io)

  // 6. Monotonic publish epoch.
  val Inv_EpochNonNeg = timer_sched_epoch >= 0

  val AllInvariants =
    Inv_GlobalMinLowerBound
    and Inv_ZeroLostDueTimer
    and Inv_ParkedHorizonBounded
    and Inv_NoUnsafeSleepPublish
    and Inv_TickGateSound
    and Inv_EpochNonNeg
}
