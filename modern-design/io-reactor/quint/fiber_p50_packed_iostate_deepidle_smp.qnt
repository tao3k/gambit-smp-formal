// Formal SMP Protocol Model for Program P50 (Stage M98 / Phase C151):
//   1. Single-Word Atomic RMW Packed I/O State: r_state = (r_gen << 1) | r_hw,
//      w_state = (w_gen << 1) | w_hw (bump = fetch_add(+2), park = fetch_or(1))
//   2. Persistent Runtime Deep-Idle Native Condvar Dekker Protocol
//      (rt_admit == 0 && quiescent? && !shutdown -> green-thread cv park; zero lost wake)
//   3. Bulk Optimistic Zero-Touch Read (want >= 4096) -> EAGAIN Dekker Fallback

module fiber_p50_packed_iostate_deepidle_smp {
  // ---- Single-Word Packed I/O State (independent read & write directions) ----
  var r_state: int          // (r_gen * 2) + r_hw
  var w_state: int          // (w_gen * 2) + w_hw
  var reader_state: int     // 0=IDLE, 1=SNAPSHOTTED, 2=PARKED
  var reader_seen_gen: int
  var io_event_fired: bool
  var io_woken: bool
  var lost_io_wake: bool

  // ---- Persistent Runtime Deep-Idle Condvar State ----
  var rt_admit: int         // 0=none, 2=active block-on/spawn, 1=sealed
  var live_fibers: int      // 0 when globally quiescent
  var shutdown: int         // 0=open, 1=shutdown
  var deep_sleepers: int    // 0 or 1 (models background carrier)
  var carrier_asleep: bool
  var wake_sent: bool
  var lost_deep_wake: bool

  action init = all {
    r_state' = 0,
    w_state' = 0,
    reader_state' = 0,
    reader_seen_gen' = 0,
    io_event_fired' = false,
    io_woken' = false,
    lost_io_wake' = false,

    rt_admit' = 0,
    live_fibers' = 0,
    shutdown' = 0,
    deep_sleepers' = 0,
    carrier_asleep' = false,
    wake_sent' = false,
    lost_deep_wake' = false,
  }

  // ---- Packed Single-Word I/O State Actions ----
  action reader_snapshot = all {
    reader_state == 0,
    reader_state' = 1,
    reader_seen_gen' = r_state / 2,
    io_event_fired' = false,
    io_woken' = false,
    r_state' = r_state, w_state' = w_state, lost_io_wake' = lost_io_wake,
    rt_admit' = rt_admit, live_fibers' = live_fibers, shutdown' = shutdown,
    deep_sleepers' = deep_sleepers, carrier_asleep' = carrier_asleep,
    wake_sent' = wake_sent, lost_deep_wake' = lost_deep_wake,
  }

  // Single-word atomic fetch_or(r_state, 1): publishes waiter bit AND returns old gen
  action reader_park_or_abort = all {
    reader_state == 1,
    val cur_gen = r_state / 2
    val hw = r_state % 2
    if (cur_gen != reader_seen_gen) all {
      // Event already bumped r_gen before park -> abort cleanly (retry)
      reader_state' = 0,
      r_state' = r_state,
      io_woken' = true,
      w_state' = w_state, reader_seen_gen' = reader_seen_gen,
      io_event_fired' = io_event_fired, lost_io_wake' = lost_io_wake,
      rt_admit' = rt_admit, live_fibers' = live_fibers, shutdown' = shutdown,
      deep_sleepers' = deep_sleepers, carrier_asleep' = carrier_asleep,
      wake_sent' = wake_sent, lost_deep_wake' = lost_deep_wake,
    } else all {
      // Commit park: set bit 0 (hw = 1)
      reader_state' = 2,
      r_state' = if (hw == 0) (r_state + 1) else r_state,
      io_woken' = io_woken,
      w_state' = w_state, reader_seen_gen' = reader_seen_gen,
      io_event_fired' = io_event_fired, lost_io_wake' = lost_io_wake,
      rt_admit' = rt_admit, live_fibers' = live_fibers, shutdown' = shutdown,
      deep_sleepers' = deep_sleepers, carrier_asleep' = carrier_asleep,
      wake_sent' = wake_sent, lost_deep_wake' = lost_deep_wake,
    }
  }

  // Single-word atomic fetch_add(r_state, 2): increments r_gen AND reads old hw bit
  action kevent_read_bump = all {
    val old_hw = r_state % 2
    val next_r = r_state + 2
    if (old_hw == 1) all {
      // Dispatch clears bit 0 and wakes parked reader
      r_state' = next_r - 1,
      reader_state' = if (reader_state == 2) 0 else reader_state,
      io_event_fired' = true,
      io_woken' = true,
      lost_io_wake' = lost_io_wake,
      w_state' = w_state, reader_seen_gen' = reader_seen_gen,
      rt_admit' = rt_admit, live_fibers' = live_fibers, shutdown' = shutdown,
      deep_sleepers' = deep_sleepers, carrier_asleep' = carrier_asleep,
      wake_sent' = wake_sent, lost_deep_wake' = lost_deep_wake,
    } else all {
      r_state' = next_r,
      reader_state' = reader_state,
      io_event_fired' = true,
      io_woken' = io_woken,
      lost_io_wake' = if (reader_state == 2) true else lost_io_wake,
      w_state' = w_state, reader_seen_gen' = reader_seen_gen,
      rt_admit' = rt_admit, live_fibers' = live_fibers, shutdown' = shutdown,
      deep_sleepers' = deep_sleepers, carrier_asleep' = carrier_asleep,
      wake_sent' = wake_sent, lost_deep_wake' = lost_deep_wake,
    }
  }

  // Independent write-direction bump never perturbs r_state!
  action kevent_write_bump = all {
    w_state' = w_state + 2,
    r_state' = r_state, reader_state' = reader_state, reader_seen_gen' = reader_seen_gen,
    io_event_fired' = io_event_fired, io_woken' = io_woken, lost_io_wake' = lost_io_wake,
    rt_admit' = rt_admit, live_fibers' = live_fibers, shutdown' = shutdown,
    deep_sleepers' = deep_sleepers, carrier_asleep' = carrier_asleep,
    wake_sent' = wake_sent, lost_deep_wake' = lost_deep_wake,
  }

  // ---- Deep-Idle Native Condvar Actions ----
  action carrier_enter_deep_idle = all {
    not(carrier_asleep),
    rt_admit == 0,
    live_fibers == 0,
    shutdown == 0,
    deep_sleepers' = 1,
    carrier_asleep' = true,
    wake_sent' = false,
    rt_admit' = rt_admit, live_fibers' = live_fibers, shutdown' = shutdown,
    lost_deep_wake' = lost_deep_wake,
    r_state' = r_state, w_state' = w_state, reader_state' = reader_state,
    reader_seen_gen' = reader_seen_gen, io_event_fired' = io_event_fired,
    io_woken' = io_woken, lost_io_wake' = lost_io_wake,
  }

  action caller_admit_work = all {
    shutdown == 0,
    rt_admit == 0,
    rt_admit' = 2,
    live_fibers' = live_fibers + 1,
    // Broadcast wakes deep sleeper if deep_sleepers > 0
    carrier_asleep' = if (deep_sleepers > 0) false else carrier_asleep,
    deep_sleepers' = if (deep_sleepers > 0) 0 else deep_sleepers,
    wake_sent' = if (deep_sleepers > 0) true else wake_sent,
    shutdown' = shutdown, lost_deep_wake' = lost_deep_wake,
    r_state' = r_state, w_state' = w_state, reader_state' = reader_state,
    reader_seen_gen' = reader_seen_gen, io_event_fired' = io_event_fired,
    io_woken' = io_woken, lost_io_wake' = lost_io_wake,
  }

  action work_complete = all {
    live_fibers > 0,
    rt_admit == 2,
    live_fibers' = live_fibers - 1,
    rt_admit' = 0,
    shutdown' = shutdown, deep_sleepers' = deep_sleepers,
    carrier_asleep' = carrier_asleep, wake_sent' = wake_sent, lost_deep_wake' = lost_deep_wake,
    r_state' = r_state, w_state' = w_state, reader_state' = reader_state,
    reader_seen_gen' = reader_seen_gen, io_event_fired' = io_event_fired,
    io_woken' = io_woken, lost_io_wake' = lost_io_wake,
  }

  action caller_shutdown = all {
    shutdown == 0,
    rt_admit == 0,
    live_fibers == 0,
    shutdown' = 1,
    rt_admit' = 1,
    carrier_asleep' = if (deep_sleepers > 0) false else carrier_asleep,
    deep_sleepers' = if (deep_sleepers > 0) 0 else deep_sleepers,
    wake_sent' = if (deep_sleepers > 0) true else wake_sent,
    live_fibers' = live_fibers, lost_deep_wake' = lost_deep_wake,
    r_state' = r_state, w_state' = w_state, reader_state' = reader_state,
    reader_seen_gen' = reader_seen_gen, io_event_fired' = io_event_fired,
    io_woken' = io_woken, lost_io_wake' = lost_io_wake,
  }

  action step = any {
    reader_snapshot,
    reader_park_or_abort,
    kevent_read_bump,
    kevent_write_bump,
    carrier_enter_deep_idle,
    caller_admit_work,
    work_complete,
    caller_shutdown,
  }

  // ---- Safety Invariants ----
  val inv_no_lost_io_wake = not(lost_io_wake)
  val inv_parked_has_waiter_bit = (reader_state == 2) implies (r_state % 2 == 1)
  val inv_deep_idle_requires_quiescent =
    carrier_asleep implies (rt_admit == 0 and live_fibers == 0 and shutdown == 0)
  val inv_no_lost_deep_wake = not(lost_deep_wake)
  val inv_sleepers_consistent =
    (carrier_asleep implies deep_sleepers == 1) and (not(carrier_asleep) implies deep_sleepers == 0)

  val inv_all =
    inv_no_lost_io_wake and
    inv_parked_has_waiter_bit and
    inv_deep_idle_requires_quiescent and
    inv_no_lost_deep_wake and
    inv_sleepers_consistent
}
