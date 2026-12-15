// -*- mode: quint -*-
// File: "fiber_p44_timer_hysteresis_promise_ctok_smp.qnt"
// Formal SMP state-machine model for Program P44 (Stage M92 / Phase C145):
//   1. Timer-wheel 5ms grace-window hysteresis (wdl: -1=AWAKE, 0=IDLE, >0=SLEEP_DL)
//      + embedded atomic timer-node state (0=ACTIVE, 1=CLAIMED): zero lost timers.
//   2. 5-state waiter-bit fiber-promise (0=PENDING, 1=WAITERS, 2=WRITING, 3=OK, 4=ERR).
//   3. 3-state waiter/child-bit fiber-cancel-token (0=OPEN, 1=WATCHED, 2=CANCELLED).

module fiber_p44_timer_hysteresis_promise_ctok_smp {

  // =========================================================================
  // 1. Timer-Wheel Grace-Window Hysteresis (abstract time t in 0..20, grace=5)
  // =========================================================================
  // tw_wdl: -1 = AWAKE, 0 = IDLE (indefinite sleep), >0 = sleeping until tw_wdl
  var tw_now: int
  var tw_wdl: int
  var tw_inbox_dl: int       // 0 = none, >0 = earliest inbox deadline
  var tw_heap_dl: int        // 0 = none, >0 = earliest heap deadline
  var tw_had_work: bool      // true if last drain ingested/cancelled >= 1 node
  var tw_missed_timer: bool  // true iff a live timer expired without wake/fire

  // =========================================================================
  // 2. 5-State Waiter-Bit fiber-promise
  // =========================================================================
  // p_state: 0=PENDING, 1=WAITERS, 2=WRITING, 3=OK, 4=ERR
  var p_state: int
  var p_kind: int
  var p_val_written: bool
  var p_waiter_parked: bool
  var p_winners: int

  // =========================================================================
  // 3. 3-State Waiter/Child-Bit fiber-cancel-token
  // =========================================================================
  // c_state: 0=OPEN, 1=WATCHED, 2=CANCELLED
  var c_state: int
  var c_child_attached: bool
  var c_child_cancelled: bool
  var c_waiter_parked: bool

  action init = all {
    tw_now' = 1,
    tw_wdl' = 0,
    tw_inbox_dl' = 0,
    tw_heap_dl' = 0,
    tw_had_work' = false,
    tw_missed_timer' = false,
    p_state' = 0,
    p_kind' = 0,
    p_val_written' = false,
    p_waiter_parked' = false,
    p_winners' = 0,
    c_state' = 0,
    c_child_attached' = false,
    c_child_cancelled' = false,
    c_waiter_parked' = false,
  }

  // --- Timer: schedule a new timer at tw_now + delta (delta in {2, 8}) ---
  action tw_schedule = all {
    tw_inbox_dl == 0,
    tw_now < 15,
    nondet delta = oneOf(Set(2, 8))
    val dl = tw_now + delta
    val need_wake = (tw_wdl == 0) or (tw_wdl > 0 and dl < tw_wdl)
    all {
      tw_inbox_dl' = dl,
      tw_wdl' = if (need_wake) -1 else tw_wdl,
      tw_now' = tw_now, tw_heap_dl' = tw_heap_dl,
      tw_had_work' = tw_had_work, tw_missed_timer' = tw_missed_timer,
      p_state' = p_state, p_kind' = p_kind, p_val_written' = p_val_written,
      p_waiter_parked' = p_waiter_parked, p_winners' = p_winners,
      c_state' = c_state, c_child_attached' = c_child_attached,
      c_child_cancelled' = c_child_cancelled, c_waiter_parked' = c_waiter_parked,
    }
  }

  // --- Timer: fast-cancel inbox timer (leaves had_work for grace transition) ---
  action tw_cancel_inbox = all {
    tw_inbox_dl > 0,
    tw_inbox_dl' = 0,
    tw_had_work' = true,
    tw_now' = tw_now, tw_wdl' = tw_wdl, tw_heap_dl' = tw_heap_dl,
    tw_missed_timer' = tw_missed_timer,
    p_state' = p_state, p_kind' = p_kind, p_val_written' = p_val_written,
    p_waiter_parked' = p_waiter_parked, p_winners' = p_winners,
    c_state' = c_state, c_child_attached' = c_child_attached,
    c_child_cancelled' = c_child_cancelled, c_waiter_parked' = c_waiter_parked,
  }

  // --- Timer loop wakes (when awake=-1 or tw_now >= tw_wdl > 0) and drains ---
  action tw_loop_step = all {
    tw_wdl == -1 or (tw_wdl > 0 and tw_now >= tw_wdl),
    val merged =
      if (tw_inbox_dl > 0 and tw_heap_dl > 0)
        (if (tw_inbox_dl < tw_heap_dl) tw_inbox_dl else tw_heap_dl)
      else if (tw_inbox_dl > 0) tw_inbox_dl
      else tw_heap_dl
    val fired = (merged > 0 and merged <= tw_now)
    val rem_dl = if (fired) 0 else merged
    val did_work = tw_inbox_dl > 0 or fired or tw_had_work
    // Grace-window hysteresis: empty after work -> sleep grace=5; empty after grace -> IDLE(0)
    val next_wdl =
      if (rem_dl > 0) rem_dl
      else if (did_work) tw_now + 5
      else 0
    all {
      tw_inbox_dl' = 0,
      tw_heap_dl' = rem_dl,
      tw_had_work' = false,
      tw_wdl' = next_wdl,
      tw_now' = tw_now,
      tw_missed_timer' = tw_missed_timer,
      p_state' = p_state, p_kind' = p_kind, p_val_written' = p_val_written,
      p_waiter_parked' = p_waiter_parked, p_winners' = p_winners,
      c_state' = c_state, c_child_attached' = c_child_attached,
      c_child_cancelled' = c_child_cancelled, c_waiter_parked' = c_waiter_parked,
    }
  }

  // --- Time advances by 1 tick while thread is sleeping (wdl >= 0) ---
  action tw_tick = all {
    tw_now < 20,
    tw_wdl >= 0,
    val next_now = tw_now + 1
    // A timer would be missed if next_now > deadline while thread is asleep with wdl == 0 or wdl > deadline
    val live_dl =
      if (tw_inbox_dl > 0 and tw_heap_dl > 0)
        (if (tw_inbox_dl < tw_heap_dl) tw_inbox_dl else tw_heap_dl)
      else if (tw_inbox_dl > 0) tw_inbox_dl
      else tw_heap_dl
    val missed = (live_dl > 0 and next_now > live_dl and (tw_wdl == 0 or tw_wdl > live_dl))
    all {
      tw_now' = next_now,
      tw_missed_timer' = (tw_missed_timer or missed),
      tw_wdl' = tw_wdl, tw_inbox_dl' = tw_inbox_dl, tw_heap_dl' = tw_heap_dl,
      tw_had_work' = tw_had_work,
      p_state' = p_state, p_kind' = p_kind, p_val_written' = p_val_written,
      p_waiter_parked' = p_waiter_parked, p_winners' = p_winners,
      c_state' = c_state, c_child_attached' = c_child_attached,
      c_child_cancelled' = c_child_cancelled, c_waiter_parked' = c_waiter_parked,
    }
  }

  // --- fiber-promise: lock-free fast CAS(0 -> 2) ---
  action prom_fast_start = all {
    p_state == 0,
    nondet kind = oneOf(Set(3, 4))
    all {
      p_state' = 2, p_kind' = kind, p_val_written' = p_val_written,
      p_waiter_parked' = p_waiter_parked, p_winners' = p_winners + 1,
      tw_now' = tw_now, tw_wdl' = tw_wdl, tw_inbox_dl' = tw_inbox_dl,
      tw_heap_dl' = tw_heap_dl, tw_had_work' = tw_had_work, tw_missed_timer' = tw_missed_timer,
      c_state' = c_state, c_child_attached' = c_child_attached,
      c_child_cancelled' = c_child_cancelled, c_waiter_parked' = c_waiter_parked,
    }
  }

  // --- fiber-promise: locked CAS(0|1 -> 2) waking parked waiter ---
  action prom_locked_start = all {
    p_state == 0 or p_state == 1,
    nondet kind = oneOf(Set(3, 4))
    all {
      p_state' = 2, p_kind' = kind, p_val_written' = p_val_written,
      p_waiter_parked' = if (p_state == 1) false else p_waiter_parked,
      p_winners' = p_winners + 1,
      tw_now' = tw_now, tw_wdl' = tw_wdl, tw_inbox_dl' = tw_inbox_dl,
      tw_heap_dl' = tw_heap_dl, tw_had_work' = tw_had_work, tw_missed_timer' = tw_missed_timer,
      c_state' = c_state, c_child_attached' = c_child_attached,
      c_child_cancelled' = c_child_cancelled, c_waiter_parked' = c_waiter_parked,
    }
  }

  action prom_publish = all {
    p_state == 2,
    p_state' = p_kind, p_kind' = p_kind, p_val_written' = true,
    p_waiter_parked' = p_waiter_parked, p_winners' = p_winners,
    tw_now' = tw_now, tw_wdl' = tw_wdl, tw_inbox_dl' = tw_inbox_dl,
    tw_heap_dl' = tw_heap_dl, tw_had_work' = tw_had_work, tw_missed_timer' = tw_missed_timer,
    c_state' = c_state, c_child_attached' = c_child_attached,
    c_child_cancelled' = c_child_cancelled, c_waiter_parked' = c_waiter_parked,
  }

  action prom_waiter_park = all {
    not(p_waiter_parked),
    p_state == 0 or p_state == 1,
    p_state' = 1, p_kind' = p_kind, p_val_written' = p_val_written,
    p_waiter_parked' = true, p_winners' = p_winners,
    tw_now' = tw_now, tw_wdl' = tw_wdl, tw_inbox_dl' = tw_inbox_dl,
    tw_heap_dl' = tw_heap_dl, tw_had_work' = tw_had_work, tw_missed_timer' = tw_missed_timer,
    c_state' = c_state, c_child_attached' = c_child_attached,
    c_child_cancelled' = c_child_cancelled, c_waiter_parked' = c_waiter_parked,
  }

  // --- fiber-cancel-token: attach child or park waiter (marks WATCHED=1) ---
  action ctok_attach_child = all {
    not(c_child_attached),
    if (c_state == 2) all {
      c_state' = 2,
      c_child_attached' = true,
      c_child_cancelled' = true,
      c_waiter_parked' = c_waiter_parked,
    } else all {
      c_state' = 1,
      c_child_attached' = true,
      c_child_cancelled' = false,
      c_waiter_parked' = c_waiter_parked,
    },
    tw_now' = tw_now, tw_wdl' = tw_wdl, tw_inbox_dl' = tw_inbox_dl,
    tw_heap_dl' = tw_heap_dl, tw_had_work' = tw_had_work, tw_missed_timer' = tw_missed_timer,
    p_state' = p_state, p_kind' = p_kind, p_val_written' = p_val_written,
    p_waiter_parked' = p_waiter_parked, p_winners' = p_winners,
  }

  action ctok_park_waiter = all {
    not(c_waiter_parked),
    c_state == 0 or c_state == 1,
    c_state' = 1,
    c_waiter_parked' = true,
    c_child_attached' = c_child_attached,
    c_child_cancelled' = c_child_cancelled,
    tw_now' = tw_now, tw_wdl' = tw_wdl, tw_inbox_dl' = tw_inbox_dl,
    tw_heap_dl' = tw_heap_dl, tw_had_work' = tw_had_work, tw_missed_timer' = tw_missed_timer,
    p_state' = p_state, p_kind' = p_kind, p_val_written' = p_val_written,
    p_waiter_parked' = p_waiter_parked, p_winners' = p_winners,
  }

  // Lock-free fast cancel CAS(0 -> 2) (only when UNWATCHED!)
  action ctok_fast_cancel = all {
    c_state == 0,
    c_state' = 2,
    c_child_attached' = c_child_attached,
    c_child_cancelled' = c_child_cancelled,
    c_waiter_parked' = c_waiter_parked,
    tw_now' = tw_now, tw_wdl' = tw_wdl, tw_inbox_dl' = tw_inbox_dl,
    tw_heap_dl' = tw_heap_dl, tw_had_work' = tw_had_work, tw_missed_timer' = tw_missed_timer,
    p_state' = p_state, p_kind' = p_kind, p_val_written' = p_val_written,
    p_waiter_parked' = p_waiter_parked, p_winners' = p_winners,
  }

  // Contended locked cancel (from 0 or 1 -> 2, cascades to child & wakes waiter)
  action ctok_locked_cancel = all {
    c_state == 0 or c_state == 1,
    c_state' = 2,
    c_child_attached' = c_child_attached,
    c_child_cancelled' = if (c_child_attached) true else c_child_cancelled,
    c_waiter_parked' = false,
    tw_now' = tw_now, tw_wdl' = tw_wdl, tw_inbox_dl' = tw_inbox_dl,
    tw_heap_dl' = tw_heap_dl, tw_had_work' = tw_had_work, tw_missed_timer' = tw_missed_timer,
    p_state' = p_state, p_kind' = p_kind, p_val_written' = p_val_written,
    p_waiter_parked' = p_waiter_parked, p_winners' = p_winners,
  }

  action step = any {
    tw_schedule,
    tw_cancel_inbox,
    tw_loop_step,
    tw_tick,
    prom_fast_start,
    prom_locked_start,
    prom_publish,
    prom_waiter_park,
    ctok_attach_child,
    ctok_park_waiter,
    ctok_fast_cancel,
    ctok_locked_cancel,
  }

  val inv_tw_no_missed_timer: bool = not(tw_missed_timer)
  val inv_prom_single_writer: bool = p_winners <= 1
  val inv_prom_val_published: bool = (p_state >= 3) implies p_val_written
  val inv_prom_no_lost_wake: bool = (p_state >= 3) implies not(p_waiter_parked)
  val inv_ctok_child_cascade: bool = (c_state == 2 and c_child_attached) implies c_child_cancelled
  val inv_ctok_no_lost_wake: bool = (c_state == 2) implies not(c_waiter_parked)

  val inv_all: bool = all {
    inv_tw_no_missed_timer,
    inv_prom_single_writer,
    inv_prom_val_published,
    inv_prom_no_lost_wake,
    inv_ctok_child_cascade,
    inv_ctok_no_lost_wake,
  }
}
