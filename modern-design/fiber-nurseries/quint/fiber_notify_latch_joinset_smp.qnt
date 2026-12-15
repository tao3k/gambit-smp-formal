// Stage M30 (Phase C83) Formal Model:
//   1. Lock-Free Single-Word 3-State `fiber-notify` (0=EMPTY, 1=NOTIFIED, 2=WAITING)
//      with timeout vs notify-one! CAS linearization and notify-waiters! broadcast.
//   2. Lazy `done-ch` + Direct Single-Waiter `fiber-latch` (zero eager channel).
//   3. Structured Dynamic `fiber-join-set` (unbounded completion queue, completion-order
//      join-next!, and zero-orphan abort-all! drain).

module fiber_notify_latch_joinset_smp {
  // === Subsystem 1: 3-state lock-free fiber-notify ===
  // notify_state: 0=EMPTY, 1=NOTIFIED (1 stored permit), 2=WAITING (>=1 waiters)
  // Two waiters W0, W1: status 0=idle, 1=parked(entry_state=0), 2=woken_signal, 3=woken_timeout
  var notify_state: int
  var w0_status: int
  var w1_status: int
  var notify_permits_sent: int
  var notify_wakes_signal: int

  // === Subsystem 2: Lazy done-ch + single-waiter fiber-latch ===
  // latch_count: 2 -> 1 -> 0
  var latch_count: int
  var latch_waiter_fk: bool
  var latch_done_ch: bool
  var latch_ch_closed: bool
  var latch_w0_done: bool
  var latch_w1_done: bool

  // === Subsystem 3: Structured fiber-join-set ===
  var js_spawned: int
  var js_active: int
  var js_done_q: int
  var js_joined: int
  var js_cancelled: bool

  action init = all {
    notify_state' = 0,
    w0_status' = 0,
    w1_status' = 0,
    notify_permits_sent' = 0,
    notify_wakes_signal' = 0,
    latch_count' = 2,
    latch_waiter_fk' = false,
    latch_done_ch' = false,
    latch_ch_closed' = false,
    latch_w0_done' = false,
    latch_w1_done' = false,
    js_spawned' = 0,
    js_active' = 0,
    js_done_q' = 0,
    js_joined' = 0,
    js_cancelled' = false,
  }

  // --- Subsystem 1 actions ---
  action notify_waiter0_enter = all {
    w0_status == 0,
    if (notify_state == 1) all {
      // Fast-path lock-free CAS(1 -> 0): consume stored permit
      notify_state' = 0,
      w0_status' = 2,
      notify_wakes_signal' = notify_wakes_signal + 1,
    } else all {
      // Park: CAS(0 -> 2) or stay 2
      notify_state' = 2,
      w0_status' = 1,
      notify_wakes_signal' = notify_wakes_signal,
    },
    w1_status' = w1_status,
    notify_permits_sent' = notify_permits_sent,
    latch_count' = latch_count, latch_waiter_fk' = latch_waiter_fk,
    latch_done_ch' = latch_done_ch, latch_ch_closed' = latch_ch_closed,
    latch_w0_done' = latch_w0_done, latch_w1_done' = latch_w1_done,
    js_spawned' = js_spawned, js_active' = js_active, js_done_q' = js_done_q,
    js_joined' = js_joined, js_cancelled' = js_cancelled,
  }

  action notify_waiter1_enter = all {
    w1_status == 0,
    if (notify_state == 1) all {
      notify_state' = 0,
      w1_status' = 2,
      notify_wakes_signal' = notify_wakes_signal + 1,
    } else all {
      notify_state' = 2,
      w1_status' = 1,
      notify_wakes_signal' = notify_wakes_signal,
    },
    w0_status' = w0_status,
    notify_permits_sent' = notify_permits_sent,
    latch_count' = latch_count, latch_waiter_fk' = latch_waiter_fk,
    latch_done_ch' = latch_done_ch, latch_ch_closed' = latch_ch_closed,
    latch_w0_done' = latch_w0_done, latch_w1_done' = latch_w1_done,
    js_spawned' = js_spawned, js_active' = js_active, js_done_q' = js_done_q,
    js_joined' = js_joined, js_cancelled' = js_cancelled,
  }

  action notify_one = all {
    if (notify_state == 0) all {
      // Fast-path CAS(0 -> 1)
      notify_state' = 1,
      w0_status' = w0_status,
      w1_status' = w1_status,
      notify_permits_sent' = notify_permits_sent + 1,
      notify_wakes_signal' = notify_wakes_signal,
    } else if (notify_state == 1) all {
      // Idempotent stored permit (at most 1 stored)
      notify_state' = 1,
      w0_status' = w0_status,
      w1_status' = w1_status,
      notify_permits_sent' = notify_permits_sent,
      notify_wakes_signal' = notify_wakes_signal,
    } else if (w0_status == 1) all {
      // Wake W0 under lock; clear WAITING iff W1 not parked
      w0_status' = 2,
      w1_status' = w1_status,
      notify_state' = if (w1_status == 1) 2 else 0,
      notify_permits_sent' = notify_permits_sent + 1,
      notify_wakes_signal' = notify_wakes_signal + 1,
    } else if (w1_status == 1) all {
      w0_status' = w0_status,
      w1_status' = 2,
      notify_state' = 0,
      notify_permits_sent' = notify_permits_sent + 1,
      notify_wakes_signal' = notify_wakes_signal + 1,
    } else all {
      // All queued waiters timed out already -> store permit
      w0_status' = w0_status,
      w1_status' = w1_status,
      notify_state' = 1,
      notify_permits_sent' = notify_permits_sent + 1,
      notify_wakes_signal' = notify_wakes_signal,
    },
    latch_count' = latch_count, latch_waiter_fk' = latch_waiter_fk,
    latch_done_ch' = latch_done_ch, latch_ch_closed' = latch_ch_closed,
    latch_w0_done' = latch_w0_done, latch_w1_done' = latch_w1_done,
    js_spawned' = js_spawned, js_active' = js_active, js_done_q' = js_done_q,
    js_joined' = js_joined, js_cancelled' = js_cancelled,
  }

  action notify_waiters = all {
    if (notify_state != 2) all {
      // Fast-path no-op: preserves stored permit (1) and never stores permit from EMPTY (0)
      notify_state' = notify_state,
      w0_status' = w0_status,
      w1_status' = w1_status,
      notify_wakes_signal' = notify_wakes_signal,
    } else all {
      // Broadcast wakes all currently parked waiters and resets state -> 0 (no lingering permit)
      notify_state' = 0,
      w0_status' = if (w0_status == 1) 2 else w0_status,
      w1_status' = if (w1_status == 1) 2 else w1_status,
      notify_wakes_signal' = notify_wakes_signal
        + (if (w0_status == 1) 1 else 0)
        + (if (w1_status == 1) 1 else 0),
    },
    notify_permits_sent' = notify_permits_sent,
    latch_count' = latch_count, latch_waiter_fk' = latch_waiter_fk,
    latch_done_ch' = latch_done_ch, latch_ch_closed' = latch_ch_closed,
    latch_w0_done' = latch_w0_done, latch_w1_done' = latch_w1_done,
    js_spawned' = js_spawned, js_active' = js_active, js_done_q' = js_done_q,
    js_joined' = js_joined, js_cancelled' = js_cancelled,
  }

  action notify_waiter0_timeout = all {
    w0_status == 1,
    w0_status' = 3,
    w1_status' = w1_status,
    notify_state' = if (w1_status == 1) 2 else 0,
    notify_permits_sent' = notify_permits_sent,
    notify_wakes_signal' = notify_wakes_signal,
    latch_count' = latch_count, latch_waiter_fk' = latch_waiter_fk,
    latch_done_ch' = latch_done_ch, latch_ch_closed' = latch_ch_closed,
    latch_w0_done' = latch_w0_done, latch_w1_done' = latch_w1_done,
    js_spawned' = js_spawned, js_active' = js_active, js_done_q' = js_done_q,
    js_joined' = js_joined, js_cancelled' = js_cancelled,
  }

  // --- Subsystem 2 actions (Lazy fiber-latch) ---
  action latch_waiter0_wait = all {
    not(latch_w0_done),
    not(latch_waiter_fk),
    if (latch_count == 0) all {
      latch_w0_done' = true,
      latch_waiter_fk' = false,
      latch_done_ch' = latch_done_ch,
      latch_ch_closed' = latch_ch_closed,
    } else if (not(latch_done_ch)) all {
      // Single-waiter fast park without allocating done-ch
      latch_w0_done' = false,
      latch_waiter_fk' = true,
      latch_done_ch' = false,
      latch_ch_closed' = false,
    } else all {
      latch_w0_done' = latch_ch_closed,
      latch_waiter_fk' = false,
      latch_done_ch' = true,
      latch_ch_closed' = latch_ch_closed,
    },
    latch_count' = latch_count, latch_w1_done' = latch_w1_done,
    notify_state' = notify_state, w0_status' = w0_status, w1_status' = w1_status,
    notify_permits_sent' = notify_permits_sent, notify_wakes_signal' = notify_wakes_signal,
    js_spawned' = js_spawned, js_active' = js_active, js_done_q' = js_done_q,
    js_joined' = js_joined, js_cancelled' = js_cancelled,
  }

  action latch_waiter1_materialize_and_wait = all {
    not(latch_w1_done),
    if (latch_count == 0) all {
      latch_done_ch' = true,
      latch_ch_closed' = true,
      latch_w1_done' = true,
    } else all {
      latch_done_ch' = true,
      latch_ch_closed' = latch_ch_closed,
      latch_w1_done' = false,
    },
    latch_count' = latch_count, latch_waiter_fk' = latch_waiter_fk,
    latch_w0_done' = latch_w0_done,
    notify_state' = notify_state, w0_status' = w0_status, w1_status' = w1_status,
    notify_permits_sent' = notify_permits_sent, notify_wakes_signal' = notify_wakes_signal,
    js_spawned' = js_spawned, js_active' = js_active, js_done_q' = js_done_q,
    js_joined' = js_joined, js_cancelled' = js_cancelled,
  }

  action latch_countdown = all {
    latch_count > 0,
    val nxt = latch_count - 1
    all {
      latch_count' = nxt,
      if (nxt == 0) all {
        latch_waiter_fk' = false,
        latch_done_ch' = latch_done_ch,
        latch_ch_closed' = latch_done_ch,
        latch_w0_done' = if (latch_waiter_fk or latch_done_ch) true else latch_w0_done,
        latch_w1_done' = if (latch_done_ch) true else latch_w1_done,
      } else all {
        latch_waiter_fk' = latch_waiter_fk,
        latch_done_ch' = latch_done_ch,
        latch_ch_closed' = latch_ch_closed,
        latch_w0_done' = latch_w0_done,
        latch_w1_done' = latch_w1_done,
      },
    },
    notify_state' = notify_state, w0_status' = w0_status, w1_status' = w1_status,
    notify_permits_sent' = notify_permits_sent, notify_wakes_signal' = notify_wakes_signal,
    js_spawned' = js_spawned, js_active' = js_active, js_done_q' = js_done_q,
    js_joined' = js_joined, js_cancelled' = js_cancelled,
  }

  // --- Subsystem 3 actions (Structured fiber-join-set) ---
  action js_spawn = all {
    js_spawned < 4,
    not(js_cancelled),
    js_spawned' = js_spawned + 1,
    js_active' = js_active + 1,
    js_done_q' = js_done_q,
    js_joined' = js_joined,
    js_cancelled' = js_cancelled,
    notify_state' = notify_state, w0_status' = w0_status, w1_status' = w1_status,
    notify_permits_sent' = notify_permits_sent, notify_wakes_signal' = notify_wakes_signal,
    latch_count' = latch_count, latch_waiter_fk' = latch_waiter_fk,
    latch_done_ch' = latch_done_ch, latch_ch_closed' = latch_ch_closed,
    latch_w0_done' = latch_w0_done, latch_w1_done' = latch_w1_done,
  }

  action js_task_finish = all {
    js_active > 0,
    js_spawned' = js_spawned,
    js_active' = js_active - 1,
    js_done_q' = js_done_q + 1,
    js_joined' = js_joined,
    js_cancelled' = js_cancelled,
    notify_state' = notify_state, w0_status' = w0_status, w1_status' = w1_status,
    notify_permits_sent' = notify_permits_sent, notify_wakes_signal' = notify_wakes_signal,
    latch_count' = latch_count, latch_waiter_fk' = latch_waiter_fk,
    latch_done_ch' = latch_done_ch, latch_ch_closed' = latch_ch_closed,
    latch_w0_done' = latch_w0_done, latch_w1_done' = latch_w1_done,
  }

  action js_join_next = all {
    js_done_q > 0,
    js_spawned' = js_spawned,
    js_active' = js_active,
    js_done_q' = js_done_q - 1,
    js_joined' = js_joined + 1,
    js_cancelled' = js_cancelled,
    notify_state' = notify_state, w0_status' = w0_status, w1_status' = w1_status,
    notify_permits_sent' = notify_permits_sent, notify_wakes_signal' = notify_wakes_signal,
    latch_count' = latch_count, latch_waiter_fk' = latch_waiter_fk,
    latch_done_ch' = latch_done_ch, latch_ch_closed' = latch_ch_closed,
    latch_w0_done' = latch_w0_done, latch_w1_done' = latch_w1_done,
  }

  action js_abort_cancel = all {
    not(js_cancelled),
    js_spawned' = js_spawned,
    js_active' = js_active,
    js_done_q' = js_done_q,
    js_joined' = js_joined,
    js_cancelled' = true,
    notify_state' = notify_state, w0_status' = w0_status, w1_status' = w1_status,
    notify_permits_sent' = notify_permits_sent, notify_wakes_signal' = notify_wakes_signal,
    latch_count' = latch_count, latch_waiter_fk' = latch_waiter_fk,
    latch_done_ch' = latch_done_ch, latch_ch_closed' = latch_ch_closed,
    latch_w0_done' = latch_w0_done, latch_w1_done' = latch_w1_done,
  }

  action step = any {
    notify_waiter0_enter,
    notify_waiter1_enter,
    notify_one,
    notify_waiters,
    notify_waiter0_timeout,
    latch_waiter0_wait,
    latch_waiter1_materialize_and_wait,
    latch_countdown,
    js_spawn,
    js_task_finish,
    js_join_next,
    js_abort_cancel,
  }

  // === Safety Invariants ===
  val inv_notify_state_exact =
    (notify_state == 0 or notify_state == 1 or notify_state == 2)
    and ((w0_status == 1 or w1_status == 1) implies notify_state == 2)
    and (notify_state == 1 implies (w0_status != 1 and w1_status != 1))

  val inv_latch_zero_clears_waiters =
    (latch_count >= 0)
    and (latch_count == 0 implies (not(latch_waiter_fk) and (latch_done_ch implies latch_ch_closed)))
    and (latch_ch_closed implies latch_count == 0)

  val inv_joinset_exact_conservation =
    (js_active >= 0 and js_done_q >= 0 and js_joined >= 0)
    and (js_active + js_done_q + js_joined == js_spawned)

  val inv_all = inv_notify_state_exact and inv_latch_zero_clears_waiters and inv_joinset_exact_conservation

  // === Deterministic Tests ===
  run test_notify_stored_permit_fast =
    init.then(notify_one).then(notify_one).then(notify_waiter0_enter)
        .expect(notify_state == 0 and w0_status == 2 and inv_all)

  run test_notify_timeout_then_wake_remaining =
    init.then(notify_waiter0_enter).then(notify_waiter1_enter)
        .then(notify_waiter0_timeout)
        .expect(notify_state == 2 and w0_status == 3 and w1_status == 1)
        .then(notify_one)
        .expect(notify_state == 0 and w1_status == 2 and inv_all)

  run test_notify_waiters_no_lingering_permit =
    init.then(notify_waiters).expect(notify_state == 0)
        .then(notify_waiter0_enter).then(notify_waiter1_enter)
        .then(notify_waiters)
        .expect(notify_state == 0 and w0_status == 2 and w1_status == 2 and inv_all)

  run test_latch_single_waiter_plus_late_channel =
    init.then(latch_waiter0_wait)
        .expect(latch_waiter_fk and not(latch_done_ch))
        .then(latch_countdown).then(latch_countdown)
        .expect(latch_count == 0 and latch_w0_done and not(latch_done_ch))
        .then(latch_waiter1_materialize_and_wait)
        .expect(latch_done_ch and latch_ch_closed and latch_w1_done and inv_all)

  run test_joinset_unbounded_spawn_and_abort_drain =
    init.then(js_spawn).then(js_spawn).then(js_spawn)
        .then(js_task_finish).then(js_join_next)
        .then(js_abort_cancel)
        .then(js_task_finish).then(js_task_finish)
        .then(js_join_next).then(js_join_next)
        .expect(js_active == 0 and js_done_q == 0 and js_joined == 3 and inv_all)
}
