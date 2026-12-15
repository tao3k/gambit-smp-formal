// Stage M31 (Phase C84) Formal Model:
//   1. Wait-Free Atomic-Snapshot `fiber-watch`:
//      - Immutable `(ver, val)` snapshot published with release store, read wait-free
//        with acquire load (zero torn reads!).
//      - Waiter-count gated condvar broadcast under `w.mtx` guarantees zero lost wakeups
//        even when uncontended `send!` skips condvar lock when `waiters == 0`.
//   2. Power-of-2 Bitmask `fiber-broadcast`:
//      - Ring size `ring_cap = 2^k >= cap`, logical retention window `cap`,
//        slot index `idx & (ring_cap - 1)` never aliases live window `[tail - cap, tail)`.
//      - Exact wait-free `len` and lock-free empty fast path on `try-recv!`.
//   3. Wait-Free `fiber-once-try-get`:
//      - Returns committed value iff `state == 2` (DONE); never exposes partial/rolled-back value.

module fiber_waitfree_watch_broadcast_smp {
  // === Subsystem 1: Wait-Free Snapshot fiber-watch ===
  var w_ver: int
  var w_val: int           // invariant: w_val == w_ver * 10 (no torn (ver, val) pair!)
  var w_closed: bool
  var w_waiters: int       // waiters currently inside slow-path wait under w.mtx
  var rx_seen: int
  var rx_val: int
  var rx_parked: bool
  var rx_woken: bool

  // === Subsystem 2: Power-of-2 Bitmask fiber-broadcast ===
  // Logical cap = 3, power-of-2 ring_cap = 4 (mask = 3)
  val BC_CAP = 3
  val BC_RING = 4
  var bc_tail: int
  var bc_closed: bool
  var bc_ring: int -> int  // slot -> published sequence value
  var sub_next: int
  var sub_lagged: int
  var sub_recv_ok: bool

  // === Subsystem 3: Wait-Free fiber-once-try-get ===
  // 0=UNINIT, 1=RUNNING, 2=DONE
  var once_state: int
  var once_val: int

  action init = all {
    w_ver' = 0,
    w_val' = 0,
    w_closed' = false,
    w_waiters' = 0,
    rx_seen' = 0,
    rx_val' = 0,
    rx_parked' = false,
    rx_woken' = false,
    bc_tail' = 0,
    bc_closed' = false,
    bc_ring' = Map(0 -> -1, 1 -> -1, 2 -> -1, 3 -> -1),
    sub_next' = 0,
    sub_lagged' = 0,
    sub_recv_ok' = true,
    once_state' = 0,
    once_val' = 0,
  }

  // --- Subsystem 1 actions (fiber-watch) ---
  action watch_send = all {
    not(w_closed),
    w_ver < 6,
    val nv = w_ver + 1
    all {
      w_ver' = nv,
      w_val' = nv * 10,
      w_closed' = false,
      w_waiters' = w_waiters,
      rx_seen' = rx_seen,
      rx_val' = rx_val,
      rx_parked' = if (w_waiters > 0 and rx_parked) false else rx_parked,
      rx_woken' = if (w_waiters > 0 and rx_parked) true else rx_woken,
    },
    bc_tail' = bc_tail, bc_closed' = bc_closed, bc_ring' = bc_ring,
    sub_next' = sub_next, sub_lagged' = sub_lagged, sub_recv_ok' = sub_recv_ok,
    once_state' = once_state, once_val' = once_val,
  }

  action watch_close = all {
    not(w_closed),
    w_ver' = w_ver,
    w_val' = w_val,
    w_closed' = true,
    w_waiters' = w_waiters,
    rx_seen' = rx_seen,
    rx_val' = rx_val,
    rx_parked' = if (w_waiters > 0 and rx_parked) false else rx_parked,
    rx_woken' = if (w_waiters > 0 and rx_parked) true else rx_woken,
    bc_tail' = bc_tail, bc_closed' = bc_closed, bc_ring' = bc_ring,
    sub_next' = sub_next, sub_lagged' = sub_lagged, sub_recv_ok' = sub_recv_ok,
    once_state' = once_state, once_val' = once_val,
  }

  action watch_rx_changed_fast_or_park = all {
    not(rx_parked),
    if (w_ver > rx_seen) all {
      // Lock-free wait-free snapshot consume!
      rx_seen' = w_ver,
      rx_val' = w_val,
      rx_parked' = false,
      rx_woken' = false,
      w_waiters' = w_waiters,
    } else if (w_closed) all {
      // Lock-free EOF
      rx_seen' = rx_seen,
      rx_val' = rx_val,
      rx_parked' = false,
      rx_woken' = false,
      w_waiters' = w_waiters,
    } else all {
      // Park under w.mtx: increment w_waiters before releasing mutex
      rx_seen' = rx_seen,
      rx_val' = rx_val,
      rx_parked' = true,
      rx_woken' = false,
      w_waiters' = w_waiters + 1,
    },
    w_ver' = w_ver, w_val' = w_val, w_closed' = w_closed,
    bc_tail' = bc_tail, bc_closed' = bc_closed, bc_ring' = bc_ring,
    sub_next' = sub_next, sub_lagged' = sub_lagged, sub_recv_ok' = sub_recv_ok,
    once_state' = once_state, once_val' = once_val,
  }

  action watch_rx_resume = all {
    rx_woken,
    not(rx_parked),
    w_waiters > 0,
    w_waiters' = w_waiters - 1,
    rx_woken' = false,
    rx_parked' = false,
    rx_seen' = if (w_ver > rx_seen) w_ver else rx_seen,
    rx_val' = if (w_ver > rx_seen) w_val else rx_val,
    w_ver' = w_ver, w_val' = w_val, w_closed' = w_closed,
    bc_tail' = bc_tail, bc_closed' = bc_closed, bc_ring' = bc_ring,
    sub_next' = sub_next, sub_lagged' = sub_lagged, sub_recv_ok' = sub_recv_ok,
    once_state' = once_state, once_val' = once_val,
  }

  // --- Subsystem 2 actions (Power-of-2 bitmask fiber-broadcast) ---
  action bc_send = all {
    not(bc_closed),
    bc_tail < 10,
    val slot = bc_tail % BC_RING
    all {
      bc_ring' = bc_ring.set(slot, bc_tail),
      bc_tail' = bc_tail + 1,
      bc_closed' = false,
      sub_next' = sub_next,
      sub_lagged' = sub_lagged,
      sub_recv_ok' = sub_recv_ok,
    },
    w_ver' = w_ver, w_val' = w_val, w_closed' = w_closed, w_waiters' = w_waiters,
    rx_seen' = rx_seen, rx_val' = rx_val, rx_parked' = rx_parked, rx_woken' = rx_woken,
    once_state' = once_state, once_val' = once_val,
  }

  action bc_try_recv = all {
    val oldest = if (bc_tail > BC_CAP) bc_tail - BC_CAP else 0
    val clamped = if (sub_next < oldest) oldest else sub_next
    val lag_add = if (sub_next < oldest) oldest - sub_next else 0
    if (clamped < bc_tail) all {
      val slot = clamped % BC_RING
      val got = bc_ring.get(slot)
      all {
        sub_next' = clamped + 1,
        sub_lagged' = sub_lagged + lag_add,
        sub_recv_ok' = (sub_recv_ok and (got == clamped)),
      }
    } else all {
      sub_next' = clamped,
      sub_lagged' = sub_lagged + lag_add,
      sub_recv_ok' = sub_recv_ok,
    },
    bc_tail' = bc_tail, bc_closed' = bc_closed, bc_ring' = bc_ring,
    w_ver' = w_ver, w_val' = w_val, w_closed' = w_closed, w_waiters' = w_waiters,
    rx_seen' = rx_seen, rx_val' = rx_val, rx_parked' = rx_parked, rx_woken' = rx_woken,
    once_state' = once_state, once_val' = once_val,
  }

  action bc_close = all {
    not(bc_closed),
    bc_closed' = true,
    bc_tail' = bc_tail, bc_ring' = bc_ring,
    sub_next' = sub_next, sub_lagged' = sub_lagged, sub_recv_ok' = sub_recv_ok,
    w_ver' = w_ver, w_val' = w_val, w_closed' = w_closed, w_waiters' = w_waiters,
    rx_seen' = rx_seen, rx_val' = rx_val, rx_parked' = rx_parked, rx_woken' = rx_woken,
    once_state' = once_state, once_val' = once_val,
  }

  // --- Subsystem 3 actions (fiber-once-try-get) ---
  action once_start = all {
    once_state == 0,
    once_state' = 1,
    once_val' = 0,
    w_ver' = w_ver, w_val' = w_val, w_closed' = w_closed, w_waiters' = w_waiters,
    rx_seen' = rx_seen, rx_val' = rx_val, rx_parked' = rx_parked, rx_woken' = rx_woken,
    bc_tail' = bc_tail, bc_closed' = bc_closed, bc_ring' = bc_ring,
    sub_next' = sub_next, sub_lagged' = sub_lagged, sub_recv_ok' = sub_recv_ok,
  }

  action once_commit = all {
    once_state == 1,
    once_val' = 42,
    once_state' = 2,
    w_ver' = w_ver, w_val' = w_val, w_closed' = w_closed, w_waiters' = w_waiters,
    rx_seen' = rx_seen, rx_val' = rx_val, rx_parked' = rx_parked, rx_woken' = rx_woken,
    bc_tail' = bc_tail, bc_closed' = bc_closed, bc_ring' = bc_ring,
    sub_next' = sub_next, sub_lagged' = sub_lagged, sub_recv_ok' = sub_recv_ok,
  }

  action once_abort = all {
    once_state == 1,
    once_val' = 0,
    once_state' = 0,
    w_ver' = w_ver, w_val' = w_val, w_closed' = w_closed, w_waiters' = w_waiters,
    rx_seen' = rx_seen, rx_val' = rx_val, rx_parked' = rx_parked, rx_woken' = rx_woken,
    bc_tail' = bc_tail, bc_closed' = bc_closed, bc_ring' = bc_ring,
    sub_next' = sub_next, sub_lagged' = sub_lagged, sub_recv_ok' = sub_recv_ok,
  }

  action step = any {
    watch_send,
    watch_close,
    watch_rx_changed_fast_or_park,
    watch_rx_resume,
    bc_send,
    bc_try_recv,
    bc_close,
    once_start,
    once_commit,
    once_abort,
  }

  // === Safety Invariants ===
  val inv_watch_no_torn_snapshot =
    (w_val == w_ver * 10)
    and (rx_val == rx_seen * 10)
    and (rx_seen <= w_ver)
    and (rx_parked implies w_waiters >= 1)
    and (rx_parked implies (w_ver == rx_seen and not(w_closed)))

  val inv_bc_no_aliasing =
    sub_recv_ok
    and (sub_next <= bc_tail)
    and (sub_lagged >= 0)

  val inv_once_try_get_sound =
    (once_state == 2 implies once_val == 42)
    and (once_state != 2 implies once_val == 0)

  val inv_all = inv_watch_no_torn_snapshot and inv_bc_no_aliasing and inv_once_try_get_sound

  // === Deterministic Tests ===
  run test_watch_waitfree_snapshot_and_park =
    init.then(watch_send).then(watch_send)
        .then(watch_rx_changed_fast_or_park)
        .expect(rx_seen == 2 and rx_val == 20 and not(rx_parked))
        .then(watch_rx_changed_fast_or_park)
        .expect(rx_parked and w_waiters == 1)
        .then(watch_send)
        .expect(not(rx_parked) and rx_woken)
        .then(watch_rx_resume)
        .expect(rx_seen == 3 and rx_val == 30 and w_waiters == 0 and inv_all)

  run test_watch_close_wakes_parked_rx =
    init.then(watch_rx_changed_fast_or_park)
        .expect(rx_parked and w_waiters == 1)
        .then(watch_close)
        .expect(w_closed and rx_woken and not(rx_parked))
        .then(watch_rx_resume)
        .expect(w_waiters == 0 and inv_all)

  run test_bc_pow2_ring_lag_and_drain =
    init.then(bc_send).then(bc_send).then(bc_send).then(bc_send).then(bc_send)
        .then(bc_try_recv)
        .expect(sub_lagged == 2 and sub_next == 3 and sub_recv_ok)
        .then(bc_try_recv).then(bc_try_recv)
        .expect(sub_next == 5 and sub_recv_ok and inv_all)

  run test_bc_close_retains_window =
    init.then(bc_send).then(bc_send).then(bc_close)
        .then(bc_try_recv).then(bc_try_recv)
        .expect(bc_closed and sub_next == 2 and sub_recv_ok and inv_all)

  run test_once_abort_then_commit =
    init.then(once_start).then(once_abort)
        .expect(once_state == 0 and once_val == 0)
        .then(once_start).then(once_commit)
        .expect(once_state == 2 and once_val == 42 and inv_all)
}
