// Formal SMP Protocol Model for Program P51 (Stage M99 / Phase C152):
//   1. Per-FD Co-Located 128B st->lock Mutual Exclusion & Zero Stripe Collision
//      (fd0 = 8 and fd1 = 72 lock independently despite 8 % 64 == 72 % 64)
//   2. Close-vs-Park Serialization under Per-FD st->lock (zero orphaned waiters)
//   3. Single-Arm EV_CLEAR EINPROGRESS Connect Protocol
//      (snapshot seen_w_gen under st->lock BEFORE EV_ADD -> zero lost/spurious wake)

module fiber_p51_perfd_lock_single_connect_smp {
  // ---- Per-FD Lock & Close-vs-Park State (two FDs with same fd % 64) ----
  var lock0: int          // 0=FREE, 1=LOCKED (for fd=8)
  var lock1: int          // 0=FREE, 1=LOCKED (for fd=72)
  var owners0: int        // active critical sections on fd0 (must be <= 1)
  var fd0_closed: bool
  var fd0_has_waiter: bool
  var orphaned_waiter: bool

  // ---- Single-Arm EV_CLEAR EINPROGRESS Connect State ----
  var conn_w_state: int   // (w_gen * 2) + w_hw
  var conn_stage: int     // 0=INIT, 1=PREARMED, 2=PARKED, 3=CONNECTED
  var conn_seen_gen: int
  var conn_ev_fired: bool
  var conn_lost_wake: bool

  action init = all {
    lock0' = 0,
    lock1' = 0,
    owners0' = 0,
    fd0_closed' = false,
    fd0_has_waiter' = false,
    orphaned_waiter' = false,

    conn_w_state' = 4,    // arbitrary recycled non-zero w_gen = 2
    conn_stage' = 0,
    conn_seen_gen' = 0,
    conn_ev_fired' = false,
    conn_lost_wake' = false,
  }

  // ---- Per-FD Lock Actions (fd0 and fd1 lock completely independently!) ----
  action fd0_park_acquire = all {
    lock0 == 0,
    lock0' = 1,
    owners0' = owners0 + 1,
    fd0_has_waiter' = if (not(fd0_closed)) true else fd0_has_waiter,
    lock1' = lock1, fd0_closed' = fd0_closed, orphaned_waiter' = orphaned_waiter,
    conn_w_state' = conn_w_state, conn_stage' = conn_stage, conn_seen_gen' = conn_seen_gen,
    conn_ev_fired' = conn_ev_fired, conn_lost_wake' = conn_lost_wake,
  }

  action fd0_release = all {
    lock0 == 1,
    owners0 == 1,
    lock0' = 0,
    owners0' = 0,
    lock1' = lock1, fd0_closed' = fd0_closed, fd0_has_waiter' = fd0_has_waiter,
    orphaned_waiter' = orphaned_waiter,
    conn_w_state' = conn_w_state, conn_stage' = conn_stage, conn_seen_gen' = conn_seen_gen,
    conn_ev_fired' = conn_ev_fired, conn_lost_wake' = conn_lost_wake,
  }

  // Close acquires fd0's lock, marks closed, and drains any parked waiter
  action fd0_close_drain = all {
    lock0 == 0,
    not(fd0_closed),
    fd0_closed' = true,
    fd0_has_waiter' = false,
    lock0' = 0,
    owners0' = owners0,
    lock1' = lock1,
    orphaned_waiter' = orphaned_waiter,
    conn_w_state' = conn_w_state, conn_stage' = conn_stage, conn_seen_gen' = conn_seen_gen,
    conn_ev_fired' = conn_ev_fired, conn_lost_wake' = conn_lost_wake,
  }

  // fd1 (72) acquires/releases even while fd0 (8) is locked (zero stripe collision!)
  action fd1_toggle_lock = all {
    lock1' = if (lock1 == 0) 1 else 0,
    lock0' = lock0, owners0' = owners0, fd0_closed' = fd0_closed,
    fd0_has_waiter' = fd0_has_waiter, orphaned_waiter' = orphaned_waiter,
    conn_w_state' = conn_w_state, conn_stage' = conn_stage, conn_seen_gen' = conn_seen_gen,
    conn_ev_fired' = conn_ev_fired, conn_lost_wake' = conn_lost_wake,
  }

  // ---- Single-Arm EINPROGRESS Connect Protocol ----
  // Step 1: Under st->lock, snapshot seen_gen BEFORE EV_ADD | EV_CLEAR
  action conn_prearm = all {
    conn_stage == 0,
    conn_seen_gen' = conn_w_state / 2,
    conn_stage' = 1,
    conn_w_state' = conn_w_state, conn_ev_fired' = conn_ev_fired, conn_lost_wake' = conn_lost_wake,
    lock0' = lock0, lock1' = lock1, owners0' = owners0,
    fd0_closed' = fd0_closed, fd0_has_waiter' = fd0_has_waiter, orphaned_waiter' = orphaned_waiter,
  }

  // Step 2: Connector calls edge-park (fetch_or(1)): aborts immediately if EVFILT_WRITE already bumped w_gen
  action conn_park_or_complete = all {
    conn_stage == 1,
    val cur_gen = conn_w_state / 2
    val hw = conn_w_state % 2
    if (cur_gen != conn_seen_gen) all {
      conn_stage' = 3,
      conn_w_state' = conn_w_state,
      conn_seen_gen' = conn_seen_gen, conn_ev_fired' = conn_ev_fired, conn_lost_wake' = conn_lost_wake,
      lock0' = lock0, lock1' = lock1, owners0' = owners0,
      fd0_closed' = fd0_closed, fd0_has_waiter' = fd0_has_waiter, orphaned_waiter' = orphaned_waiter,
    } else all {
      conn_stage' = 2,
      conn_w_state' = if (hw == 0) (conn_w_state + 1) else conn_w_state,
      conn_seen_gen' = conn_seen_gen, conn_ev_fired' = conn_ev_fired, conn_lost_wake' = conn_lost_wake,
      lock0' = lock0, lock1' = lock1, owners0' = owners0,
      fd0_closed' = fd0_closed, fd0_has_waiter' = fd0_has_waiter, orphaned_waiter' = orphaned_waiter,
    }
  }

  // Kernel delivers EVFILT_WRITE after EV_ADD (either before or after conn_park_or_complete)
  action conn_kernel_evfilt_write = all {
    conn_stage == 1 or conn_stage == 2,
    not(conn_ev_fired),
    val old_hw = conn_w_state % 2
    val next_w = conn_w_state + 2
    if (old_hw == 1) all {
      conn_w_state' = next_w - 1,
      conn_stage' = 3,
      conn_ev_fired' = true,
      conn_lost_wake' = conn_lost_wake,
      conn_seen_gen' = conn_seen_gen,
      lock0' = lock0, lock1' = lock1, owners0' = owners0,
      fd0_closed' = fd0_closed, fd0_has_waiter' = fd0_has_waiter, orphaned_waiter' = orphaned_waiter,
    } else all {
      conn_w_state' = next_w,
      conn_stage' = conn_stage,
      conn_ev_fired' = true,
      conn_lost_wake' = if (conn_stage == 2) true else conn_lost_wake,
      conn_seen_gen' = conn_seen_gen,
      lock0' = lock0, lock1' = lock1, owners0' = owners0,
      fd0_closed' = fd0_closed, fd0_has_waiter' = fd0_has_waiter, orphaned_waiter' = orphaned_waiter,
    }
  }

  action step = any {
    fd0_park_acquire,
    fd0_release,
    fd0_close_drain,
    fd1_toggle_lock,
    conn_prearm,
    conn_park_or_complete,
    conn_kernel_evfilt_write,
  }

  // ---- Safety Invariants ----
  val inv_fd_exclusion = owners0 <= 1 and (lock0 == 0 or lock0 == 1) and (lock1 == 0 or lock1 == 1)
  val inv_no_park_after_close = fd0_closed implies not(fd0_has_waiter)
  val inv_no_lost_connect_wake = not(conn_lost_wake)
  val inv_no_premature_connect = (conn_stage == 3) implies conn_ev_fired

  val inv_all =
    inv_fd_exclusion and
    inv_no_park_after_close and
    inv_no_lost_connect_wake and
    inv_no_premature_connect
}
