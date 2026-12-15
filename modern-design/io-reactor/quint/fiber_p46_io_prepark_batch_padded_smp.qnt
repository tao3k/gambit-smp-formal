// Program P46 (Stage M94 / Phase C147): Formal SMP Model for
//   1. Pre-Park Non-Blocking kevent(0) + driver_sleeping Dekker Protocol
//   2. Fused Batch Event Dispatch In-Place Slow-Compaction (zero overwrite/drop)
//   3. Direct Empty-Queue Edge Park (fast-rc == 7) + 2-Variable FD Dekker
module fiber_p46_io_prepark_batch_padded_smp {

  // =========================================================================
  // Subsystem 1: Pre-Park Non-Blocking Poll + driver_sleeping Dekker Protocol
  // =========================================================================
  // Driver phases:
  //   0 = IDLE
  //   1 = LOCKED_PREPOLL     (driver_locked=1, driver_sleeping=0, about to kevent(0))
  //   2 = PUBLISHED_SLEEPING (driver_locked=1, driver_sleeping=1, about to recheck work)
  //   3 = BLOCKING_WAIT      (driver_locked=1, driver_sleeping=1, in blocking kevent)
  var drv_phase: int
  var drv_locked: bool
  var drv_sleeping: bool
  var work_visible: bool
  var wake_ev: bool        // latched EVFILT_USER / wake pipe byte
  var kernel_io_ev: bool   // pending ready FD event in kqueue/epoll
  var prod_step: int       // 0=idle, 1=published work_visible, 2=checked sleeping

  // =========================================================================
  // Subsystem 2: FD Edge-Triggered Waiter Dekker + Direct Park (fast-rc == 7)
  // =========================================================================
  // Waiter phases:
  //   0 = RUNNING
  //   1 = SNAPSHOTTED (seen_gen captured before EAGAIN)
  //   2 = MARKED_HW   (has_waiter=true published under slk, about to recheck gen)
  //   3 = PARKED      (fk published in r-fast, returned fast-rc=7 -> %worker-dispatch)
  //   4 = WOKEN       (dispatched once by batch/driver)
  var fd_r_gen: int
  var fd_has_waiter: bool
  var fd_r_fast_present: bool
  var w_phase: int
  var w_seen_gen: int
  var w_wake_count: int
  var io_edge_fired: bool

  // =========================================================================
  // Subsystem 3: In-Place Slow-Compaction Batch Dispatch (N = 4 events)
  // =========================================================================
  // Each slot i in 0..3 has kind in {0=FAST, 1=SLOW}.
  // Cursor idx scans 0..4; slow_n <= idx compacts SLOW slots into buf[0..slow_n).
  var b_idx: int
  var b_slow_n: int
  var b_fast_done: int
  var b_total_fast: int
  var b_total_slow: int
  var b_overwrite_err: bool

  action init = all {
    drv_phase' = 0,
    drv_locked' = false,
    drv_sleeping' = false,
    work_visible' = false,
    wake_ev' = false,
    kernel_io_ev' = false,
    prod_step' = 0,

    fd_r_gen' = 0,
    fd_has_waiter' = false,
    fd_r_fast_present' = false,
    w_phase' = 0,
    w_seen_gen' = 0,
    w_wake_count' = 0,
    io_edge_fired' = false,

    b_idx' = 0,
    b_slow_n' = 0,
    b_fast_done' = 0,
    b_total_fast' = 0,
    b_total_slow' = 0,
    b_overwrite_err' = false,
  }

  // --- Subsystem 1 actions ---

  // Kernel marks an FD ready in kqueue/epoll
  action kernel_post_io = all {
    not(kernel_io_ev),
    kernel_io_ev' = true,
    drv_phase' = drv_phase, drv_locked' = drv_locked, drv_sleeping' = drv_sleeping,
    work_visible' = work_visible, wake_ev' = wake_ev, prod_step' = prod_step,
    fd_r_gen' = fd_r_gen, fd_has_waiter' = fd_has_waiter, fd_r_fast_present' = fd_r_fast_present,
    w_phase' = w_phase, w_seen_gen' = w_seen_gen, w_wake_count' = w_wake_count,
    io_edge_fired' = io_edge_fired,
    b_idx' = b_idx, b_slow_n' = b_slow_n, b_fast_done' = b_fast_done,
    b_total_fast' = b_total_fast, b_total_slow' = b_total_slow, b_overwrite_err' = b_overwrite_err,
  }

  // Driver wins CAS(driver_locked: 0 -> 1)
  action drv_acquire = all {
    drv_phase == 0,
    not(drv_locked),
    drv_phase' = 1,
    drv_locked' = true,
    drv_sleeping' = false,
    work_visible' = work_visible, wake_ev' = wake_ev, kernel_io_ev' = kernel_io_ev, prod_step' = prod_step,
    fd_r_gen' = fd_r_gen, fd_has_waiter' = fd_has_waiter, fd_r_fast_present' = fd_r_fast_present,
    w_phase' = w_phase, w_seen_gen' = w_seen_gen, w_wake_count' = w_wake_count,
    io_edge_fired' = io_edge_fired,
    b_idx' = b_idx, b_slow_n' = b_slow_n, b_fast_done' = b_fast_done,
    b_total_fast' = b_total_fast, b_total_slow' = b_total_slow, b_overwrite_err' = b_overwrite_err,
  }

  // Pre-park kevent(0) finds ready kernel_io_ev -> consumes event, releases lock, skips blocking FFI!
  action drv_prepoll_hit = all {
    drv_phase == 1,
    kernel_io_ev,
    drv_phase' = 0,
    drv_locked' = false,
    drv_sleeping' = false,
    kernel_io_ev' = false,
    wake_ev' = false, // kevent(0) may also drain stale EVFILT_USER
    // Bump r_gen and dispatch waiter if parked
    fd_r_gen' = fd_r_gen + 1,
    fd_has_waiter' = if (fd_r_fast_present) false else fd_has_waiter,
    fd_r_fast_present' = false,
    w_phase' = if (fd_r_fast_present and w_phase == 3) 4 else w_phase,
    w_wake_count' = if (fd_r_fast_present and w_phase == 3) w_wake_count + 1 else w_wake_count,
    work_visible' = work_visible, prod_step' = prod_step,
    w_seen_gen' = w_seen_gen, io_edge_fired' = true,
    b_idx' = b_idx, b_slow_n' = b_slow_n, b_fast_done' = b_fast_done,
    b_total_fast' = b_total_fast, b_total_slow' = b_total_slow, b_overwrite_err' = b_overwrite_err,
  }

  // Pre-park kevent(0) finds 0 ready IO events (may drain stale wake_ev), then publishes driver_sleeping=1 (SEQ_CST)
  action drv_prepoll_miss_publish_sleeping = all {
    drv_phase == 1,
    not(kernel_io_ev),
    drv_phase' = 2,
    drv_locked' = true,
    drv_sleeping' = true,
    wake_ev' = false, // stale EVFILT_USER before sleeping=1 may have been drained
    work_visible' = work_visible, kernel_io_ev' = kernel_io_ev, prod_step' = prod_step,
    fd_r_gen' = fd_r_gen, fd_has_waiter' = fd_has_waiter, fd_r_fast_present' = fd_r_fast_present,
    w_phase' = w_phase, w_seen_gen' = w_seen_gen, w_wake_count' = w_wake_count,
    io_edge_fired' = io_edge_fired,
    b_idx' = b_idx, b_slow_n' = b_slow_n, b_fast_done' = b_fast_done,
    b_total_fast' = b_total_fast, b_total_slow' = b_total_slow, b_overwrite_err' = b_overwrite_err,
  }

  // After publishing driver_sleeping=1 (SEQ_CST), recheck work_visible:
  //   if work_visible -> abort (clear sleeping & locked)
  //   else -> enter BLOCKING_WAIT
  action drv_recheck_and_sleep = all {
    drv_phase == 2,
    if (work_visible) all {
      drv_phase' = 0,
      drv_locked' = false,
      drv_sleeping' = false,
    } else all {
      drv_phase' = 3,
      drv_locked' = true,
      drv_sleeping' = true,
    },
    work_visible' = work_visible, wake_ev' = wake_ev, kernel_io_ev' = kernel_io_ev, prod_step' = prod_step,
    fd_r_gen' = fd_r_gen, fd_has_waiter' = fd_has_waiter, fd_r_fast_present' = fd_r_fast_present,
    w_phase' = w_phase, w_seen_gen' = w_seen_gen, w_wake_count' = w_wake_count,
    io_edge_fired' = io_edge_fired,
    b_idx' = b_idx, b_slow_n' = b_slow_n, b_fast_done' = b_fast_done,
    b_total_fast' = b_total_fast, b_total_slow' = b_total_slow, b_overwrite_err' = b_overwrite_err,
  }

  // Blocking kevent wakes on wake_ev or kernel_io_ev
  action drv_blocking_wake = all {
    drv_phase == 3,
    (wake_ev or kernel_io_ev),
    drv_phase' = 0,
    drv_locked' = false,
    drv_sleeping' = false,
    wake_ev' = false,
    kernel_io_ev' = false,
    fd_r_gen' = if (kernel_io_ev) fd_r_gen + 1 else fd_r_gen,
    fd_has_waiter' = if (kernel_io_ev and fd_r_fast_present) false else fd_has_waiter,
    fd_r_fast_present' = if (kernel_io_ev) false else fd_r_fast_present,
    w_phase' = if (kernel_io_ev and fd_r_fast_present and w_phase == 3) 4 else w_phase,
    w_wake_count' = if (kernel_io_ev and fd_r_fast_present and w_phase == 3) w_wake_count + 1 else w_wake_count,
    io_edge_fired' = (io_edge_fired or kernel_io_ev),
    work_visible' = work_visible, prod_step' = prod_step, w_seen_gen' = w_seen_gen,
    b_idx' = b_idx, b_slow_n' = b_slow_n, b_fast_done' = b_fast_done,
    b_total_fast' = b_total_fast, b_total_slow' = b_total_slow, b_overwrite_err' = b_overwrite_err,
  }

  // Producer Step 1: publishes work_visible = true (SEQ_CST)
  action prod_publish_work = all {
    prod_step == 0,
    not(work_visible),
    work_visible' = true,
    prod_step' = 1,
    drv_phase' = drv_phase, drv_locked' = drv_locked, drv_sleeping' = drv_sleeping,
    wake_ev' = wake_ev, kernel_io_ev' = kernel_io_ev,
    fd_r_gen' = fd_r_gen, fd_has_waiter' = fd_has_waiter, fd_r_fast_present' = fd_r_fast_present,
    w_phase' = w_phase, w_seen_gen' = w_seen_gen, w_wake_count' = w_wake_count,
    io_edge_fired' = io_edge_fired,
    b_idx' = b_idx, b_slow_n' = b_slow_n, b_fast_done' = b_fast_done,
    b_total_fast' = b_total_fast, b_total_slow' = b_total_slow, b_overwrite_err' = b_overwrite_err,
  }

  // Producer Step 2: checks drv_sleeping (SEQ_CST) and triggers EVFILT_USER if true
  action prod_check_and_wake = all {
    prod_step == 1,
    prod_step' = 2,
    wake_ev' = if (drv_sleeping) true else wake_ev,
    drv_phase' = drv_phase, drv_locked' = drv_locked, drv_sleeping' = drv_sleeping,
    work_visible' = work_visible, kernel_io_ev' = kernel_io_ev,
    fd_r_gen' = fd_r_gen, fd_has_waiter' = fd_has_waiter, fd_r_fast_present' = fd_r_fast_present,
    w_phase' = w_phase, w_seen_gen' = w_seen_gen, w_wake_count' = w_wake_count,
    io_edge_fired' = io_edge_fired,
    b_idx' = b_idx, b_slow_n' = b_slow_n, b_fast_done' = b_fast_done,
    b_total_fast' = b_total_fast, b_total_slow' = b_total_slow, b_overwrite_err' = b_overwrite_err,
  }

  // --- Subsystem 2 actions: Waiter Dekker + Direct Park (fast-rc == 7) ---

  action waiter_snapshot_eagain = all {
    w_phase == 0,
    w_phase' = 1,
    w_seen_gen' = fd_r_gen,
    drv_phase' = drv_phase, drv_locked' = drv_locked, drv_sleeping' = drv_sleeping,
    work_visible' = work_visible, wake_ev' = wake_ev, kernel_io_ev' = kernel_io_ev, prod_step' = prod_step,
    fd_r_gen' = fd_r_gen, fd_has_waiter' = fd_has_waiter, fd_r_fast_present' = fd_r_fast_present,
    w_wake_count' = w_wake_count, io_edge_fired' = io_edge_fired,
    b_idx' = b_idx, b_slow_n' = b_slow_n, b_fast_done' = b_fast_done,
    b_total_fast' = b_total_fast, b_total_slow' = b_total_slow, b_overwrite_err' = b_overwrite_err,
  }

  action waiter_park_dekker = all {
    w_phase == 1,
    // Under stripe lock: set has_waiter=true, recheck r_gen == seen_gen
    if (fd_r_gen != w_seen_gen) all {
      // Dekker abort (fast-rc == 2): retry read immediately
      w_phase' = 0,
      fd_has_waiter' = false,
      fd_r_fast_present' = false,
    } else all {
      // Park cleanly in r-fast and return fast-rc == 7 -> %worker-dispatch
      w_phase' = 3,
      fd_has_waiter' = true,
      fd_r_fast_present' = true,
    },
    drv_phase' = drv_phase, drv_locked' = drv_locked, drv_sleeping' = drv_sleeping,
    work_visible' = work_visible, wake_ev' = wake_ev, kernel_io_ev' = kernel_io_ev, prod_step' = prod_step,
    fd_r_gen' = fd_r_gen, w_seen_gen' = w_seen_gen, w_wake_count' = w_wake_count,
    io_edge_fired' = io_edge_fired,
    b_idx' = b_idx, b_slow_n' = b_slow_n, b_fast_done' = b_fast_done,
    b_total_fast' = b_total_fast, b_total_slow' = b_total_slow, b_overwrite_err' = b_overwrite_err,
  }

  // --- Subsystem 3 actions: In-Place Batch Compaction ---

  action batch_step_fast = all {
    b_idx < 4,
    b_idx' = b_idx + 1,
    b_fast_done' = b_fast_done + 1,
    b_total_fast' = b_total_fast + 1,
    b_slow_n' = b_slow_n,
    b_total_slow' = b_total_slow,
    b_overwrite_err' = b_overwrite_err,
    drv_phase' = drv_phase, drv_locked' = drv_locked, drv_sleeping' = drv_sleeping,
    work_visible' = work_visible, wake_ev' = wake_ev, kernel_io_ev' = kernel_io_ev, prod_step' = prod_step,
    fd_r_gen' = fd_r_gen, fd_has_waiter' = fd_has_waiter, fd_r_fast_present' = fd_r_fast_present,
    w_phase' = w_phase, w_seen_gen' = w_seen_gen, w_wake_count' = w_wake_count,
    io_edge_fired' = io_edge_fired,
  }

  action batch_step_slow = all {
    b_idx < 4,
    b_overwrite_err' = (b_overwrite_err or (b_slow_n > b_idx)),
    b_idx' = b_idx + 1,
    b_slow_n' = b_slow_n + 1,
    b_total_slow' = b_total_slow + 1,
    b_fast_done' = b_fast_done,
    b_total_fast' = b_total_fast,
    drv_phase' = drv_phase, drv_locked' = drv_locked, drv_sleeping' = drv_sleeping,
    work_visible' = work_visible, wake_ev' = wake_ev, kernel_io_ev' = kernel_io_ev, prod_step' = prod_step,
    fd_r_gen' = fd_r_gen, fd_has_waiter' = fd_has_waiter, fd_r_fast_present' = fd_r_fast_present,
    w_phase' = w_phase, w_seen_gen' = w_seen_gen, w_wake_count' = w_wake_count,
    io_edge_fired' = io_edge_fired,
  }

  action step = any {
    kernel_post_io,
    drv_acquire,
    drv_prepoll_hit,
    drv_prepoll_miss_publish_sleeping,
    drv_recheck_and_sleep,
    drv_blocking_wake,
    prod_publish_work,
    prod_check_and_wake,
    waiter_snapshot_eagain,
    waiter_park_dekker,
    batch_step_fast,
    batch_step_slow,
  }

  // =========================================================================
  // Safety Invariants
  // =========================================================================

  // 1. Pre-park Dekker: driver NEVER sleeps in blocking kevent when producer
  //    already finished publishing work_visible without latching wake_ev.
  val inv_no_lost_driver_wake =
    not(drv_phase == 3 and prod_step == 2 and work_visible and not(wake_ev))

  // 2. Driver sleeping implies driver locked
  val inv_sleeping_implies_locked =
    (not(drv_sleeping) or drv_locked)

  // 3. Waiter woken at most once (zero duplicate %wake-fk!)
  val inv_waiter_wake_once =
    (w_wake_count <= 1)

  // 4. FD Dekker: waiter cannot stay PARKED if an edge already fired AFTER
  //    its snapshot and was already consumed by the driver.
  val inv_fd_no_lost_wake =
    not(w_phase == 3 and io_edge_fired and not(kernel_io_ev) and fd_r_gen > w_seen_gen)

  // 5. Batch in-place slow compaction: never overwrites unread slot and
  //    conserves every event (fast_done + slow_n == b_idx).
  val inv_batch_conservation =
    (not(b_overwrite_err) and
     (b_slow_n <= b_idx) and
     (b_fast_done + b_slow_n == b_idx) and
     (b_fast_done == b_total_fast) and
     (b_slow_n == b_total_slow))

  val inv_all = and {
    inv_no_lost_driver_wake,
    inv_sleeping_implies_locked,
    inv_waiter_wake_once,
    inv_fd_no_lost_wake,
    inv_batch_conservation,
  }
}
