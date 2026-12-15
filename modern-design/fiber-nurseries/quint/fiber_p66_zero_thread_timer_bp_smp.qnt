// -*- mode: quint -*-
// Program P66 (Stage M114 / Phase C167) 1-to-1 SMP Concurrency Model:
//   1. Zero-Thread Driver-Integrated Timers (zero %timer-loop threads when OS
//      parker is present; %tw-update-next-dl! returns tightened?; smart sub-2ms
//      parker wake; Dekker handshake between timer schedule and Carrier 0
//      %bp-carrier-park! guard; deep-idle timer guard; 64-tick cross-shard
//      timer poll; zero-hop driver direct jump active with timers when ctx.lifo=#f).
//   2. Tail-Latency-Free Blocking Pool (coalesced CAS(bp-woken 0->1) lock-free
//      burst submission + mutex-free wake dequeue outside bp-mtx eliminating the
//      broadcast convoy + per-completion carrier wake when pending > 0 and
//      car-waiters > 0 with SEQ_CST car-woken latch reset).

module fiber_p66_zero_thread_timer_bp_smp {
  // === Pillar 1: Zero-Thread Driver-Integrated Timers & Guards ===
  var tm_has_parker: bool
  var tm_threads_spawned: int
  var tm_next_dl: int            // 0=none, >0=earliest deadline (us)
  var tm_parker_sleeping: bool
  var tm_parker_wait_us: int
  var tm_parker_woken: bool
  var tm_c0_on_bp_cv: bool
  var tm_deep_idle: bool
  var tm_bp_car_woken_all: bool
  var tm_fired: bool
  var tm_driver_lifo_has_timer: bool
  var tm_driver_direct_jump: bool
  var tm_timer_lifo_lost: bool
  var tm_cross_shard_due: bool
  var tm_ticks: int

  // === Pillar 2: Tail-Latency-Free Blocking Pool ===
  var bp_q_len: int
  var bp_pending: int
  var bp_idle: int
  var bp_worker_woken: bool
  var bp_worker_reacq_mtx: bool
  var bp_completed_ready: int
  var bp_car_waiters: int
  var bp_car_woken_latch: int
  var bp_car_notified: bool

  action init = all {
    tm_has_parker' = true,
    tm_threads_spawned' = 0,
    tm_next_dl' = 0,
    tm_parker_sleeping' = false,
    tm_parker_wait_us' = 2000,
    tm_parker_woken' = false,
    tm_c0_on_bp_cv' = false,
    tm_deep_idle' = false,
    tm_bp_car_woken_all' = false,
    tm_fired' = false,
    tm_driver_lifo_has_timer' = false,
    tm_driver_direct_jump' = false,
    tm_timer_lifo_lost' = false,
    tm_cross_shard_due' = false,
    tm_ticks' = 0,

    bp_q_len' = 0,
    bp_pending' = 0,
    bp_idle' = 0,
    bp_worker_woken' = false,
    bp_worker_reacq_mtx' = false,
    bp_completed_ready' = 0,
    bp_car_waiters' = 0,
    bp_car_woken_latch' = 0,
    bp_car_notified' = false,
  }

  action p1_c0_enter_parker = all {
    not(tm_parker_sleeping),
    not(tm_c0_on_bp_cv),
    not(tm_deep_idle),
    tm_parker_sleeping' = true,
    tm_parker_wait_us' = if (tm_next_dl == 0 or tm_next_dl >= 2000) 2000 else tm_next_dl,
    tm_parker_woken' = false,
    tm_has_parker' = tm_has_parker, tm_threads_spawned' = tm_threads_spawned,
    tm_next_dl' = tm_next_dl, tm_c0_on_bp_cv' = tm_c0_on_bp_cv,
    tm_deep_idle' = tm_deep_idle, tm_bp_car_woken_all' = tm_bp_car_woken_all,
    tm_fired' = tm_fired, tm_driver_lifo_has_timer' = tm_driver_lifo_has_timer,
    tm_driver_direct_jump' = tm_driver_direct_jump, tm_timer_lifo_lost' = tm_timer_lifo_lost,
    tm_cross_shard_due' = tm_cross_shard_due, tm_ticks' = tm_ticks,
    bp_q_len' = bp_q_len, bp_pending' = bp_pending, bp_idle' = bp_idle,
    bp_worker_woken' = bp_worker_woken, bp_worker_reacq_mtx' = bp_worker_reacq_mtx,
    bp_completed_ready' = bp_completed_ready, bp_car_waiters' = bp_car_waiters,
    bp_car_woken_latch' = bp_car_woken_latch, bp_car_notified' = bp_car_notified,
  }

  action p1_c0_try_bp_park = all {
    not(tm_parker_sleeping),
    not(tm_c0_on_bp_cv),
    not(tm_deep_idle),
    tm_next_dl == 0,
    tm_c0_on_bp_cv' = true,
    tm_bp_car_woken_all' = false,
    tm_has_parker' = tm_has_parker, tm_threads_spawned' = tm_threads_spawned,
    tm_next_dl' = tm_next_dl, tm_parker_sleeping' = tm_parker_sleeping,
    tm_parker_wait_us' = tm_parker_wait_us, tm_parker_woken' = tm_parker_woken,
    tm_deep_idle' = tm_deep_idle, tm_fired' = tm_fired,
    tm_driver_lifo_has_timer' = tm_driver_lifo_has_timer,
    tm_driver_direct_jump' = tm_driver_direct_jump, tm_timer_lifo_lost' = tm_timer_lifo_lost,
    tm_cross_shard_due' = tm_cross_shard_due, tm_ticks' = tm_ticks,
    bp_q_len' = bp_q_len, bp_pending' = bp_pending, bp_idle' = bp_idle,
    bp_worker_woken' = bp_worker_woken, bp_worker_reacq_mtx' = bp_worker_reacq_mtx,
    bp_completed_ready' = bp_completed_ready, bp_car_waiters' = bp_car_waiters,
    bp_car_woken_latch' = bp_car_woken_latch, bp_car_notified' = bp_car_notified,
  }

  action p1_try_deep_idle = all {
    not(tm_parker_sleeping),
    not(tm_c0_on_bp_cv),
    not(tm_deep_idle),
    // Deep-idle guard: never enter unbounded %ep-wait! when any timer is pending
    tm_next_dl == 0,
    tm_deep_idle' = true,
    tm_has_parker' = tm_has_parker, tm_threads_spawned' = tm_threads_spawned,
    tm_next_dl' = tm_next_dl, tm_parker_sleeping' = tm_parker_sleeping,
    tm_parker_wait_us' = tm_parker_wait_us, tm_parker_woken' = tm_parker_woken,
    tm_c0_on_bp_cv' = tm_c0_on_bp_cv, tm_bp_car_woken_all' = tm_bp_car_woken_all,
    tm_fired' = tm_fired, tm_driver_lifo_has_timer' = tm_driver_lifo_has_timer,
    tm_driver_direct_jump' = tm_driver_direct_jump, tm_timer_lifo_lost' = tm_timer_lifo_lost,
    tm_cross_shard_due' = tm_cross_shard_due, tm_ticks' = tm_ticks,
    bp_q_len' = bp_q_len, bp_pending' = bp_pending, bp_idle' = bp_idle,
    bp_worker_woken' = bp_worker_woken, bp_worker_reacq_mtx' = bp_worker_reacq_mtx,
    bp_completed_ready' = bp_completed_ready, bp_car_waiters' = bp_car_waiters,
    bp_car_woken_latch' = bp_car_woken_latch, bp_car_notified' = bp_car_notified,
  }

  action p1_schedule_timer = all {
    not(tm_deep_idle), // timers only scheduled by active fibers (caller_slot > 0 / non-quiescent)
    nondet dl = oneOf(Set(500, 1500, 3000))
    val tightened = (tm_next_dl == 0) or (dl < tm_next_dl)
    all {
      tm_threads_spawned' = if (tm_has_parker) 0 else 1,
      tm_next_dl' = if (tightened) dl else tm_next_dl,
      tm_parker_woken' = (tm_parker_woken or (tightened and (dl < 2000) and tm_parker_sleeping)),
      tm_bp_car_woken_all' = (tm_bp_car_woken_all or (tightened and tm_c0_on_bp_cv)),
      tm_c0_on_bp_cv' = if (tightened and tm_c0_on_bp_cv) false else tm_c0_on_bp_cv,
      tm_has_parker' = tm_has_parker,
      tm_parker_sleeping' = tm_parker_sleeping,
      tm_parker_wait_us' = tm_parker_wait_us,
      tm_deep_idle' = tm_deep_idle,
      tm_fired' = false,
      tm_driver_lifo_has_timer' = tm_driver_lifo_has_timer,
      tm_driver_direct_jump' = tm_driver_direct_jump,
      tm_timer_lifo_lost' = tm_timer_lifo_lost,
      tm_cross_shard_due' = true,
      tm_ticks' = tm_ticks,
      bp_q_len' = bp_q_len, bp_pending' = bp_pending, bp_idle' = bp_idle,
      bp_worker_woken' = bp_worker_woken, bp_worker_reacq_mtx' = bp_worker_reacq_mtx,
      bp_completed_ready' = bp_completed_ready, bp_car_waiters' = bp_car_waiters,
      bp_car_woken_latch' = bp_car_woken_latch, bp_car_notified' = bp_car_notified,
    }
  }

  action p1_tick_64_poll_all = all {
    val nxt_t = (tm_ticks + 1) % 64
    val poll_all = (tm_ticks == 63)
    all {
      tm_ticks' = nxt_t,
      tm_cross_shard_due' = if (poll_all) false else tm_cross_shard_due,
      tm_fired' = (tm_fired or (poll_all and tm_cross_shard_due)),
      tm_next_dl' = if (poll_all) 0 else tm_next_dl,
      tm_has_parker' = tm_has_parker, tm_threads_spawned' = tm_threads_spawned,
      tm_parker_sleeping' = tm_parker_sleeping, tm_parker_wait_us' = tm_parker_wait_us,
      tm_parker_woken' = tm_parker_woken, tm_c0_on_bp_cv' = tm_c0_on_bp_cv,
      tm_deep_idle' = tm_deep_idle, tm_bp_car_woken_all' = tm_bp_car_woken_all,
      tm_driver_lifo_has_timer' = tm_driver_lifo_has_timer,
      tm_driver_direct_jump' = tm_driver_direct_jump, tm_timer_lifo_lost' = tm_timer_lifo_lost,
      bp_q_len' = bp_q_len, bp_pending' = bp_pending, bp_idle' = bp_idle,
      bp_worker_woken' = bp_worker_woken, bp_worker_reacq_mtx' = bp_worker_reacq_mtx,
      bp_completed_ready' = bp_completed_ready, bp_car_waiters' = bp_car_waiters,
      bp_car_woken_latch' = bp_car_woken_latch, bp_car_notified' = bp_car_notified,
    }
  }

  action p1_driver_finish_batch = all {
    nondet timer_due = oneOf(Set(false, true))
    val lifo_filled = timer_due and (tm_next_dl > 0)
    all {
      tm_driver_lifo_has_timer' = lifo_filled,
      tm_driver_direct_jump' = not(lifo_filled),
      tm_timer_lifo_lost' = false,
      tm_fired' = (tm_fired or lifo_filled),
      tm_next_dl' = if (lifo_filled) 0 else tm_next_dl,
      tm_cross_shard_due' = if (lifo_filled) false else tm_cross_shard_due,
      tm_has_parker' = tm_has_parker, tm_threads_spawned' = tm_threads_spawned,
      tm_parker_sleeping' = false, tm_parker_wait_us' = tm_parker_wait_us,
      tm_parker_woken' = false, tm_c0_on_bp_cv' = tm_c0_on_bp_cv,
      tm_deep_idle' = false, tm_bp_car_woken_all' = tm_bp_car_woken_all,
      tm_ticks' = tm_ticks,
      bp_q_len' = bp_q_len, bp_pending' = bp_pending, bp_idle' = bp_idle,
      bp_worker_woken' = bp_worker_woken, bp_worker_reacq_mtx' = bp_worker_reacq_mtx,
      bp_completed_ready' = bp_completed_ready, bp_car_waiters' = bp_car_waiters,
      bp_car_woken_latch' = bp_car_woken_latch, bp_car_notified' = bp_car_notified,
    }
  }

  // --- Pillar 2 Actions (Blocking Pool) ---
  action p2_worker_park = all {
    bp_idle < 2,
    bp_q_len == 0,
    bp_idle' = bp_idle + 1,
    bp_worker_woken' = false,
    bp_q_len' = bp_q_len, bp_pending' = bp_pending,
    bp_worker_reacq_mtx' = false,
    bp_completed_ready' = bp_completed_ready, bp_car_waiters' = bp_car_waiters,
    bp_car_woken_latch' = bp_car_woken_latch, bp_car_notified' = bp_car_notified,
    tm_has_parker' = tm_has_parker, tm_threads_spawned' = tm_threads_spawned,
    tm_next_dl' = tm_next_dl, tm_parker_sleeping' = tm_parker_sleeping,
    tm_parker_wait_us' = tm_parker_wait_us, tm_parker_woken' = tm_parker_woken,
    tm_c0_on_bp_cv' = tm_c0_on_bp_cv, tm_deep_idle' = tm_deep_idle,
    tm_bp_car_woken_all' = tm_bp_car_woken_all, tm_fired' = tm_fired,
    tm_driver_lifo_has_timer' = tm_driver_lifo_has_timer,
    tm_driver_direct_jump' = tm_driver_direct_jump, tm_timer_lifo_lost' = tm_timer_lifo_lost,
    tm_cross_shard_due' = tm_cross_shard_due, tm_ticks' = tm_ticks,
  }

  action p2_submit_job = all {
    bp_q_len < 4,
    bp_pending < 4,
    bp_q_len' = bp_q_len + 1,
    bp_pending' = bp_pending + 1,
    bp_worker_woken' = (bp_worker_woken or (bp_idle > 0)),
    bp_idle' = bp_idle, bp_worker_reacq_mtx' = false,
    bp_completed_ready' = bp_completed_ready, bp_car_waiters' = bp_car_waiters,
    bp_car_woken_latch' = bp_car_woken_latch, bp_car_notified' = bp_car_notified,
    tm_has_parker' = tm_has_parker, tm_threads_spawned' = tm_threads_spawned,
    tm_next_dl' = tm_next_dl, tm_parker_sleeping' = tm_parker_sleeping,
    tm_parker_wait_us' = tm_parker_wait_us, tm_parker_woken' = tm_parker_woken,
    tm_c0_on_bp_cv' = tm_c0_on_bp_cv, tm_deep_idle' = tm_deep_idle,
    tm_bp_car_woken_all' = tm_bp_car_woken_all, tm_fired' = tm_fired,
    tm_driver_lifo_has_timer' = tm_driver_lifo_has_timer,
    tm_driver_direct_jump' = tm_driver_direct_jump, tm_timer_lifo_lost' = tm_timer_lifo_lost,
    tm_cross_shard_due' = tm_cross_shard_due, tm_ticks' = tm_ticks,
  }

  action p2_carrier_park = all {
    bp_pending > 0,
    bp_completed_ready == 0,
    bp_car_waiters < 2,
    bp_car_waiters' = bp_car_waiters + 1,
    bp_car_woken_latch' = 0,
    bp_car_notified' = false,
    bp_q_len' = bp_q_len, bp_pending' = bp_pending, bp_idle' = bp_idle,
    bp_worker_woken' = bp_worker_woken, bp_worker_reacq_mtx' = false,
    bp_completed_ready' = bp_completed_ready,
    tm_has_parker' = tm_has_parker, tm_threads_spawned' = tm_threads_spawned,
    tm_next_dl' = tm_next_dl, tm_parker_sleeping' = tm_parker_sleeping,
    tm_parker_wait_us' = tm_parker_wait_us, tm_parker_woken' = tm_parker_woken,
    tm_c0_on_bp_cv' = tm_c0_on_bp_cv, tm_deep_idle' = tm_deep_idle,
    tm_bp_car_woken_all' = tm_bp_car_woken_all, tm_fired' = tm_fired,
    tm_driver_lifo_has_timer' = tm_driver_lifo_has_timer,
    tm_driver_direct_jump' = tm_driver_direct_jump, tm_timer_lifo_lost' = tm_timer_lifo_lost,
    tm_cross_shard_due' = tm_cross_shard_due, tm_ticks' = tm_ticks,
  }

  action p2_worker_run_and_complete = all {
    bp_q_len > 0,
    bp_pending > 0,
    val new_pend = bp_pending - 1
    val wake_car = (bp_car_waiters > 0) and ((new_pend == 0) or (bp_car_woken_latch == 0))
    all {
      bp_q_len' = bp_q_len - 1,
      bp_pending' = new_pend,
      bp_idle' = if (bp_idle > 0 and bp_worker_woken) bp_idle - 1 else bp_idle,
      bp_worker_woken' = ((bp_q_len - 1 > 0) and (bp_idle > 1)),
      bp_worker_reacq_mtx' = false,
      bp_completed_ready' = if (bp_completed_ready < 4) bp_completed_ready + 1 else bp_completed_ready,
      bp_car_waiters' = bp_car_waiters,
      bp_car_woken_latch' = if (wake_car) 1 else bp_car_woken_latch,
      bp_car_notified' = (bp_car_notified or wake_car),
      tm_has_parker' = tm_has_parker, tm_threads_spawned' = tm_threads_spawned,
      tm_next_dl' = tm_next_dl, tm_parker_sleeping' = tm_parker_sleeping,
      tm_parker_wait_us' = tm_parker_wait_us, tm_parker_woken' = tm_parker_woken,
      tm_c0_on_bp_cv' = tm_c0_on_bp_cv, tm_deep_idle' = tm_deep_idle,
      tm_bp_car_woken_all' = tm_bp_car_woken_all, tm_fired' = tm_fired,
      tm_driver_lifo_has_timer' = tm_driver_lifo_has_timer,
      tm_driver_direct_jump' = tm_driver_direct_jump, tm_timer_lifo_lost' = tm_timer_lifo_lost,
      tm_cross_shard_due' = tm_cross_shard_due, tm_ticks' = tm_ticks,
    }
  }

  action p2_carrier_wake_and_drain = all {
    bp_car_waiters > 0,
    bp_car_notified,
    bp_car_waiters' = bp_car_waiters - 1,
    bp_car_woken_latch' = 0,
    bp_car_notified' = ((bp_car_waiters - 1 > 0) and (bp_pending == 0)),
    bp_completed_ready' = 0,
    bp_q_len' = bp_q_len, bp_pending' = bp_pending, bp_idle' = bp_idle,
    bp_worker_woken' = bp_worker_woken, bp_worker_reacq_mtx' = false,
    tm_has_parker' = tm_has_parker, tm_threads_spawned' = tm_threads_spawned,
    tm_next_dl' = tm_next_dl, tm_parker_sleeping' = tm_parker_sleeping,
    tm_parker_wait_us' = tm_parker_wait_us, tm_parker_woken' = tm_parker_woken,
    tm_c0_on_bp_cv' = tm_c0_on_bp_cv, tm_deep_idle' = tm_deep_idle,
    tm_bp_car_woken_all' = tm_bp_car_woken_all, tm_fired' = tm_fired,
    tm_driver_lifo_has_timer' = tm_driver_lifo_has_timer,
    tm_driver_direct_jump' = tm_driver_direct_jump, tm_timer_lifo_lost' = tm_timer_lifo_lost,
    tm_cross_shard_due' = tm_cross_shard_due, tm_ticks' = tm_ticks,
  }

  action step = any {
    p1_c0_enter_parker,
    p1_c0_try_bp_park,
    p1_try_deep_idle,
    p1_schedule_timer,
    p1_tick_64_poll_all,
    p1_driver_finish_batch,
    p2_worker_park,
    p2_submit_job,
    p2_carrier_park,
    p2_worker_run_and_complete,
    p2_carrier_wake_and_drain,
  }

  // === Safety & Progress Invariants ===
  val inv_p1_zero_timer_threads =
    tm_has_parker implies (tm_threads_spawned == 0)

  val inv_p1_c0_never_trapped_on_bp_cv_with_timer =
    (tm_next_dl > 0) implies not(tm_c0_on_bp_cv)

  val inv_p1_never_deep_idle_with_timer =
    (tm_next_dl > 0) implies not(tm_deep_idle)

  val inv_p1_sub2ms_timer_never_misses_parker =
    (tm_parker_sleeping and tm_next_dl > 0 and tm_next_dl < tm_parker_wait_us)
      implies tm_parker_woken

  val inv_p1_driver_jump_preserves_timer_lifo =
    not(tm_timer_lifo_lost) and
    (tm_driver_lifo_has_timer implies not(tm_driver_direct_jump))

  val inv_p2_no_wakeup_mtx_convoy =
    not(bp_worker_reacq_mtx)

  val inv_p2_no_lost_worker_wakeup =
    (bp_q_len > 0 and bp_idle > 0) implies bp_worker_woken

  val inv_p2_no_starved_completion_carrier =
    (bp_completed_ready > 0 and bp_car_waiters > 0) implies bp_car_notified

  val inv_all = all {
    inv_p1_zero_timer_threads,
    inv_p1_c0_never_trapped_on_bp_cv_with_timer,
    inv_p1_never_deep_idle_with_timer,
    inv_p1_sub2ms_timer_never_misses_parker,
    inv_p1_driver_jump_preserves_timer_lifo,
    inv_p2_no_wakeup_mtx_convoy,
    inv_p2_no_lost_worker_wakeup,
    inv_p2_no_starved_completion_carrier,
  }
}
