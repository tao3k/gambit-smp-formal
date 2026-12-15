// Program P52 (Stage M100 / Phase C153):
// Formal SMP Model for Per-Shard Uncovered I/O Status, Arm 0->1 Dekker Liveness,
// Zero-Latency Driver Handoff on Event Harvest, & Sleeper-Only Parker Wake.
module fiber_p52_shard_driver_liveness_handoff_smp {
  // 2 kqueue shards (0, 1)
  // 3 workers: W0 (P-core), W1 (P-core), W2 (E-core)
  // Worker states:
  //   0 = BUSY (running fiber / arming)
  //   1 = IDLE (searching / checking io_status)
  //   2 = DRIVING_S0 (holds driver_locked[0])
  //   3 = DRIVING_S1 (holds driver_locked[1])
  //   4 = PARK_BEGIN (published park_waiters += 1, before io_status Dekker recheck)
  //   5 = PARKED (asleep in OS parker until woken)

  var armed0: int
  var armed1: int
  var lock0: bool
  var lock1: bool
  var sleep0: bool
  var sleep1: bool
  var w0: int
  var w1: int
  var w2: int
  var park_waiters: int
  var park_woken: int
  var sibling_kicked: bool
  var step_cnt: int

  pure def io_status_fn(a0: int, l0: bool, a1: int, l1: bool): int =
    if (a0 == 0 and a1 == 0) 0
    else if ((a0 > 0 and not(l0)) or (a1 > 0 and not(l1))) 2
    else 1

  pure def is_uncovered(a0: int, l0: bool, a1: int, l1: bool): bool =
    (a0 > 0 and not(l0)) or (a1 > 0 and not(l1))

  action init = all {
    armed0' = 1,   // listener starts on shard 0
    armed1' = 0,   // shard 1 starts empty
    lock0' = false,
    lock1' = false,
    sleep0' = false,
    sleep1' = false,
    w0' = 0,       // P-core running root/accept/connect
    w1' = 1,       // P-core idle
    w2' = 1,       // E-core idle
    park_waiters' = 0,
    park_woken' = 0,
    sibling_kicked' = false,
    step_cnt' = 0,
  }

  // W0 arms a new FD on shard 1 (0 -> 1 or n -> n+1); if 0->1 & !lock1, wake_sleeper_only
  action arm_shard1 = all {
    w0 == 0,
    armed1 < 4,
    armed1' = armed1 + 1,
    armed0' = armed0,
    lock0' = lock0,
    lock1' = lock1,
    sleep0' = sleep0, // wake_sleeper_only NEVER touches sibling shard's driver_sleeping
    sleep1' = sleep1,
    w0' = w0,
    w1' = w1,
    w2' = w2,
    park_waiters' = park_waiters,
    park_woken' = if (armed1 == 0 and not(lock1) and park_waiters > 0 and park_woken == 0) 1 else park_woken,
    sibling_kicked' = sibling_kicked,
    step_cnt' = step_cnt + 1,
  }

  // W1 (P-core) claims shard 0
  action w1_claim_s0 = all {
    w1 == 1,
    armed0 > 0,
    not(lock0),
    lock0' = true,
    sleep0' = true,
    w1' = 2,
    armed0' = armed0, armed1' = armed1, lock1' = lock1, sleep1' = sleep1,
    w0' = w0, w2' = w2, park_waiters' = park_waiters, park_woken' = park_woken,
    sibling_kicked' = sibling_kicked, step_cnt' = step_cnt + 1,
  }

  // W1 (P-core) claims shard 1
  action w1_claim_s1 = all {
    w1 == 1,
    armed1 > 0,
    not(lock1),
    lock1' = true,
    sleep1' = true,
    w1' = 3,
    armed0' = armed0, armed1' = armed1, lock0' = lock0, sleep0' = sleep0,
    w0' = w0, w2' = w2, park_waiters' = park_waiters, park_woken' = park_woken,
    sibling_kicked' = sibling_kicked, step_cnt' = step_cnt + 1,
  }

  // W2 (E-core) claims shard 0 or shard 1 whenever io_status == 2
  action w2_claim_s0 = all {
    w2 == 1,
    io_status_fn(armed0, lock0, armed1, lock1) == 2,
    armed0 > 0,
    not(lock0),
    lock0' = true,
    sleep0' = true,
    w2' = 2,
    armed0' = armed0, armed1' = armed1, lock1' = lock1, sleep1' = sleep1,
    w0' = w0, w1' = w1, park_waiters' = park_waiters, park_woken' = park_woken,
    sibling_kicked' = sibling_kicked, step_cnt' = step_cnt + 1,
  }

  action w2_claim_s1 = all {
    w2 == 1,
    io_status_fn(armed0, lock0, armed1, lock1) == 2,
    armed1 > 0,
    not(lock1),
    lock1' = true,
    sleep1' = true,
    w2' = 3,
    armed0' = armed0, armed1' = armed1, lock0' = lock0, sleep0' = sleep0,
    w0' = w0, w1' = w1, park_waiters' = park_waiters, park_woken' = park_woken,
    sibling_kicked' = sibling_kicked, step_cnt' = step_cnt + 1,
  }

  // Driver on S0 (W1 or W2) harvests 1 event, releases lock0, runs fiber, and performs handoff wake_sleeper_only
  action w1_harvest_s0 = all {
    w1 == 2,
    lock0' = false,
    sleep0' = false,
    w1' = 0, // becomes BUSY running woken fiber
    park_woken' = if (io_status_fn(armed0, false, armed1, lock1) == 2 and park_waiters > 0 and park_woken == 0) 1 else park_woken,
    armed0' = armed0, armed1' = armed1, lock1' = lock1, sleep1' = sleep1,
    w0' = w0, w2' = w2, park_waiters' = park_waiters,
    sibling_kicked' = sibling_kicked, step_cnt' = step_cnt + 1,
  }

  action w1_harvest_s1 = all {
    w1 == 3,
    lock1' = false,
    sleep1' = false,
    w1' = 0,
    park_woken' = if (io_status_fn(armed0, lock0, armed1, false) == 2 and park_waiters > 0 and park_woken == 0) 1 else park_woken,
    armed0' = armed0, armed1' = armed1, lock0' = lock0, sleep0' = sleep0,
    w0' = w0, w2' = w2, park_waiters' = park_waiters,
    sibling_kicked' = sibling_kicked, step_cnt' = step_cnt + 1,
  }

  action w2_harvest_s0 = all {
    w2 == 2,
    lock0' = false,
    sleep0' = false,
    w2' = 0,
    park_woken' = if (io_status_fn(armed0, false, armed1, lock1) == 2 and park_waiters > 0 and park_woken == 0) 1 else park_woken,
    armed0' = armed0, armed1' = armed1, lock1' = lock1, sleep1' = sleep1,
    w0' = w0, w1' = w1, park_waiters' = park_waiters,
    sibling_kicked' = sibling_kicked, step_cnt' = step_cnt + 1,
  }

  action w2_harvest_s1 = all {
    w2 == 3,
    lock1' = false,
    sleep1' = false,
    w2' = 0,
    park_woken' = if (io_status_fn(armed0, lock0, armed1, false) == 2 and park_waiters > 0 and park_woken == 0) 1 else park_woken,
    armed0' = armed0, armed1' = armed1, lock0' = lock0, sleep0' = sleep0,
    w0' = w0, w1' = w1, park_waiters' = park_waiters,
    sibling_kicked' = sibling_kicked, step_cnt' = step_cnt + 1,
  }

  // Busy worker finishes fiber and becomes IDLE
  action w1_finish = all {
    w1 == 0, w1' = 1,
    armed0' = armed0, armed1' = armed1, lock0' = lock0, lock1' = lock1,
    sleep0' = sleep0, sleep1' = sleep1, w0' = w0, w2' = w2,
    park_waiters' = park_waiters, park_woken' = park_woken,
    sibling_kicked' = sibling_kicked, step_cnt' = step_cnt + 1,
  }

  action w2_finish = all {
    w2 == 0, w2' = 1,
    armed0' = armed0, armed1' = armed1, lock0' = lock0, lock1' = lock1,
    sleep0' = sleep0, sleep1' = sleep1, w0' = w0, w1' = w1,
    park_waiters' = park_waiters, park_woken' = park_woken,
    sibling_kicked' = sibling_kicked, step_cnt' = step_cnt + 1,
  }

  // Idle worker W2 enters parker Dekker begin_wait (when io_status != 2)
  action w2_park_begin = all {
    w2 == 1,
    io_status_fn(armed0, lock0, armed1, lock1) != 2,
    w2' = 4,
    park_waiters' = park_waiters + 1,
    armed0' = armed0, armed1' = armed1, lock0' = lock0, lock1' = lock1,
    sleep0' = sleep0, sleep1' = sleep1, w0' = w0, w1' = w1,
    park_woken' = park_woken, sibling_kicked' = sibling_kicked, step_cnt' = step_cnt + 1,
  }

  // W2 completes Dekker post-begin_wait check: abort if io_status == 2, else sleep
  action w2_park_finish_or_abort = all {
    w2 == 4,
    if (io_status_fn(armed0, lock0, armed1, lock1) == 2) all {
      w2' = 1,
      park_waiters' = park_waiters - 1,
      park_woken' = if (park_woken > park_waiters - 1) park_waiters - 1 else park_woken,
    } else all {
      w2' = 5,
      park_waiters' = park_waiters,
      park_woken' = park_woken,
    },
    armed0' = armed0, armed1' = armed1, lock0' = lock0, lock1' = lock1,
    sleep0' = sleep0, sleep1' = sleep1, w0' = w0, w1' = w1,
    sibling_kicked' = sibling_kicked, step_cnt' = step_cnt + 1,
  }

  // Parked W2 consumes wake token and becomes IDLE
  action w2_wake_from_park = all {
    w2 == 5,
    park_woken > 0,
    w2' = 1,
    park_waiters' = park_waiters - 1,
    park_woken' = park_woken - 1,
    armed0' = armed0, armed1' = armed1, lock0' = lock0, lock1' = lock1,
    sleep0' = sleep0, sleep1' = sleep1, w0' = w0, w1' = w1,
    sibling_kicked' = sibling_kicked, step_cnt' = step_cnt + 1,
  }

  // Idle worker W1 enters parker Dekker begin_wait (when io_status != 2)
  action w1_park_begin = all {
    w1 == 1,
    io_status_fn(armed0, lock0, armed1, lock1) != 2,
    w1' = 4,
    park_waiters' = park_waiters + 1,
    armed0' = armed0, armed1' = armed1, lock0' = lock0, lock1' = lock1,
    sleep0' = sleep0, sleep1' = sleep1, w0' = w0, w2' = w2,
    park_woken' = park_woken, sibling_kicked' = sibling_kicked, step_cnt' = step_cnt + 1,
  }

  action w1_park_finish_or_abort = all {
    w1 == 4,
    if (io_status_fn(armed0, lock0, armed1, lock1) == 2) all {
      w1' = 1,
      park_waiters' = park_waiters - 1,
      park_woken' = if (park_woken > park_waiters - 1) park_waiters - 1 else park_woken,
    } else all {
      w1' = 5,
      park_waiters' = park_waiters,
      park_woken' = park_woken,
    },
    armed0' = armed0, armed1' = armed1, lock0' = lock0, lock1' = lock1,
    sleep0' = sleep0, sleep1' = sleep1, w0' = w0, w2' = w2,
    sibling_kicked' = sibling_kicked, step_cnt' = step_cnt + 1,
  }

  action w1_wake_from_park = all {
    w1 == 5,
    park_woken > 0,
    w1' = 1,
    park_waiters' = park_waiters - 1,
    park_woken' = park_woken - 1,
    armed0' = armed0, armed1' = armed1, lock0' = lock0, lock1' = lock1,
    sleep0' = sleep0, sleep1' = sleep1, w0' = w0, w2' = w2,
    sibling_kicked' = sibling_kicked, step_cnt' = step_cnt + 1,
  }

  action step = any {
    arm_shard1,
    w1_claim_s0, w1_claim_s1,
    w2_claim_s0, w2_claim_s1,
    w1_harvest_s0, w1_harvest_s1,
    w2_harvest_s0, w2_harvest_s1,
    w1_finish, w2_finish,
    w1_park_begin, w1_park_finish_or_abort, w1_wake_from_park,
    w2_park_begin, w2_park_finish_or_abort, w2_wake_from_park,
  }

  // Invariant 1: Exact driver mutual exclusion on both shards
  val inv_driver_exclusion: bool =
    (not(w1 == 2 and w2 == 2)) and
    (not(w1 == 3 and w2 == 3)) and
    (lock0 == (w1 == 2 or w2 == 2)) and
    (lock1 == (w1 == 3 or w2 == 3))

  // Invariant 2: io_status == 2 iff at least one armed shard is uncovered
  val inv_io_status_exact: bool =
    (io_status_fn(armed0, lock0, armed1, lock1) == 2) == is_uncovered(armed0, lock0, armed1, lock1)

  // Invariant 3: Core liveness — NEVER an uncovered armed shard while a worker is
  // actually asleep in PARKED (state 5) with park_woken == 0!
  val inv_no_orphaned_shard_while_parked: bool =
    (is_uncovered(armed0, lock0, armed1, lock1) and (w1 == 5 or w2 == 5)) implies (park_woken > 0)

  // Invariant 4: wake_sleeper_only never disturbs a covered sibling shard driver
  val inv_no_sibling_kick: bool = not(sibling_kicked) and (sleep0 == lock0) and (sleep1 == lock1)

  // Invariant 5: parker accounting bounds
  val inv_parker_bounds: bool =
    park_waiters >= 0 and park_woken >= 0 and park_woken <= park_waiters

  val inv_all: bool =
    inv_driver_exclusion and inv_io_status_exact and
    inv_no_orphaned_shard_while_parked and inv_no_sibling_kick and inv_parker_bounds
}
