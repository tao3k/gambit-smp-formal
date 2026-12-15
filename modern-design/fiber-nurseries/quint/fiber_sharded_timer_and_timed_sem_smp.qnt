// Stage M35 (Phase C88) — Sharded Multi-Core Lazy Timer Wheels,
// Timed FIFO Multi-Permit fiber-semaphore-acquire-timeout! (Head-of-Line Cascade),
// and Wait-Free Clamped fiber-channel-len / fiber-channel-empty?
module fiber_sharded_timer_and_timed_sem_smp {
  // ---- A. Timed FIFO Multi-Permit Semaphore with Head-of-Line Timeout Cascade ----
  // Capacity = 4. Initially holder holds 2 permits, exposed perm = 2 (banked = 0).
  // Waiter A (timed, needs 3) parks -> banked=2, exposed=0, waitbit=1.
  // Waiter B (untimed, needs 1) parks behind A -> blocked by A!
  // Either holder releases 1 (waking A with 3) OR A times out (unlinking A and
  // cascading banked=2 to wake B with 1 and exposing leftover 1 to perm!).
  var sem_exposed: int     // exposed permits when waitbit == 0
  var sem_waitbit: int     // 0 or 1
  var sem_banked: int      // banked permits under lock
  var holder_held: int     // permits held by initial holder (starts 2)
  // Waiter A (timed, need=3): pc 0=INIT, 1=PARKED, 2=GRANTED, 3=TIMED_OUT_PENDING_UNLINK, 4=TIMED_OUT_DONE
  var a_pc: int
  var a_held: int
  var a_wakes: int
  // Waiter B (untimed, need=1): pc 0=INIT, 1=PARKED, 2=GRANTED
  var b_pc: int
  var b_held: int
  var b_wakes: int
  var sem_in_q_a: bool
  var sem_in_q_b: bool

  // ---- B. Sharded Lazy Timer Bank (2 shards) ----
  // shard_st: 0=UNINIT, 1=RUNNING, 2=STOPPED
  var sh0: int
  var sh1: int
  var shutdown_done: bool

  // ---- C. Wait-Free Clamped Channel Len (cap=4) ----
  var ch_tail: int
  var ch_head: int
  var ch_len_obs_ok: bool

  action init = all {
    sem_exposed' = 2, sem_waitbit' = 0, sem_banked' = 0,
    holder_held' = 2,
    a_pc' = 0, a_held' = 0, a_wakes' = 0,
    b_pc' = 0, b_held' = 0, b_wakes' = 0,
    sem_in_q_a' = false, sem_in_q_b' = false,

    sh0' = 0, sh1' = 0, shutdown_done' = false,

    ch_tail' = 0, ch_head' = 0, ch_len_obs_ok' = true,
  }

  // Waiter A (timed, need=3) attempts park under sem.lock
  action a_park = {
    val pool = sem_banked + sem_exposed
    all {
      a_pc == 0,
      if (not(sem_in_q_a) and not(sem_in_q_b) and pool >= 3) all {
        sem_exposed' = pool - 3,
        sem_waitbit' = 0,
        sem_banked' = 0,
        a_pc' = 2,
        a_held' = 3,
        a_wakes' = a_wakes,
        sem_in_q_a' = false,
      } else all {
        sem_exposed' = 0,
        sem_waitbit' = 1,
        sem_banked' = pool,
        a_pc' = 1,
        a_held' = 0,
        a_wakes' = a_wakes,
        sem_in_q_a' = true,
      },
      holder_held' = holder_held,
      b_pc' = b_pc, b_held' = b_held, b_wakes' = b_wakes, sem_in_q_b' = sem_in_q_b,
      sh0' = sh0, sh1' = sh1, shutdown_done' = shutdown_done,
      ch_tail' = ch_tail, ch_head' = ch_head, ch_len_obs_ok' = ch_len_obs_ok,
    }
  }

  // Waiter B (untimed, need=1) parks behind A (only after A parked to test head-of-line)
  action b_park = {
    val pool = sem_banked + sem_exposed
    all {
      b_pc == 0,
      a_pc >= 1,
      if (not(sem_in_q_a) and not(sem_in_q_b) and pool >= 1) all {
        sem_exposed' = pool - 1,
        sem_waitbit' = 0,
        sem_banked' = 0,
        b_pc' = 2,
        b_held' = 1,
        b_wakes' = b_wakes,
        sem_in_q_b' = false,
      } else all {
        sem_exposed' = 0,
        sem_waitbit' = 1,
        sem_banked' = pool,
        b_pc' = 1,
        b_held' = 0,
        b_wakes' = b_wakes,
        sem_in_q_b' = true,
      },
      holder_held' = holder_held,
      a_pc' = a_pc, a_held' = a_held, a_wakes' = a_wakes, sem_in_q_a' = sem_in_q_a,
      sh0' = sh0, sh1' = sh1, shutdown_done' = shutdown_done,
      ch_tail' = ch_tail, ch_head' = ch_head, ch_len_obs_ok' = ch_len_obs_ok,
    }
  }

  // Timer fires on parked A: CAS(1 -> 4) claims A for timeout
  action a_timer_fire = all {
    a_pc == 1,
    a_pc' = 3,
    a_wakes' = a_wakes + 1,
    sem_exposed' = sem_exposed, sem_waitbit' = sem_waitbit, sem_banked' = sem_banked,
    holder_held' = holder_held, a_held' = a_held,
    b_pc' = b_pc, b_held' = b_held, b_wakes' = b_wakes,
    sem_in_q_a' = sem_in_q_a, sem_in_q_b' = sem_in_q_b,
    sh0' = sh0, sh1' = sh1, shutdown_done' = shutdown_done,
    ch_tail' = ch_tail, ch_head' = ch_head, ch_len_obs_ok' = ch_len_obs_ok,
  }

  // A unlinks itself and cascades banked permits to B (and flushes exposed if q empty!)
  action a_unlink_cascade = {
    val pool = sem_banked + sem_exposed
    all {
      a_pc == 3,
      a_pc' = 4,
      sem_in_q_a' = false,
      if (sem_in_q_b and pool >= 1) all {
        // B wakes with 1, queue now empty -> flush pool-1 to exposed, clear waitbit!
        b_pc' = 2,
        b_held' = 1,
        b_wakes' = b_wakes + 1,
        sem_in_q_b' = false,
        sem_banked' = 0,
        sem_exposed' = pool - 1,
        sem_waitbit' = 0,
      } else if (sem_in_q_b) all {
        b_pc' = b_pc, b_held' = b_held, b_wakes' = b_wakes, sem_in_q_b' = true,
        sem_banked' = pool, sem_exposed' = 0, sem_waitbit' = 1,
      } else all {
        b_pc' = b_pc, b_held' = b_held, b_wakes' = b_wakes, sem_in_q_b' = false,
        sem_banked' = 0, sem_exposed' = pool, sem_waitbit' = 0,
      },
      holder_held' = holder_held, a_held' = a_held, a_wakes' = a_wakes,
      sh0' = sh0, sh1' = sh1, shutdown_done' = shutdown_done,
      ch_tail' = ch_tail, ch_head' = ch_head, ch_len_obs_ok' = ch_len_obs_ok,
    }
  }

  // Holder releases 1 permit -> FIFO drain under lock
  action holder_release1 = {
    val pool = sem_banked + sem_exposed + 1
    val rem1 = pool - 3
    all {
      holder_held > 0,
      holder_held' = holder_held - 1,
      if (sem_in_q_a and a_pc == 1) all {
        // Live A is head (needs 3)
        if (pool >= 3) all {
          a_pc' = 2, a_held' = 3, a_wakes' = a_wakes + 1, sem_in_q_a' = false,
          if (sem_in_q_b and rem1 >= 1) all {
            b_pc' = 2, b_held' = 1, b_wakes' = b_wakes + 1, sem_in_q_b' = false,
            sem_banked' = 0, sem_exposed' = rem1 - 1, sem_waitbit' = 0,
          } else if (sem_in_q_b) all {
            b_pc' = b_pc, b_held' = b_held, b_wakes' = b_wakes, sem_in_q_b' = true,
            sem_banked' = rem1, sem_exposed' = 0, sem_waitbit' = 1,
          } else all {
            b_pc' = b_pc, b_held' = b_held, b_wakes' = b_wakes, sem_in_q_b' = false,
            sem_banked' = 0, sem_exposed' = rem1, sem_waitbit' = 0,
          }
        } else all {
          // Not enough for A -> bank all permits, do NOT wake B!
          a_pc' = a_pc, a_held' = a_held, a_wakes' = a_wakes, sem_in_q_a' = true,
          b_pc' = b_pc, b_held' = b_held, b_wakes' = b_wakes, sem_in_q_b' = sem_in_q_b,
          sem_banked' = pool, sem_exposed' = 0, sem_waitbit' = 1,
        }
      } else if (sem_in_q_b and pool >= 1) all {
        // A already timed out (dead head popped) or not in queue -> wake B!
        a_pc' = a_pc, a_held' = a_held, a_wakes' = a_wakes, sem_in_q_a' = false,
        b_pc' = 2, b_held' = 1, b_wakes' = b_wakes + 1, sem_in_q_b' = false,
        sem_banked' = 0, sem_exposed' = pool - 1, sem_waitbit' = 0,
      } else all {
        a_pc' = a_pc, a_held' = a_held, a_wakes' = a_wakes, sem_in_q_a' = false,
        b_pc' = b_pc, b_held' = b_held, b_wakes' = b_wakes, sem_in_q_b' = sem_in_q_b,
        sem_banked' = 0, sem_exposed' = pool, sem_waitbit' = 0,
      },
      sh0' = sh0, sh1' = sh1, shutdown_done' = shutdown_done,
      ch_tail' = ch_tail, ch_head' = ch_head, ch_len_obs_ok' = ch_len_obs_ok,
    }
  }

  // ---- Sharded timer bank actions ----
  action sh0_init = all {
    not(shutdown_done), sh0 == 0,
    sh0' = 1,
    sh1' = sh1, shutdown_done' = shutdown_done,
    sem_exposed' = sem_exposed, sem_waitbit' = sem_waitbit, sem_banked' = sem_banked,
    holder_held' = holder_held, a_pc' = a_pc, a_held' = a_held, a_wakes' = a_wakes,
    b_pc' = b_pc, b_held' = b_held, b_wakes' = b_wakes,
    sem_in_q_a' = sem_in_q_a, sem_in_q_b' = sem_in_q_b,
    ch_tail' = ch_tail, ch_head' = ch_head, ch_len_obs_ok' = ch_len_obs_ok,
  }

  action sh1_init = all {
    not(shutdown_done), sh1 == 0,
    sh1' = 1,
    sh0' = sh0, shutdown_done' = shutdown_done,
    sem_exposed' = sem_exposed, sem_waitbit' = sem_waitbit, sem_banked' = sem_banked,
    holder_held' = holder_held, a_pc' = a_pc, a_held' = a_held, a_wakes' = a_wakes,
    b_pc' = b_pc, b_held' = b_held, b_wakes' = b_wakes,
    sem_in_q_a' = sem_in_q_a, sem_in_q_b' = sem_in_q_b,
    ch_tail' = ch_tail, ch_head' = ch_head, ch_len_obs_ok' = ch_len_obs_ok,
  }

  action sh_shutdown = all {
    not(shutdown_done),
    sh0' = if (sh0 == 1) 2 else sh0,
    sh1' = if (sh1 == 1) 2 else sh1,
    shutdown_done' = true,
    sem_exposed' = sem_exposed, sem_waitbit' = sem_waitbit, sem_banked' = sem_banked,
    holder_held' = holder_held, a_pc' = a_pc, a_held' = a_held, a_wakes' = a_wakes,
    b_pc' = b_pc, b_held' = b_held, b_wakes' = b_wakes,
    sem_in_q_a' = sem_in_q_a, sem_in_q_b' = sem_in_q_b,
    ch_tail' = ch_tail, ch_head' = ch_head, ch_len_obs_ok' = ch_len_obs_ok,
  }

  // ---- Channel len actions (cap = 4) ----
  action ch_push = {
    val d = (ch_tail + 1) - ch_head
    val clamped = if (d < 0) 0 else if (d > 4) 4 else d
    all {
      ch_tail - ch_head < 4,
      ch_tail' = ch_tail + 1,
      ch_head' = ch_head,
      ch_len_obs_ok' = (ch_len_obs_ok and clamped >= 0 and clamped <= 4),
      sem_exposed' = sem_exposed, sem_waitbit' = sem_waitbit, sem_banked' = sem_banked,
      holder_held' = holder_held, a_pc' = a_pc, a_held' = a_held, a_wakes' = a_wakes,
      b_pc' = b_pc, b_held' = b_held, b_wakes' = b_wakes,
      sem_in_q_a' = sem_in_q_a, sem_in_q_b' = sem_in_q_b,
      sh0' = sh0, sh1' = sh1, shutdown_done' = shutdown_done,
    }
  }

  action ch_pop = {
    val d = ch_tail - (ch_head + 1)
    val clamped = if (d < 0) 0 else if (d > 4) 4 else d
    all {
      ch_tail > ch_head,
      ch_tail' = ch_tail,
      ch_head' = ch_head + 1,
      ch_len_obs_ok' = (ch_len_obs_ok and clamped >= 0 and clamped <= 4),
      sem_exposed' = sem_exposed, sem_waitbit' = sem_waitbit, sem_banked' = sem_banked,
      holder_held' = holder_held, a_pc' = a_pc, a_held' = a_held, a_wakes' = a_wakes,
      b_pc' = b_pc, b_held' = b_held, b_wakes' = b_wakes,
      sem_in_q_a' = sem_in_q_a, sem_in_q_b' = sem_in_q_b,
      sh0' = sh0, sh1' = sh1, shutdown_done' = shutdown_done,
    }
  }

  action step = any {
    a_park, b_park, a_timer_fire, a_unlink_cascade, holder_release1,
    sh0_init, sh1_init, sh_shutdown,
    ch_push, ch_pop,
  }

  // ---- Safety Invariants ----
  // Exact permit conservation across exposed + banked + all holders = 4
  val inv_sem_conservation =
    sem_exposed + sem_banked + holder_held + a_held + b_held == 4

  // No double-wake on either A or B
  val inv_sem_no_double_wake =
    a_wakes <= 1 and b_wakes <= 1

  // If A finished timeout-unlink and B is still parked, banked must be < 1 (no missed cascade!)
  val inv_sem_no_missed_cascade =
    (a_pc == 4 and sem_in_q_b) implies (sem_banked < 1)

  // If no live waiters queued, waitbit == 0 and banked == 0
  val inv_sem_clean_empty_q =
    (not(sem_in_q_a) and not(sem_in_q_b)) implies (sem_waitbit == 0 and sem_banked == 0)

  // After sharded timer shutdown, no shard remains RUNNING(1)
  val inv_shards_clean_shutdown =
    shutdown_done implies (sh0 != 1 and sh1 != 1)

  val inv_ch_len_bounded = ch_len_obs_ok

  val inv_all =
    inv_sem_conservation and
    inv_sem_no_double_wake and
    inv_sem_no_missed_cascade and
    inv_sem_clean_empty_q and
    inv_shards_clean_shutdown and
    inv_ch_len_bounded

  // ---- Deterministic Scenarios ----
  // 1. Classic head-of-line timeout cascade: A(3) parks with banked=2, B(1) parks behind A,
  //    A times out & unlinks -> B immediately wakes with 1, exposed=1, waitbit=0!
  run test_sem_timeout_cascade_unblocks_b =
    init.then(a_park).then(b_park).then(a_timer_fire).then(a_unlink_cascade)
      .expect(a_pc == 4 and a_held == 0 and b_pc == 2 and b_held == 1 and sem_exposed == 1 and sem_waitbit == 0 and inv_all)

  // 2. Release 1 wakes A(3) first while B(1) stays parked with banked=0; second release wakes B!
  run test_sem_fifo_release_wakes_a_then_b =
    init.then(a_park).then(b_park).then(holder_release1).then(holder_release1)
      .expect(a_pc == 2 and a_held == 3 and b_pc == 2 and b_held == 1 and sem_exposed == 0 and sem_waitbit == 0 and inv_all)

  // 3. A times out BEFORE release1 -> release1 skips dead A and wakes B cleanly!
  run test_sem_dead_head_skipped_by_release =
    init.then(a_park).then(b_park).then(a_timer_fire).then(holder_release1)
      .expect(a_pc == 3 and a_held == 0 and b_pc == 2 and b_held == 1 and sem_exposed == 2 and inv_all)

  // 4. Sharded timer bank initializes lazily and shuts down every materialized shard
  run test_sharded_timer_lazy_shutdown =
    init.then(sh0_init).then(sh1_init).then(sh_shutdown)
      .expect(sh0 == 2 and sh1 == 2 and inv_all)

  // 5. Channel push/pop length clamping
  run test_ch_len_clamped =
    init.then(ch_push).then(ch_push).then(ch_pop)
      .expect(ch_tail - ch_head == 1 and inv_all)
}
