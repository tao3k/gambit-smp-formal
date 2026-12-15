// Stage M33 (Phase C86) Formal Model:
//   1. FIFO Multi-Permit Waiter-Bit `fiber-semaphore` with Banked Permits:
//      - `perm_word = (avail << 1) | has_waiters`.
//      - When waiters are queued (has_waiters == 1), `avail == 0` in `perm_word`
//        and ungranted permits accumulate in `banked` under `sem.lock` so
//        large-permit waiters are NEVER starved by small-permit fast-path cutters.
//      - Exact permit conservation: `avail + banked + held == total_permits`.
//   2. Direct Single-Waiter `fiber-cancel-token`:
//      - Single waiter parks directly in `waiter_fk` with zero channel allocation;
//        cascade cancel wakes both `waiter_fk` and lazily materialized `done_ch`.
//   3. Leader Zero-Capture `fiber-barrier`:
//      - Exact single-leader election per generation (`leaders == gen`), zero lost wakeups.

module fiber_multipermit_sem_cancel_barrier_smp {
  // === Subsystem 1: FIFO Multi-Permit Semaphore ===
  // Total permits = 4. Two waiters: W0 needs 3, W1 needs 1.
  val TOTAL_PERMS = 4
  var sem_avail: int       // exposed in perm_word >> 1 (0 while waiters queued!)
  var sem_has_wait: bool   // bit 0 of perm_word
  var sem_banked: int      // banked permits under sem.lock while waiters queued
  var sem_held: int        // permits currently held by callers
  var sem_w0_state: int    // 0=idle, 1=parked(head, need=3), 2=holding(3)
  var sem_w1_state: int    // 0=idle, 1=parked(tail, need=1), 2=holding(1)

  // === Subsystem 2: Direct Single-Waiter fiber-cancel-token ===
  var tok_cancelled: bool
  var tok_waiter_fk: bool
  var tok_done_ch: bool
  var tok_ch_closed: bool
  var tok_w0_done: bool
  var tok_w1_done: bool

  // === Subsystem 3: Leader Zero-Capture 2-Party Barrier ===
  var bar_rem: int         // 2 -> 1 -> 2
  var bar_gen: int
  var bar_parked: int
  var bar_leaders: int

  action init = all {
    sem_avail' = 4,
    sem_has_wait' = false,
    sem_banked' = 0,
    sem_held' = 0,
    sem_w0_state' = 0,
    sem_w1_state' = 0,
    tok_cancelled' = false,
    tok_waiter_fk' = false,
    tok_done_ch' = false,
    tok_ch_closed' = false,
    tok_w0_done' = false,
    tok_w1_done' = false,
    bar_rem' = 2,
    bar_gen' = 0,
    bar_parked' = 0,
    bar_leaders' = 0,
  }

  // --- Subsystem 1 actions (Multi-Permit Semaphore) ---
  // Fast-path small acquire (1 permit): succeeds ONLY if not(sem_has_wait) and sem_avail >= 1
  action sem_fast_acq1 = all {
    not(sem_has_wait),
    sem_avail >= 1,
    sem_avail' = sem_avail - 1,
    sem_has_wait' = false,
    sem_banked' = 0,
    sem_held' = sem_held + 1,
    sem_w0_state' = sem_w0_state,
    sem_w1_state' = sem_w1_state,
    tok_cancelled' = tok_cancelled, tok_waiter_fk' = tok_waiter_fk,
    tok_done_ch' = tok_done_ch, tok_ch_closed' = tok_ch_closed,
    tok_w0_done' = tok_w0_done, tok_w1_done' = tok_w1_done,
    bar_rem' = bar_rem, bar_gen' = bar_gen, bar_parked' = bar_parked, bar_leaders' = bar_leaders,
  }

  // W0 attempts to acquire 3 permits (parks at head if avail < 3, banking any existing avail!)
  action sem_w0_acq3 = all {
    sem_w0_state == 0,
    if (not(sem_has_wait) and sem_avail >= 3) all {
      sem_avail' = sem_avail - 3,
      sem_has_wait' = false,
      sem_banked' = 0,
      sem_held' = sem_held + 3,
      sem_w0_state' = 2,
    } else all {
      // Under sem.lock: bank current avail into sem_banked and set perm_word = 1 (avail=0, wait=1)
      sem_avail' = 0,
      sem_has_wait' = true,
      sem_banked' = sem_banked + sem_avail,
      sem_held' = sem_held,
      sem_w0_state' = 1,
    },
    sem_w1_state' = sem_w1_state,
    tok_cancelled' = tok_cancelled, tok_waiter_fk' = tok_waiter_fk,
    tok_done_ch' = tok_done_ch, tok_ch_closed' = tok_ch_closed,
    tok_w0_done' = tok_w0_done, tok_w1_done' = tok_w1_done,
    bar_rem' = bar_rem, bar_gen' = bar_gen, bar_parked' = bar_parked, bar_leaders' = bar_leaders,
  }

  // W1 attempts to acquire 1 permit (parks behind W0 if W0 is parked, NEVER cuts ahead!)
  action sem_w1_acq1 = all {
    sem_w1_state == 0,
    if (not(sem_has_wait) and sem_avail >= 1) all {
      sem_avail' = sem_avail - 1,
      sem_has_wait' = false,
      sem_banked' = 0,
      sem_held' = sem_held + 1,
      sem_w1_state' = 2,
    } else all {
      sem_avail' = 0,
      sem_has_wait' = true,
      sem_banked' = sem_banked + sem_avail,
      sem_held' = sem_held,
      sem_w1_state' = 1,
    },
    sem_w0_state' = sem_w0_state,
    tok_cancelled' = tok_cancelled, tok_waiter_fk' = tok_waiter_fk,
    tok_done_ch' = tok_done_ch, tok_ch_closed' = tok_ch_closed,
    tok_w0_done' = tok_w0_done, tok_w1_done' = tok_w1_done,
    bar_rem' = bar_rem, bar_gen' = bar_gen, bar_parked' = bar_parked, bar_leaders' = bar_leaders,
  }

  // Release 1 held permit (not from W0/W1 holding) or release W0/W1
  action sem_release1 = all {
    sem_held >= 1,
    // Keep W0/W1 accounting consistent: only release free held permits not owned by W0/W1
    sem_held > (if (sem_w0_state == 2) 3 else 0) + (if (sem_w1_state == 2) 1 else 0),
    if (not(sem_has_wait)) all {
      sem_avail' = sem_avail + 1,
      sem_has_wait' = false,
      sem_banked' = 0,
      sem_held' = sem_held - 1,
      sem_w0_state' = sem_w0_state,
      sem_w1_state' = sem_w1_state,
    } else (
      val pool = sem_banked + sem_avail + 1
      if (sem_w0_state == 1 and pool >= 3) (
        val rem1 = pool - 3
        if (sem_w1_state == 1 and rem1 >= 1) all {
          // Wake BOTH W0(3) and W1(1), queue now empty -> flush leftover to avail
          sem_w0_state' = 2,
          sem_w1_state' = 2,
          sem_held' = sem_held - 1 + 3 + 1,
          sem_avail' = rem1 - 1,
          sem_banked' = 0,
          sem_has_wait' = false,
        } else if (sem_w1_state == 1) all {
          // Wake W0(3), W1(1) stays parked with banked = rem1 (== 0)
          sem_w0_state' = 2,
          sem_w1_state' = 1,
          sem_held' = sem_held - 1 + 3,
          sem_avail' = 0,
          sem_banked' = rem1,
          sem_has_wait' = true,
        } else all {
          // Wake W0(3), queue now empty -> flush rem1 to avail
          sem_w0_state' = 2,
          sem_w1_state' = sem_w1_state,
          sem_held' = sem_held - 1 + 3,
          sem_avail' = rem1,
          sem_banked' = 0,
          sem_has_wait' = false,
        }
      ) else if (sem_w0_state != 1 and sem_w1_state == 1 and pool >= 1) all {
        sem_w0_state' = sem_w0_state,
        sem_w1_state' = 2,
        sem_held' = sem_held - 1 + 1,
        sem_avail' = pool - 1,
        sem_banked' = 0,
        sem_has_wait' = false,
      } else all {
        // Not enough permits for head waiter yet -> bank them!
        sem_w0_state' = sem_w0_state,
        sem_w1_state' = sem_w1_state,
        sem_held' = sem_held - 1,
        sem_avail' = 0,
        sem_banked' = pool,
        sem_has_wait' = true,
      }
    ),
    tok_cancelled' = tok_cancelled, tok_waiter_fk' = tok_waiter_fk,
    tok_done_ch' = tok_done_ch, tok_ch_closed' = tok_ch_closed,
    tok_w0_done' = tok_w0_done, tok_w1_done' = tok_w1_done,
    bar_rem' = bar_rem, bar_gen' = bar_gen, bar_parked' = bar_parked, bar_leaders' = bar_leaders,
  }

  // --- Subsystem 2 actions (Direct Single-Waiter fiber-cancel-token) ---
  action tok_wait0 = all {
    not(tok_w0_done),
    not(tok_waiter_fk),
    if (tok_cancelled) all {
      tok_w0_done' = true,
      tok_waiter_fk' = false,
      tok_done_ch' = tok_done_ch,
      tok_ch_closed' = tok_ch_closed,
    } else if (not(tok_done_ch)) all {
      tok_w0_done' = false,
      tok_waiter_fk' = true,
      tok_done_ch' = false,
      tok_ch_closed' = false,
    } else all {
      tok_w0_done' = tok_ch_closed,
      tok_waiter_fk' = false,
      tok_done_ch' = true,
      tok_ch_closed' = tok_ch_closed,
    },
    tok_cancelled' = tok_cancelled, tok_w1_done' = tok_w1_done,
    sem_avail' = sem_avail, sem_has_wait' = sem_has_wait, sem_banked' = sem_banked,
    sem_held' = sem_held, sem_w0_state' = sem_w0_state, sem_w1_state' = sem_w1_state,
    bar_rem' = bar_rem, bar_gen' = bar_gen, bar_parked' = bar_parked, bar_leaders' = bar_leaders,
  }

  action tok_wait1_channel = all {
    not(tok_w1_done),
    if (tok_cancelled) all {
      tok_done_ch' = true,
      tok_ch_closed' = true,
      tok_w1_done' = true,
    } else all {
      tok_done_ch' = true,
      tok_ch_closed' = tok_ch_closed,
      tok_w1_done' = false,
    },
    tok_cancelled' = tok_cancelled, tok_waiter_fk' = tok_waiter_fk, tok_w0_done' = tok_w0_done,
    sem_avail' = sem_avail, sem_has_wait' = sem_has_wait, sem_banked' = sem_banked,
    sem_held' = sem_held, sem_w0_state' = sem_w0_state, sem_w1_state' = sem_w1_state,
    bar_rem' = bar_rem, bar_gen' = bar_gen, bar_parked' = bar_parked, bar_leaders' = bar_leaders,
  }

  action tok_cancel = all {
    not(tok_cancelled),
    tok_cancelled' = true,
    tok_waiter_fk' = false,
    tok_done_ch' = tok_done_ch,
    tok_ch_closed' = tok_done_ch,
    tok_w0_done' = if (tok_waiter_fk or tok_done_ch) true else tok_w0_done,
    tok_w1_done' = if (tok_done_ch) true else tok_w1_done,
    sem_avail' = sem_avail, sem_has_wait' = sem_has_wait, sem_banked' = sem_banked,
    sem_held' = sem_held, sem_w0_state' = sem_w0_state, sem_w1_state' = sem_w1_state,
    bar_rem' = bar_rem, bar_gen' = bar_gen, bar_parked' = bar_parked, bar_leaders' = bar_leaders,
  }

  // --- Subsystem 3 actions (2-Party Leader Fast-Path Barrier) ---
  action bar_arrive = all {
    bar_gen < 4,
    if (bar_rem == 1) all {
      // Leader fast path: skips continuation capture, resets rem=2, advances gen, wakes parked
      bar_rem' = 2,
      bar_gen' = bar_gen + 1,
      bar_parked' = 0,
      bar_leaders' = bar_leaders + 1,
    } else all {
      bar_rem' = bar_rem - 1,
      bar_gen' = bar_gen,
      bar_parked' = bar_parked + 1,
      bar_leaders' = bar_leaders,
    },
    sem_avail' = sem_avail, sem_has_wait' = sem_has_wait, sem_banked' = sem_banked,
    sem_held' = sem_held, sem_w0_state' = sem_w0_state, sem_w1_state' = sem_w1_state,
    tok_cancelled' = tok_cancelled, tok_waiter_fk' = tok_waiter_fk,
    tok_done_ch' = tok_done_ch, tok_ch_closed' = tok_ch_closed,
    tok_w0_done' = tok_w0_done, tok_w1_done' = tok_w1_done,
  }

  action step = any {
    sem_fast_acq1,
    sem_w0_acq3,
    sem_w1_acq1,
    sem_release1,
    tok_wait0,
    tok_wait1_channel,
    tok_cancel,
    bar_arrive,
  }

  // === Safety Invariants ===
  val inv_sem_exact_conservation =
    (sem_avail >= 0 and sem_banked >= 0 and sem_held >= 0)
    and (sem_avail + sem_banked + sem_held == TOTAL_PERMS)
    and (sem_has_wait implies sem_avail == 0)
    and (not(sem_has_wait) implies (sem_banked == 0 and sem_w0_state != 1 and sem_w1_state != 1))

  val inv_tok_clean =
    (tok_cancelled implies (not(tok_waiter_fk) and (tok_done_ch implies tok_ch_closed)))
    and (tok_ch_closed implies tok_cancelled)

  val inv_bar_exact_leader =
    (bar_leaders == bar_gen)
    and (bar_rem + bar_parked == 2)

  val inv_all = inv_sem_exact_conservation and inv_tok_clean and inv_bar_exact_leader

  // === Deterministic Tests ===
  run test_sem_fifo_no_starvation_large_waiter =
    init.then(sem_fast_acq1).then(sem_fast_acq1) // avail=2, held=2
        .then(sem_w0_acq3)                       // parks W0(need=3), banks 2 -> avail=0, banked=2, has_wait=true
        .expect(sem_w0_state == 1 and sem_banked == 2 and sem_avail == 0 and sem_has_wait)
        .then(sem_w1_acq1)                       // parks W1(need=1) behind W0 (cannot cut ahead!)
        .expect(sem_w1_state == 1 and sem_banked == 2)
        .then(sem_release1)                      // pool=3 -> wakes W0(3)! W1 still waits (banked=0)
        .expect(sem_w0_state == 2 and sem_w1_state == 1 and sem_banked == 0)
        .then(sem_release1)                      // pool=1 -> wakes W1(1)! queue empty!
        .expect(sem_w1_state == 2 and not(sem_has_wait) and inv_all)

  run test_sem_uncontended_multi_acquire =
    init.then(sem_w0_acq3)
        .expect(sem_w0_state == 2 and sem_avail == 1 and sem_held == 3 and inv_all)

  run test_tok_single_waiter_zero_channel =
    init.then(tok_wait0)
        .expect(tok_waiter_fk and not(tok_done_ch))
        .then(tok_cancel)
        .expect(tok_cancelled and tok_w0_done and not(tok_done_ch))
        .then(tok_wait1_channel)
        .expect(tok_done_ch and tok_ch_closed and tok_w1_done and inv_all)

  run test_tok_multi_waiter_broadcast =
    init.then(tok_wait0).then(tok_wait1_channel)
        .then(tok_cancel)
        .expect(tok_w0_done and tok_w1_done and tok_ch_closed and inv_all)

  run test_bar_multi_gen_leader_fastpath =
    init.then(bar_arrive).expect(bar_rem == 1 and bar_parked == 1)
        .then(bar_arrive).expect(bar_rem == 2 and bar_gen == 1 and bar_leaders == 1)
        .then(bar_arrive).then(bar_arrive)
        .expect(bar_gen == 2 and bar_leaders == 2 and inv_all)
}
