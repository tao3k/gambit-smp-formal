// -*- mode: quint -*-
// File: "fiber_p42_ratelimit_spinbar_ttas_smp.qnt"
// Formal SMP state-machine model for Program P42 (Stage M90 / Phase C143):
//   1. Generation-aware SMP spin barrier (zero-capture arrival + bail-to-park
//      gen re-check + exact participant conservation + timed-wait refund).
//   2. Unboxed token-bucket rate limiter (bounded [0, burst] token conservation).
//   3. TTAS idle micro-spin for fiber-mutex (0->1 only) & writer-fair fiber-rwlock
//      (reader spin blocked when has_waiters==1; writer spin 0->1 only).

module fiber_p42_ratelimit_spinbar_ttas_smp {

  // =========================================================================
  // 1. Generation-Aware SMP Spin Barrier (parties = 3)
  // =========================================================================
  pure val PARTIES: int = 3
  // Per-party state: 0 = IDLE, 1 = SPINNING, 2 = PARKED_WAITQ, 3 = PARKED_TIMEDQ
  var b_gen: int
  var b_rem: int
  var b_p0_st: int
  var b_p0_gen: int
  var b_p1_st: int
  var b_p1_gen: int
  var b_p2_st: int
  var b_p2_gen: int
  var b_stale_park_err: bool

  // =========================================================================
  // 2. Token-Bucket Rate Limiter (integer scaled tokens: burst=10, rate=3)
  // =========================================================================
  pure val RL_BURST: int = 10
  var rl_tokens: int

  // =========================================================================
  // 3. TTAS Mutex & Writer-Fair RWLock
  // =========================================================================
  var mtx_owners: int       // 0 or 1
  var mtx_waiters: int      // >= 0
  var rw_readers: int       // >= 0
  var rw_writer: int        // 0 or 1
  var rw_has_waiters: bool
  var rw_fairness_err: bool

  action init = all {
    b_gen' = 0,
    b_rem' = PARTIES,
    b_p0_st' = 0, b_p0_gen' = 0,
    b_p1_st' = 0, b_p1_gen' = 0,
    b_p2_st' = 0, b_p2_gen' = 0,
    b_stale_park_err' = false,
    rl_tokens' = RL_BURST,
    mtx_owners' = 0,
    mtx_waiters' = 0,
    rw_readers' = 0,
    rw_writer' = 0,
    rw_has_waiters' = false,
    rw_fairness_err' = false,
  }

  // --- Barrier Party 0 arrive (spin fast path or leader completion) ---
  action bar_p0_arrive = all {
    b_p0_st == 0,
    if (b_rem == 1) all {
      // Leader completes generation: resets rem=PARTIES, bumps gen, wakes all parked
      b_gen' = b_gen + 1,
      b_rem' = PARTIES,
      b_p0_st' = 0, b_p0_gen' = b_gen + 1,
      b_p1_st' = if (b_p1_st == 2 or b_p1_st == 3) 0 else b_p1_st, b_p1_gen' = b_p1_gen,
      b_p2_st' = if (b_p2_st == 2 or b_p2_st == 3) 0 else b_p2_st, b_p2_gen' = b_p2_gen,
    } else all {
      b_gen' = b_gen,
      b_rem' = b_rem - 1,
      b_p0_st' = 1, b_p0_gen' = b_gen,
      b_p1_st' = b_p1_st, b_p1_gen' = b_p1_gen,
      b_p2_st' = b_p2_st, b_p2_gen' = b_p2_gen,
    },
    b_stale_park_err' = b_stale_park_err,
    rl_tokens' = rl_tokens, mtx_owners' = mtx_owners, mtx_waiters' = mtx_waiters,
    rw_readers' = rw_readers, rw_writer' = rw_writer, rw_has_waiters' = rw_has_waiters,
    rw_fairness_err' = rw_fairness_err,
  }

  // Party 0 observes gen != my_gen while spinning (zero-park exit!)
  action bar_p0_spin_done = all {
    b_p0_st == 1,
    b_gen != b_p0_gen,
    b_p0_st' = 0, b_p0_gen' = b_gen,
    b_gen' = b_gen, b_rem' = b_rem,
    b_p1_st' = b_p1_st, b_p1_gen' = b_p1_gen,
    b_p2_st' = b_p2_st, b_p2_gen' = b_p2_gen,
    b_stale_park_err' = b_stale_park_err,
    rl_tokens' = rl_tokens, mtx_owners' = mtx_owners, mtx_waiters' = mtx_waiters,
    rw_readers' = rw_readers, rw_writer' = rw_writer, rw_has_waiters' = rw_has_waiters,
    rw_fairness_err' = rw_fairness_err,
  }

  // Party 0 spin expires -> bail to park under bar.lock (checks gen == my_gen, NO double dec!)
  action bar_p0_bail_park = all {
    b_p0_st == 1,
    if (b_gen != b_p0_gen) all {
      b_p0_st' = 0, b_p0_gen' = b_gen,
      b_stale_park_err' = b_stale_park_err,
    } else all {
      b_p0_st' = 2, b_p0_gen' = b_p0_gen,
      b_stale_park_err' = b_stale_park_err,
    },
    b_gen' = b_gen, b_rem' = b_rem,
    b_p1_st' = b_p1_st, b_p1_gen' = b_p1_gen,
    b_p2_st' = b_p2_st, b_p2_gen' = b_p2_gen,
    rl_tokens' = rl_tokens, mtx_owners' = mtx_owners, mtx_waiters' = mtx_waiters,
    rw_readers' = rw_readers, rw_writer' = rw_writer, rw_has_waiters' = rw_has_waiters,
    rw_fairness_err' = rw_fairness_err,
  }

  // Party 1 arrive (spin fast path or leader completion)
  action bar_p1_arrive = all {
    b_p1_st == 0,
    if (b_rem == 1) all {
      b_gen' = b_gen + 1,
      b_rem' = PARTIES,
      b_p1_st' = 0, b_p1_gen' = b_gen + 1,
      b_p0_st' = if (b_p0_st == 2 or b_p0_st == 3) 0 else b_p0_st, b_p0_gen' = b_p0_gen,
      b_p2_st' = if (b_p2_st == 2 or b_p2_st == 3) 0 else b_p2_st, b_p2_gen' = b_p2_gen,
    } else all {
      b_gen' = b_gen,
      b_rem' = b_rem - 1,
      b_p1_st' = 1, b_p1_gen' = b_gen,
      b_p0_st' = b_p0_st, b_p0_gen' = b_p0_gen,
      b_p2_st' = b_p2_st, b_p2_gen' = b_p2_gen,
    },
    b_stale_park_err' = b_stale_park_err,
    rl_tokens' = rl_tokens, mtx_owners' = mtx_owners, mtx_waiters' = mtx_waiters,
    rw_readers' = rw_readers, rw_writer' = rw_writer, rw_has_waiters' = rw_has_waiters,
    rw_fairness_err' = rw_fairness_err,
  }

  action bar_p1_spin_done = all {
    b_p1_st == 1,
    b_gen != b_p1_gen,
    b_p1_st' = 0, b_p1_gen' = b_gen,
    b_gen' = b_gen, b_rem' = b_rem,
    b_p0_st' = b_p0_st, b_p0_gen' = b_p0_gen,
    b_p2_st' = b_p2_st, b_p2_gen' = b_p2_gen,
    b_stale_park_err' = b_stale_park_err,
    rl_tokens' = rl_tokens, mtx_owners' = mtx_owners, mtx_waiters' = mtx_waiters,
    rw_readers' = rw_readers, rw_writer' = rw_writer, rw_has_waiters' = rw_has_waiters,
    rw_fairness_err' = rw_fairness_err,
  }

  action bar_p1_bail_park = all {
    b_p1_st == 1,
    if (b_gen != b_p1_gen) all {
      b_p1_st' = 0, b_p1_gen' = b_gen,
    } else all {
      b_p1_st' = 2, b_p1_gen' = b_p1_gen,
    },
    b_gen' = b_gen, b_rem' = b_rem,
    b_p0_st' = b_p0_st, b_p0_gen' = b_p0_gen,
    b_p2_st' = b_p2_st, b_p2_gen' = b_p2_gen,
    b_stale_park_err' = b_stale_park_err,
    rl_tokens' = rl_tokens, mtx_owners' = mtx_owners, mtx_waiters' = mtx_waiters,
    rw_readers' = rw_readers, rw_writer' = rw_writer, rw_has_waiters' = rw_has_waiters,
    rw_fairness_err' = rw_fairness_err,
  }

  // Party 2 arrives timed (or completes as leader) & can time out refunding b_rem
  action bar_p2_arrive_timed = all {
    b_p2_st == 0,
    if (b_rem == 1) all {
      b_gen' = b_gen + 1,
      b_rem' = PARTIES,
      b_p2_st' = 0, b_p2_gen' = b_gen + 1,
      b_p0_st' = if (b_p0_st == 2 or b_p0_st == 3) 0 else b_p0_st, b_p0_gen' = b_p0_gen,
      b_p1_st' = if (b_p1_st == 2 or b_p1_st == 3) 0 else b_p1_st, b_p1_gen' = b_p1_gen,
    } else all {
      b_gen' = b_gen,
      b_rem' = b_rem - 1,
      b_p2_st' = 3, b_p2_gen' = b_gen,
      b_p0_st' = b_p0_st, b_p0_gen' = b_p0_gen,
      b_p1_st' = b_p1_st, b_p1_gen' = b_p1_gen,
    },
    b_stale_park_err' = b_stale_park_err,
    rl_tokens' = rl_tokens, mtx_owners' = mtx_owners, mtx_waiters' = mtx_waiters,
    rw_readers' = rw_readers, rw_writer' = rw_writer, rw_has_waiters' = rw_has_waiters,
    rw_fairness_err' = rw_fairness_err,
  }

  action bar_p2_timeout_refund = all {
    b_p2_st == 3,
    b_p2_gen == b_gen,
    b_rem' = b_rem + 1,
    b_p2_st' = 0, b_p2_gen' = b_gen,
    b_gen' = b_gen,
    b_p0_st' = b_p0_st, b_p0_gen' = b_p0_gen,
    b_p1_st' = b_p1_st, b_p1_gen' = b_p1_gen,
    b_stale_park_err' = b_stale_park_err,
    rl_tokens' = rl_tokens, mtx_owners' = mtx_owners, mtx_waiters' = mtx_waiters,
    rw_readers' = rw_readers, rw_writer' = rw_writer, rw_has_waiters' = rw_has_waiters,
    rw_fairness_err' = rw_fairness_err,
  }

  // --- Rate limiter refill & try-acquire ---
  action rl_refill_and_try = all {
    nondet dt = oneOf(Set(0, 1, 2, 5))
    nondet req = oneOf(Set(1, 3, 6))
    val avail = if (rl_tokens + dt * 3 > RL_BURST) RL_BURST else rl_tokens + dt * 3
    all {
      rl_tokens' = if (avail >= req) avail - req else avail,
      b_gen' = b_gen, b_rem' = b_rem,
      b_p0_st' = b_p0_st, b_p0_gen' = b_p0_gen,
      b_p1_st' = b_p1_st, b_p1_gen' = b_p1_gen,
      b_p2_st' = b_p2_st, b_p2_gen' = b_p2_gen,
      b_stale_park_err' = b_stale_park_err,
      mtx_owners' = mtx_owners, mtx_waiters' = mtx_waiters,
      rw_readers' = rw_readers, rw_writer' = rw_writer, rw_has_waiters' = rw_has_waiters,
      rw_fairness_err' = rw_fairness_err,
    }
  }

  // --- Mutex TTAS spin acquire (only from 0) & release ---
  action mtx_ttas_acquire = all {
    mtx_owners == 0,
    mtx_waiters == 0,
    mtx_owners' = 1,
    mtx_waiters' = mtx_waiters,
    b_gen' = b_gen, b_rem' = b_rem,
    b_p0_st' = b_p0_st, b_p0_gen' = b_p0_gen,
    b_p1_st' = b_p1_st, b_p1_gen' = b_p1_gen,
    b_p2_st' = b_p2_st, b_p2_gen' = b_p2_gen,
    b_stale_park_err' = b_stale_park_err,
    rl_tokens' = rl_tokens,
    rw_readers' = rw_readers, rw_writer' = rw_writer, rw_has_waiters' = rw_has_waiters,
    rw_fairness_err' = rw_fairness_err,
  }

  action mtx_release = all {
    mtx_owners == 1,
    mtx_owners' = 0,
    mtx_waiters' = mtx_waiters,
    b_gen' = b_gen, b_rem' = b_rem,
    b_p0_st' = b_p0_st, b_p0_gen' = b_p0_gen,
    b_p1_st' = b_p1_st, b_p1_gen' = b_p1_gen,
    b_p2_st' = b_p2_st, b_p2_gen' = b_p2_gen,
    b_stale_park_err' = b_stale_park_err,
    rl_tokens' = rl_tokens,
    rw_readers' = rw_readers, rw_writer' = rw_writer, rw_has_waiters' = rw_has_waiters,
    rw_fairness_err' = rw_fairness_err,
  }

  // --- RWLock TTAS reader/writer spin acquire & release ---
  action rw_reader_ttas = all {
    rw_writer == 0,
    not(rw_has_waiters),
    rw_readers < 4,
    rw_readers' = rw_readers + 1,
    rw_fairness_err' = (rw_fairness_err or rw_has_waiters),
    rw_writer' = rw_writer, rw_has_waiters' = rw_has_waiters,
    b_gen' = b_gen, b_rem' = b_rem,
    b_p0_st' = b_p0_st, b_p0_gen' = b_p0_gen,
    b_p1_st' = b_p1_st, b_p1_gen' = b_p1_gen,
    b_p2_st' = b_p2_st, b_p2_gen' = b_p2_gen,
    b_stale_park_err' = b_stale_park_err,
    rl_tokens' = rl_tokens, mtx_owners' = mtx_owners, mtx_waiters' = mtx_waiters,
  }

  action rw_reader_release = all {
    rw_readers > 0,
    rw_readers' = rw_readers - 1,
    rw_writer' = rw_writer, rw_has_waiters' = rw_has_waiters,
    rw_fairness_err' = rw_fairness_err,
    b_gen' = b_gen, b_rem' = b_rem,
    b_p0_st' = b_p0_st, b_p0_gen' = b_p0_gen,
    b_p1_st' = b_p1_st, b_p1_gen' = b_p1_gen,
    b_p2_st' = b_p2_st, b_p2_gen' = b_p2_gen,
    b_stale_park_err' = b_stale_park_err,
    rl_tokens' = rl_tokens, mtx_owners' = mtx_owners, mtx_waiters' = mtx_waiters,
  }

  action rw_writer_ttas = all {
    rw_writer == 0,
    rw_readers == 0,
    not(rw_has_waiters),
    rw_writer' = 1,
    rw_readers' = rw_readers, rw_has_waiters' = rw_has_waiters,
    rw_fairness_err' = rw_fairness_err,
    b_gen' = b_gen, b_rem' = b_rem,
    b_p0_st' = b_p0_st, b_p0_gen' = b_p0_gen,
    b_p1_st' = b_p1_st, b_p1_gen' = b_p1_gen,
    b_p2_st' = b_p2_st, b_p2_gen' = b_p2_gen,
    b_stale_park_err' = b_stale_park_err,
    rl_tokens' = rl_tokens, mtx_owners' = mtx_owners, mtx_waiters' = mtx_waiters,
  }

  action rw_writer_release = all {
    rw_writer == 1,
    rw_writer' = 0,
    rw_readers' = rw_readers, rw_has_waiters' = false,
    rw_fairness_err' = rw_fairness_err,
    b_gen' = b_gen, b_rem' = b_rem,
    b_p0_st' = b_p0_st, b_p0_gen' = b_p0_gen,
    b_p1_st' = b_p1_st, b_p1_gen' = b_p1_gen,
    b_p2_st' = b_p2_st, b_p2_gen' = b_p2_gen,
    b_stale_park_err' = b_stale_park_err,
    rl_tokens' = rl_tokens, mtx_owners' = mtx_owners, mtx_waiters' = mtx_waiters,
  }

  action rw_writer_mark_waiting = all {
    rw_readers > 0 or rw_writer == 1,
    not(rw_has_waiters),
    rw_has_waiters' = true,
    rw_readers' = rw_readers, rw_writer' = rw_writer, rw_fairness_err' = rw_fairness_err,
    b_gen' = b_gen, b_rem' = b_rem,
    b_p0_st' = b_p0_st, b_p0_gen' = b_p0_gen,
    b_p1_st' = b_p1_st, b_p1_gen' = b_p1_gen,
    b_p2_st' = b_p2_st, b_p2_gen' = b_p2_gen,
    b_stale_park_err' = b_stale_park_err,
    rl_tokens' = rl_tokens, mtx_owners' = mtx_owners, mtx_waiters' = mtx_waiters,
  }

  action step = any {
    bar_p0_arrive,
    bar_p0_spin_done,
    bar_p0_bail_park,
    bar_p1_arrive,
    bar_p1_spin_done,
    bar_p1_bail_park,
    bar_p2_arrive_timed,
    bar_p2_timeout_refund,
    rl_refill_and_try,
    mtx_ttas_acquire,
    mtx_release,
    rw_reader_ttas,
    rw_reader_release,
    rw_writer_ttas,
    rw_writer_release,
    rw_writer_mark_waiting,
  }

  // --- Invariants ---
  val in_cur_gen =
    (if (b_p0_st != 0 and b_p0_gen == b_gen) 1 else 0) +
    (if (b_p1_st != 0 and b_p1_gen == b_gen) 1 else 0) +
    (if (b_p2_st != 0 and b_p2_gen == b_gen) 1 else 0)

  val inv_bar_conservation = (b_rem + in_cur_gen == PARTIES) and (b_rem >= 1) and (b_rem <= PARTIES)
  val inv_bar_no_stale_park =
    not(b_stale_park_err) and
    ((b_p0_st == 2 or b_p0_st == 3) implies b_p0_gen == b_gen) and
    ((b_p1_st == 2 or b_p1_st == 3) implies b_p1_gen == b_gen) and
    ((b_p2_st == 2 or b_p2_st == 3) implies b_p2_gen == b_gen)
  val inv_rl_bounded = (rl_tokens >= 0) and (rl_tokens <= RL_BURST)
  val inv_mtx_excl = (mtx_owners == 0 or mtx_owners == 1)
  val inv_rw_excl = (rw_writer == 0 or rw_readers == 0) and not(rw_fairness_err)

  val inv_all = and {
    inv_bar_conservation,
    inv_bar_no_stale_park,
    inv_rl_bounded,
    inv_mtx_excl,
    inv_rw_excl,
  }
}
