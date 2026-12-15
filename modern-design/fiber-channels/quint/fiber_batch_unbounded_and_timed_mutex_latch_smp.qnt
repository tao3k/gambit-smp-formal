// Stage M38 (Phase C91) — Quint Formal Model
// Models:
//   1. Batched lock-free unbounded channel: amortized len CAS(s -> s + 4*k),
//      batch dequeue sub(4*m), in-flight close safety & last-drain broadcast.
//   2. Timed wait-bit fiber-mutex: single-word locked in {0,1,3}, 5-state timed
//      entry A + live follower B, unlock skip-dead handoff & ownership conservation.
//   3. Direct zero-channel timed cancel-token / latch: 5-state waiter-fk + cleanup.

module fiber_batch_unbounded_and_timed_mutex_latch_smp {

  // ---- Part 1: Batched Unbounded Channel ----
  var uch_len: int        // admitted - received (encoded as state >> 2)
  var uch_q_len: int      // materialized items in lf-queue
  var uch_closed: bool
  var uch_admitted: int
  var uch_received: int
  var uch_prod_pc: int    // 0=idle, 1=admitted(k=2), 2=enqueued
  var uch_r2_parked: bool // second receiver parked while closed & in-flight
  var uch_r2_woken: bool

  // ---- Part 2: Timed Wait-Bit Mutex ----
  // mtx_locked: 0=FREE, 1=LOCKED, 3=LOCKED|WAITERS
  var mtx_locked: int
  var mtx_owner: int      // 0=NONE, 1=HOLDER, 2=WAITER_A, 3=WAITER_B
  var mtx_q_a: bool       // timed entry A present in wait-q
  var mtx_q_b: bool       // untimed waiter B present in wait-q
  var mtx_a_est: int      // 1=PARKED, 2=WOKEN(OWNED), 4=TIMED_OUT
  var mtx_a_wakes: int
  var mtx_b_woken: bool
  var mtx_holder_done: bool

  // ---- Part 3: Direct Zero-Channel Timed Latch/CancelToken ----
  var l_done: bool
  var l_waiter: int       // 0=NONE, 1=ENTRY_A, 2=WAITER_B
  var l_a_est: int        // 0=NONE, 1=PARKED, 2=WOKEN, 4=TIMED_OUT
  var l_a_wakes: int
  var l_a_cleaned: bool
  var l_b_direct: bool

  action init = all {
    uch_len' = 0, uch_q_len' = 0, uch_closed' = false,
    uch_admitted' = 0, uch_received' = 0, uch_prod_pc' = 0,
    uch_r2_parked' = false, uch_r2_woken' = false,

    mtx_locked' = 3, mtx_owner' = 1,
    mtx_q_a' = true, mtx_q_b' = true,
    mtx_a_est' = 1, mtx_a_wakes' = 0, mtx_b_woken' = false,
    mtx_holder_done' = false,

    l_done' = false, l_waiter' = 0, l_a_est' = 0,
    l_a_wakes' = 0, l_a_cleaned' = false, l_b_direct' = false,
  }

  // ---- Part 1 Actions: Batched Unbounded Channel ----
  action uch_send_batch_admit = all {
    uch_prod_pc == 0,
    not(uch_closed),
    uch_len' = uch_len + 2,
    uch_admitted' = uch_admitted + 2,
    uch_prod_pc' = 1,
    uch_q_len' = uch_q_len, uch_closed' = uch_closed,
    uch_received' = uch_received, uch_r2_parked' = uch_r2_parked,
    uch_r2_woken' = uch_r2_woken,
    mtx_locked' = mtx_locked, mtx_owner' = mtx_owner,
    mtx_q_a' = mtx_q_a, mtx_q_b' = mtx_q_b,
    mtx_a_est' = mtx_a_est, mtx_a_wakes' = mtx_a_wakes,
    mtx_b_woken' = mtx_b_woken, mtx_holder_done' = mtx_holder_done,
    l_done' = l_done, l_waiter' = l_waiter, l_a_est' = l_a_est,
    l_a_wakes' = l_a_wakes, l_a_cleaned' = l_a_cleaned, l_b_direct' = l_b_direct,
  }

  action uch_send_batch_enqueue = all {
    uch_prod_pc == 1,
    uch_q_len' = uch_q_len + 2,
    uch_prod_pc' = 2,
    uch_len' = uch_len, uch_closed' = uch_closed,
    uch_admitted' = uch_admitted, uch_received' = uch_received,
    uch_r2_parked' = uch_r2_parked, uch_r2_woken' = uch_r2_woken,
    mtx_locked' = mtx_locked, mtx_owner' = mtx_owner,
    mtx_q_a' = mtx_q_a, mtx_q_b' = mtx_q_b,
    mtx_a_est' = mtx_a_est, mtx_a_wakes' = mtx_a_wakes,
    mtx_b_woken' = mtx_b_woken, mtx_holder_done' = mtx_holder_done,
    l_done' = l_done, l_waiter' = l_waiter, l_a_est' = l_a_est,
    l_a_wakes' = l_a_wakes, l_a_cleaned' = l_a_cleaned, l_b_direct' = l_b_direct,
  }

  action uch_close = all {
    not(uch_closed),
    uch_closed' = true,
    uch_r2_woken' = if (uch_r2_parked) true else uch_r2_woken,
    uch_len' = uch_len, uch_q_len' = uch_q_len,
    uch_admitted' = uch_admitted, uch_received' = uch_received,
    uch_prod_pc' = uch_prod_pc, uch_r2_parked' = uch_r2_parked,
    mtx_locked' = mtx_locked, mtx_owner' = mtx_owner,
    mtx_q_a' = mtx_q_a, mtx_q_b' = mtx_q_b,
    mtx_a_est' = mtx_a_est, mtx_a_wakes' = mtx_a_wakes,
    mtx_b_woken' = mtx_b_woken, mtx_holder_done' = mtx_holder_done,
    l_done' = l_done, l_waiter' = l_waiter, l_a_est' = l_a_est,
    l_a_wakes' = l_a_wakes, l_a_cleaned' = l_a_cleaned, l_b_direct' = l_b_direct,
  }

  // Receiver R2 tries to park while closed & in-flight (len > 0, q_len == 0)
  action uch_r2_park = all {
    not(uch_r2_parked),
    uch_q_len == 0,
    not(uch_closed and uch_len == 0),
    uch_r2_parked' = true,
    uch_r2_woken' = false,
    uch_len' = uch_len, uch_q_len' = uch_q_len, uch_closed' = uch_closed,
    uch_admitted' = uch_admitted, uch_received' = uch_received,
    uch_prod_pc' = uch_prod_pc,
    mtx_locked' = mtx_locked, mtx_owner' = mtx_owner,
    mtx_q_a' = mtx_q_a, mtx_q_b' = mtx_q_b,
    mtx_a_est' = mtx_a_est, mtx_a_wakes' = mtx_a_wakes,
    mtx_b_woken' = mtx_b_woken, mtx_holder_done' = mtx_holder_done,
    l_done' = l_done, l_waiter' = l_waiter, l_a_est' = l_a_est,
    l_a_wakes' = l_a_wakes, l_a_cleaned' = l_a_cleaned, l_b_direct' = l_b_direct,
  }

  // Receiver R1 drains a batch of m=2 items; if closed and len drops to 0, wakes R2!
  action uch_recv_batch = all {
    uch_q_len >= 2,
    uch_q_len' = uch_q_len - 2,
    uch_len' = uch_len - 2,
    uch_received' = uch_received + 2,
    uch_r2_woken' = if (uch_closed and uch_len == 2 and uch_r2_parked) true else uch_r2_woken,
    uch_closed' = uch_closed, uch_admitted' = uch_admitted,
    uch_prod_pc' = uch_prod_pc, uch_r2_parked' = uch_r2_parked,
    mtx_locked' = mtx_locked, mtx_owner' = mtx_owner,
    mtx_q_a' = mtx_q_a, mtx_q_b' = mtx_q_b,
    mtx_a_est' = mtx_a_est, mtx_a_wakes' = mtx_a_wakes,
    mtx_b_woken' = mtx_b_woken, mtx_holder_done' = mtx_holder_done,
    l_done' = l_done, l_waiter' = l_waiter, l_a_est' = l_a_est,
    l_a_wakes' = l_a_wakes, l_a_cleaned' = l_a_cleaned, l_b_direct' = l_b_direct,
  }

  // ---- Part 2 Actions: Timed Wait-Bit Mutex ----
  action mtx_a_timeout = all {
    mtx_a_est == 1,
    mtx_a_est' = 4,
    mtx_a_wakes' = mtx_a_wakes + 1,
    mtx_locked' = mtx_locked, mtx_owner' = mtx_owner,
    mtx_q_a' = mtx_q_a, mtx_q_b' = mtx_q_b,
    mtx_b_woken' = mtx_b_woken, mtx_holder_done' = mtx_holder_done,
    uch_len' = uch_len, uch_q_len' = uch_q_len, uch_closed' = uch_closed,
    uch_admitted' = uch_admitted, uch_received' = uch_received,
    uch_prod_pc' = uch_prod_pc, uch_r2_parked' = uch_r2_parked,
    uch_r2_woken' = uch_r2_woken,
    l_done' = l_done, l_waiter' = l_waiter, l_a_est' = l_a_est,
    l_a_wakes' = l_a_wakes, l_a_cleaned' = l_a_cleaned, l_b_direct' = l_b_direct,
  }

  // Unlink A after timeout: only clear wait-bit (3 -> 1) when wait-q becomes empty!
  action mtx_a_unlink = all {
    mtx_a_est == 4,
    mtx_q_a,
    mtx_q_a' = false,
    mtx_locked' = if (not(mtx_q_b) and mtx_locked == 3) 1 else mtx_locked,
    mtx_owner' = mtx_owner, mtx_q_b' = mtx_q_b,
    mtx_a_est' = mtx_a_est, mtx_a_wakes' = mtx_a_wakes,
    mtx_b_woken' = mtx_b_woken, mtx_holder_done' = mtx_holder_done,
    uch_len' = uch_len, uch_q_len' = uch_q_len, uch_closed' = uch_closed,
    uch_admitted' = uch_admitted, uch_received' = uch_received,
    uch_prod_pc' = uch_prod_pc, uch_r2_parked' = uch_r2_parked,
    uch_r2_woken' = uch_r2_woken,
    l_done' = l_done, l_waiter' = l_waiter, l_a_est' = l_a_est,
    l_a_wakes' = l_a_wakes, l_a_cleaned' = l_a_cleaned, l_b_direct' = l_b_direct,
  }

  // Holder unlocks: skips timed-out A (est==4), hands directly to live A or B, else releases 0!
  action mtx_holder_unlock = all {
    not(mtx_holder_done),
    mtx_owner == 1,
    mtx_holder_done' = true,
    if (mtx_q_a and mtx_a_est == 1) all {
      mtx_q_a' = false,
      mtx_q_b' = mtx_q_b,
      mtx_a_est' = 2,
      mtx_a_wakes' = mtx_a_wakes + 1,
      mtx_owner' = 2,
      mtx_b_woken' = mtx_b_woken,
      mtx_locked' = if (mtx_q_b) 3 else 1,
    } else if (mtx_q_b) all {
      mtx_q_a' = false,
      mtx_q_b' = false,
      mtx_a_est' = mtx_a_est,
      mtx_a_wakes' = mtx_a_wakes,
      mtx_owner' = 3,
      mtx_b_woken' = true,
      mtx_locked' = 1,
    } else all {
      mtx_q_a' = false,
      mtx_q_b' = false,
      mtx_a_est' = mtx_a_est,
      mtx_a_wakes' = mtx_a_wakes,
      mtx_owner' = 0,
      mtx_b_woken' = mtx_b_woken,
      mtx_locked' = 0,
    },
    uch_len' = uch_len, uch_q_len' = uch_q_len, uch_closed' = uch_closed,
    uch_admitted' = uch_admitted, uch_received' = uch_received,
    uch_prod_pc' = uch_prod_pc, uch_r2_parked' = uch_r2_parked,
    uch_r2_woken' = uch_r2_woken,
    l_done' = l_done, l_waiter' = l_waiter, l_a_est' = l_a_est,
    l_a_wakes' = l_a_wakes, l_a_cleaned' = l_a_cleaned, l_b_direct' = l_b_direct,
  }

  // ---- Part 3 Actions: Direct Zero-Channel Timed Latch / CancelToken ----
  action latch_a_park = all {
    not(l_done),
    l_waiter == 0,
    l_a_est == 0,
    l_waiter' = 1,
    l_a_est' = 1,
    l_done' = l_done, l_a_wakes' = l_a_wakes, l_a_cleaned' = l_a_cleaned,
    l_b_direct' = l_b_direct,
    uch_len' = uch_len, uch_q_len' = uch_q_len, uch_closed' = uch_closed,
    uch_admitted' = uch_admitted, uch_received' = uch_received,
    uch_prod_pc' = uch_prod_pc, uch_r2_parked' = uch_r2_parked,
    uch_r2_woken' = uch_r2_woken,
    mtx_locked' = mtx_locked, mtx_owner' = mtx_owner,
    mtx_q_a' = mtx_q_a, mtx_q_b' = mtx_q_b,
    mtx_a_est' = mtx_a_est, mtx_a_wakes' = mtx_a_wakes,
    mtx_b_woken' = mtx_b_woken, mtx_holder_done' = mtx_holder_done,
  }

  action latch_a_timeout = all {
    l_a_est == 1,
    l_a_est' = 4,
    l_a_wakes' = l_a_wakes + 1,
    l_done' = l_done, l_waiter' = l_waiter, l_a_cleaned' = l_a_cleaned,
    l_b_direct' = l_b_direct,
    uch_len' = uch_len, uch_q_len' = uch_q_len, uch_closed' = uch_closed,
    uch_admitted' = uch_admitted, uch_received' = uch_received,
    uch_prod_pc' = uch_prod_pc, uch_r2_parked' = uch_r2_parked,
    uch_r2_woken' = uch_r2_woken,
    mtx_locked' = mtx_locked, mtx_owner' = mtx_owner,
    mtx_q_a' = mtx_q_a, mtx_q_b' = mtx_q_b,
    mtx_a_est' = mtx_a_est, mtx_a_wakes' = mtx_a_wakes,
    mtx_b_woken' = mtx_b_woken, mtx_holder_done' = mtx_holder_done,
  }

  action latch_a_cleanup = all {
    l_a_est == 4,
    not(l_a_cleaned),
    l_a_cleaned' = true,
    l_waiter' = if (l_waiter == 1) 0 else l_waiter,
    l_done' = l_done, l_a_est' = l_a_est, l_a_wakes' = l_a_wakes,
    l_b_direct' = l_b_direct,
    uch_len' = uch_len, uch_q_len' = uch_q_len, uch_closed' = uch_closed,
    uch_admitted' = uch_admitted, uch_received' = uch_received,
    uch_prod_pc' = uch_prod_pc, uch_r2_parked' = uch_r2_parked,
    uch_r2_woken' = uch_r2_woken,
    mtx_locked' = mtx_locked, mtx_owner' = mtx_owner,
    mtx_q_a' = mtx_q_a, mtx_q_b' = mtx_q_b,
    mtx_a_est' = mtx_a_est, mtx_a_wakes' = mtx_a_wakes,
    mtx_b_woken' = mtx_b_woken, mtx_holder_done' = mtx_holder_done,
  }

  action latch_b_direct_park = all {
    l_a_cleaned,
    not(l_done),
    l_waiter == 0,
    not(l_b_direct),
    l_waiter' = 2,
    l_b_direct' = true,
    l_done' = l_done, l_a_est' = l_a_est, l_a_wakes' = l_a_wakes,
    l_a_cleaned' = l_a_cleaned,
    uch_len' = uch_len, uch_q_len' = uch_q_len, uch_closed' = uch_closed,
    uch_admitted' = uch_admitted, uch_received' = uch_received,
    uch_prod_pc' = uch_prod_pc, uch_r2_parked' = uch_r2_parked,
    uch_r2_woken' = uch_r2_woken,
    mtx_locked' = mtx_locked, mtx_owner' = mtx_owner,
    mtx_q_a' = mtx_q_a, mtx_q_b' = mtx_q_b,
    mtx_a_est' = mtx_a_est, mtx_a_wakes' = mtx_a_wakes,
    mtx_b_woken' = mtx_b_woken, mtx_holder_done' = mtx_holder_done,
  }

  action latch_signal = all {
    not(l_done),
    l_done' = true,
    l_waiter' = 0,
    if (l_waiter == 1 and l_a_est == 1) all {
      l_a_est' = 2,
      l_a_wakes' = l_a_wakes + 1,
    } else all {
      l_a_est' = l_a_est,
      l_a_wakes' = l_a_wakes,
    },
    l_a_cleaned' = l_a_cleaned, l_b_direct' = l_b_direct,
    uch_len' = uch_len, uch_q_len' = uch_q_len, uch_closed' = uch_closed,
    uch_admitted' = uch_admitted, uch_received' = uch_received,
    uch_prod_pc' = uch_prod_pc, uch_r2_parked' = uch_r2_parked,
    uch_r2_woken' = uch_r2_woken,
    mtx_locked' = mtx_locked, mtx_owner' = mtx_owner,
    mtx_q_a' = mtx_q_a, mtx_q_b' = mtx_q_b,
    mtx_a_est' = mtx_a_est, mtx_a_wakes' = mtx_a_wakes,
    mtx_b_woken' = mtx_b_woken, mtx_holder_done' = mtx_holder_done,
  }

  action step = any {
    uch_send_batch_admit, uch_send_batch_enqueue, uch_close, uch_r2_park, uch_recv_batch,
    mtx_a_timeout, mtx_a_unlink, mtx_holder_unlock,
    latch_a_park, latch_a_timeout, latch_a_cleanup, latch_b_direct_park, latch_signal,
  }

  // ---- Safety Invariants ----
  val inv_uch_batch_conservation =
    uch_admitted == uch_len + uch_received and uch_q_len <= uch_len

  val inv_uch_batch_close_broadcast =
    (uch_closed and uch_len == 0 and uch_r2_parked) implies uch_r2_woken

  val inv_mtx_single_wake_a =
    mtx_a_wakes <= 1

  // Timed-out A never owns the mutex, and once holder unlocks, live waiter B is never stranded
  val inv_mtx_ownership_sound =
    not(mtx_a_est == 4 and mtx_owner == 2) and
    (mtx_holder_done implies (mtx_owner == 2 or mtx_owner == 3)) and
    (mtx_q_b implies (mtx_locked == 3))

  val inv_latch_single_wake_and_clean =
    l_a_wakes <= 1 and (l_a_cleaned implies (l_waiter != 1))

  val inv_all =
    inv_uch_batch_conservation and
    inv_uch_batch_close_broadcast and
    inv_mtx_single_wake_a and
    inv_mtx_ownership_sound and
    inv_latch_single_wake_and_clean

  // ---- Deterministic Scenarios ----
  run uchBatchCloseInflightBroadcastTest =
    init.then(uch_send_batch_admit).then(uch_close).then(uch_r2_park)
      .then(uch_send_batch_enqueue).then(uch_recv_batch)
      .expect(uch_len == 0 and uch_received == 2 and uch_r2_woken and inv_all)

  run mtxTimeoutHeadHandoffToFollowerBTest =
    init.then(mtx_a_timeout).then(mtx_holder_unlock)
      .expect(mtx_owner == 3 and mtx_b_woken and mtx_locked == 1 and mtx_a_wakes == 1 and inv_all)

  run mtxTimeoutUnlinkPreservesWaitBitForBTest =
    init.then(mtx_a_timeout).then(mtx_a_unlink).then(mtx_holder_unlock)
      .expect(mtx_locked == 1 and mtx_owner == 3 and mtx_b_woken and inv_all)

  run mtxHolderUnlockHandsDirectToLiveATest =
    init.then(mtx_holder_unlock)
      .expect(mtx_owner == 2 and mtx_a_est == 2 and mtx_a_wakes == 1 and mtx_locked == 3 and inv_all)

  run latchDirectTimedTimeoutCleanupAllowsBTest =
    init.then(latch_a_park).then(latch_a_timeout).then(latch_a_cleanup)
      .then(latch_b_direct_park).then(latch_signal)
      .expect(l_a_wakes == 1 and l_b_direct and l_done and l_waiter == 0 and inv_all)
}
