// Stage M37 (Phase C90) — Lock-Free Unbounded MPSC/MPMC Channel (fiber-unbounded-channel)
// & Direct Zero-Channel Timed fiber-await-timeout / fiber-promise-await-timeout
module fiber_unbounded_channel_and_timed_await_smp {
  // ---- A. Lock-Free Unbounded Channel (in-flight close linearizability + Dekker wake) ----
  var uch_len: int        // admitted items not yet dequeued (bits 2.. of state)
  var uch_q_len: int      // items actually visible in lf-queue (<= uch_len)
  var uch_rx_wait: int    // bit 1 of state
  var uch_closed: bool    // bit 0 of state
  // Producer PC: 0=INIT, 1=ADMITTED(len++), 2=ENQUEUED(q++), 3=DONE
  var prod_pc: int
  var prod_admitted: bool
  // Consumer PC: 0=INIT, 1=SET_WAIT_BIT, 2=PARKED, 3=GOT_ITEM, 4=GOT_EOF
  var cons_pc: int
  var cons_got: int
  var cons_woken: bool

  // ---- B. Direct Zero-Channel Timed Await (5-state entry + stale waiter cleanup) ----
  // task_st: 0=RUNNING, 1=DONE_OK
  var task_st: int
  var task_val: int
  var task_waiter: int    // 0=NONE, 1=TIMED_ENTRY_A, 2=TIMED_ENTRY_B
  // Entry A: est 0=INIT, 1=PARKED, 2=COMPLETED, 3=EARLY_COMPLETE, 4=TIMED_OUT
  var a_est: int
  var a_wakes: int
  var a_cleaned: bool
  var b_got_direct: bool

  action init = all {
    uch_len' = 0, uch_q_len' = 0, uch_rx_wait' = 0, uch_closed' = false,
    prod_pc' = 0, prod_admitted' = false,
    cons_pc' = 0, cons_got' = 0, cons_woken' = false,

    task_st' = 0, task_val' = 0, task_waiter' = 0,
    a_est' = 0, a_wakes' = 0, a_cleaned' = false, b_got_direct' = false,
  }

  // ---- Unbounded Channel Actions ----
  // Producer step 1: CAS(len += 1) if not closed
  action uch_prod_admit = all {
    prod_pc == 0,
    if (not(uch_closed)) all {
      uch_len' = uch_len + 1,
      prod_pc' = 1,
      prod_admitted' = true,
    } else all {
      uch_len' = uch_len,
      prod_pc' = 3,
      prod_admitted' = false,
    },
    uch_q_len' = uch_q_len, uch_rx_wait' = uch_rx_wait, uch_closed' = uch_closed,
    cons_pc' = cons_pc, cons_got' = cons_got, cons_woken' = cons_woken,
    task_st' = task_st, task_val' = task_val, task_waiter' = task_waiter,
    a_est' = a_est, a_wakes' = a_wakes, a_cleaned' = a_cleaned, b_got_direct' = b_got_direct,
  }

  // Producer step 2: lf-queue-enqueue!
  action uch_prod_enqueue = all {
    prod_pc == 1,
    uch_q_len' = uch_q_len + 1,
    prod_pc' = 2,
    uch_len' = uch_len, uch_rx_wait' = uch_rx_wait, uch_closed' = uch_closed,
    prod_admitted' = prod_admitted,
    cons_pc' = cons_pc, cons_got' = cons_got, cons_woken' = cons_woken,
    task_st' = task_st, task_val' = task_val, task_waiter' = task_waiter,
    a_est' = a_est, a_wakes' = a_wakes, a_cleaned' = a_cleaned, b_got_direct' = b_got_direct,
  }

  // Producer step 3: Dekker check rx_wait -> wake consumer if parked
  action uch_prod_wake = all {
    prod_pc == 2,
    prod_pc' = 3,
    if (uch_rx_wait == 1 and cons_pc == 2) all {
      uch_rx_wait' = 0,
      cons_woken' = true,
    } else all {
      uch_rx_wait' = uch_rx_wait,
      cons_woken' = cons_woken,
    },
    uch_len' = uch_len, uch_q_len' = uch_q_len, uch_closed' = uch_closed,
    prod_admitted' = prod_admitted, cons_pc' = cons_pc, cons_got' = cons_got,
    task_st' = task_st, task_val' = task_val, task_waiter' = task_waiter,
    a_est' = a_est, a_wakes' = a_wakes, a_cleaned' = a_cleaned, b_got_direct' = b_got_direct,
  }

  // Close channel: sets closed=1 and wakes parked waiter
  action uch_close = all {
    not(uch_closed),
    uch_closed' = true,
    if (uch_rx_wait == 1 and cons_pc == 2) all {
      uch_rx_wait' = 0,
      cons_woken' = true,
    } else all {
      uch_rx_wait' = uch_rx_wait,
      cons_woken' = cons_woken,
    },
    uch_len' = uch_len, uch_q_len' = uch_q_len,
    prod_pc' = prod_pc, prod_admitted' = prod_admitted,
    cons_pc' = cons_pc, cons_got' = cons_got,
    task_st' = task_st, task_val' = task_val, task_waiter' = task_waiter,
    a_est' = a_est, a_wakes' = a_wakes, a_cleaned' = a_cleaned, b_got_direct' = b_got_direct,
  }

  // Consumer step 1: fast try-dequeue or set rx_wait=1 under rx-lock
  action uch_cons_set_wait = all {
    cons_pc == 0,
    if (uch_q_len > 0) all {
      uch_q_len' = uch_q_len - 1,
      uch_len' = uch_len - 1,
      cons_got' = cons_got + 1,
      cons_pc' = 3,
      uch_rx_wait' = uch_rx_wait,
    } else if (uch_closed and uch_len == 0) all {
      uch_q_len' = uch_q_len,
      uch_len' = uch_len,
      cons_got' = cons_got,
      cons_pc' = 4,
      uch_rx_wait' = uch_rx_wait,
    } else all {
      uch_q_len' = uch_q_len,
      uch_len' = uch_len,
      cons_got' = cons_got,
      cons_pc' = 1,
      uch_rx_wait' = 1,
    },
    uch_closed' = uch_closed, prod_pc' = prod_pc, prod_admitted' = prod_admitted,
    cons_woken' = cons_woken,
    task_st' = task_st, task_val' = task_val, task_waiter' = task_waiter,
    a_est' = a_est, a_wakes' = a_wakes, a_cleaned' = a_cleaned, b_got_direct' = b_got_direct,
  }

  // Consumer step 2: Dekker re-check lf-queue & (closed and len==0) before parking
  action uch_cons_park_or_pop = all {
    cons_pc == 1,
    if (uch_q_len > 0) all {
      uch_q_len' = uch_q_len - 1,
      uch_len' = uch_len - 1,
      uch_rx_wait' = 0,
      cons_got' = cons_got + 1,
      cons_pc' = 3,
    } else if (uch_closed and uch_len == 0) all {
      uch_q_len' = uch_q_len,
      uch_len' = uch_len,
      uch_rx_wait' = 0,
      cons_got' = cons_got,
      cons_pc' = 4,
    } else all {
      uch_q_len' = uch_q_len,
      uch_len' = uch_len,
      uch_rx_wait' = 1,
      cons_got' = cons_got,
      cons_pc' = 2,
    },
    uch_closed' = uch_closed, prod_pc' = prod_pc, prod_admitted' = prod_admitted,
    cons_woken' = cons_woken,
    task_st' = task_st, task_val' = task_val, task_waiter' = task_waiter,
    a_est' = a_est, a_wakes' = a_wakes, a_cleaned' = a_cleaned, b_got_direct' = b_got_direct,
  }

  // Consumer wakes and retries dequeue
  action uch_cons_resume = all {
    cons_pc == 2,
    cons_woken,
    cons_woken' = false,
    cons_pc' = 0,
    uch_len' = uch_len, uch_q_len' = uch_q_len, uch_rx_wait' = uch_rx_wait,
    uch_closed' = uch_closed, prod_pc' = prod_pc, prod_admitted' = prod_admitted,
    cons_got' = cons_got,
    task_st' = task_st, task_val' = task_val, task_waiter' = task_waiter,
    a_est' = a_est, a_wakes' = a_wakes, a_cleaned' = a_cleaned, b_got_direct' = b_got_direct,
  }

  // ---- Direct Zero-Channel Timed Await Actions ----
  action task_a_install_and_park = all {
    task_waiter == 0,
    a_est == 0,
    task_st == 0,
    task_waiter' = 1,
    a_est' = 1,
    a_wakes' = a_wakes, a_cleaned' = a_cleaned, b_got_direct' = b_got_direct,
    task_st' = task_st, task_val' = task_val,
    uch_len' = uch_len, uch_q_len' = uch_q_len, uch_rx_wait' = uch_rx_wait,
    uch_closed' = uch_closed, prod_pc' = prod_pc, prod_admitted' = prod_admitted,
    cons_pc' = cons_pc, cons_got' = cons_got, cons_woken' = cons_woken,
  }

  action task_a_timeout = all {
    a_est == 1,
    a_est' = 4,
    a_wakes' = a_wakes + 1,
    task_waiter' = task_waiter, a_cleaned' = a_cleaned, b_got_direct' = b_got_direct,
    task_st' = task_st, task_val' = task_val,
    uch_len' = uch_len, uch_q_len' = uch_q_len, uch_rx_wait' = uch_rx_wait,
    uch_closed' = uch_closed, prod_pc' = prod_pc, prod_admitted' = prod_admitted,
    cons_pc' = cons_pc, cons_got' = cons_got, cons_woken' = cons_woken,
  }

  action task_a_cleanup = all {
    a_est == 4,
    not(a_cleaned),
    a_cleaned' = true,
    task_waiter' = if (task_waiter == 1) 0 else task_waiter,
    a_est' = a_est, a_wakes' = a_wakes, b_got_direct' = b_got_direct,
    task_st' = task_st, task_val' = task_val,
    uch_len' = uch_len, uch_q_len' = uch_q_len, uch_rx_wait' = uch_rx_wait,
    uch_closed' = uch_closed, prod_pc' = prod_pc, prod_admitted' = prod_admitted,
    cons_pc' = cons_pc, cons_got' = cons_got, cons_woken' = cons_woken,
  }

  action task_b_direct_park = all {
    a_cleaned,
    task_st == 0,
    task_waiter == 0,
    not(b_got_direct),
    task_waiter' = 2,
    b_got_direct' = true,
    a_est' = a_est, a_wakes' = a_wakes, a_cleaned' = a_cleaned,
    task_st' = task_st, task_val' = task_val,
    uch_len' = uch_len, uch_q_len' = uch_q_len, uch_rx_wait' = uch_rx_wait,
    uch_closed' = uch_closed, prod_pc' = prod_pc, prod_admitted' = prod_admitted,
    cons_pc' = cons_pc, cons_got' = cons_got, cons_woken' = cons_woken,
  }

  action task_complete = all {
    task_st == 0,
    task_val' = 77,
    task_st' = 1,
    task_waiter' = 0,
    if (task_waiter == 1 and a_est == 1) all {
      a_est' = 2,
      a_wakes' = a_wakes + 1,
    } else all {
      a_est' = a_est,
      a_wakes' = a_wakes,
    },
    a_cleaned' = a_cleaned, b_got_direct' = b_got_direct,
    uch_len' = uch_len, uch_q_len' = uch_q_len, uch_rx_wait' = uch_rx_wait,
    uch_closed' = uch_closed, prod_pc' = prod_pc, prod_admitted' = prod_admitted,
    cons_pc' = cons_pc, cons_got' = cons_got, cons_woken' = cons_woken,
  }

  action step = any {
    uch_prod_admit, uch_prod_enqueue, uch_prod_wake, uch_close,
    uch_cons_set_wait, uch_cons_park_or_pop, uch_cons_resume,
    task_a_install_and_park, task_a_timeout, task_a_cleanup,
    task_b_direct_park, task_complete,
  }

  // ---- Safety Invariants ----
  // Linearizable close: consumer NEVER receives EOF while an admitted item was not yet delivered!
  val inv_uch_no_eof_before_admitted_item =
    (cons_pc == 4) implies (not(prod_admitted) or cons_got == 1)

  // Dekker liveness-safety: impossible for producer to finish after enqueueing while consumer
  // stays parked (pc==2) with cons_woken==false and item sitting unconsumed!
  val inv_uch_no_lost_wakeup =
    not(prod_pc == 3 and uch_q_len > 0 and cons_pc == 2 and not(cons_woken))

  // Exact len conservation: admitted == uch_len + cons_got
  val inv_uch_len_conservation =
    (if (prod_admitted) 1 else 0) == uch_len + cons_got

  // Direct timed await: at most 1 wake on A (never double-woken by timeout + complete)
  val inv_task_no_double_wake =
    a_wakes <= 1

  // Once A completes cleanup after timeout, stale waiter slot is cleared (not 1)
  val inv_task_no_stale_waiter =
    a_cleaned implies (task_waiter != 1)

  val inv_all =
    inv_uch_no_eof_before_admitted_item and
    inv_uch_no_lost_wakeup and
    inv_uch_len_conservation and
    inv_task_no_double_wake and
    inv_task_no_stale_waiter

  // ---- Deterministic Scenarios ----
  run uchInflightAdmitThenCloseNoPrematureEofTest =
    init.then(uch_prod_admit).then(uch_close).then(uch_cons_set_wait)
      .then(uch_cons_park_or_pop).then(uch_prod_enqueue).then(uch_prod_wake)
      .then(uch_cons_resume).then(uch_cons_set_wait)
      .expect(cons_pc == 3 and cons_got == 1 and uch_len == 0 and inv_all)

  run uchCloseWhenEmptyReturnsEofTest =
    init.then(uch_close).then(uch_cons_set_wait)
      .expect(cons_pc == 4 and cons_got == 0 and inv_all)

  run uchParkedConsumerWokenBySendTest =
    init.then(uch_cons_set_wait).then(uch_cons_park_or_pop)
      .then(uch_prod_admit).then(uch_prod_enqueue).then(uch_prod_wake)
      .then(uch_cons_resume).then(uch_cons_set_wait)
      .expect(cons_pc == 3 and cons_got == 1 and inv_all)

  run taskTimedAwaitTimeoutCleanupAllowsNextDirectWaiterTest =
    init.then(task_a_install_and_park).then(task_a_timeout).then(task_a_cleanup)
      .then(task_b_direct_park).then(task_complete)
      .expect(a_wakes == 1 and b_got_direct and task_st == 1 and task_waiter == 0 and inv_all)

  run taskCompleteWinsOverTimeoutSingleWakeTest =
    init.then(task_a_install_and_park).then(task_complete)
      .expect(a_est == 2 and a_wakes == 1 and task_val == 77 and inv_all)
}
