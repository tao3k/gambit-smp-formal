// Stage M41 (Phase C94): Formal SMP model for:
//   (A) Blocking & timed batched unbounded receive (`fiber-unbounded-recv-batch!`
//       and `fiber-unbounded-recv-batch-timeout!`),
//   (B) Bounded worker pool admission control (`fiber-pool-try-submit!`,
//       `fiber-pool-submit-timeout!`, `fiber-pool-closed?`) vs `fiber-pool-close!`,
//   (C) Scoped cooperative cancellation deadline (`with-fiber-cancel-timeout`)
//       with O(1) timer disarm and leak-free parent child detachment.

module fiber_unbounded_recv_batch_pool_timeout_cancel_scope_smp {
  // -------------------------------------------------------------------------
  // Part A: Blocking & timed batched unbounded receive
  // -------------------------------------------------------------------------
  // Receiver timed entry state:
  //   0=IDLE, 1=ARMING, 2=PARKED, 3=WOKEN, 4=EARLY_WOKEN, 5=TIMED_OUT
  var uch_len: int         // admitted items (len >= enqueued)
  var uch_enq: int         // items visible in lf-queue
  var uch_closed: bool
  var uch_rx_wait: bool
  var uch_sent: int
  var uch_consumed: int
  var uch_rx_phase: int    // 0=IDLE, 1=LOCKED_RECHECK, 2=ARMING, 3=PARKED, 4=DONE_BATCH, 5=DONE_EOF, 6=DONE_TIMEOUT
  var uch_est: int         // 0=ARMING, 1=PARKED, 2=WOKEN, 3=EARLY_WOKEN, 4=TIMED_OUT
  var uch_wakes: int
  var uch_in_queue: bool

  // -------------------------------------------------------------------------
  // Part B: Bounded fiber-pool try-submit / submit-timeout vs close
  // -------------------------------------------------------------------------
  val POOL_CAP = 2
  var pool_closed: bool
  var pool_pending: int
  var pool_q_len: int
  var pool_q_closed: bool
  var pool_submitted: int
  var pool_completed: int
  var pool_sub_phase: int  // 0=IDLE, 1=ADMITTED_SENDING, 2=DONE_OK, 3=DONE_TIMEOUT, 4=DONE_FULL, 5=DONE_CLOSED_ERR
  var pool_worker_done: bool

  // -------------------------------------------------------------------------
  // Part C: with-fiber-cancel-timeout scope (parent cascade + timer + detach)
  // -------------------------------------------------------------------------
  // timer_st: 0=UNARMED, 1=ACTIVE, 2=FIRED, 3=CANCELLED
  var scope_phase: int     // 0=BEFORE, 1=ACTIVE, 2=EXITED
  var parent_cancelled: bool
  var child_attached: bool
  var child_cancelled: bool
  var timer_st: int

  action init = all {
    uch_len' = 0,
    uch_enq' = 0,
    uch_closed' = false,
    uch_rx_wait' = false,
    uch_sent' = 0,
    uch_consumed' = 0,
    uch_rx_phase' = 0,
    uch_est' = 0,
    uch_wakes' = 0,
    uch_in_queue' = false,

    pool_closed' = false,
    pool_pending' = 0,
    pool_q_len' = 0,
    pool_q_closed' = false,
    pool_submitted' = 0,
    pool_completed' = 0,
    pool_sub_phase' = 0,
    pool_worker_done' = false,

    scope_phase' = 0,
    parent_cancelled' = false,
    child_attached' = false,
    child_cancelled' = false,
    timer_st' = 0,
  }

  // --- Unchanged helpers ---
  action keepUch = all {
    uch_len' = uch_len,
    uch_enq' = uch_enq,
    uch_closed' = uch_closed,
    uch_rx_wait' = uch_rx_wait,
    uch_sent' = uch_sent,
    uch_consumed' = uch_consumed,
    uch_rx_phase' = uch_rx_phase,
    uch_est' = uch_est,
    uch_wakes' = uch_wakes,
    uch_in_queue' = uch_in_queue,
  }

  action keepPool = all {
    pool_closed' = pool_closed,
    pool_pending' = pool_pending,
    pool_q_len' = pool_q_len,
    pool_q_closed' = pool_q_closed,
    pool_submitted' = pool_submitted,
    pool_completed' = pool_completed,
    pool_sub_phase' = pool_sub_phase,
    pool_worker_done' = pool_worker_done,
  }

  action keepScope = all {
    scope_phase' = scope_phase,
    parent_cancelled' = parent_cancelled,
    child_attached' = child_attached,
    child_cancelled' = child_cancelled,
    timer_st' = timer_st,
  }

  // =========================================================================
  // Part A Actions: Unbounded Recv-Batch + Timeout
  // =========================================================================

  // Producer admits a batch of k items (k in 1..2) while open
  action uchProducerAdmit(k: int): bool = all {
    not(uch_closed),
    uch_sent + k <= 4,
    uch_len' = uch_len + k,
    uch_sent' = uch_sent + k,
    uch_enq' = uch_enq,
    uch_closed' = uch_closed,
    uch_rx_wait' = uch_rx_wait,
    uch_consumed' = uch_consumed,
    uch_rx_phase' = uch_rx_phase,
    uch_est' = uch_est,
    uch_wakes' = uch_wakes,
    uch_in_queue' = uch_in_queue,
    keepPool,
    keepScope,
  }

  // Producer finishes lf-queue enqueue for 1 admitted item & runs Dekker wake
  action uchProducerEnqueueAndWake = all {
    uch_enq < uch_len,
    uch_enq' = uch_enq + 1,
    uch_len' = uch_len,
    uch_closed' = uch_closed,
    uch_sent' = uch_sent,
    uch_consumed' = uch_consumed,
    if (uch_rx_wait and uch_in_queue) {
      all {
        uch_in_queue' = false,
        uch_rx_wait' = false,
        if (uch_est == 1) {
          all {
            uch_est' = 2, // WOKEN
            uch_wakes' = uch_wakes + 1,
            uch_rx_phase' = 0, // returns RETRY -> loops to fast batch dequeue
          }
        } else if (uch_est == 0) {
          all {
            uch_est' = 3, // EARLY_WOKEN
            uch_wakes' = uch_wakes,
            uch_rx_phase' = uch_rx_phase,
          }
        } else {
          all {
            uch_est' = uch_est,
            uch_wakes' = uch_wakes,
            uch_rx_phase' = uch_rx_phase,
          }
        }
      }
    } else {
      all {
        uch_in_queue' = uch_in_queue,
        uch_rx_wait' = uch_rx_wait,
        uch_est' = uch_est,
        uch_wakes' = uch_wakes,
        uch_rx_phase' = uch_rx_phase,
      }
    },
    keepPool,
    keepScope,
  }

  // Closer seals closed bit & broadcasts all parked receivers
  action uchClose = all {
    not(uch_closed),
    uch_closed' = true,
    uch_len' = uch_len,
    uch_enq' = uch_enq,
    uch_sent' = uch_sent,
    uch_consumed' = uch_consumed,
    if (uch_in_queue) {
      all {
        uch_in_queue' = false,
        uch_rx_wait' = false,
        if (uch_est == 1) {
          all {
            uch_est' = 2,
            uch_wakes' = uch_wakes + 1,
            uch_rx_phase' = 0,
          }
        } else if (uch_est == 0) {
          all {
            uch_est' = 3,
            uch_wakes' = uch_wakes,
            uch_rx_phase' = uch_rx_phase,
          }
        } else {
          all {
            uch_est' = uch_est,
            uch_wakes' = uch_wakes,
            uch_rx_phase' = uch_rx_phase,
          }
        }
      }
    } else {
      all {
        uch_in_queue' = uch_in_queue,
        uch_rx_wait' = false,
        uch_est' = uch_est,
        uch_wakes' = uch_wakes,
        uch_rx_phase' = uch_rx_phase,
      }
    },
    keepPool,
    keepScope,
  }

  // Receiver fast-path batch dequeue (up to lim=2 items)
  action uchReceiverFastBatch = all {
    uch_rx_phase == 0,
    uch_enq > 0,
    val got = if (uch_enq >= 2) 2 else uch_enq
    all {
      uch_enq' = uch_enq - got,
      uch_len' = uch_len - got,
      uch_consumed' = uch_consumed + got,
      uch_rx_phase' = 4, // DONE_BATCH
      uch_closed' = uch_closed,
      uch_rx_wait' = uch_rx_wait,
      uch_sent' = uch_sent,
      uch_est' = uch_est,
      uch_wakes' = uch_wakes,
      uch_in_queue' = uch_in_queue,
    },
    keepPool,
    keepScope,
  }

  // Receiver observes closed && len == 0 -> EOF
  action uchReceiverObserveEof = all {
    uch_rx_phase == 0,
    uch_enq == 0,
    uch_closed,
    uch_len == 0,
    uch_rx_phase' = 5, // DONE_EOF
    uch_len' = uch_len,
    uch_enq' = uch_enq,
    uch_closed' = uch_closed,
    uch_rx_wait' = uch_rx_wait,
    uch_sent' = uch_sent,
    uch_consumed' = uch_consumed,
    uch_est' = uch_est,
    uch_wakes' = uch_wakes,
    uch_in_queue' = uch_in_queue,
    keepPool,
    keepScope,
  }

  // Receiver enters rx-lock, sets rx_wait, rechecks queue & closed, or enqueues timed entry
  action uchReceiverParkEnqueue = all {
    uch_rx_phase == 0,
    uch_enq == 0,
    not(uch_closed and uch_len == 0),
    uch_rx_wait' = true,
    uch_in_queue' = true,
    uch_est' = 0, // ARMING
    uch_wakes' = 0,
    uch_rx_phase' = 2, // ARMING
    uch_len' = uch_len,
    uch_enq' = uch_enq,
    uch_closed' = uch_closed,
    uch_sent' = uch_sent,
    uch_consumed' = uch_consumed,
    keepPool,
    keepScope,
  }

  // Receiver commits CAS(est: 0 -> 1) after scheduling timer
  action uchReceiverCommitPark = all {
    uch_rx_phase == 2,
    if (uch_est == 0) {
      all {
        uch_est' = 1, // PARKED
        uch_rx_phase' = 3, // PARKED
        uch_in_queue' = uch_in_queue,
        uch_rx_wait' = uch_rx_wait,
      }
    } else if (uch_est == 3) {
      // EARLY_WOKEN -> retry fast batch dequeue
      all {
        uch_est' = uch_est,
        uch_rx_phase' = 0,
        uch_in_queue' = uch_in_queue,
        uch_rx_wait' = uch_rx_wait,
      }
    } else {
      // TIMED_OUT during ARMING -> unlink & return timeout
      all {
        uch_est' = uch_est,
        uch_rx_phase' = 6, // DONE_TIMEOUT
        uch_in_queue' = false,
        uch_rx_wait' = false,
      }
    },
    uch_len' = uch_len,
    uch_enq' = uch_enq,
    uch_closed' = uch_closed,
    uch_sent' = uch_sent,
    uch_consumed' = uch_consumed,
    uch_wakes' = uch_wakes,
    keepPool,
    keepScope,
  }

  // Timer fires on timed entry
  action uchTimerFire = all {
    uch_rx_phase == 2 or uch_rx_phase == 3,
    uch_est == 0 or uch_est == 1,
    if (uch_est == 1) {
      all {
        uch_est' = 4, // TIMED_OUT
        uch_wakes' = uch_wakes + 1,
        uch_rx_phase' = 6, // DONE_TIMEOUT (unlinks on wake)
        uch_in_queue' = false,
        uch_rx_wait' = false,
      }
    } else {
      all {
        uch_est' = 4, // TIMED_OUT while arming
        uch_wakes' = uch_wakes,
        uch_rx_phase' = uch_rx_phase,
        uch_in_queue' = uch_in_queue,
        uch_rx_wait' = uch_rx_wait,
      }
    },
    uch_len' = uch_len,
    uch_enq' = uch_enq,
    uch_closed' = uch_closed,
    uch_sent' = uch_sent,
    uch_consumed' = uch_consumed,
    keepPool,
    keepScope,
  }

  // Receiver resets for next batch call after finishing a batch
  action uchReceiverReset = all {
    uch_rx_phase == 4 or uch_rx_phase == 6,
    uch_rx_phase' = 0,
    uch_est' = 0,
    uch_wakes' = 0,
    uch_len' = uch_len,
    uch_enq' = uch_enq,
    uch_closed' = uch_closed,
    uch_rx_wait' = uch_rx_wait,
    uch_sent' = uch_sent,
    uch_consumed' = uch_consumed,
    uch_in_queue' = uch_in_queue,
    keepPool,
    keepScope,
  }

  // =========================================================================
  // Part B Actions: Bounded Worker Pool try-submit / submit-timeout vs close
  // =========================================================================

  // Submitter acquires pool.lock: if open, increments pending; if closed, raises
  action poolSubmitBegin = all {
    pool_sub_phase == 0,
    if (not(pool_closed)) {
      all {
        pool_pending' = pool_pending + 1,
        pool_sub_phase' = 1, // ADMITTED_SENDING
      }
    } else {
      all {
        pool_pending' = pool_pending,
        pool_sub_phase' = 5, // DONE_CLOSED_ERR
      }
    },
    pool_closed' = pool_closed,
    pool_q_len' = pool_q_len,
    pool_q_closed' = pool_q_closed,
    pool_submitted' = pool_submitted,
    pool_completed' = pool_completed,
    pool_worker_done' = pool_worker_done,
    keepUch,
    keepScope,
  }

  // Submitter succeeds enqueuing job into qch, decrements pending in finally
  action poolSubmitEnqueueOk = all {
    pool_sub_phase == 1,
    not(pool_q_closed),
    pool_q_len < POOL_CAP,
    pool_q_len' = pool_q_len + 1,
    pool_submitted' = pool_submitted + 1,
    pool_pending' = pool_pending - 1,
    pool_sub_phase' = 2, // DONE_OK
    pool_closed' = pool_closed,
    pool_q_closed' = pool_q_closed,
    pool_completed' = pool_completed,
    pool_worker_done' = pool_worker_done,
    keepUch,
    keepScope,
  }

  // Submitter rejects full (try-submit!) or times out (submit-timeout!), decrements pending in finally
  action poolSubmitRejectOrTimeout(isTimeout: bool): bool = all {
    pool_sub_phase == 1,
    pool_q_len == POOL_CAP,
    pool_pending' = pool_pending - 1,
    pool_sub_phase' = if (isTimeout) 3 else 4,
    pool_closed' = pool_closed,
    pool_q_len' = pool_q_len,
    pool_q_closed' = pool_q_closed,
    pool_submitted' = pool_submitted,
    pool_completed' = pool_completed,
    pool_worker_done' = pool_worker_done,
    keepUch,
    keepScope,
  }

  // Submitter resets to submit another job
  action poolSubmitReset = all {
    pool_sub_phase == 2 or pool_sub_phase == 3 or pool_sub_phase == 4,
    pool_sub_phase' = 0,
    pool_closed' = pool_closed,
    pool_pending' = pool_pending,
    pool_q_len' = pool_q_len,
    pool_q_closed' = pool_q_closed,
    pool_submitted' = pool_submitted,
    pool_completed' = pool_completed,
    pool_worker_done' = pool_worker_done,
    keepUch,
    keepScope,
  }

  // Pool worker processes one queued job
  action poolWorkerProcess = all {
    not(pool_worker_done),
    pool_q_len > 0,
    pool_q_len' = pool_q_len - 1,
    pool_completed' = pool_completed + 1,
    pool_closed' = pool_closed,
    pool_pending' = pool_pending,
    pool_q_closed' = pool_q_closed,
    pool_submitted' = pool_submitted,
    pool_sub_phase' = pool_sub_phase,
    pool_worker_done' = pool_worker_done,
    keepUch,
    keepScope,
  }

  // Pool close phase 1: mark closed under pool.lock
  action poolCloseMark = all {
    not(pool_closed),
    pool_closed' = true,
    pool_pending' = pool_pending,
    pool_q_len' = pool_q_len,
    pool_q_closed' = pool_q_closed,
    pool_submitted' = pool_submitted,
    pool_completed' = pool_completed,
    pool_sub_phase' = pool_sub_phase,
    pool_worker_done' = pool_worker_done,
    keepUch,
    keepScope,
  }

  // Pool close phase 2: once pending == 0, close qch
  action poolCloseChannel = all {
    pool_closed,
    not(pool_q_closed),
    pool_pending == 0,
    pool_q_closed' = true,
    pool_closed' = pool_closed,
    pool_pending' = pool_pending,
    pool_q_len' = pool_q_len,
    pool_submitted' = pool_submitted,
    pool_completed' = pool_completed,
    pool_sub_phase' = pool_sub_phase,
    pool_worker_done' = pool_worker_done,
    keepUch,
    keepScope,
  }

  // Pool worker observes qch closed & empty -> exits & counts down latch
  action poolWorkerExit = all {
    not(pool_worker_done),
    pool_q_closed,
    pool_q_len == 0,
    pool_worker_done' = true,
    pool_closed' = pool_closed,
    pool_pending' = pool_pending,
    pool_q_len' = pool_q_len,
    pool_q_closed' = pool_q_closed,
    pool_submitted' = pool_submitted,
    pool_completed' = pool_completed,
    pool_sub_phase' = pool_sub_phase,
    keepUch,
    keepScope,
  }

  // =========================================================================
  // Part C Actions: with-fiber-cancel-timeout scope
  // =========================================================================

  // Enter scope with parent: if parent already cancelled -> immediate cancelled child, no timer, no attach
  action scopeEnter = all {
    scope_phase == 0,
    scope_phase' = 1,
    if (parent_cancelled) {
      all {
        child_attached' = false,
        child_cancelled' = true,
        timer_st' = 0, // UNARMED
      }
    } else {
      all {
        child_attached' = true,
        child_cancelled' = false,
        timer_st' = 1, // ACTIVE
      }
    },
    parent_cancelled' = parent_cancelled,
    keepUch,
    keepPool,
  }

  // Scope deadline timer fires: CAS(timer_st: 1 -> 2), cancels child ONLY (never parent!)
  action scopeTimerFire = all {
    timer_st == 1,
    timer_st' = 2, // FIRED
    child_cancelled' = true,
    parent_cancelled' = parent_cancelled,
    child_attached' = child_attached,
    scope_phase' = scope_phase,
    keepUch,
    keepPool,
  }

  // Parent cancelled: sets parent_cancelled, cascades to attached child & clears children list
  action scopeParentCancel = all {
    not(parent_cancelled),
    parent_cancelled' = true,
    if (child_attached) {
      all {
        child_cancelled' = true,
        child_attached' = false,
      }
    } else {
      all {
        child_cancelled' = child_cancelled,
        child_attached' = child_attached,
      }
    },
    scope_phase' = scope_phase,
    timer_st' = timer_st,
    keepUch,
    keepPool,
  }

  // Scope exits (normal or exception): disarms timer (if ACTIVE -> CANCELLED) & detaches child from parent
  action scopeExit = all {
    scope_phase == 1,
    scope_phase' = 2,
    child_attached' = false,
    timer_st' = if (timer_st == 1) 3 else timer_st,
    parent_cancelled' = parent_cancelled,
    child_cancelled' = child_cancelled,
    keepUch,
    keepPool,
  }

  action step = any {
    uchProducerAdmit(1),
    uchProducerAdmit(2),
    uchProducerEnqueueAndWake,
    uchClose,
    uchReceiverFastBatch,
    uchReceiverObserveEof,
    uchReceiverParkEnqueue,
    uchReceiverCommitPark,
    uchTimerFire,
    uchReceiverReset,

    poolSubmitBegin,
    poolSubmitEnqueueOk,
    poolSubmitRejectOrTimeout(false),
    poolSubmitRejectOrTimeout(true),
    poolSubmitReset,
    poolWorkerProcess,
    poolCloseMark,
    poolCloseChannel,
    poolWorkerExit,

    scopeEnter,
    scopeTimerFire,
    scopeParentCancel,
    scopeExit,
  }

  // =========================================================================
  // Safety Invariants
  // =========================================================================
  val uchConservationInv =
    uch_len >= 0 and uch_enq >= 0 and uch_enq <= uch_len and
    uch_consumed + uch_len == uch_sent

  val uchNoPrematureEofInv =
    (uch_rx_phase == 5) implies (uch_closed and uch_len == 0 and uch_enq == 0)

  val uchSingleWakeInv =
    uch_wakes <= 1

  val poolPendingAndCloseBarrierInv =
    pool_pending >= 0 and
    pool_q_len >= 0 and pool_q_len <= POOL_CAP and
    (pool_q_closed implies (pool_closed and pool_pending == 0)) and
    (pool_sub_phase == 1 implies (pool_pending == 1 and not(pool_q_closed))) and
    (pool_worker_done implies (pool_q_closed and pool_q_len == 0 and pool_completed == pool_submitted))

  val scopeCleanExitAndCascadeInv =
    // Zero timer leak & zero parent-child leak after scope exit
    ((scope_phase == 2) implies (not(child_attached) and timer_st != 1)) and
    // Fired timer always cancelled child
    ((timer_st == 2) implies child_cancelled) and
    // Parent cancelled while attached always cascaded to child
    ((parent_cancelled and child_attached) implies child_cancelled)

  val Inv =
    uchConservationInv and
    uchNoPrematureEofInv and
    uchSingleWakeInv and
    poolPendingAndCloseBarrierInv and
    scopeCleanExitAndCascadeInv

  // =========================================================================
  // Deterministic Unit Traces (run *Test)
  // =========================================================================

  // 1. Unbounded batch receive parks, producer admits 2 + enqueues -> wakes -> drains batch -> close -> EOF
  run uchBatchParkWakeAndEofTest =
    init
      .then(uchReceiverParkEnqueue)
      .then(uchReceiverCommitPark)
      .then(uchProducerAdmit(2))
      .then(uchProducerEnqueueAndWake)
      .then(uchProducerEnqueueAndWake)
      .then(uchReceiverFastBatch)
      .then(uchReceiverReset)
      .then(uchClose)
      .then(uchReceiverObserveEof)
      .expect(Inv and uch_consumed == 2 and uch_rx_phase == 5)

  // 2. Unbounded batch receive times out while parked, unlinks cleanly, then later drains items
  run uchBatchTimeoutThenDrainTest =
    init
      .then(uchReceiverParkEnqueue)
      .then(uchReceiverCommitPark)
      .then(uchTimerFire)
      .expect(Inv and uch_rx_phase == 6 and not(uch_in_queue) and uch_wakes == 1)
      .then(uchReceiverReset)
      .then(uchProducerAdmit(2))
      .then(uchProducerEnqueueAndWake)
      .then(uchProducerEnqueueAndWake)
      .then(uchReceiverFastBatch)
      .expect(Inv and uch_consumed == 2)

  // 3. Unbounded batch receive early-woken during ARMING retries without losing items
  run uchBatchEarlyWakeDuringArmingTest =
    init
      .then(uchReceiverParkEnqueue)
      .then(uchProducerAdmit(1))
      .then(uchProducerEnqueueAndWake)
      .then(uchReceiverCommitPark)
      .then(uchReceiverFastBatch)
      .expect(Inv and uch_consumed == 1 and uch_wakes == 0)

  // 4. Pool full -> submit-timeout times out while close waits for pending == 0 -> clean drain & exit
  run poolTimeoutDuringCloseBarrierTest =
    init
      .then(poolSubmitBegin).then(poolSubmitEnqueueOk).then(poolSubmitReset)
      .then(poolSubmitBegin).then(poolSubmitEnqueueOk).then(poolSubmitReset)
      .then(poolSubmitBegin) // 3rd submit admitted, q full
      .then(poolCloseMark)   // close! called concurrently while pending == 1
      .then(poolSubmitRejectOrTimeout(true)) // times out -> pending drops to 0
      .then(poolCloseChannel)
      .then(poolWorkerProcess)
      .then(poolWorkerProcess)
      .then(poolWorkerExit)
      .expect(Inv and pool_worker_done and pool_completed == 2 and pool_submitted == 2)

  // 5. Cancel scope: timer fires inside scope -> child cancelled, parent stays uncancelled, clean exit
  run cancelScopeTimeoutIsolationTest =
    init
      .then(scopeEnter)
      .then(scopeTimerFire)
      .then(scopeExit)
      .expect(Inv and child_cancelled and not(parent_cancelled) and not(child_attached) and timer_st == 2)

  // 6. Cancel scope: parent cancels mid-scope -> cascades to child, exit disarms timer cleanly
  run cancelScopeParentCascadeAndDisarmTest =
    init
      .then(scopeEnter)
      .then(scopeParentCancel)
      .then(scopeExit)
      .expect(Inv and child_cancelled and parent_cancelled and not(child_attached) and timer_st == 3)
}
