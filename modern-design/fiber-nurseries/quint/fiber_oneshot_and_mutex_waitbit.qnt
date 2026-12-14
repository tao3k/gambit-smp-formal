// Protocol (Protocol): Lock-Free Single-Word 7-State fiber-oneshot Channel
// & Waiter-Bit-in-State Zero-seq_cst Fused fiber-mutex.
//
// Verifies:
//   1. fiber-oneshot linearizes send (0->1->2 or 4->5), close (0->6 or 4->5),
//      and receiver park (0->3->4) on a single atomic state word:
//      - At most one delivery (value OR eof) ever occurs.
//      - Receiver never strands in WAITING (4) once send or close executes.
//      - Value is always visible before state becomes SENT (2).
//   2. Waiter-bit-in-state fiber-mutex (0=FREE, 1=LOCKED, 3=LOCKED|WAITERS):
//      - Strict mutual exclusion (owners <= 1 at all states).
//      - Waiters > 0 implies state == 3 (waiter bit preserved).
//      - Fast-path unlock CAS(1 -> 0) never runs while waiters > 0.
//      - Direct ownership handoff on contended unlock wakes exactly 1 waiter
//        without dropping mutual exclusion.

module fiber_oneshot_and_mutex_waitbit {
  // --- Subsystem 1: Lock-Free 7-State fiber-oneshot ---
  // 0=EMPTY, 1=SENDING, 2=SENT, 3=PARKING, 4=WAITING, 5=HANDOFF, 6=CLOSED
  var os_state: int
  var os_val_written: bool
  var os_fk_written: bool
  var os_deliveries: int
  var os_recv_done: bool
  var os_recv_val: int // 0=none, 1=payload, 2=eof

  // --- Subsystem 2: Waiter-Bit-in-State fiber-mutex ---
  // mtx_state: 0=FREE, 1=LOCKED(no waiters), 3=LOCKED(has waiters)
  var mtx_state: int
  var mtx_owners: int
  var mtx_waiters: int
  var mtx_unlocks: int

  action init = all {
    os_state' = 0,
    os_val_written' = false,
    os_fk_written' = false,
    os_deliveries' = 0,
    os_recv_done' = false,
    os_recv_val' = 0,

    mtx_state' = 0,
    mtx_owners' = 0,
    mtx_waiters' = 0,
    mtx_unlocks' = 0,
  }

  // --- Subsystem 1 actions (fiber-oneshot) ---
  action os_send_begin_empty: bool = all {
    os_state == 0,
    os_state' = 1,
    os_val_written' = true,
    os_fk_written' = os_fk_written,
    os_deliveries' = os_deliveries,
    os_recv_done' = os_recv_done,
    os_recv_val' = os_recv_val,
    mtx_state' = mtx_state,
    mtx_owners' = mtx_owners,
    mtx_waiters' = mtx_waiters,
    mtx_unlocks' = mtx_unlocks,
  }

  action os_send_commit_sent: bool = all {
    os_state == 1,
    os_val_written,
    os_state' = 2,
    os_deliveries' = os_deliveries + 1,
    os_val_written' = os_val_written,
    os_fk_written' = os_fk_written,
    os_recv_done' = os_recv_done,
    os_recv_val' = os_recv_val,
    mtx_state' = mtx_state,
    mtx_owners' = mtx_owners,
    mtx_waiters' = mtx_waiters,
    mtx_unlocks' = mtx_unlocks,
  }

  action os_recv_park_begin: bool = all {
    os_state == 0,
    not(os_recv_done),
    os_state' = 3,
    os_fk_written' = true,
    os_val_written' = os_val_written,
    os_deliveries' = os_deliveries,
    os_recv_done' = os_recv_done,
    os_recv_val' = os_recv_val,
    mtx_state' = mtx_state,
    mtx_owners' = mtx_owners,
    mtx_waiters' = mtx_waiters,
    mtx_unlocks' = mtx_unlocks,
  }

  action os_recv_park_publish: bool = all {
    os_state == 3,
    os_fk_written,
    os_state' = 4,
    os_val_written' = os_val_written,
    os_fk_written' = os_fk_written,
    os_deliveries' = os_deliveries,
    os_recv_done' = os_recv_done,
    os_recv_val' = os_recv_val,
    mtx_state' = mtx_state,
    mtx_owners' = mtx_owners,
    mtx_waiters' = mtx_waiters,
    mtx_unlocks' = mtx_unlocks,
  }

  action os_send_handoff_waiting: bool = all {
    os_state == 4,
    os_fk_written,
    os_state' = 5,
    os_deliveries' = os_deliveries + 1,
    os_recv_done' = true,
    os_recv_val' = 1,
    os_val_written' = os_val_written,
    os_fk_written' = false,
    mtx_state' = mtx_state,
    mtx_owners' = mtx_owners,
    mtx_waiters' = mtx_waiters,
    mtx_unlocks' = mtx_unlocks,
  }

  action os_close_empty: bool = all {
    os_state == 0,
    os_state' = 6,
    os_deliveries' = os_deliveries + 1,
    os_val_written' = os_val_written,
    os_fk_written' = os_fk_written,
    os_recv_done' = os_recv_done,
    os_recv_val' = os_recv_val,
    mtx_state' = mtx_state,
    mtx_owners' = mtx_owners,
    mtx_waiters' = mtx_waiters,
    mtx_unlocks' = mtx_unlocks,
  }

  action os_close_waiting: bool = all {
    os_state == 4,
    os_fk_written,
    os_state' = 5,
    os_deliveries' = os_deliveries + 1,
    os_recv_done' = true,
    os_recv_val' = 2,
    os_val_written' = os_val_written,
    os_fk_written' = false,
    mtx_state' = mtx_state,
    mtx_owners' = mtx_owners,
    mtx_waiters' = mtx_waiters,
    mtx_unlocks' = mtx_unlocks,
  }

  action os_recv_fast_consume: bool = all {
    (os_state == 2 or os_state == 6),
    not(os_recv_done),
    os_recv_done' = true,
    os_recv_val' = if (os_state == 2) 1 else 2,
    os_state' = os_state,
    os_val_written' = os_val_written,
    os_fk_written' = os_fk_written,
    os_deliveries' = os_deliveries,
    mtx_state' = mtx_state,
    mtx_owners' = mtx_owners,
    mtx_waiters' = mtx_waiters,
    mtx_unlocks' = mtx_unlocks,
  }

  // --- Subsystem 2 actions (waiter-bit-in-state fiber-mutex) ---
  action mtx_fast_lock: bool = all {
    mtx_state == 0,
    mtx_state' = 1,
    mtx_owners' = mtx_owners + 1,
    mtx_waiters' = mtx_waiters,
    mtx_unlocks' = mtx_unlocks,
    os_state' = os_state,
    os_val_written' = os_val_written,
    os_fk_written' = os_fk_written,
    os_deliveries' = os_deliveries,
    os_recv_done' = os_recv_done,
    os_recv_val' = os_recv_val,
  }

  action mtx_park_waiter: bool = all {
    (mtx_state == 1 or mtx_state == 3),
    mtx_waiters < 3,
    mtx_state' = 3,
    mtx_waiters' = mtx_waiters + 1,
    mtx_owners' = mtx_owners,
    mtx_unlocks' = mtx_unlocks,
    os_state' = os_state,
    os_val_written' = os_val_written,
    os_fk_written' = os_fk_written,
    os_deliveries' = os_deliveries,
    os_recv_done' = os_recv_done,
    os_recv_val' = os_recv_val,
  }

  // Uncontended unlock: single release CAS(1 -> 0), 0 seq_cst!
  action mtx_fast_unlock: bool = all {
    mtx_state == 1,
    mtx_owners == 1,
    mtx_state' = 0,
    mtx_owners' = 0,
    mtx_waiters' = mtx_waiters,
    mtx_unlocks' = mtx_unlocks + 1,
    os_state' = os_state,
    os_val_written' = os_val_written,
    os_fk_written' = os_fk_written,
    os_deliveries' = os_deliveries,
    os_recv_done' = os_recv_done,
    os_recv_val' = os_recv_val,
  }

  // Contended unlock (state == 3): direct ownership handoff to 1 waiter!
  action mtx_slow_unlock_handoff: bool = all {
    mtx_state == 3,
    mtx_owners == 1,
    mtx_waiters > 0,
    mtx_waiters' = mtx_waiters - 1,
    // Clear waiter bit if last waiter popped, else preserve 3
    mtx_state' = if (mtx_waiters == 1) 1 else 3,
    mtx_owners' = 1, // direct handoff keeps owners == 1
    mtx_unlocks' = mtx_unlocks + 1,
    os_state' = os_state,
    os_val_written' = os_val_written,
    os_fk_written' = os_fk_written,
    os_deliveries' = os_deliveries,
    os_recv_done' = os_recv_done,
    os_recv_val' = os_recv_val,
  }

  action step = any {
    os_send_begin_empty,
    os_send_commit_sent,
    os_recv_park_begin,
    os_recv_park_publish,
    os_send_handoff_waiting,
    os_close_empty,
    os_close_waiting,
    os_recv_fast_consume,
    mtx_fast_lock,
    mtx_park_waiter,
    mtx_fast_unlock,
    mtx_slow_unlock_handoff,
  }

  // --- Safety Invariants ---
  val inv_oneshot: bool =
    os_deliveries <= 1 and
    (os_state == 2 implies os_val_written) and
    (os_state == 4 implies os_fk_written) and
    (os_recv_done implies os_deliveries == 1)

  val inv_mutex: bool =
    (mtx_state == 0 or mtx_state == 1 or mtx_state == 3) and
    mtx_owners >= 0 and mtx_owners <= 1 and
    (mtx_state == 0 implies (mtx_owners == 0 and mtx_waiters == 0)) and
    (mtx_state == 1 implies (mtx_owners == 1 and mtx_waiters == 0)) and
    (mtx_state == 3 implies (mtx_owners == 1 and mtx_waiters > 0))

  val inv_all: bool = all {
    inv_oneshot,
    inv_mutex,
  }

  // --- Deterministic Unit Tests (5/5) ---
  run oneshotSendBeforeRecvTest =
    init
      .then(os_send_begin_empty)
      .then(os_send_commit_sent)
      .then(os_recv_fast_consume)
      .expect(os_recv_done and os_recv_val == 1 and os_deliveries == 1 and inv_all)

  run oneshotRecvParkThenSendHandoffTest =
    init
      .then(os_recv_park_begin)
      .then(os_recv_park_publish)
      .then(os_send_handoff_waiting)
      .expect(os_recv_done and os_recv_val == 1 and os_state == 5 and inv_all)

  run oneshotCloseWakesWaitingRecvTest =
    init
      .then(os_recv_park_begin)
      .then(os_recv_park_publish)
      .then(os_close_waiting)
      .expect(os_recv_done and os_recv_val == 2 and os_deliveries == 1 and inv_all)

  run mutexUncontendedFastCycleTest =
    init
      .then(mtx_fast_lock)
      .expect(mtx_state == 1 and mtx_owners == 1)
      .then(mtx_fast_unlock)
      .expect(mtx_state == 0 and mtx_owners == 0 and mtx_unlocks == 1 and inv_all)

  run mutexContendedWaitBitHandoffTest =
    init
      .then(mtx_fast_lock)
      .then(mtx_park_waiter)
      .then(mtx_park_waiter)
      .expect(mtx_state == 3 and mtx_waiters == 2 and mtx_owners == 1)
      .then(mtx_slow_unlock_handoff)
      .expect(mtx_state == 3 and mtx_waiters == 1 and mtx_owners == 1)
      .then(mtx_slow_unlock_handoff)
      .expect(mtx_state == 1 and mtx_waiters == 0 and mtx_owners == 1)
      .then(mtx_fast_unlock)
      .expect(mtx_state == 0 and mtx_owners == 0 and inv_all)
}
