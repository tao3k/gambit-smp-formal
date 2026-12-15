// Stage M29 (Phase C82): Single-Word Waiter-Bit-in-State fiber-semaphore &
// Writer-Fair fiber-rwlock, plus Lazy Broadcast done-ch + Single-Waiter fiber-task.
//
// Verifies:
//   1. fiber-semaphore word = (permits * 2) + has_waiters:
//      - Permits >= 0 always; has_waiters == 1 iff waiters > 0.
//      - Fast release CAS((p*2) -> ((p+n)*2)) never runs while waiters > 0.
//   2. Writer-fair fiber-rwlock word = (readers * 4) + (has_waiters * 2) + writer:
//      - Strict exclusion: writer == 1 implies readers == 0; readers > 0 implies writer == 0.
//      - Fast read-lock checks (word % 4 == 0), guaranteeing writer fairness.
//      - Fast read-unlock handles readers >= 2 even when has_waiters == 1 without spinlock,
//        falling back to dispatch strictly when last reader exits with has_waiters == 1.
//   3. Lazy done-ch + single-waiter fiber-task:
//      - Single waiter parks in waiter_fk with ZERO channel allocation.
//      - On completion, both waiter_fk and lazy done_ch (if materialized) are woken/closed.

module fiber_waitbit_sem_rwlock_and_lazytask_smp {
  // --- Subsystem 1: Waiter-Bit-in-State fiber-semaphore ---
  var sem_word: int       // (permits * 2) + has_waiters
  var sem_waiters: int
  var sem_held: int

  // --- Subsystem 2: Waiter-Bit-in-State Writer-Fair fiber-rwlock ---
  var rw_word: int        // (readers * 4) + (has_waiters * 2) + writer
  var rw_wait_r: int
  var rw_wait_w: int

  // --- Subsystem 3: Lazy done-ch + single-waiter fiber-task ---
  var task_state: int     // 0=RUNNING, 1=OK, 2=ERR
  var task_wfk: bool      // single-waiter slot occupied
  var task_ch_alloc: bool // lazy broadcast channel allocated
  var task_ch_closed: bool
  var task_wfk_woken: bool

  pure def sem_permits(w: int): int = w / 2
  pure def sem_wbit(w: int): int = w % 2

  pure def rw_readers(w: int): int = w / 4
  pure def rw_wbit(w: int): int = (w / 2) % 2
  pure def rw_writer(w: int): int = w % 2

  action init = all {
    sem_word' = 2,        // 1 initial permit, 0 waiters
    sem_waiters' = 0,
    sem_held' = 0,

    rw_word' = 0,
    rw_wait_r' = 0,
    rw_wait_w' = 0,

    task_state' = 0,
    task_wfk' = false,
    task_ch_alloc' = false,
    task_ch_closed' = false,
    task_wfk_woken' = false,
  }

  // --- Subsystem 1: fiber-semaphore ---
  action sem_fast_acquire: bool = all {
    sem_permits(sem_word) > 0,
    sem_word' = sem_word - 2,
    sem_held' = sem_held + 1,
    sem_waiters' = sem_waiters,
    rw_word' = rw_word,
    rw_wait_r' = rw_wait_r,
    rw_wait_w' = rw_wait_w,
    task_state' = task_state,
    task_wfk' = task_wfk,
    task_ch_alloc' = task_ch_alloc,
    task_ch_closed' = task_ch_closed,
    task_wfk_woken' = task_wfk_woken,
  }

  action sem_park_waiter: bool = all {
    sem_permits(sem_word) == 0,
    sem_waiters < 2,
    sem_word' = 1,
    sem_waiters' = sem_waiters + 1,
    sem_held' = sem_held,
    rw_word' = rw_word,
    rw_wait_r' = rw_wait_r,
    rw_wait_w' = rw_wait_w,
    task_state' = task_state,
    task_wfk' = task_wfk,
    task_ch_alloc' = task_ch_alloc,
    task_ch_closed' = task_ch_closed,
    task_wfk_woken' = task_wfk_woken,
  }

  action sem_fast_release: bool = all {
    sem_held > 0,
    sem_wbit(sem_word) == 0,
    sem_word' = sem_word + 2,
    sem_held' = sem_held - 1,
    sem_waiters' = sem_waiters,
    rw_word' = rw_word,
    rw_wait_r' = rw_wait_r,
    rw_wait_w' = rw_wait_w,
    task_state' = task_state,
    task_wfk' = task_wfk,
    task_ch_alloc' = task_ch_alloc,
    task_ch_closed' = task_ch_closed,
    task_wfk_woken' = task_wfk_woken,
  }

  action sem_slow_release_handoff: bool = all {
    sem_held > 0,
    sem_wbit(sem_word) == 1,
    sem_waiters > 0,
    sem_waiters' = sem_waiters - 1,
    // Direct permit handoff to waiter (sem_held unchanged!); clear wait bit if last waiter
    sem_word' = if (sem_waiters == 1) (sem_permits(sem_word) * 2) else sem_word,
    sem_held' = sem_held,
    rw_word' = rw_word,
    rw_wait_r' = rw_wait_r,
    rw_wait_w' = rw_wait_w,
    task_state' = task_state,
    task_wfk' = task_wfk,
    task_ch_alloc' = task_ch_alloc,
    task_ch_closed' = task_ch_closed,
    task_wfk_woken' = task_wfk_woken,
  }

  // --- Subsystem 2: Writer-Fair fiber-rwlock ---
  action rw_fast_read_lock: bool = all {
    rw_word % 4 == 0,
    rw_readers(rw_word) < 3,
    rw_word' = rw_word + 4,
    rw_wait_r' = rw_wait_r,
    rw_wait_w' = rw_wait_w,
    sem_word' = sem_word,
    sem_waiters' = sem_waiters,
    sem_held' = sem_held,
    task_state' = task_state,
    task_wfk' = task_wfk,
    task_ch_alloc' = task_ch_alloc,
    task_ch_closed' = task_ch_closed,
    task_wfk_woken' = task_wfk_woken,
  }

  action rw_fast_write_lock: bool = all {
    rw_word == 0,
    rw_word' = 1,
    rw_wait_r' = rw_wait_r,
    rw_wait_w' = rw_wait_w,
    sem_word' = sem_word,
    sem_waiters' = sem_waiters,
    sem_held' = sem_held,
    task_state' = task_state,
    task_wfk' = task_wfk,
    task_ch_alloc' = task_ch_alloc,
    task_ch_closed' = task_ch_closed,
    task_wfk_woken' = task_wfk_woken,
  }

  action rw_park_writer: bool = all {
    rw_word != 0,
    rw_wait_w < 2,
    rw_wait_w' = rw_wait_w + 1,
    rw_word' = if (rw_wbit(rw_word) == 0) (rw_word + 2) else rw_word,
    rw_wait_r' = rw_wait_r,
    sem_word' = sem_word,
    sem_waiters' = sem_waiters,
    sem_held' = sem_held,
    task_state' = task_state,
    task_wfk' = task_wfk,
    task_ch_alloc' = task_ch_alloc,
    task_ch_closed' = task_ch_closed,
    task_wfk_woken' = task_wfk_woken,
  }

  action rw_park_reader: bool = all {
    rw_word % 4 != 0,
    rw_wait_r < 2,
    rw_wait_r' = rw_wait_r + 1,
    rw_word' = if (rw_wbit(rw_word) == 0) (rw_word + 2) else rw_word,
    rw_wait_w' = rw_wait_w,
    sem_word' = sem_word,
    sem_waiters' = sem_waiters,
    sem_held' = sem_held,
    task_state' = task_state,
    task_wfk' = task_wfk,
    task_ch_alloc' = task_ch_alloc,
    task_ch_closed' = task_ch_closed,
    task_wfk_woken' = task_wfk_woken,
  }

  // Fast read unlock: succeeds without spinlock whenever readers > 1 OR has_waiters == 0!
  action rw_fast_read_unlock: bool = all {
    rw_readers(rw_word) > 0,
    rw_word != 6,
    rw_word' = rw_word - 4,
    rw_wait_r' = rw_wait_r,
    rw_wait_w' = rw_wait_w,
    sem_word' = sem_word,
    sem_waiters' = sem_waiters,
    sem_held' = sem_held,
    task_state' = task_state,
    task_wfk' = task_wfk,
    task_ch_alloc' = task_ch_alloc,
    task_ch_closed' = task_ch_closed,
    task_wfk_woken' = task_wfk_woken,
  }

  // Last reader exits with has_waiters == 1 (rw_word == 6): dispatch waiting writer or readers!
  action rw_slow_last_reader_dispatch: bool = all {
    rw_word == 6,
    if (rw_wait_w > 0) all {
      rw_wait_w' = rw_wait_w - 1,
      rw_wait_r' = rw_wait_r,
      rw_word' = if ((rw_wait_w - 1) + rw_wait_r > 0) 3 else 1,
    } else all {
      rw_wait_w' = 0,
      rw_wait_r' = 0,
      rw_word' = rw_wait_r * 4,
    },
    sem_word' = sem_word,
    sem_waiters' = sem_waiters,
    sem_held' = sem_held,
    task_state' = task_state,
    task_wfk' = task_wfk,
    task_ch_alloc' = task_ch_alloc,
    task_ch_closed' = task_ch_closed,
    task_wfk_woken' = task_wfk_woken,
  }

  action rw_fast_write_unlock: bool = all {
    rw_word == 1,
    rw_word' = 0,
    rw_wait_r' = rw_wait_r,
    rw_wait_w' = rw_wait_w,
    sem_word' = sem_word,
    sem_waiters' = sem_waiters,
    sem_held' = sem_held,
    task_state' = task_state,
    task_wfk' = task_wfk,
    task_ch_alloc' = task_ch_alloc,
    task_ch_closed' = task_ch_closed,
    task_wfk_woken' = task_wfk_woken,
  }

  action rw_slow_write_unlock_dispatch: bool = all {
    rw_word == 3,
    if (rw_wait_w > 0) all {
      rw_wait_w' = rw_wait_w - 1,
      rw_wait_r' = rw_wait_r,
      rw_word' = if ((rw_wait_w - 1) + rw_wait_r > 0) 3 else 1,
    } else all {
      rw_wait_w' = 0,
      rw_wait_r' = 0,
      rw_word' = rw_wait_r * 4,
    },
    sem_word' = sem_word,
    sem_waiters' = sem_waiters,
    sem_held' = sem_held,
    task_state' = task_state,
    task_wfk' = task_wfk,
    task_ch_alloc' = task_ch_alloc,
    task_ch_closed' = task_ch_closed,
    task_wfk_woken' = task_wfk_woken,
  }

  // --- Subsystem 3: Lazy done-ch + single-waiter fiber-task ---
  action task_park_single_waiter: bool = all {
    task_state == 0,
    not(task_wfk),
    not(task_ch_alloc),
    task_wfk' = true,
    task_state' = task_state,
    task_ch_alloc' = task_ch_alloc,
    task_ch_closed' = task_ch_closed,
    task_wfk_woken' = task_wfk_woken,
    sem_word' = sem_word,
    sem_waiters' = sem_waiters,
    sem_held' = sem_held,
    rw_word' = rw_word,
    rw_wait_r' = rw_wait_r,
    rw_wait_w' = rw_wait_w,
  }

  action task_materialize_channel: bool = all {
    not(task_ch_alloc),
    task_ch_alloc' = true,
    task_ch_closed' = (task_state != 0),
    task_state' = task_state,
    task_wfk' = task_wfk,
    task_wfk_woken' = task_wfk_woken,
    sem_word' = sem_word,
    sem_waiters' = sem_waiters,
    sem_held' = sem_held,
    rw_word' = rw_word,
    rw_wait_r' = rw_wait_r,
    rw_wait_w' = rw_wait_w,
  }

  action task_complete_ok: bool = all {
    task_state == 0,
    task_state' = 1,
    task_wfk' = false,
    task_wfk_woken' = if (task_wfk) true else task_wfk_woken,
    task_ch_closed' = if (task_ch_alloc) true else task_ch_closed,
    task_ch_alloc' = task_ch_alloc,
    sem_word' = sem_word,
    sem_waiters' = sem_waiters,
    sem_held' = sem_held,
    rw_word' = rw_word,
    rw_wait_r' = rw_wait_r,
    rw_wait_w' = rw_wait_w,
  }

  action step = any {
    sem_fast_acquire,
    sem_park_waiter,
    sem_fast_release,
    sem_slow_release_handoff,
    rw_fast_read_lock,
    rw_fast_write_lock,
    rw_park_writer,
    rw_park_reader,
    rw_fast_read_unlock,
    rw_slow_last_reader_dispatch,
    rw_fast_write_unlock,
    rw_slow_write_unlock_dispatch,
    task_park_single_waiter,
    task_materialize_channel,
    task_complete_ok,
  }

  // --- Safety Invariants ---
  val inv_sem: bool =
    sem_permits(sem_word) >= 0 and
    sem_held >= 0 and
    sem_permits(sem_word) + sem_held == 1 and
    (sem_waiters > 0 iff sem_wbit(sem_word) == 1)

  val inv_rw: bool =
    not(rw_writer(rw_word) == 1 and rw_readers(rw_word) > 0) and
    ((rw_wait_r + rw_wait_w > 0) iff rw_wbit(rw_word) == 1) and
    (rw_word == 0 implies (rw_wait_r == 0 and rw_wait_w == 0))

  val inv_task: bool =
    (task_state != 0 implies not(task_wfk)) and
    ((task_state != 0 and task_ch_alloc) implies task_ch_closed)

  val inv_all: bool = all { inv_sem, inv_rw, inv_task }

  // --- Deterministic Unit Tests (5/5) ---
  run semWaitBitHandoffTest =
    init
      .then(sem_fast_acquire)
      .then(sem_park_waiter)
      .expect(sem_wbit(sem_word) == 1 and sem_waiters == 1)
      .then(sem_slow_release_handoff)
      .expect(sem_wbit(sem_word) == 0 and sem_waiters == 0 and sem_held == 1 and inv_all)

  run rwlockFastMultiReaderWithWaiterTest =
    init
      .then(rw_fast_read_lock)
      .then(rw_fast_read_lock)
      .then(rw_park_writer)
      .expect(rw_readers(rw_word) == 2 and rw_wbit(rw_word) == 1)
      .then(rw_fast_read_unlock)
      .expect(rw_word == 6 and inv_all)
      .then(rw_slow_last_reader_dispatch)
      .expect(rw_word == 1 and rw_wait_w == 0 and inv_all)

  run rwlockWriteToReadersBroadcastTest =
    init
      .then(rw_fast_write_lock)
      .then(rw_park_reader)
      .then(rw_park_reader)
      .expect(rw_word == 3 and rw_wait_r == 2)
      .then(rw_slow_write_unlock_dispatch)
      .expect(rw_readers(rw_word) == 2 and rw_wbit(rw_word) == 0 and inv_all)

  run taskSingleWaiterZeroChannelAllocTest =
    init
      .then(task_park_single_waiter)
      .expect(task_wfk and not(task_ch_alloc))
      .then(task_complete_ok)
      .expect(task_wfk_woken and not(task_ch_alloc) and inv_all)

  run taskLazyChannelAfterCompleteTest =
    init
      .then(task_complete_ok)
      .then(task_materialize_channel)
      .expect(task_ch_alloc and task_ch_closed and inv_all)
}
