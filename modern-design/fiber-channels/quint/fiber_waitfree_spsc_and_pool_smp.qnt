// Stage M27 (Phase C80): Wait-Free LDADDL SPSC Consumer Pop, Deferred
// Spawn-Wake Coalescing, and Structured Bounded Fiber Pool (fiber-pool).
//
// Verifies:
//   1. Wait-free fetch_add(head, +2) on SPSC consumer pop preserves bit 0
//      (tx_wait) atomically under concurrent producer CAS(head, rh, rh | 1)
//      and never loses a wakeup.
//   2. Deferred spawn-wake coalescing (wake on dq_len < 2 or periodic stride,
//      plus mandatory flush-wake before spawner parks) never strands a task
//      when all workers are asleep.
//   3. Structured fiber-pool enforces bounded queueing, exact job conservation
//      across exceptions, rejection after close!, and complete drain before
//      worker exit.

module fiber_waitfree_spsc_and_pool_smp {
  pure val CAP = 2
  pure val POOL_WORKERS = 2
  pure val POOL_QCAP = 2

  // --- Subsystem 1: Wait-free LDADDL SPSC pop + tx_wait Dekker ---
  var spsc_tail: int          // producer cursor
  var spsc_head_word: int     // (head_pos * 2) + tx_wait_bit
  var spsc_prod_parked: bool
  var spsc_prod_sent: int
  var spsc_cons_got: int

  // --- Subsystem 2: Deferred spawn-wake coalescing ---
  var spawner_active: bool
  var spawner_flushed: bool
  var dq_len: int
  var worker_asleep: bool
  var wake_signal: bool
  var tasks_done: int

  // --- Subsystem 3: Structured fiber-pool ---
  var pool_closed: bool
  var pool_accepted: int
  var pool_queued: int
  var pool_inflight: int
  var pool_done_ok: int
  var pool_done_err: int
  var pool_workers_alive: int

  pure def head_pos(hw: int): int = hw / 2
  pure def tx_wait_bit(hw: int): int = hw % 2

  action init = all {
    spsc_tail' = 0,
    spsc_head_word' = 0,
    spsc_prod_parked' = false,
    spsc_prod_sent' = 0,
    spsc_cons_got' = 0,

    spawner_active' = true,
    spawner_flushed' = false,
    dq_len' = 0,
    worker_asleep' = true,
    wake_signal' = false,
    tasks_done' = 0,

    pool_closed' = false,
    pool_accepted' = 0,
    pool_queued' = 0,
    pool_inflight' = 0,
    pool_done_ok' = 0,
    pool_done_err' = 0,
    pool_workers_alive' = POOL_WORKERS,
  }

  // --- Subsystem 1 actions ---
  action spsc_prod_push: bool = all {
    not(spsc_prod_parked),
    spsc_tail - head_pos(spsc_head_word) < CAP,
    spsc_tail' = spsc_tail + 1,
    spsc_prod_sent' = spsc_prod_sent + 1,
    spsc_head_word' = spsc_head_word,
    spsc_prod_parked' = spsc_prod_parked,
    spsc_cons_got' = spsc_cons_got,
    spawner_active' = spawner_active,
    spawner_flushed' = spawner_flushed,
    dq_len' = dq_len,
    worker_asleep' = worker_asleep,
    wake_signal' = wake_signal,
    tasks_done' = tasks_done,
    pool_closed' = pool_closed,
    pool_accepted' = pool_accepted,
    pool_queued' = pool_queued,
    pool_inflight' = pool_inflight,
    pool_done_ok' = pool_done_ok,
    pool_done_err' = pool_done_err,
    pool_workers_alive' = pool_workers_alive,
  }

  action spsc_prod_park_full: bool = all {
    not(spsc_prod_parked),
    spsc_tail - head_pos(spsc_head_word) == CAP,
    // Set tx_wait bit (bit 0) atomically while preserving head_pos
    spsc_head_word' = head_pos(spsc_head_word) * 2 + 1,
    spsc_prod_parked' = true,
    spsc_tail' = spsc_tail,
    spsc_prod_sent' = spsc_prod_sent,
    spsc_cons_got' = spsc_cons_got,
    spawner_active' = spawner_active,
    spawner_flushed' = spawner_flushed,
    dq_len' = dq_len,
    worker_asleep' = worker_asleep,
    wake_signal' = wake_signal,
    tasks_done' = tasks_done,
    pool_closed' = pool_closed,
    pool_accepted' = pool_accepted,
    pool_queued' = pool_queued,
    pool_inflight' = pool_inflight,
    pool_done_ok' = pool_done_ok,
    pool_done_err' = pool_done_err,
    pool_workers_alive' = pool_workers_alive,
  }

  // Wait-free LDADDL(head_word, +2): advances head_pos by 1, preserves tx_wait bit!
  // If old tx_wait == 1 and producer is parked, wakes producer and clears tx_wait.
  action spsc_cons_ldadd_pop: bool = {
    val hp = head_pos(spsc_head_word)
    val old_tw = tx_wait_bit(spsc_head_word)
    val after_ldadd = spsc_head_word + 2
    all {
      hp < spsc_tail,
      spsc_cons_got' = spsc_cons_got + 1,
      spsc_head_word' = if (old_tw == 1 and spsc_prod_parked) (head_pos(after_ldadd) * 2) else after_ldadd,
      spsc_prod_parked' = if (old_tw == 1) false else spsc_prod_parked,
      spsc_tail' = spsc_tail,
      spsc_prod_sent' = spsc_prod_sent,
      spawner_active' = spawner_active,
      spawner_flushed' = spawner_flushed,
      dq_len' = dq_len,
      worker_asleep' = worker_asleep,
      wake_signal' = wake_signal,
      tasks_done' = tasks_done,
      pool_closed' = pool_closed,
      pool_accepted' = pool_accepted,
      pool_queued' = pool_queued,
      pool_inflight' = pool_inflight,
      pool_done_ok' = pool_done_ok,
      pool_done_err' = pool_done_err,
      pool_workers_alive' = pool_workers_alive,
    }
  }

  // --- Subsystem 2 actions: Deferred spawn-wake coalescing ---
  action spawn_push: bool = all {
    spawner_active,
    dq_len < 6,
    dq_len' = dq_len + 1,
    // Wake immediately when dq was empty or on stride boundary
    wake_signal' = if (dq_len < 2 or (dq_len % 4 == 0)) true else wake_signal,
    spawner_active' = spawner_active,
    spawner_flushed' = spawner_flushed,
    worker_asleep' = worker_asleep,
    tasks_done' = tasks_done,
    spsc_tail' = spsc_tail,
    spsc_head_word' = spsc_head_word,
    spsc_prod_parked' = spsc_prod_parked,
    spsc_prod_sent' = spsc_prod_sent,
    spsc_cons_got' = spsc_cons_got,
    pool_closed' = pool_closed,
    pool_accepted' = pool_accepted,
    pool_queued' = pool_queued,
    pool_inflight' = pool_inflight,
    pool_done_ok' = pool_done_ok,
    pool_done_err' = pool_done_err,
    pool_workers_alive' = pool_workers_alive,
  }

  // Spawner stops spawning and parks: mandatory flush-wake if dq_len > 0
  action spawner_flush_and_park: bool = all {
    spawner_active,
    spawner_active' = false,
    spawner_flushed' = true,
    wake_signal' = if (dq_len > 0) true else wake_signal,
    dq_len' = dq_len,
    worker_asleep' = worker_asleep,
    tasks_done' = tasks_done,
    spsc_tail' = spsc_tail,
    spsc_head_word' = spsc_head_word,
    spsc_prod_parked' = spsc_prod_parked,
    spsc_prod_sent' = spsc_prod_sent,
    spsc_cons_got' = spsc_cons_got,
    pool_closed' = pool_closed,
    pool_accepted' = pool_accepted,
    pool_queued' = pool_queued,
    pool_inflight' = pool_inflight,
    pool_done_ok' = pool_done_ok,
    pool_done_err' = pool_done_err,
    pool_workers_alive' = pool_workers_alive,
  }

  action worker_wake_and_run: bool = all {
    worker_asleep,
    wake_signal,
    worker_asleep' = false,
    wake_signal' = false,
    dq_len' = dq_len,
    tasks_done' = tasks_done,
    spawner_active' = spawner_active,
    spawner_flushed' = spawner_flushed,
    spsc_tail' = spsc_tail,
    spsc_head_word' = spsc_head_word,
    spsc_prod_parked' = spsc_prod_parked,
    spsc_prod_sent' = spsc_prod_sent,
    spsc_cons_got' = spsc_cons_got,
    pool_closed' = pool_closed,
    pool_accepted' = pool_accepted,
    pool_queued' = pool_queued,
    pool_inflight' = pool_inflight,
    pool_done_ok' = pool_done_ok,
    pool_done_err' = pool_done_err,
    pool_workers_alive' = pool_workers_alive,
  }

  action worker_steal_one: bool = all {
    not(worker_asleep),
    dq_len > 0,
    dq_len' = dq_len - 1,
    tasks_done' = tasks_done + 1,
    worker_asleep' = worker_asleep,
    wake_signal' = wake_signal,
    spawner_active' = spawner_active,
    spawner_flushed' = spawner_flushed,
    spsc_tail' = spsc_tail,
    spsc_head_word' = spsc_head_word,
    spsc_prod_parked' = spsc_prod_parked,
    spsc_prod_sent' = spsc_prod_sent,
    spsc_cons_got' = spsc_cons_got,
    pool_closed' = pool_closed,
    pool_accepted' = pool_accepted,
    pool_queued' = pool_queued,
    pool_inflight' = pool_inflight,
    pool_done_ok' = pool_done_ok,
    pool_done_err' = pool_done_err,
    pool_workers_alive' = pool_workers_alive,
  }

  action worker_sleep_empty: bool = all {
    not(worker_asleep),
    dq_len == 0,
    worker_asleep' = true,
    wake_signal' = wake_signal,
    dq_len' = dq_len,
    tasks_done' = tasks_done,
    spawner_active' = spawner_active,
    spawner_flushed' = spawner_flushed,
    spsc_tail' = spsc_tail,
    spsc_head_word' = spsc_head_word,
    spsc_prod_parked' = spsc_prod_parked,
    spsc_prod_sent' = spsc_prod_sent,
    spsc_cons_got' = spsc_cons_got,
    pool_closed' = pool_closed,
    pool_accepted' = pool_accepted,
    pool_queued' = pool_queued,
    pool_inflight' = pool_inflight,
    pool_done_ok' = pool_done_ok,
    pool_done_err' = pool_done_err,
    pool_workers_alive' = pool_workers_alive,
  }

  // --- Subsystem 3 actions: Structured fiber-pool ---
  action pool_submit: bool = all {
    not(pool_closed),
    pool_queued < POOL_QCAP,
    pool_accepted' = pool_accepted + 1,
    pool_queued' = pool_queued + 1,
    pool_closed' = pool_closed,
    pool_inflight' = pool_inflight,
    pool_done_ok' = pool_done_ok,
    pool_done_err' = pool_done_err,
    pool_workers_alive' = pool_workers_alive,
    spsc_tail' = spsc_tail,
    spsc_head_word' = spsc_head_word,
    spsc_prod_parked' = spsc_prod_parked,
    spsc_prod_sent' = spsc_prod_sent,
    spsc_cons_got' = spsc_cons_got,
    spawner_active' = spawner_active,
    spawner_flushed' = spawner_flushed,
    dq_len' = dq_len,
    worker_asleep' = worker_asleep,
    wake_signal' = wake_signal,
    tasks_done' = tasks_done,
  }

  action pool_worker_start_job: bool = all {
    pool_queued > 0,
    pool_inflight < pool_workers_alive,
    pool_queued' = pool_queued - 1,
    pool_inflight' = pool_inflight + 1,
    pool_closed' = pool_closed,
    pool_accepted' = pool_accepted,
    pool_done_ok' = pool_done_ok,
    pool_done_err' = pool_done_err,
    pool_workers_alive' = pool_workers_alive,
    spsc_tail' = spsc_tail,
    spsc_head_word' = spsc_head_word,
    spsc_prod_parked' = spsc_prod_parked,
    spsc_prod_sent' = spsc_prod_sent,
    spsc_cons_got' = spsc_cons_got,
    spawner_active' = spawner_active,
    spawner_flushed' = spawner_flushed,
    dq_len' = dq_len,
    worker_asleep' = worker_asleep,
    wake_signal' = wake_signal,
    tasks_done' = tasks_done,
  }

  action pool_worker_finish_ok: bool = all {
    pool_inflight > 0,
    pool_inflight' = pool_inflight - 1,
    pool_done_ok' = pool_done_ok + 1,
    pool_closed' = pool_closed,
    pool_accepted' = pool_accepted,
    pool_queued' = pool_queued,
    pool_done_err' = pool_done_err,
    pool_workers_alive' = pool_workers_alive,
    spsc_tail' = spsc_tail,
    spsc_head_word' = spsc_head_word,
    spsc_prod_parked' = spsc_prod_parked,
    spsc_prod_sent' = spsc_prod_sent,
    spsc_cons_got' = spsc_cons_got,
    spawner_active' = spawner_active,
    spawner_flushed' = spawner_flushed,
    dq_len' = dq_len,
    worker_asleep' = worker_asleep,
    wake_signal' = wake_signal,
    tasks_done' = tasks_done,
  }

  // Exception captured into promise: worker stays alive!
  action pool_worker_finish_err: bool = all {
    pool_inflight > 0,
    pool_inflight' = pool_inflight - 1,
    pool_done_err' = pool_done_err + 1,
    pool_workers_alive' = pool_workers_alive,
    pool_closed' = pool_closed,
    pool_accepted' = pool_accepted,
    pool_queued' = pool_queued,
    pool_done_ok' = pool_done_ok,
    spsc_tail' = spsc_tail,
    spsc_head_word' = spsc_head_word,
    spsc_prod_parked' = spsc_prod_parked,
    spsc_prod_sent' = spsc_prod_sent,
    spsc_cons_got' = spsc_cons_got,
    spawner_active' = spawner_active,
    spawner_flushed' = spawner_flushed,
    dq_len' = dq_len,
    worker_asleep' = worker_asleep,
    wake_signal' = wake_signal,
    tasks_done' = tasks_done,
  }

  action pool_close: bool = all {
    not(pool_closed),
    pool_closed' = true,
    pool_accepted' = pool_accepted,
    pool_queued' = pool_queued,
    pool_inflight' = pool_inflight,
    pool_done_ok' = pool_done_ok,
    pool_done_err' = pool_done_err,
    pool_workers_alive' = pool_workers_alive,
    spsc_tail' = spsc_tail,
    spsc_head_word' = spsc_head_word,
    spsc_prod_parked' = spsc_prod_parked,
    spsc_prod_sent' = spsc_prod_sent,
    spsc_cons_got' = spsc_cons_got,
    spawner_active' = spawner_active,
    spawner_flushed' = spawner_flushed,
    dq_len' = dq_len,
    worker_asleep' = worker_asleep,
    wake_signal' = wake_signal,
    tasks_done' = tasks_done,
  }

  action pool_worker_exit_eof: bool = all {
    pool_closed,
    pool_queued == 0,
    pool_workers_alive > pool_inflight,
    pool_workers_alive' = pool_workers_alive - 1,
    pool_closed' = pool_closed,
    pool_accepted' = pool_accepted,
    pool_queued' = pool_queued,
    pool_inflight' = pool_inflight,
    pool_done_ok' = pool_done_ok,
    pool_done_err' = pool_done_err,
    spsc_tail' = spsc_tail,
    spsc_head_word' = spsc_head_word,
    spsc_prod_parked' = spsc_prod_parked,
    spsc_prod_sent' = spsc_prod_sent,
    spsc_cons_got' = spsc_cons_got,
    spawner_active' = spawner_active,
    spawner_flushed' = spawner_flushed,
    dq_len' = dq_len,
    worker_asleep' = worker_asleep,
    wake_signal' = wake_signal,
    tasks_done' = tasks_done,
  }

  action step = any {
    spsc_prod_push,
    spsc_prod_park_full,
    spsc_cons_ldadd_pop,
    spawn_push,
    spawner_flush_and_park,
    worker_wake_and_run,
    worker_steal_one,
    worker_sleep_empty,
    pool_submit,
    pool_worker_start_job,
    pool_worker_finish_ok,
    pool_worker_finish_err,
    pool_close,
    pool_worker_exit_eof,
  }

  // --- Safety Invariants ---
  val inv_spsc_bounds: bool =
    head_pos(spsc_head_word) <= spsc_tail and
    spsc_tail - head_pos(spsc_head_word) <= CAP and
    spsc_prod_sent == spsc_tail and
    spsc_cons_got == head_pos(spsc_head_word)

  val inv_spsc_wait_bit: bool =
    spsc_prod_parked implies tx_wait_bit(spsc_head_word) == 1

  val inv_spawn_no_strand: bool =
    (spawner_flushed and dq_len > 0) implies (not(worker_asleep) or wake_signal)

  val inv_pool_conservation: bool =
    pool_queued >= 0 and pool_queued <= POOL_QCAP and
    pool_inflight >= 0 and pool_inflight <= pool_workers_alive and
    pool_workers_alive >= 0 and pool_workers_alive <= POOL_WORKERS and
    pool_queued + pool_inflight + pool_done_ok + pool_done_err == pool_accepted and
    (pool_workers_alive == 0 implies (pool_closed and pool_queued == 0 and pool_inflight == 0))

  val inv_all: bool = all {
    inv_spsc_bounds,
    inv_spsc_wait_bit,
    inv_spawn_no_strand,
    inv_pool_conservation,
  }

  // --- Deterministic Unit Tests (5/5) ---
  run spscLdaddPreservesWaitBitTest =
    init
      .then(spsc_prod_push)
      .then(spsc_prod_push)
      .then(spsc_prod_park_full)
      .expect(spsc_prod_parked and tx_wait_bit(spsc_head_word) == 1)
      .then(spsc_cons_ldadd_pop)
      .expect(not(spsc_prod_parked) and head_pos(spsc_head_word) == 1 and inv_all)

  run spscLdaddWrapAroundTest =
    init
      .then(spsc_prod_push)
      .then(spsc_cons_ldadd_pop)
      .then(spsc_prod_push)
      .then(spsc_prod_push)
      .then(spsc_cons_ldadd_pop)
      .then(spsc_cons_ldadd_pop)
      .expect(spsc_prod_sent == 3 and spsc_cons_got == 3 and inv_all)

  run deferredSpawnFlushNoStrandTest =
    init
      .then(spawn_push)
      .then(spawn_push)
      .then(spawn_push)
      .then(spawner_flush_and_park)
      .expect(inv_spawn_no_strand and wake_signal)
      .then(worker_wake_and_run)
      .then(worker_steal_one)
      .then(worker_steal_one)
      .then(worker_steal_one)
      .then(worker_sleep_empty)
      .expect(dq_len == 0 and tasks_done == 3 and inv_all)

  run poolExceptionKeepsWorkerAliveTest =
    init
      .then(pool_submit)
      .then(pool_submit)
      .then(pool_worker_start_job)
      .then(pool_worker_finish_err)
      .expect(pool_workers_alive == POOL_WORKERS and pool_done_err == 1)
      .then(pool_worker_start_job)
      .then(pool_worker_finish_ok)
      .expect(pool_done_ok == 1 and pool_done_err == 1 and inv_all)

  run poolCloseDrainCompleteTest =
    init
      .then(pool_submit)
      .then(pool_submit)
      .then(pool_close)
      .then(pool_worker_start_job)
      .then(pool_worker_start_job)
      .then(pool_worker_finish_ok)
      .then(pool_worker_finish_ok)
      .then(pool_worker_exit_eof)
      .then(pool_worker_exit_eof)
      .expect(pool_workers_alive == 0 and pool_done_ok == 2 and inv_all)
}
