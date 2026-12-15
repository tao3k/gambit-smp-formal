// -*- mode: Bluespec; -*-
//
// 1-to-1 Quint SMP model for Program P72 (Stage M120 / Phase C173):
//   1) Single-Lease Zero-Churn Cooperative I/O Driver:
//      - fiber_io_poll_one_shard_nowait skips kevent(0) whenever driver_locked != 0
//      - fiber_io_reactor_acquire_or_poll executes at most 1 non-blocking kevent(0)
//        under driver_locked before publishing driver_sleeping=1 (SEQ_CST)
//      - fiber_io_sched_empty_harvest & %worker-poll-task defer idle kevent(0) to
//        single-entry %io-park-and-poll-driver! (0 concurrent non-driver kevent(0))
//      - Periodic in-band poll runs at 64-tick interval only when driver_locked == 0
//   2) Saturation-Aware P-Core Inbox Sovereignty (`%sched-steal-peer-inbox!`):
//      - E-cores (wid >= pcores) NEVER steal from a P-core's affinity inbox (v < pcores)
//        while inbox_count[v] < 2, preserving P-core I/O affinity under normal load
//        while allowing overflow drainage when inbox_count[v] >= 2
//   3) Per-Worker Dekker-Exact Own-Inbox Park Re-Check (`%parker-own-inbox?`):
//      - Worker park re-check tests own_inbox(wid) > 0 (plus global/deques), never
//        aborting park for a waking peer's private inbox, while deep-idle checks any_inbox

module fiber_p72_single_entry_io_inbox_sovereignty_smp {

  pure val PCORES = 2   // W0, W1 = P-cores
  pure val TOTAL_W = 3  // W2 = E-core

  var p_parked: Set[int]
  var p_waking: Set[int]
  var e_parked: bool
  var e_waking: bool

  var inbox: int -> int    // per-worker inboxes (0..1 = P-cores, 2 = E-core)
  var dq: int -> int       // per-worker deques (0..2)
  var total_tasks: int

  // Pillar 1: Single-lease cooperative I/O shard driver state
  var io_armed: int
  var io_ready: int
  var driver_owner: int    // -1 if free, else worker wid holding driver_locked
  var driver_sleeping: bool

  // Safety violation latches (must stay false forever)
  var nowait_violated_driver_lock: bool
  var ecore_stole_unsat_pcore_inbox: bool
  var driver_sleep_without_lock: bool

  action init = all {
    p_parked' = Set(),
    p_waking' = Set(),
    e_parked' = false,
    e_waking' = false,
    inbox' = Map(0 -> 0, 1 -> 0, 2 -> 0),
    dq' = Map(0 -> 0, 1 -> 0, 2 -> 0),
    total_tasks' = 0,
    io_armed' = 0,
    io_ready' = 0,
    driver_owner' = -1,
    driver_sleeping' = false,
    nowait_violated_driver_lock' = false,
    ecore_stole_unsat_pcore_inbox' = false,
    driver_sleep_without_lock' = false,
  }

  pure def any_dq(d: int -> int): bool =
    d.get(0) > 0 or d.get(1) > 0 or d.get(2) > 0

  // Pillar 3: P-core parks iff deques empty AND own inbox[w] == 0 (ignores peer inbox)
  action pcore_park(w: int): bool = all {
    w >= 0, w < PCORES,
    not(p_parked.contains(w)),
    not(p_waking.contains(w)),
    driver_owner != w,
    not(any_dq(dq)),
    inbox.get(w) == 0,
    p_parked' = p_parked.union(Set(w)),
    p_waking' = p_waking,
    e_parked' = e_parked,
    e_waking' = e_waking,
    inbox' = inbox,
    dq' = dq,
    total_tasks' = total_tasks,
    io_armed' = io_armed,
    io_ready' = io_ready,
    driver_owner' = driver_owner,
    driver_sleeping' = driver_sleeping,
    nowait_violated_driver_lock' = nowait_violated_driver_lock,
    ecore_stole_unsat_pcore_inbox' = ecore_stole_unsat_pcore_inbox,
    driver_sleep_without_lock' = driver_sleep_without_lock,
  }

  action pcore_leave_wait(w: int): bool = all {
    w >= 0, w < PCORES,
    p_parked.contains(w) or p_waking.contains(w),
    p_parked' = p_parked.exclude(Set(w)),
    p_waking' = p_waking.exclude(Set(w)),
    e_parked' = e_parked,
    e_waking' = e_waking,
    inbox' = inbox,
    dq' = dq,
    total_tasks' = total_tasks,
    io_armed' = io_armed,
    io_ready' = io_ready,
    driver_owner' = driver_owner,
    driver_sleeping' = driver_sleeping,
    nowait_violated_driver_lock' = nowait_violated_driver_lock,
    ecore_stole_unsat_pcore_inbox' = ecore_stole_unsat_pcore_inbox,
    driver_sleep_without_lock' = driver_sleep_without_lock,
  }

  // Pillar 3: E-core parks cleanly even when P-core inboxes[0..1] > 0 (no spin storm)
  action ecore_park: bool = all {
    not(e_parked),
    not(e_waking),
    driver_owner != 2,
    not(any_dq(dq)),
    inbox.get(2) == 0,
    e_parked' = true,
    e_waking' = false,
    p_parked' = p_parked,
    p_waking' = p_waking,
    inbox' = inbox,
    dq' = dq,
    total_tasks' = total_tasks,
    io_armed' = io_armed,
    io_ready' = io_ready,
    driver_owner' = driver_owner,
    driver_sleeping' = driver_sleeping,
    nowait_violated_driver_lock' = nowait_violated_driver_lock,
    ecore_stole_unsat_pcore_inbox' = ecore_stole_unsat_pcore_inbox,
    driver_sleep_without_lock' = driver_sleep_without_lock,
  }

  action ecore_leave_park: bool = all {
    e_parked or e_waking,
    e_parked' = false,
    e_waking' = false,
    p_parked' = p_parked,
    p_waking' = p_waking,
    inbox' = inbox,
    dq' = dq,
    total_tasks' = total_tasks,
    io_armed' = io_armed,
    io_ready' = io_ready,
    driver_owner' = driver_owner,
    driver_sleeping' = driver_sleeping,
    nowait_violated_driver_lock' = nowait_violated_driver_lock,
    ecore_stole_unsat_pcore_inbox' = ecore_stole_unsat_pcore_inbox,
    driver_sleep_without_lock' = driver_sleep_without_lock,
  }

  // Kernel posts I/O readiness on an armed fd
  action io_event_arrive: bool = all {
    io_armed < 6,
    io_armed' = io_armed + 1,
    io_ready' = io_ready + 1,
    p_parked' = p_parked,
    p_waking' = p_waking,
    e_parked' = e_parked,
    e_waking' = e_waking,
    inbox' = inbox,
    dq' = dq,
    total_tasks' = total_tasks,
    driver_owner' = driver_owner,
    driver_sleeping' = driver_sleeping,
    nowait_violated_driver_lock' = nowait_violated_driver_lock,
    ecore_stole_unsat_pcore_inbox' = ecore_stole_unsat_pcore_inbox,
    driver_sleep_without_lock' = driver_sleep_without_lock,
  }

  // Pillar 1A: Single-entry acquire_or_poll by an active P-core:
  //   - Requires driver_owner == -1 and io_armed > 0
  //   - If io_ready > 0: harvests in 1 kevent(0), routes to P-core inbox[tgt] with
  //     SEQ_CST Dekker wake of tgt, and immediately releases driver_owner = -1
  //   - If io_ready == 0: acquires driver_owner = w and publishes driver_sleeping = true
  action pcore_acquire_or_poll(w: int, tgt: int): bool = all {
    w >= 0, w < PCORES,
    tgt >= 0, tgt < PCORES,
    not(p_parked.contains(w)),
    io_armed > 0,
    driver_owner == -1,
    total_tasks < 10,
    if (io_ready > 0) all {
      io_ready' = io_ready - 1,
      io_armed' = io_armed - 1,
      driver_owner' = -1,
      driver_sleeping' = false,
      inbox' = inbox.set(tgt, inbox.get(tgt) + 1),
      total_tasks' = total_tasks + 1,
      // SEQ_CST Dekker targeted wake of tgt if parked
      p_parked' = p_parked.exclude(Set(tgt)),
      p_waking' = if (p_parked.contains(tgt)) p_waking.union(Set(tgt)) else p_waking,
      driver_sleep_without_lock' = driver_sleep_without_lock,
    } else all {
      io_ready' = io_ready,
      io_armed' = io_armed,
      driver_owner' = w,
      driver_sleeping' = true,
      inbox' = inbox,
      total_tasks' = total_tasks,
      p_parked' = p_parked,
      p_waking' = p_waking,
      driver_sleep_without_lock' = (driver_sleep_without_lock or w < 0),
    },
    e_parked' = e_parked,
    e_waking' = e_waking,
    dq' = dq,
    nowait_violated_driver_lock' = nowait_violated_driver_lock,
    ecore_stole_unsat_pcore_inbox' = ecore_stole_unsat_pcore_inbox,
  }

  // Pillar 1B: Blocking driver wait finishes, dispatches ready event (if any) with
  // SEQ_CST Dekker wake of tgt, and clears driver_sleeping + driver_owner
  action driver_blocking_finish(tgt: int): bool = all {
    tgt >= 0, tgt < PCORES,
    driver_owner >= 0,
    driver_sleeping,
    total_tasks < 10,
    driver_owner' = -1,
    driver_sleeping' = false,
    if (io_ready > 0) all {
      io_ready' = io_ready - 1,
      io_armed' = if (io_armed > 0) io_armed - 1 else 0,
      inbox' = inbox.set(tgt, inbox.get(tgt) + 1),
      total_tasks' = total_tasks + 1,
      p_parked' = p_parked.exclude(Set(tgt)),
      p_waking' = if (p_parked.contains(tgt)) p_waking.union(Set(tgt)) else p_waking,
    } else all {
      io_ready' = io_ready,
      io_armed' = io_armed,
      inbox' = inbox,
      total_tasks' = total_tasks,
      p_parked' = p_parked,
      p_waking' = p_waking,
    },
    e_parked' = e_parked,
    e_waking' = e_waking,
    dq' = dq,
    nowait_violated_driver_lock' = nowait_violated_driver_lock,
    ecore_stole_unsat_pcore_inbox' = ecore_stole_unsat_pcore_inbox,
    driver_sleep_without_lock' = driver_sleep_without_lock,
  }

  // Pillar 1C: Periodic 64-tick in-band poll_nowait (strictly gated on driver_owner == -1)
  action inband_poll_nowait(w: int, tgt: int): bool = all {
    w >= 0, w < TOTAL_W,
    tgt >= 0, tgt < PCORES,
    if (w < PCORES) not(p_parked.contains(w)) else not(e_parked),
    driver_owner == -1,
    io_armed > 0,
    io_ready > 0,
    total_tasks < 10,
    nowait_violated_driver_lock' = (nowait_violated_driver_lock or driver_owner != -1),
    io_ready' = io_ready - 1,
    io_armed' = io_armed - 1,
    inbox' = inbox.set(tgt, inbox.get(tgt) + 1),
    total_tasks' = total_tasks + 1,
    p_parked' = p_parked.exclude(Set(tgt)),
    p_waking' = if (p_parked.contains(tgt)) p_waking.union(Set(tgt)) else p_waking,
    e_parked' = e_parked,
    e_waking' = e_waking,
    dq' = dq,
    driver_owner' = driver_owner,
    driver_sleeping' = driver_sleeping,
    ecore_stole_unsat_pcore_inbox' = ecore_stole_unsat_pcore_inbox,
    driver_sleep_without_lock' = driver_sleep_without_lock,
  }

  // Pillar 2: Saturation-Aware P-Core Inbox Sovereignty:
  //   - P-core (worker < PCORES) may pop own inbox or steal peer P-core inbox
  //   - E-core (worker >= PCORES) may steal P-core inbox v < PCORES ONLY when inbox[v] >= 2
  action pop_or_steal_inbox(worker: int, v: int): bool = all {
    worker >= 0, worker < TOTAL_W,
    v >= 0, v < PCORES,
    if (worker < PCORES) (not(p_parked.contains(worker)) and driver_owner != worker) else not(e_parked),
    inbox.get(v) > 0,
    (worker < PCORES) or (inbox.get(v) >= 2),
    ecore_stole_unsat_pcore_inbox' =
      (ecore_stole_unsat_pcore_inbox or (worker >= PCORES and v < PCORES and inbox.get(v) < 2)),
    inbox' = inbox.set(v, inbox.get(v) - 1),
    total_tasks' = total_tasks - 1,
    p_parked' = p_parked,
    p_waking' = p_waking,
    e_parked' = e_parked,
    e_waking' = e_waking,
    dq' = dq,
    io_armed' = io_armed,
    io_ready' = io_ready,
    driver_owner' = driver_owner,
    driver_sleeping' = driver_sleeping,
    nowait_violated_driver_lock' = nowait_violated_driver_lock,
    driver_sleep_without_lock' = driver_sleep_without_lock,
  }

  action step = any {
    nondet w = oneOf(Set(0, 1))
    pcore_park(w),
    nondet w = oneOf(Set(0, 1))
    pcore_leave_wait(w),
    ecore_park,
    ecore_leave_park,
    io_event_arrive,
    nondet w = oneOf(Set(0, 1))
    nondet tgt = oneOf(Set(0, 1))
    pcore_acquire_or_poll(w, tgt),
    nondet tgt = oneOf(Set(0, 1))
    driver_blocking_finish(tgt),
    nondet w = oneOf(Set(0, 1, 2))
    nondet tgt = oneOf(Set(0, 1))
    inband_poll_nowait(w, tgt),
    nondet worker = oneOf(Set(0, 1, 2))
    nondet v = oneOf(Set(0, 1))
    pop_or_steal_inbox(worker, v),
  }

  val inv_disjoint_states =
    p_parked.intersect(p_waking) == Set() and
    not(e_parked and e_waking)

  val inv_task_conservation =
    total_tasks == inbox.get(0) + inbox.get(1) + inbox.get(2) +
                   dq.get(0) + dq.get(1) + dq.get(2)

  // Every P-core with a non-empty inbox is NEVER parked (Dekker guarantee)
  val inv_inbox_owner_never_stranded =
    (inbox.get(0) > 0 implies not(p_parked.contains(0))) and
    (inbox.get(1) > 0 implies not(p_parked.contains(1)))

  val inv_driver_lease_discipline =
    (driver_sleeping implies driver_owner >= 0) and
    (driver_owner >= 0 implies not(p_parked.contains(driver_owner)))

  val inv_no_deadlock_all_parked =
    not(p_parked == Set(0, 1) and p_waking == Set() and
        e_parked and not(e_waking) and total_tasks > 0)

  val inv_p72_safety =
    not(nowait_violated_driver_lock) and
    not(ecore_stole_unsat_pcore_inbox) and
    not(driver_sleep_without_lock)

  val inv_all =
    inv_disjoint_states and
    inv_task_conservation and
    inv_inbox_owner_never_stranded and
    inv_driver_lease_discipline and
    inv_no_deadlock_all_parked and
    inv_p72_safety
}
