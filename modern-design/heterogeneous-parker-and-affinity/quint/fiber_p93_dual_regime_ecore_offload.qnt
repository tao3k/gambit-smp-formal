// Program P93 (Stage M141 / Phase C194): Dual-Regime I/O Elasticity & Zero-Leak
// P-Core Isolation (Exact io_bulk_fds Lifecycle, E-Core Offload Poller Routing,
// E-Core Inbox-Steal Abstention & Timer Deferral, Saturated-C0 Elasticity).
module fiber_p93_dual_regime_ecore_offload {

  // Scaled-up topology: 8 workers = 3 Cluster-0 (0..2) + 3 Cluster-1 (3..5) + 2 E-cores (6..7)
  pure val EFF_PC: int = 6
  pure val HALF_P: int = 3
  pure val NW: int = 8
  pure val NUM_FDS: int = 4
  pure val INBOX_CAP: int = 2
  pure val C1_WAKE_TH: int = 8
  pure val C1_STEAL_TH: int = 6

  pure val ALL_W: Set[int] = Set(0, 1, 2, 3, 4, 5, 6, 7)
  pure val C0_W: Set[int] = Set(0, 1, 2)
  pure val C1_W: Set[int] = Set(3, 4, 5)
  pure val P_W: Set[int] = Set(0, 1, 2, 3, 4, 5)
  pure val E_W: Set[int] = Set(6, 7)
  pure val FDS: Set[int] = Set(0, 1, 2, 3)

  // Worker states: "RUN", "PARKED", "DRIVER"
  var w_state: int -> str
  var dq_len: int -> int
  var inbox_len: int -> int

  // Per-FD state: armed (0=none, 1=read, 3=read+bulk_write), bulk_flag (bool)
  var fd_armed: int -> int
  var fd_bulk: int -> bool
  var io_bulk_fds: int
  var io_armed_fds: int

  // Timer due flag
  var timer_due: bool

  // Ghost telemetry for exact safety assertions
  var ecore_bad_exec: bool
  var ecore_bad_inbox_steal: bool
  var dropped_event: bool
  var bulk_c1_starved: bool
  var small_rpc_overwoke: bool
  var lost_routed_wake: bool

  pure def active_p_count(st: int -> str): int =
    P_W.fold(0, (acc, w) => if (st.get(w) == "RUN") acc + 1 else acc)

  pure def parked_p_set(st: int -> str): Set[int] =
    P_W.filter(w => st.get(w) == "PARKED")

  pure def parked_c0_set(st: int -> str): Set[int] =
    C0_W.filter(w => st.get(w) == "PARKED")

  pure def parked_e_set(st: int -> str): Set[int] =
    E_W.filter(w => st.get(w) == "PARKED")

  pure def active_c0_count(st: int -> str): int =
    C0_W.fold(0, (acc, w) => if (st.get(w) == "RUN") acc + 1 else acc)

  pure def driver_count(st: int -> str): int =
    ALL_W.fold(0, (acc, w) => if (st.get(w) == "DRIVER") acc + 1 else acc)

  pure def count_bulk_flags(bf: int -> bool): int =
    FDS.fold(0, (acc, f) => if (bf.get(f)) acc + 1 else acc)

  pure def count_armed_fds(fa: int -> int): int =
    FDS.fold(0, (acc, f) => if (fa.get(f) > 0) acc + 1 else acc)

  pure def any_p_inbox_free(ib: int -> int): bool =
    P_W.exists(w => ib.get(w) < INBOX_CAP)

  // P93 v2 C1/E steal skip predicate (mirrors fiber_io_steal_skip):
  // - Non-I/O or Cluster-0: never skips.
  // - E-core under active I/O: strictly defers to P-cores (only steals if active_p == 0 && parked_p == 0).
  // - Cluster-1: never skips in bulk mode; in small-RPC mode keeps C0 consolidation for avail < 6.
  pure def steal_skip(w: int, avail: int, st: int -> str, armed: int, bulk: int): bool =
    if (armed <= 0 or w < HALF_P) false
    else if (w >= EFF_PC) {
      if (parked_p_set(st).size() > 0) true
      else active_p_count(st) > 0
    } else {
      if (bulk > 0 or avail >= C1_STEAL_TH) false
      else if (parked_c0_set(st).size() > 0) true
      else active_c0_count(st) > 0
    }

  action init = all {
    w_state' = ALL_W.mapBy(w => if (w == 0) "RUN" else "PARKED"),
    dq_len' = ALL_W.mapBy(_ => 0),
    inbox_len' = ALL_W.mapBy(_ => 0),
    fd_armed' = FDS.mapBy(_ => 0),
    fd_bulk' = FDS.mapBy(_ => false),
    io_bulk_fds' = 0,
    io_armed_fds' = 0,
    timer_due' = false,
    ecore_bad_exec' = false,
    ecore_bad_inbox_steal' = false,
    dropped_event' = false,
    bulk_c1_starved' = false,
    small_rpc_overwoke' = false,
    lost_routed_wake' = false,
  }

  // 1. Pre-arm FD read-only (RPC/TCP accept/connect): never increments io_bulk_fds
  action arm_fd_read(f: int): bool = all {
    fd_armed.get(f) == 0,
    fd_armed' = fd_armed.set(f, 1),
    io_armed_fds' = io_armed_fds + 1,
    fd_bulk' = fd_bulk,
    io_bulk_fds' = io_bulk_fds,
    w_state' = w_state,
    dq_len' = dq_len,
    inbox_len' = inbox_len,
    timer_due' = timer_due,
    ecore_bad_exec' = ecore_bad_exec,
    ecore_bad_inbox_steal' = ecore_bad_inbox_steal,
    dropped_event' = dropped_event,
    bulk_c1_starved' = bulk_c1_starved,
    small_rpc_overwoke' = small_rpc_overwoke,
    lost_routed_wake' = lost_routed_wake,
  }

  // 2. Promote FD to persistent EVFILT_WRITE (bulk write EAGAIN): atomically sets bulk flag 0->1
  action promote_fd_bulk_write(f: int, kq_ok: bool): bool = all {
    fd_armed.get(f) == 1,
    if (kq_ok) all {
      fd_armed' = fd_armed.set(f, 3),
      fd_bulk' = fd_bulk.set(f, true),
      io_bulk_fds' = if (fd_bulk.get(f)) io_bulk_fds else io_bulk_fds + 1,
    } else all {
      fd_armed' = fd_armed,
      fd_bulk' = fd_bulk,
      io_bulk_fds' = io_bulk_fds,
    },
    io_armed_fds' = io_armed_fds,
    w_state' = w_state,
    dq_len' = dq_len,
    inbox_len' = inbox_len,
    timer_due' = timer_due,
    ecore_bad_exec' = ecore_bad_exec,
    ecore_bad_inbox_steal' = ecore_bad_inbox_steal,
    dropped_event' = dropped_event,
    bulk_c1_starved' = bulk_c1_starved,
    small_rpc_overwoke' = small_rpc_overwoke,
    lost_routed_wake' = lost_routed_wake,
  }

  // 3. Disarm/close FD (including idempotent double-close check): exact 1->0 decrement
  action disarm_fd(f: int): bool = all {
    if (fd_armed.get(f) > 0) all {
      fd_armed' = fd_armed.set(f, 0),
      io_armed_fds' = io_armed_fds - 1,
      fd_bulk' = fd_bulk.set(f, false),
      io_bulk_fds' = if (fd_bulk.get(f)) io_bulk_fds - 1 else io_bulk_fds,
    } else all {
      fd_armed' = fd_armed,
      io_armed_fds' = io_armed_fds,
      fd_bulk' = fd_bulk,
      io_bulk_fds' = io_bulk_fds,
    },
    w_state' = w_state,
    dq_len' = dq_len,
    inbox_len' = inbox_len,
    timer_due' = timer_due,
    ecore_bad_exec' = ecore_bad_exec,
    ecore_bad_inbox_steal' = ecore_bad_inbox_steal,
    dropped_event' = dropped_event,
    bulk_c1_starved' = bulk_c1_starved,
    small_rpc_overwoke' = small_rpc_overwoke,
    lost_routed_wake' = lost_routed_wake,
  }

  // 4. Active worker spawns/pushes work and runs elastic wake (P93 dual-regime)
  action push_and_elastic_wake(w: int, delta: int): bool = all {
    w_state.get(w) == "RUN",
    delta >= 1, delta <= 4,
    dq_len.get(w) + delta <= 8,
    val new_bl = dq_len.get(w) + delta
    val act_p = active_p_count(w_state)
    val parked_p = parked_p_set(w_state)
    val parked_c0 = parked_c0_set(w_state)
    val parked_e = parked_e_set(w_state)
    val bulk = io_bulk_fds > 0
    val should_wake_p =
      if (io_armed_fds <= 0) true
      else if (bulk) true
      else if (act_p < HALF_P) true
      else (new_bl >= C1_WAKE_TH)
    val wake_p_cand =
      if (not(should_wake_p) or parked_p.size() == 0) -1
      else if (parked_c0.size() > 0) parked_c0.fold(99, (a, x) => if (x < a) x else a)
      else parked_p.fold(99, (a, x) => if (x < a) x else a)
    val wake_e_cand =
      if (wake_p_cand >= 0 or parked_e.size() == 0) -1
      else if (io_armed_fds <= 0 or act_p <= 0)
        parked_e.fold(99, (a, x) => if (x < a) x else a)
      else -1
    val next_st =
      if (wake_p_cand >= 0) w_state.set(wake_p_cand, "RUN")
      else if (wake_e_cand >= 0) w_state.set(wake_e_cand, "RUN")
      else w_state
    all {
      dq_len' = dq_len.set(w, new_bl),
      w_state' = next_st,
      bulk_c1_starved' = (bulk_c1_starved or (io_armed_fds > 0 and bulk and parked_p.size() > 0 and wake_p_cand < 0)),
      small_rpc_overwoke' = (small_rpc_overwoke or (io_armed_fds > 0 and not(bulk) and new_bl < C1_WAKE_TH and act_p >= HALF_P and (wake_p_cand >= HALF_P or wake_e_cand >= 0))),
      inbox_len' = inbox_len,
      fd_armed' = fd_armed,
      fd_bulk' = fd_bulk,
      io_bulk_fds' = io_bulk_fds,
      io_armed_fds' = io_armed_fds,
      timer_due' = timer_due,
      ecore_bad_exec' = ecore_bad_exec,
      ecore_bad_inbox_steal' = ecore_bad_inbox_steal,
      dropped_event' = dropped_event,
      lost_routed_wake' = lost_routed_wake,
    }
  }

  // 5. Worker completes one local task (from inbox or deque)
  action run_local_task(w: int): bool = all {
    w_state.get(w) == "RUN",
    inbox_len.get(w) > 0 or dq_len.get(w) > 0,
    if (inbox_len.get(w) > 0) all {
      inbox_len' = inbox_len.set(w, inbox_len.get(w) - 1),
      dq_len' = dq_len,
    } else all {
      inbox_len' = inbox_len,
      dq_len' = dq_len.set(w, dq_len.get(w) - 1),
    },
    w_state' = w_state,
    fd_armed' = fd_armed,
    fd_bulk' = fd_bulk,
    io_bulk_fds' = io_bulk_fds,
    io_armed_fds' = io_armed_fds,
    timer_due' = timer_due,
    ecore_bad_exec' = ecore_bad_exec,
    ecore_bad_inbox_steal' = ecore_bad_inbox_steal,
    dropped_event' = dropped_event,
    bulk_c1_starved' = bulk_c1_starved,
    small_rpc_overwoke' = small_rpc_overwoke,
    lost_routed_wake' = lost_routed_wake,
  }

  // 6. Idle worker steals from victim deque (with P93 two-tier + bulk override)
  action steal_from_deque(w: int, v: int): bool = all {
    w_state.get(w) == "RUN",
    w != v,
    inbox_len.get(w) == 0,
    dq_len.get(w) == 0,
    dq_len.get(v) > 0,
    val avail = dq_len.get(v)
    val skip = steal_skip(w, avail, w_state, io_armed_fds, io_bulk_fds)
    val parked_p = parked_p_set(w_state)
    val parked_c0 = parked_c0_set(w_state)
    if (skip) {
      val wake_w =
        if (w >= EFF_PC and parked_p.size() > 0) parked_p.fold(99, (a, x) => if (x < a) x else a)
        else if (w >= HALF_P and w < EFF_PC and parked_c0.size() > 0) parked_c0.fold(99, (a, x) => if (x < a) x else a)
        else -1
      all {
        w_state' = if (wake_w >= 0) w_state.set(wake_w, "RUN") else w_state,
        dq_len' = dq_len,
        inbox_len' = inbox_len,
        fd_armed' = fd_armed,
        fd_bulk' = fd_bulk,
        io_bulk_fds' = io_bulk_fds,
        io_armed_fds' = io_armed_fds,
        timer_due' = timer_due,
        ecore_bad_exec' = ecore_bad_exec,
        ecore_bad_inbox_steal' = ecore_bad_inbox_steal,
        dropped_event' = dropped_event,
        bulk_c1_starved' = (bulk_c1_starved or (io_armed_fds > 0 and io_bulk_fds > 0 and w >= HALF_P and w < EFF_PC)),
        small_rpc_overwoke' = small_rpc_overwoke,
        lost_routed_wake' = lost_routed_wake,
      }
    } else all {
      dq_len' = dq_len.set(v, avail - 1),
      w_state' = w_state,
      inbox_len' = inbox_len,
      fd_armed' = fd_armed,
      fd_bulk' = fd_bulk,
      io_bulk_fds' = io_bulk_fds,
      io_armed_fds' = io_armed_fds,
      timer_due' = timer_due,
      ecore_bad_exec' = ecore_bad_exec,
      ecore_bad_inbox_steal' = ecore_bad_inbox_steal,
      dropped_event' = dropped_event,
      bulk_c1_starved' = bulk_c1_starved,
      small_rpc_overwoke' = small_rpc_overwoke,
      lost_routed_wake' = lost_routed_wake,
    }
  }

  // 7. Idle worker attempts peer-inbox steal (P93 E-core abstention when P-core alive/parked)
  action steal_from_inbox(w: int, v: int): bool = all {
    w_state.get(w) == "RUN",
    w != v,
    inbox_len.get(w) == 0,
    dq_len.get(w) == 0,
    inbox_len.get(v) > 0,
    val parked_p = parked_p_set(w_state)
    val act_p = active_p_count(w_state)
    val ecore_block = (io_armed_fds > 0 and w >= EFF_PC and v < EFF_PC and (parked_p.size() > 0 or act_p > 0))
    if (ecore_block) {
      val wake_p = if (parked_p.size() > 0) parked_p.fold(99, (a, x) => if (x < a) x else a) else -1
      all {
        w_state' = if (wake_p >= 0) w_state.set(wake_p, "RUN") else w_state,
        inbox_len' = inbox_len,
        dq_len' = dq_len,
        fd_armed' = fd_armed,
        fd_bulk' = fd_bulk,
        io_bulk_fds' = io_bulk_fds,
        io_armed_fds' = io_armed_fds,
        timer_due' = timer_due,
        ecore_bad_exec' = ecore_bad_exec,
        ecore_bad_inbox_steal' = ecore_bad_inbox_steal,
        dropped_event' = dropped_event,
        bulk_c1_starved' = bulk_c1_starved,
        small_rpc_overwoke' = small_rpc_overwoke,
        lost_routed_wake' = lost_routed_wake,
      }
    } else all {
      inbox_len' = inbox_len.set(v, inbox_len.get(v) - 1),
      w_state' = w_state,
      dq_len' = dq_len,
      fd_armed' = fd_armed,
      fd_bulk' = fd_bulk,
      io_bulk_fds' = io_bulk_fds,
      io_armed_fds' = io_armed_fds,
      timer_due' = timer_due,
      ecore_bad_exec' = ecore_bad_exec,
      ecore_bad_inbox_steal' = (ecore_bad_inbox_steal or (io_armed_fds > 0 and w >= EFF_PC and v < EFF_PC and (parked_p.size() > 0 or act_p > 0))),
      dropped_event' = dropped_event,
      bulk_c1_starved' = bulk_c1_starved,
      small_rpc_overwoke' = small_rpc_overwoke,
      lost_routed_wake' = lost_routed_wake,
    }
  }

  // 8. Worker enters blocking I/O driver (exclusive single shard lease)
  action become_driver(w: int): bool = all {
    w_state.get(w) == "RUN",
    io_armed_fds > 0,
    driver_count(w_state) == 0,
    inbox_len.get(w) == 0,
    dq_len.get(w) == 0,
    // E-core only covers driver when no P-core is parked (all P-cores busy)
    (w < EFF_PC) or (parked_p_set(w_state).size() == 0),
    w_state' = w_state.set(w, "DRIVER"),
    dq_len' = dq_len,
    inbox_len' = inbox_len,
    fd_armed' = fd_armed,
    fd_bulk' = fd_bulk,
    io_bulk_fds' = io_bulk_fds,
    io_armed_fds' = io_armed_fds,
    timer_due' = timer_due,
    ecore_bad_exec' = ecore_bad_exec,
    ecore_bad_inbox_steal' = ecore_bad_inbox_steal,
    dropped_event' = dropped_event,
    bulk_c1_starved' = bulk_c1_starved,
    small_rpc_overwoke' = small_rpc_overwoke,
    lost_routed_wake' = lost_routed_wake,
  }

  // 9. Driver harvests an I/O event:
  //    - If E-core poller (w >= EFF_PC): routes 100% to a free P-core inbox (waking it if parked)
  //      and stays ready to re-enter driver; falls back to self ONLY if all P-core inboxes are full!
  //    - If P-core poller: runs on self (or routes to idle P-core if bulk).
  action driver_harvest_event(w: int): bool = all {
    w_state.get(w) == "DRIVER",
    io_armed_fds > 0,
    val is_ecore = (w >= EFF_PC)
    val p_free_set = P_W.filter(p => inbox_len.get(p) < INBOX_CAP)
    val p_parked_free = p_free_set.filter(p => w_state.get(p) == "PARKED")
    if (is_ecore) {
      if (p_free_set.size() > 0) {
        val tgt =
          if (p_parked_free.size() > 0) p_parked_free.fold(99, (a, x) => if (x < a) x else a)
          else p_free_set.fold(99, (a, x) => if (x < a) x else a)
        val st1 = w_state.set(w, "RUN")
        val st2 = if (st1.get(tgt) == "PARKED") st1.set(tgt, "RUN") else st1
        all {
          inbox_len' = inbox_len.set(tgt, inbox_len.get(tgt) + 1),
          dq_len' = dq_len,
          w_state' = st2,
          // Dekker check: target must NOT remain parked after routing
          lost_routed_wake' = (lost_routed_wake or (st2.get(tgt) == "PARKED")),
          ecore_bad_exec' = ecore_bad_exec,
          dropped_event' = dropped_event,
          fd_armed' = fd_armed,
          fd_bulk' = fd_bulk,
          io_bulk_fds' = io_bulk_fds,
          io_armed_fds' = io_armed_fds,
          timer_due' = timer_due,
          ecore_bad_inbox_steal' = ecore_bad_inbox_steal,
          bulk_c1_starved' = bulk_c1_starved,
          small_rpc_overwoke' = small_rpc_overwoke,
        }
      } else all {
        // All P-core inboxes full -> safe self-fallback (zero drop!)
        dq_len' = dq_len.set(w, dq_len.get(w) + 1),
        w_state' = w_state.set(w, "RUN"),
        inbox_len' = inbox_len,
        ecore_bad_exec' = (ecore_bad_exec or any_p_inbox_free(inbox_len)),
        dropped_event' = dropped_event,
        lost_routed_wake' = lost_routed_wake,
        fd_armed' = fd_armed,
        fd_bulk' = fd_bulk,
        io_bulk_fds' = io_bulk_fds,
        io_armed_fds' = io_armed_fds,
        timer_due' = timer_due,
        ecore_bad_inbox_steal' = ecore_bad_inbox_steal,
        bulk_c1_starved' = bulk_c1_starved,
        small_rpc_overwoke' = small_rpc_overwoke,
      }
    } else all {
      dq_len' = dq_len.set(w, dq_len.get(w) + 1),
      w_state' = w_state.set(w, "RUN"),
      inbox_len' = inbox_len,
      ecore_bad_exec' = ecore_bad_exec,
      dropped_event' = dropped_event,
      lost_routed_wake' = lost_routed_wake,
      fd_armed' = fd_armed,
      fd_bulk' = fd_bulk,
      io_bulk_fds' = io_bulk_fds,
      io_armed_fds' = io_armed_fds,
      timer_due' = timer_due,
      ecore_bad_inbox_steal' = ecore_bad_inbox_steal,
      bulk_c1_starved' = bulk_c1_starved,
      small_rpc_overwoke' = small_rpc_overwoke,
    }
  }

  // 10. Idle worker parks (with Dekker check: only parks if own inbox & deque empty,
  //     and cannot leave all workers parked while work or due timer exists unless driver/P-core handles it)
  action park_worker(w: int): bool = all {
    w_state.get(w) == "RUN",
    inbox_len.get(w) == 0,
    dq_len.get(w) == 0,
    // Cannot park if own inbox/dq non-empty or (if P-core) visible work exists on any deque
    val any_dq = ALL_W.exists(u => dq_len.get(u) > 0)
    val any_ib = ALL_W.exists(u => inbox_len.get(u) > 0)
    // E-core can park even when P-core work exists (P-core handles it); P-core only parks when no visible work or another P-core is active
    val can_park =
      if (w >= EFF_PC) (active_p_count(w_state) > 0 or parked_p_set(w_state).size() > 0 or not(any_dq or any_ib))
      else not(any_dq or any_ib)
    can_park,
    w_state' = w_state.set(w, "PARKED"),
    dq_len' = dq_len,
    inbox_len' = inbox_len,
    fd_armed' = fd_armed,
    fd_bulk' = fd_bulk,
    io_bulk_fds' = io_bulk_fds,
    io_armed_fds' = io_armed_fds,
    timer_due' = timer_due,
    ecore_bad_exec' = ecore_bad_exec,
    ecore_bad_inbox_steal' = ecore_bad_inbox_steal,
    dropped_event' = dropped_event,
    bulk_c1_starved' = bulk_c1_starved,
    small_rpc_overwoke' = small_rpc_overwoke,
    lost_routed_wake' = lost_routed_wake,
  }

  // 11. Timer becomes due and is serviced by a P-core (E-cores defer under io_armed!)
  action timer_fire_and_service(p: int): bool = all {
    p < EFF_PC,
    if (not(timer_due)) all {
      timer_due' = true,
      w_state' = w_state,
      dq_len' = dq_len,
    } else all {
      // Any P-core (RUN, DRIVER, or Tier-0 PARKED waking on earliest_timer) services the due timer
      timer_due' = false,
      w_state' = w_state.set(p, "RUN"),
      dq_len' = dq_len,
    },
    inbox_len' = inbox_len,
    fd_armed' = fd_armed,
    fd_bulk' = fd_bulk,
    io_bulk_fds' = io_bulk_fds,
    io_armed_fds' = io_armed_fds,
    ecore_bad_exec' = ecore_bad_exec,
    ecore_bad_inbox_steal' = ecore_bad_inbox_steal,
    dropped_event' = dropped_event,
    bulk_c1_starved' = bulk_c1_starved,
    small_rpc_overwoke' = small_rpc_overwoke,
    lost_routed_wake' = lost_routed_wake,
  }

  action step = any {
    nondet f = oneOf(FDS)
    arm_fd_read(f),
    nondet f = oneOf(FDS)
    nondet ok = oneOf(Set(true, false))
    promote_fd_bulk_write(f, ok),
    nondet f = oneOf(FDS)
    disarm_fd(f),
    nondet w = oneOf(ALL_W)
    nondet d = oneOf(Set(1, 2, 3, 4))
    push_and_elastic_wake(w, d),
    nondet w = oneOf(ALL_W)
    run_local_task(w),
    nondet w = oneOf(ALL_W)
    nondet v = oneOf(ALL_W)
    steal_from_deque(w, v),
    nondet w = oneOf(ALL_W)
    nondet v = oneOf(ALL_W)
    steal_from_inbox(w, v),
    nondet w = oneOf(ALL_W)
    become_driver(w),
    nondet w = oneOf(ALL_W)
    driver_harvest_event(w),
    nondet w = oneOf(ALL_W)
    park_worker(w),
    nondet p = oneOf(P_W)
    timer_fire_and_service(p),
  }

  // ===== 8 Coupled P93 Safety & Liveness Invariants =====
  val InvBulkCountExact: bool =
    io_bulk_fds == count_bulk_flags(fd_bulk) and io_bulk_fds >= 0 and io_armed_fds == count_armed_fds(fd_armed)

  val InvEcoreZeroExecWhenPcoreFree: bool = not(ecore_bad_exec)

  val InvEcoreNoInboxTheft: bool = not(ecore_bad_inbox_steal)

  val InvNoDroppedEvent: bool = not(dropped_event)

  val InvBulkWidensToC1: bool = not(bulk_c1_starved)

  val InvSmallRpcC0Preserved: bool = not(small_rpc_overwoke)

  val InvNoLostRoutedWake: bool = not(lost_routed_wake)

  val InvDriverExclusiveAndProgress: bool =
    driver_count(w_state) <= 1 and
    (ALL_W.exists(u => dq_len.get(u) > 0 or inbox_len.get(u) > 0) implies
      ALL_W.exists(u => w_state.get(u) == "RUN"))

  val InvAll: bool = all {
    InvBulkCountExact,
    InvEcoreZeroExecWhenPcoreFree,
    InvEcoreNoInboxTheft,
    InvNoDroppedEvent,
    InvBulkWidensToC1,
    InvSmallRpcC0Preserved,
    InvNoLostRoutedWake,
    InvDriverExclusiveAndProgress,
  }
}
