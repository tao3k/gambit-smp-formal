// -*- mode: Bluespec; -*-
//
// fiber_p99_tc_fastpath_cluster_widen.qnt
//
// Unbounded-state Quint specification & Red-Blue mutation suite for:
//   1. Unified `tc`-aware zero-hop C fast paths (Detach-Before-Publish,
//      Dekker Reclaim-Win-Only-Restore, Freelist-Clear + Mount-After-Oneshot-Win,
//      Yuasa SATB Mount-Boundary, and Suspend-Dirtying).
//   2. Saturation-aware Cluster-1 I/O widening (anti-starvation when Cluster-0
//      is 100% saturated while preserving light-load Cluster-0 locality).
//
// Epochs (`gc_epoch`), FD edge generations (`fd_gen`), cluster dimensions, and
// backlogs are modeled as unbounded `int` values (verified with Apalache SMT +
// high-volume Rust MC + explicit Red-team mutant falsification).

module fiber_p99_tc_fastpath_cluster_widen {
  type CarrierId = int
  type FkId = int
  type TcId = int

  // 0 = InPool(owner, zombie_tc), 1 = Published(tc), 2 = Claimed(carrier, tc)
  type FkRec = {
    kind: int,
    owner: CarrierId,
    tc: TcId,        // 0 = none (#f), >0 = tc id
    seen_gen: int
  }

  type TcMeta = {
    shaded_epoch: int,
    dirty_card: bool,
    has_young: bool
  }

  // ---- Mutable Protocol State ----
  var gc_epoch: int
  var satb_active: bool
  var fd_gen: int
  var fd_slot: FkId                      // 0 = empty, >0 = published fk id
  var carrier_tc: CarrierId -> TcId      // 0 = none (#f), >0 = mounted tc
  var fks: FkId -> FkRec
  var tc_meta: TcId -> TcMeta
  var next_tc: int
  var next_fk: int

  // ---- Cluster-0 / Cluster-1 Saturation State (unbounded ints) ----
  var half_p: int
  var eff_p: int
  var parked_c0: int
  var driver_c0: int
  var io_armed: bool
  var io_bulk: bool
  var backlog: int
  var nev: int
  var c1_woken: bool
  var c1_steal_allowed: bool
  var dispatch_widened: bool
  var c1_poller_evicts: bool
  var c1_pause_limit: int

  // ---- Yield-Spin Cooperative Empty-Poll Throttle State (unbounded ints) ----
  var io_waiters: int
  var io_driver_locked: bool
  var io_nowait_locked: bool
  var last_empty_us: int
  var now_us: int
  var yield_poll_ok: bool
  var idle_poll_ok: bool

  pure val CARRIERS: Set[CarrierId] = Set(1, 2, 3)

  // Cluster-0 has zero idle/parked cores (every C0 core is either running user
  // fibers or occupied driving kevent/epoll).
  pure def c0_saturated(pc0: int, dc0: int): bool =
    pc0 == 0 and dc0 >= 0

  pure def compute_widen_c1_wake(bulk: bool, bl: int, pc0: int, dc0: int): bool =
    bulk or bl >= 8 or (c0_saturated(pc0, dc0) and bl >= 2)

  pure def compute_c1_steal_skip(armed: bool, bulk: bool, avail: int, pc0: int, dc0: int, hp: int): bool =
    if (not(armed)) false
    else if (bulk or avail >= 6) false
    else if (c0_saturated(pc0, dc0) and avail >= 2) false
    else if (pc0 > 0) true
    else (hp - (pc0 + dc0)) > 0

  pure def compute_dispatch_widened(bulk: bool, evs: int, pc0: int, dc0: int): bool =
    bulk or evs >= 16 or (c0_saturated(pc0, dc0) and evs >= 4)

  pure def compute_c1_poller_evicts(bulk: bool, evs: int, pc0: int, dc0: int, hp: int, ep: int): bool =
    not(bulk) and not(compute_dispatch_widened(bulk, evs, pc0, dc0)) and (ep > hp)

  pure def compute_c1_pause_limit(armed: bool, pc0: int, dc0: int): int =
    if (not(armed)) 48 else 0

  pure def compute_yield_poll(waiters: int, drv: bool, nw: bool, last_e: int, cur_now: int): bool =
    if (waiters > 0 and not(drv) and not(nw))
      (last_e == 0 or (cur_now >= last_e and (cur_now - last_e) >= 10))
    else false

  pure def compute_idle_poll(waiters: int, drv: bool, nw: bool): bool =
    waiters > 0 and not(drv) and not(nw)

  action init = all {
    gc_epoch' = 1,
    satb_active' = false,
    fd_gen' = 1,
    fd_slot' = 0,
    carrier_tc' = Map(1 -> 1, 2 -> 2, 3 -> 0),
    fks' = Map(
      1 -> { kind: 0, owner: 1, tc: 0, seen_gen: 0 },
      2 -> { kind: 0, owner: 2, tc: 0, seen_gen: 0 },
      3 -> { kind: 0, owner: 3, tc: 0, seen_gen: 0 }
    ),
    tc_meta' = Map(
      1 -> { shaded_epoch: 1, dirty_card: false, has_young: true },
      2 -> { shaded_epoch: 1, dirty_card: false, has_young: true }
    ),
    next_tc' = 3,
    next_fk' = 4,
    half_p' = 4,
    eff_p' = 8,
    parked_c0' = 1,
    driver_c0' = 0,
    io_armed' = true,
    io_bulk' = false,
    backlog' = 1,
    nev' = 2,
    c1_woken' = false,
    c1_steal_allowed' = false,
    dispatch_widened' = false,
    c1_poller_evicts' = true,
    c1_pause_limit' = 0,
    io_waiters' = 1,
    io_driver_locked' = false,
    io_nowait_locked' = false,
    last_empty_us' = 0,
    now_us' = 100,
    yield_poll_ok' = true,
    idle_poll_ok' = true
  }

  // ---- Blue Protocol Transitions ----

  // 1. Zero-switch fiber-yield no-op fast path (even with tc != 0!)
  action yield_noop(c: CarrierId): bool = all {
    c.in(CARRIERS),
    gc_epoch' = gc_epoch,
    satb_active' = satb_active,
    fd_gen' = fd_gen,
    fd_slot' = fd_slot,
    carrier_tc' = carrier_tc,
    fks' = fks,
    tc_meta' = tc_meta,
    next_tc' = next_tc,
    next_fk' = next_fk,
    half_p' = half_p, eff_p' = eff_p, parked_c0' = parked_c0, driver_c0' = driver_c0,
    io_armed' = io_armed, io_bulk' = io_bulk, backlog' = backlog, nev' = nev,
    c1_woken' = c1_woken, c1_steal_allowed' = c1_steal_allowed, dispatch_widened' = dispatch_widened,
    c1_poller_evicts' = c1_poller_evicts, c1_pause_limit' = c1_pause_limit,
    io_waiters' = io_waiters, io_driver_locked' = io_driver_locked, io_nowait_locked' = io_nowait_locked,
    last_empty_us' = last_empty_us, now_us' = now_us, yield_poll_ok' = yield_poll_ok, idle_poll_ok' = idle_poll_ok
  }

  // 2. Detach-Before-Publish: carrier c detaches cur_tc (marking dirtyCard if >0),
  //    stores cur_tc into its pooled fk, and publishes fk into fd_slot.
  action park_detach_and_publish(c: CarrierId, fk: FkId): bool = all {
    c.in(CARRIERS),
    fk.in(fks.keys()),
    fks.get(fk).kind == 0,
    fks.get(fk).owner == c,
    fd_slot == 0,
    val cur_tc = carrier_tc.get(c)
    all {
      carrier_tc' = carrier_tc.set(c, 0),
      fks' = fks.set(fk, { kind: 1, owner: c, tc: cur_tc, seen_gen: fd_gen }),
      fd_slot' = fk,
      tc_meta' = if (cur_tc > 0)
        tc_meta.set(cur_tc, { ...tc_meta.get(cur_tc), dirty_card: true })
      else tc_meta,
      gc_epoch' = gc_epoch, satb_active' = satb_active, fd_gen' = fd_gen,
      next_tc' = next_tc, next_fk' = next_fk,
      half_p' = half_p, eff_p' = eff_p, parked_c0' = parked_c0, driver_c0' = driver_c0,
      io_armed' = io_armed, io_bulk' = io_bulk, backlog' = backlog, nev' = nev,
      c1_woken' = c1_woken, c1_steal_allowed' = c1_steal_allowed, dispatch_widened' = dispatch_widened,
    c1_poller_evicts' = c1_poller_evicts, c1_pause_limit' = c1_pause_limit,
    io_waiters' = io_waiters, io_driver_locked' = io_driver_locked, io_nowait_locked' = io_nowait_locked,
    last_empty_us' = last_empty_us, now_us' = now_us, yield_poll_ok' = yield_poll_ok, idle_poll_ok' = idle_poll_ok
    }
  }

  // 3. Kernel edge bumps fd_gen (concurrent with Dekker check)
  action io_edge_bump: bool = all {
    fd_gen' = fd_gen + 1,
    gc_epoch' = gc_epoch, satb_active' = satb_active, fd_slot' = fd_slot,
    carrier_tc' = carrier_tc, fks' = fks, tc_meta' = tc_meta,
    next_tc' = next_tc, next_fk' = next_fk,
    half_p' = half_p, eff_p' = eff_p, parked_c0' = parked_c0, driver_c0' = driver_c0,
    io_armed' = io_armed, io_bulk' = io_bulk, backlog' = backlog, nev' = nev,
    c1_woken' = c1_woken, c1_steal_allowed' = c1_steal_allowed, dispatch_widened' = dispatch_widened,
    c1_poller_evicts' = c1_poller_evicts, c1_pause_limit' = c1_pause_limit,
    io_waiters' = io_waiters, io_driver_locked' = io_driver_locked, io_nowait_locked' = io_nowait_locked,
    last_empty_us' = last_empty_us, now_us' = now_us, yield_poll_ok' = yield_poll_ok, idle_poll_ok' = idle_poll_ok
  }

  // 4. Dekker Abort Reclaim-Win-Only-Restore: carrier c wins CAS(fd_slot: fk -> 0)
  //    and restores fk.tc onto c with mount barrier.
  action dekker_reclaim_win(c: CarrierId, fk: FkId): bool = all {
    c.in(CARRIERS),
    fk.in(fks.keys()),
    fd_slot == fk,
    fks.get(fk).kind == 1,
    fks.get(fk).owner == c,
    fks.get(fk).seen_gen != fd_gen,
    carrier_tc.get(c) == 0,
    val t = fks.get(fk).tc
    all {
      fd_slot' = 0,
      fks' = fks.set(fk, { kind: 0, owner: c, tc: 0, seen_gen: 0 }),
      carrier_tc' = carrier_tc.set(c, t),
      tc_meta' = if (t > 0 and satb_active)
        tc_meta.set(t, { ...tc_meta.get(t), shaded_epoch: gc_epoch })
      else tc_meta,
      gc_epoch' = gc_epoch, satb_active' = satb_active, fd_gen' = fd_gen,
      next_tc' = next_tc, next_fk' = next_fk,
      half_p' = half_p, eff_p' = eff_p, parked_c0' = parked_c0, driver_c0' = driver_c0,
      io_armed' = io_armed, io_bulk' = io_bulk, backlog' = backlog, nev' = nev,
      c1_woken' = c1_woken, c1_steal_allowed' = c1_steal_allowed, dispatch_widened' = dispatch_widened,
    c1_poller_evicts' = c1_poller_evicts, c1_pause_limit' = c1_pause_limit,
    io_waiters' = io_waiters, io_driver_locked' = io_driver_locked, io_nowait_locked' = io_nowait_locked,
    last_empty_us' = last_empty_us, now_us' = now_us, yield_poll_ok' = yield_poll_ok, idle_poll_ok' = idle_poll_ok
    }
  }

  // 5. Peer Claim (`fiber_io_dispatch_batch_inline` claims published fk from fd_slot)
  action peer_claim_fk(c: CarrierId, fk: FkId): bool = all {
    c.in(CARRIERS),
    fk.in(fks.keys()),
    fd_slot == fk,
    fks.get(fk).kind == 1,
    fd_slot' = 0,
    fks' = fks.set(fk, { kind: 2, owner: c, tc: fks.get(fk).tc, seen_gen: 0 }),
    gc_epoch' = gc_epoch, satb_active' = satb_active, fd_gen' = fd_gen,
    carrier_tc' = carrier_tc, tc_meta' = tc_meta,
    next_tc' = next_tc, next_fk' = next_fk,
    half_p' = half_p, eff_p' = eff_p, parked_c0' = parked_c0, driver_c0' = driver_c0,
    io_armed' = io_armed, io_bulk' = io_bulk, backlog' = backlog, nev' = nev,
    c1_woken' = c1_woken, c1_steal_allowed' = c1_steal_allowed, dispatch_widened' = dispatch_widened,
    c1_poller_evicts' = c1_poller_evicts, c1_pause_limit' = c1_pause_limit,
    io_waiters' = io_waiters, io_driver_locked' = io_driver_locked, io_nowait_locked' = io_nowait_locked,
    last_empty_us' = last_empty_us, now_us' = now_us, yield_poll_ok' = yield_poll_ok, idle_poll_ok' = idle_poll_ok
  }

  // 6. Recycle + Mount-After-Oneshot-Win (`FIBER_FK_RECYCLE_AND_TRY_ONESHOT_RETURN`)
  action recycle_and_mount_oneshot(c: CarrierId, fk: FkId): bool = all {
    c.in(CARRIERS),
    fk.in(fks.keys()),
    fks.get(fk).kind == 2,
    fks.get(fk).owner == c,
    carrier_tc.get(c) == 0,
    val t = fks.get(fk).tc
    all {
      fks' = fks.set(fk, { kind: 0, owner: c, tc: 0, seen_gen: 0 }),
      carrier_tc' = carrier_tc.set(c, t),
      tc_meta' = if (t > 0 and satb_active)
        tc_meta.set(t, { ...tc_meta.get(t), shaded_epoch: gc_epoch })
      else tc_meta,
      gc_epoch' = gc_epoch, satb_active' = satb_active, fd_gen' = fd_gen,
      fd_slot' = fd_slot, next_tc' = next_tc, next_fk' = next_fk,
      half_p' = half_p, eff_p' = eff_p, parked_c0' = parked_c0, driver_c0' = driver_c0,
      io_armed' = io_armed, io_bulk' = io_bulk, backlog' = backlog, nev' = nev,
      c1_woken' = c1_woken, c1_steal_allowed' = c1_steal_allowed, dispatch_widened' = dispatch_widened,
    c1_poller_evicts' = c1_poller_evicts, c1_pause_limit' = c1_pause_limit,
    io_waiters' = io_waiters, io_driver_locked' = io_driver_locked, io_nowait_locked' = io_nowait_locked,
    last_empty_us' = last_empty_us, now_us' = now_us, yield_poll_ok' = yield_poll_ok, idle_poll_ok' = idle_poll_ok
    }
  }

  // 7. Mark-Start Handshake (advances gc_epoch, eagerly shades mounted tcs)
  action gc_mark_start: bool = all {
    val next_ep = gc_epoch + 1
    all {
      gc_epoch' = next_ep,
      satb_active' = true,
      tc_meta' = tc_meta.keys().mapBy(t =>
        if (CARRIERS.exists(c => carrier_tc.get(c) == t))
          { ...tc_meta.get(t), shaded_epoch: next_ep }
        else tc_meta.get(t)
      ),
      fd_gen' = fd_gen, fd_slot' = fd_slot, carrier_tc' = carrier_tc, fks' = fks,
      next_tc' = next_tc, next_fk' = next_fk,
      half_p' = half_p, eff_p' = eff_p, parked_c0' = parked_c0, driver_c0' = driver_c0,
      io_armed' = io_armed, io_bulk' = io_bulk, backlog' = backlog, nev' = nev,
      c1_woken' = c1_woken, c1_steal_allowed' = c1_steal_allowed, dispatch_widened' = dispatch_widened,
    c1_poller_evicts' = c1_poller_evicts, c1_pause_limit' = c1_pause_limit,
    io_waiters' = io_waiters, io_driver_locked' = io_driver_locked, io_nowait_locked' = io_nowait_locked,
    last_empty_us' = last_empty_us, now_us' = now_us, yield_poll_ok' = yield_poll_ok, idle_poll_ok' = idle_poll_ok
    }
  }

  // 8. Mark-End
  action gc_mark_end: bool = all {
    satb_active,
    satb_active' = false,
    gc_epoch' = gc_epoch, fd_gen' = fd_gen, fd_slot' = fd_slot,
    carrier_tc' = carrier_tc, fks' = fks, tc_meta' = tc_meta,
    next_tc' = next_tc, next_fk' = next_fk,
    half_p' = half_p, eff_p' = eff_p, parked_c0' = parked_c0, driver_c0' = driver_c0,
    io_armed' = io_armed, io_bulk' = io_bulk, backlog' = backlog, nev' = nev,
    c1_woken' = c1_woken, c1_steal_allowed' = c1_steal_allowed, dispatch_widened' = dispatch_widened,
    c1_poller_evicts' = c1_poller_evicts, c1_pause_limit' = c1_pause_limit,
    io_waiters' = io_waiters, io_driver_locked' = io_driver_locked, io_nowait_locked' = io_nowait_locked,
    last_empty_us' = last_empty_us, now_us' = now_us, yield_poll_ok' = yield_poll_ok, idle_poll_ok' = idle_poll_ok
  }

  // 9. Cluster saturation state step (evaluates saturation-aware Cluster-1 widening)
  action cluster_step(pc0: int, dc0: int, bl: int, evs: int, armed: bool, bulk: bool): bool = all {
    pc0 >= 0, dc0 >= 0, pc0 + dc0 <= half_p,
    bl >= 0, evs >= 0,
    parked_c0' = pc0,
    driver_c0' = dc0,
    backlog' = bl,
    nev' = evs,
    io_armed' = armed,
    io_bulk' = bulk,
    c1_woken' = compute_widen_c1_wake(bulk, bl, pc0, dc0),
    c1_steal_allowed' = not(compute_c1_steal_skip(armed, bulk, bl, pc0, dc0, half_p)),
    dispatch_widened' = compute_dispatch_widened(bulk, evs, pc0, dc0),
    c1_poller_evicts' = compute_c1_poller_evicts(bulk, evs, pc0, dc0, half_p, eff_p),
    c1_pause_limit' = compute_c1_pause_limit(armed, pc0, dc0),
    gc_epoch' = gc_epoch, satb_active' = satb_active, fd_gen' = fd_gen, fd_slot' = fd_slot,
    carrier_tc' = carrier_tc, fks' = fks, tc_meta' = tc_meta,
    next_tc' = next_tc, next_fk' = next_fk, half_p' = half_p, eff_p' = eff_p,
    io_waiters' = io_waiters, io_driver_locked' = io_driver_locked, io_nowait_locked' = io_nowait_locked,
    last_empty_us' = last_empty_us, now_us' = now_us, yield_poll_ok' = yield_poll_ok, idle_poll_ok' = idle_poll_ok
  }

  // 10. Cooperative yield-spin empty-poll throttle & harvest step (unbounded now_us!)
  action poll_throttle_step(w: int, drv: bool, nw: bool, n_ev: int, dt: int): bool = all {
    w >= 0, n_ev >= 0, dt >= 0,
    val cur_now = now_us + dt
    val next_le = if (n_ev == 0) cur_now else 0
    all {
      io_waiters' = w,
      io_driver_locked' = drv,
      io_nowait_locked' = nw,
      now_us' = cur_now,
      last_empty_us' = next_le,
      yield_poll_ok' = compute_yield_poll(w, drv, nw, next_le, cur_now),
      idle_poll_ok' = compute_idle_poll(w, drv, nw),
      gc_epoch' = gc_epoch, satb_active' = satb_active, fd_gen' = fd_gen, fd_slot' = fd_slot,
      carrier_tc' = carrier_tc, fks' = fks, tc_meta' = tc_meta,
      next_tc' = next_tc, next_fk' = next_fk, half_p' = half_p, eff_p' = eff_p,
      parked_c0' = parked_c0, driver_c0' = driver_c0, io_armed' = io_armed, io_bulk' = io_bulk,
      backlog' = backlog, nev' = nev, c1_woken' = c1_woken, c1_steal_allowed' = c1_steal_allowed,
      dispatch_widened' = dispatch_widened, c1_poller_evicts' = c1_poller_evicts, c1_pause_limit' = c1_pause_limit
    }
  }

  // 11. Time advance & re-evaluate yield-spin throttle predicate
  action advance_time_poll_check(dt: int): bool = all {
    dt >= 0,
    val cur_now = now_us + dt
    all {
      now_us' = cur_now,
      yield_poll_ok' = compute_yield_poll(io_waiters, io_driver_locked, io_nowait_locked, last_empty_us, cur_now),
      idle_poll_ok' = compute_idle_poll(io_waiters, io_driver_locked, io_nowait_locked),
      io_waiters' = io_waiters, io_driver_locked' = io_driver_locked, io_nowait_locked' = io_nowait_locked,
      last_empty_us' = last_empty_us,
      gc_epoch' = gc_epoch, satb_active' = satb_active, fd_gen' = fd_gen, fd_slot' = fd_slot,
      carrier_tc' = carrier_tc, fks' = fks, tc_meta' = tc_meta,
      next_tc' = next_tc, next_fk' = next_fk, half_p' = half_p, eff_p' = eff_p,
      parked_c0' = parked_c0, driver_c0' = driver_c0, io_armed' = io_armed, io_bulk' = io_bulk,
      backlog' = backlog, nev' = nev, c1_woken' = c1_woken, c1_steal_allowed' = c1_steal_allowed,
      dispatch_widened' = dispatch_widened, c1_poller_evicts' = c1_poller_evicts, c1_pause_limit' = c1_pause_limit
    }
  }

  action step = any {
    nondet c = CARRIERS.oneOf()
    yield_noop(c),
    nondet c = CARRIERS.oneOf()
    nondet fk = fks.keys().oneOf()
    park_detach_and_publish(c, fk),
    io_edge_bump,
    nondet c = CARRIERS.oneOf()
    nondet fk = fks.keys().oneOf()
    dekker_reclaim_win(c, fk),
    nondet c = CARRIERS.oneOf()
    nondet fk = fks.keys().oneOf()
    peer_claim_fk(c, fk),
    nondet c = CARRIERS.oneOf()
    nondet fk = fks.keys().oneOf()
    recycle_and_mount_oneshot(c, fk),
    gc_mark_start,
    gc_mark_end,
    nondet pc0 = Set(0, 1, 2, 4).oneOf()
    nondet dc0 = Set(0, 1).oneOf()
    nondet bl = Set(0, 1, 2, 4, 6, 8, 12).oneOf()
    nondet evs = Set(0, 1, 2, 3, 4, 8, 16).oneOf()
    nondet armed = Set(true, false).oneOf()
    nondet bulk = Set(true, false).oneOf()
    cluster_step(pc0, dc0, bl, evs, armed, bulk),
    nondet w = Set(0, 1, 4).oneOf()
    nondet drv = Set(true, false).oneOf()
    nondet nw = Set(true, false).oneOf()
    nondet n_ev = Set(0, 1, 4).oneOf()
    nondet dt = Set(0, 5, 10, 25).oneOf()
    poll_throttle_step(w, drv, nw, n_ev, dt),
    nondet dt = Set(1, 5, 10, 20).oneOf()
    advance_time_poll_check(dt)
  }

  // ---- Safety & Anti-Starvation Invariants ----

  // I1: No two carriers mount the same tc simultaneously
  val inv_exclusive_mount: bool =
    CARRIERS.forall(c1 => CARRIERS.forall(c2 =>
      (carrier_tc.get(c1) > 0 and carrier_tc.get(c1) == carrier_tc.get(c2)) implies c1 == c2
    ))

  // I2: No tc is simultaneously mounted on a carrier and stored in a published/claimed fk
  val inv_mounted_disjoint_fk: bool =
    CARRIERS.forall(c => fks.keys().forall(fk =>
      (carrier_tc.get(c) > 0 and fks.get(fk).kind != 0) implies (carrier_tc.get(c) != fks.get(fk).tc)
    ))

  // I3: Zero zombie tc in any pooled fk
  val inv_zero_freelist_zombie_tc: bool =
    fks.keys().forall(fk => fks.get(fk).kind == 0 implies fks.get(fk).tc == 0)

  // I4: Distinct live fks never alias the same tc
  val inv_unique_fk_tc: bool =
    fks.keys().forall(fk1 => fks.keys().forall(fk2 =>
      (fks.get(fk1).kind != 0 and fks.get(fk2).kind != 0 and
       fks.get(fk1).tc > 0 and fks.get(fk1).tc == fks.get(fk2).tc)
      implies fk1 == fk2
    ))

  // I5: SATB Mount-Boundary invariant
  val inv_satb_mounted_shaded: bool =
    satb_active implies CARRIERS.forall(c =>
      carrier_tc.get(c) > 0 implies tc_meta.get(carrier_tc.get(c)).shaded_epoch == gc_epoch
    )

  // I6: Generational Suspend-Dirtying invariant
  val inv_suspended_young_dirty: bool =
    fks.keys().forall(fk =>
      (fks.get(fk).kind != 0 and fks.get(fk).tc > 0 and tc_meta.get(fks.get(fk).tc).has_young)
      implies tc_meta.get(fks.get(fk).tc).dirty_card
    )

  // I7: Cluster-0 Saturation Anti-Starvation (no bistable 4-core trap!)
  val inv_no_c0_saturation_trap: bool =
    (c0_saturated(parked_c0, driver_c0) and backlog >= 2) implies (c1_woken and c1_steal_allowed)

  val inv_no_c0_dispatch_trap: bool =
    (c0_saturated(parked_c0, driver_c0) and nev >= 4) implies dispatch_widened

  val inv_c1_no_evict_when_c0_sat: bool =
    (c0_saturated(parked_c0, driver_c0) and nev >= 4) implies (not(c1_poller_evicts) and (io_armed implies c1_pause_limit == 0))

  // I8: Small-Load Cluster-0 Locality Preservation
  val inv_light_load_locality: bool =
    (io_armed and not(io_bulk) and not(c0_saturated(parked_c0, driver_c0)) and backlog < 6 and nev < 16)
    implies (not(c1_woken) and not(dispatch_widened) and c1_pause_limit == 0)

  // I9: Unthrottled Idle Poll + Bounded Yield-Spin Liveness + Zero-Waiter Skip
  val inv_idle_poll_unthrottled: bool =
    (io_waiters > 0 and not(io_driver_locked) and not(io_nowait_locked)) implies idle_poll_ok

  val inv_yield_throttle_bounded_liveness: bool =
    (io_waiters > 0 and not(io_driver_locked) and not(io_nowait_locked) and
     (last_empty_us == 0 or now_us >= last_empty_us + 10))
    implies yield_poll_ok

  val inv_zero_waiters_no_midslice_poll: bool =
    (io_waiters == 0) implies not(yield_poll_ok)

  val safe: bool = and {
    inv_exclusive_mount,
    inv_mounted_disjoint_fk,
    inv_zero_freelist_zombie_tc,
    inv_unique_fk_tc,
    inv_satb_mounted_shaded,
    inv_suspended_young_dirty,
    inv_no_c0_saturation_trap,
    inv_no_c0_dispatch_trap,
    inv_c1_no_evict_when_c0_sat,
    inv_light_load_locality,
    inv_idle_poll_unthrottled,
    inv_yield_throttle_bounded_liveness,
    inv_zero_waiters_no_midslice_poll
  }

  // ---- Red-Team Mutants (MUST be falsified by run tests!) ----

  // Mutant R1: Publish-Before-Detach (forgot to clear carrier_tc[c] before publishing fk)
  action mutant_r1_publish_without_detach(c: CarrierId, fk: FkId): bool = all {
    c.in(CARRIERS), fk.in(fks.keys()),
    fks.get(fk).kind == 0, fks.get(fk).owner == c, fd_slot == 0,
    carrier_tc.get(c) > 0,
    val cur_tc = carrier_tc.get(c)
    all {
      carrier_tc' = carrier_tc, // BUG: still mounted!
      fks' = fks.set(fk, { kind: 1, owner: c, tc: cur_tc, seen_gen: fd_gen }),
      fd_slot' = fk,
      tc_meta' = tc_meta.set(cur_tc, { ...tc_meta.get(cur_tc), dirty_card: true }),
      gc_epoch' = gc_epoch, satb_active' = satb_active, fd_gen' = fd_gen,
      next_tc' = next_tc, next_fk' = next_fk,
      half_p' = half_p, eff_p' = eff_p, parked_c0' = parked_c0, driver_c0' = driver_c0,
      io_armed' = io_armed, io_bulk' = io_bulk, backlog' = backlog, nev' = nev,
      c1_woken' = c1_woken, c1_steal_allowed' = c1_steal_allowed, dispatch_widened' = dispatch_widened,
    c1_poller_evicts' = c1_poller_evicts, c1_pause_limit' = c1_pause_limit,
    io_waiters' = io_waiters, io_driver_locked' = io_driver_locked, io_nowait_locked' = io_nowait_locked,
    last_empty_us' = last_empty_us, now_us' = now_us, yield_poll_ok' = yield_poll_ok, idle_poll_ok' = idle_poll_ok
    }
  }

  // Mutant R2: Missing Mount Barrier on oneshot direct return during SATB
  action mutant_r2_missing_mount_barrier(c: CarrierId, fk: FkId): bool = all {
    c.in(CARRIERS), fk.in(fks.keys()),
    fks.get(fk).kind == 2, fks.get(fk).owner == c, carrier_tc.get(c) == 0,
    val t = fks.get(fk).tc
    all {
      t > 0,
      fks' = fks.set(fk, { kind: 0, owner: c, tc: 0, seen_gen: 0 }),
      carrier_tc' = carrier_tc.set(c, t),
      tc_meta' = tc_meta, // BUG: omitted ___TC_MOUNT_BARRIER!
      gc_epoch' = gc_epoch, satb_active' = satb_active, fd_gen' = fd_gen,
      fd_slot' = fd_slot, next_tc' = next_tc, next_fk' = next_fk,
      half_p' = half_p, eff_p' = eff_p, parked_c0' = parked_c0, driver_c0' = driver_c0,
      io_armed' = io_armed, io_bulk' = io_bulk, backlog' = backlog, nev' = nev,
      c1_woken' = c1_woken, c1_steal_allowed' = c1_steal_allowed, dispatch_widened' = dispatch_widened,
    c1_poller_evicts' = c1_poller_evicts, c1_pause_limit' = c1_pause_limit,
    io_waiters' = io_waiters, io_driver_locked' = io_driver_locked, io_nowait_locked' = io_nowait_locked,
    last_empty_us' = last_empty_us, now_us' = now_us, yield_poll_ok' = yield_poll_ok, idle_poll_ok' = idle_poll_ok
    }
  }

  // Mutant R3: Missing Freelist tc Clear on recycle (retains zombie tc in pool)
  action mutant_r3_freelist_zombie_tc(c: CarrierId, fk: FkId): bool = all {
    c.in(CARRIERS), fk.in(fks.keys()),
    fks.get(fk).kind == 2, fks.get(fk).owner == c, carrier_tc.get(c) == 0,
    val t = fks.get(fk).tc
    all {
      t > 0,
      fks' = fks.set(fk, { kind: 0, owner: c, tc: t, seen_gen: 0 }), // BUG: zombie tc!
      carrier_tc' = carrier_tc.set(c, t),
      tc_meta' = if (satb_active) tc_meta.set(t, { ...tc_meta.get(t), shaded_epoch: gc_epoch }) else tc_meta,
      gc_epoch' = gc_epoch, satb_active' = satb_active, fd_gen' = fd_gen,
      fd_slot' = fd_slot, next_tc' = next_tc, next_fk' = next_fk,
      half_p' = half_p, eff_p' = eff_p, parked_c0' = parked_c0, driver_c0' = driver_c0,
      io_armed' = io_armed, io_bulk' = io_bulk, backlog' = backlog, nev' = nev,
      c1_woken' = c1_woken, c1_steal_allowed' = c1_steal_allowed, dispatch_widened' = dispatch_widened,
    c1_poller_evicts' = c1_poller_evicts, c1_pause_limit' = c1_pause_limit,
    io_waiters' = io_waiters, io_driver_locked' = io_driver_locked, io_nowait_locked' = io_nowait_locked,
    last_empty_us' = last_empty_us, now_us' = now_us, yield_poll_ok' = yield_poll_ok, idle_poll_ok' = idle_poll_ok
    }
  }

  // Mutant R4: Legacy Cluster-0 Trap (omits c0_saturated widening)
  action mutant_r4_legacy_c0_trap: bool = all {
    parked_c0' = 0, driver_c0' = 0, backlog' = 4, nev' = 8,
    io_armed' = true, io_bulk' = false,
    c1_woken' = false,          // BUG: legacy backlog >= 8 missed saturated C0!
    c1_steal_allowed' = false,  // BUG: legacy avail >= 6 missed saturated C0!
    dispatch_widened' = false,  // BUG: legacy nev >= 16 missed saturated C0!
    c1_poller_evicts' = true,   // BUG: evicts C1 back to saturated C0!
    c1_pause_limit' = 0,        // BUG: drops C1 immediately to sleep!
    gc_epoch' = gc_epoch, satb_active' = satb_active, fd_gen' = fd_gen, fd_slot' = fd_slot,
    carrier_tc' = carrier_tc, fks' = fks, tc_meta' = tc_meta,
    next_tc' = next_tc, next_fk' = next_fk, half_p' = half_p, eff_p' = eff_p,
    io_waiters' = io_waiters, io_driver_locked' = io_driver_locked, io_nowait_locked' = io_nowait_locked,
    last_empty_us' = last_empty_us, now_us' = now_us, yield_poll_ok' = yield_poll_ok, idle_poll_ok' = idle_poll_ok
  }

  // Mutant R5: Wrongly applies empty-poll throttle on idle-driver path (lost wakeup!)
  action mutant_r5_throttle_idle_poll: bool = all {
    io_waiters' = 2, io_driver_locked' = false, io_nowait_locked' = false,
    last_empty_us' = now_us,
    yield_poll_ok' = false,
    idle_poll_ok' = false, // BUG: idle path throttled!
    now_us' = now_us,
    gc_epoch' = gc_epoch, satb_active' = satb_active, fd_gen' = fd_gen, fd_slot' = fd_slot,
    carrier_tc' = carrier_tc, fks' = fks, tc_meta' = tc_meta,
    next_tc' = next_tc, next_fk' = next_fk, half_p' = half_p, eff_p' = eff_p,
    parked_c0' = parked_c0, driver_c0' = driver_c0, io_armed' = io_armed, io_bulk' = io_bulk,
    backlog' = backlog, nev' = nev, c1_woken' = c1_woken, c1_steal_allowed' = c1_steal_allowed,
    dispatch_widened' = dispatch_widened, c1_poller_evicts' = c1_poller_evicts, c1_pause_limit' = c1_pause_limit
  }

  // Mutant R6: Fails to clear last_empty_us on non-empty harvest (stalls chained batch!)
  action mutant_r6_stale_ts_after_nonempty: bool = all {
    io_waiters' = 2, io_driver_locked' = false, io_nowait_locked' = false,
    last_empty_us' = 0,
    yield_poll_ok' = false, // BUG: stayed throttled even when last_empty_us == 0!
    idle_poll_ok' = true,
    now_us' = now_us,
    gc_epoch' = gc_epoch, satb_active' = satb_active, fd_gen' = fd_gen, fd_slot' = fd_slot,
    carrier_tc' = carrier_tc, fks' = fks, tc_meta' = tc_meta,
    next_tc' = next_tc, next_fk' = next_fk, half_p' = half_p, eff_p' = eff_p,
    parked_c0' = parked_c0, driver_c0' = driver_c0, io_armed' = io_armed, io_bulk' = io_bulk,
    backlog' = backlog, nev' = nev, c1_woken' = c1_woken, c1_steal_allowed' = c1_steal_allowed,
    dispatch_widened' = dispatch_widened, c1_poller_evicts' = c1_poller_evicts, c1_pause_limit' = c1_pause_limit
  }

  // ---- Quint Built-in Red-Team Falsification Tests ----
  run red_mutant_r1_caughtTest =
    init.then(mutant_r1_publish_without_detach(1, 1)).expect(not(inv_mounted_disjoint_fk))

  run red_mutant_r2_caughtTest =
    init
      .then(park_detach_and_publish(1, 1))
      .then(gc_mark_start)
      .then(peer_claim_fk(3, 1))
      .then(mutant_r2_missing_mount_barrier(3, 1))
      .expect(not(inv_satb_mounted_shaded))

  run red_mutant_r3_caughtTest =
    init
      .then(park_detach_and_publish(1, 1))
      .then(peer_claim_fk(3, 1))
      .then(mutant_r3_freelist_zombie_tc(3, 1))
      .expect(not(inv_zero_freelist_zombie_tc))

  run red_mutant_r4_caughtTest =
    init
      .then(mutant_r4_legacy_c0_trap)
      .expect(not(inv_no_c0_saturation_trap) and not(inv_no_c0_dispatch_trap) and not(inv_c1_no_evict_when_c0_sat))

  run red_mutant_r5_caughtTest =
    init
      .then(mutant_r5_throttle_idle_poll)
      .expect(not(inv_idle_poll_unthrottled))

  run red_mutant_r6_caughtTest =
    init
      .then(mutant_r6_stale_ts_after_nonempty)
      .expect(not(inv_yield_throttle_bounded_liveness))

  run blue_full_lifecycleTest =
    init
      .then(yield_noop(1))
      .then(park_detach_and_publish(1, 1))
      .then(gc_mark_start)
      .then(peer_claim_fk(3, 1))
      .then(recycle_and_mount_oneshot(3, 1))
      .then(cluster_step(0, 0, 3, 4, true, false))
      .then(poll_throttle_step(2, false, false, 0, 5))
      .then(advance_time_poll_check(10))
      .then(poll_throttle_step(2, false, false, 3, 1))
      .expect(safe)
}
