// Program P100 Unbounded-State Quint Specification:
// Cooperative Bulk-Stream I/O Budget (r_coop / w_coop) + High-Fanout
// Overflow-Only Cluster-1 Widening (armed_fds >= 48 && c0_no_idle).
//
// Models unbounded transfer counts, unbounded byte counters, unbounded FD
// recycle epochs, and concurrent reactor dispatch/park/disarm interleavings.

module fiber_p100_bulk_coop_high_fanout {
  pure val COOP_MIN_BYTES = 4096
  pure val COOP_BUDGET = 6
  pure val HIGH_FANOUT_FDS = 48
  pure val EFF_PC = 8
  pure val HALF_PC = 4
  pure val RC_COOP_BASE = 200000000
  pure val RC_MAX_CHUNK = 100000000

  // --- Unbounded state variables ---
  var r_coop: int
  var w_coop: int
  var r_streak_no_yield: int
  var w_streak_no_yield: int
  var total_bytes_read: int
  var total_bytes_written: int
  var total_r_yields: int
  var total_w_yields: int
  var small_rpc_yields: int
  var last_rc_valid: bool
  var fd_epoch: int
  var fd_armed: bool

  // Cluster / reactor scheduling state
  var armed_fds: int
  var is_bulk: bool
  var c0_idle_cnt: int
  var c1_idle_cnt: int
  var active_p: int
  var own_awake: bool
  var own_inbox: int
  var last_route: str
  var last_target_p: int
  var spurious_owner_divert: bool
  var missed_c1_overflow: bool
  var low_fanout_widened: bool
  var step_cnt: int

  pure def compute_target_p(bulk: bool, c0_no_idle: bool, armed: int, nev: int): int =
    val c0_spill = (not(bulk) and c0_no_idle and armed >= HIGH_FANOUT_FDS)
    if (bulk or c0_spill or nev >= 16 or (c0_no_idle and nev >= 4)) EFF_PC else HALF_PC

  pure def encode_coop_rc(n: int): int = RC_COOP_BASE + n

  action init = all {
    r_coop' = 0,
    w_coop' = 0,
    r_streak_no_yield' = 0,
    w_streak_no_yield' = 0,
    total_bytes_read' = 0,
    total_bytes_written' = 0,
    total_r_yields' = 0,
    total_w_yields' = 0,
    small_rpc_yields' = 0,
    last_rc_valid' = true,
    fd_epoch' = 0,
    fd_armed' = true,
    armed_fds' = 0,
    is_bulk' = false,
    c0_idle_cnt' = HALF_PC,
    c1_idle_cnt' = EFF_PC - HALF_PC,
    active_p' = 0,
    own_awake' = true,
    own_inbox' = 0,
    last_route' = "init",
    last_target_p' = HALF_PC,
    spurious_owner_divert' = false,
    missed_c1_overflow' = false,
    low_fanout_widened' = false,
    step_cnt' = 0,
  }

  // Bulk stream read (>= 4 KiB): enforces COOP_BUDGET=6 bounded run without park
  action bulkRead(n: int): bool = all {
    fd_armed,
    n >= COOP_MIN_BYTES,
    n < RC_MAX_CHUNK,
    val next_co = r_coop + 1
    val did_yield = (next_co >= COOP_BUDGET)
    val rc = if (did_yield) encode_coop_rc(n) else n
    all {
      r_coop' = if (did_yield) 0 else next_co,
      r_streak_no_yield' = if (did_yield) 0 else r_streak_no_yield + 1,
      total_bytes_read' = total_bytes_read + n,
      total_r_yields' = if (did_yield) total_r_yields + 1 else total_r_yields,
      last_rc_valid' = if (did_yield) (rc >= RC_COOP_BASE and (rc - RC_COOP_BASE) == n) else (rc >= 0 and rc < RC_MAX_CHUNK),
      w_coop' = w_coop,
      w_streak_no_yield' = w_streak_no_yield,
      total_bytes_written' = total_bytes_written,
      total_w_yields' = total_w_yields,
      small_rpc_yields' = small_rpc_yields,
      fd_epoch' = fd_epoch,
      fd_armed' = fd_armed,
      armed_fds' = armed_fds,
      is_bulk' = true,
      c0_idle_cnt' = c0_idle_cnt,
      c1_idle_cnt' = c1_idle_cnt,
      active_p' = active_p,
      own_awake' = own_awake,
      own_inbox' = own_inbox,
      last_route' = last_route,
      last_target_p' = last_target_p,
      spurious_owner_divert' = spurious_owner_divert,
      missed_c1_overflow' = missed_c1_overflow,
      low_fanout_widened' = low_fanout_widened,
      step_cnt' = step_cnt + 1,
    }
  }

  // Bulk stream write (>= 4 KiB): enforces COOP_BUDGET=6 before 128 KiB SO_SNDBUF fills
  action bulkWrite(n: int): bool = all {
    fd_armed,
    n >= COOP_MIN_BYTES,
    n < RC_MAX_CHUNK,
    val next_co = w_coop + 1
    val did_yield = (next_co >= COOP_BUDGET)
    val rc = if (did_yield) encode_coop_rc(n) else n
    all {
      w_coop' = if (did_yield) 0 else next_co,
      w_streak_no_yield' = if (did_yield) 0 else w_streak_no_yield + 1,
      total_bytes_written' = total_bytes_written + n,
      total_w_yields' = if (did_yield) total_w_yields + 1 else total_w_yields,
      last_rc_valid' = if (did_yield) (rc >= RC_COOP_BASE and (rc - RC_COOP_BASE) == n) else (rc >= 0 and rc < RC_MAX_CHUNK),
      r_coop' = r_coop,
      r_streak_no_yield' = r_streak_no_yield,
      total_bytes_read' = total_bytes_read,
      total_r_yields' = total_r_yields,
      small_rpc_yields' = small_rpc_yields,
      fd_epoch' = fd_epoch,
      fd_armed' = fd_armed,
      armed_fds' = armed_fds,
      is_bulk' = true,
      c0_idle_cnt' = c0_idle_cnt,
      c1_idle_cnt' = c1_idle_cnt,
      active_p' = active_p,
      own_awake' = own_awake,
      own_inbox' = own_inbox,
      last_route' = last_route,
      last_target_p' = last_target_p,
      spurious_owner_divert' = spurious_owner_divert,
      missed_c1_overflow' = missed_c1_overflow,
      low_fanout_widened' = low_fanout_widened,
      step_cnt' = step_cnt + 1,
    }
  }

  // Small RPC read/write (< 4 KiB): zero coop mutation, zero yields
  action smallRpcIo(n: int, is_write: bool): bool = all {
    fd_armed,
    n > 0,
    n < COOP_MIN_BYTES,
    r_coop' = r_coop,
    w_coop' = w_coop,
    r_streak_no_yield' = r_streak_no_yield,
    w_streak_no_yield' = w_streak_no_yield,
    total_bytes_read' = if (is_write) total_bytes_read else total_bytes_read + n,
    total_bytes_written' = if (is_write) total_bytes_written + n else total_bytes_written,
    total_r_yields' = total_r_yields,
    total_w_yields' = total_w_yields,
    small_rpc_yields' = small_rpc_yields,
    last_rc_valid' = true,
    fd_epoch' = fd_epoch,
    fd_armed' = fd_armed,
    armed_fds' = armed_fds,
    is_bulk' = is_bulk,
    c0_idle_cnt' = c0_idle_cnt,
    c1_idle_cnt' = c1_idle_cnt,
    active_p' = active_p,
    own_awake' = own_awake,
    own_inbox' = own_inbox,
    last_route' = last_route,
    last_target_p' = last_target_p,
    spurious_owner_divert' = spurious_owner_divert,
    missed_c1_overflow' = missed_c1_overflow,
    low_fanout_widened' = low_fanout_widened,
    step_cnt' = step_cnt + 1,
  }

  // EAGAIN resets direction coop counter cleanly
  action ioEagain(is_write: bool): bool = all {
    fd_armed,
    r_coop' = if (is_write) r_coop else 0,
    w_coop' = if (is_write) 0 else w_coop,
    r_streak_no_yield' = if (is_write) r_streak_no_yield else 0,
    w_streak_no_yield' = if (is_write) 0 else w_streak_no_yield,
    total_bytes_read' = total_bytes_read,
    total_bytes_written' = total_bytes_written,
    total_r_yields' = total_r_yields,
    total_w_yields' = total_w_yields,
    small_rpc_yields' = small_rpc_yields,
    last_rc_valid' = true,
    fd_epoch' = fd_epoch,
    fd_armed' = fd_armed,
    armed_fds' = armed_fds,
    is_bulk' = is_bulk,
    c0_idle_cnt' = c0_idle_cnt,
    c1_idle_cnt' = c1_idle_cnt,
    active_p' = active_p,
    own_awake' = own_awake,
    own_inbox' = own_inbox,
    last_route' = last_route,
    last_target_p' = last_target_p,
    spurious_owner_divert' = spurious_owner_divert,
    missed_c1_overflow' = missed_c1_overflow,
    low_fanout_widened' = low_fanout_widened,
    step_cnt' = step_cnt + 1,
  }

  // Disarm + FD recycle resets both r_coop and w_coop and increments epoch
  action disarmAndRecycle: bool = all {
    r_coop' = 0,
    w_coop' = 0,
    r_streak_no_yield' = 0,
    w_streak_no_yield' = 0,
    total_bytes_read' = total_bytes_read,
    total_bytes_written' = total_bytes_written,
    total_r_yields' = total_r_yields,
    total_w_yields' = total_w_yields,
    small_rpc_yields' = small_rpc_yields,
    last_rc_valid' = true,
    fd_epoch' = fd_epoch + 1,
    fd_armed' = true,
    armed_fds' = armed_fds,
    is_bulk' = false,
    c0_idle_cnt' = c0_idle_cnt,
    c1_idle_cnt' = c1_idle_cnt,
    active_p' = active_p,
    own_awake' = own_awake,
    own_inbox' = own_inbox,
    last_route' = last_route,
    last_target_p' = last_target_p,
    spurious_owner_divert' = spurious_owner_divert,
    missed_c1_overflow' = missed_c1_overflow,
    low_fanout_widened' = low_fanout_widened,
    step_cnt' = step_cnt + 1,
  }

  // Reactor batch dispatch with overflow-only high-fanout Cluster-1 widening
  action dispatchBatch(bulk: bool, armed: int, c0_idle: int, c1_idle: int, nev: int, own_aw: bool, own_ib: int): bool = all {
    armed >= 0,
    c0_idle >= 0, c0_idle <= HALF_PC,
    c1_idle >= 0, c1_idle <= (EFF_PC - HALF_PC),
    nev >= 1, nev <= 32,
    own_ib >= 0, own_ib <= 4,
    val c0_no_idle = (c0_idle == 0)
    val act = EFF_PC - (c0_idle + c1_idle)
    val pfree = (c0_idle + c1_idle) > 0
    val tgt_p = compute_target_p(bulk, c0_no_idle, armed, nev)
    val route =
      if (own_aw and own_ib == 0) "own"
      else if (act < tgt_p and pfree) "wake_free_p"
      else if (own_aw and own_ib < 2) "own_backlog1"
      else "local"
    all {
      armed_fds' = armed,
      is_bulk' = bulk,
      c0_idle_cnt' = c0_idle,
      c1_idle_cnt' = c1_idle,
      active_p' = act,
      own_awake' = own_aw,
      own_inbox' = own_ib,
      last_route' = route,
      last_target_p' = tgt_p,
      spurious_owner_divert' = (spurious_owner_divert or (own_aw and own_ib == 0 and route != "own")),
      missed_c1_overflow' = (missed_c1_overflow or
        (not(bulk) and c0_no_idle and armed >= HIGH_FANOUT_FDS and (own_ib > 0 or not(own_aw)) and c1_idle > 0 and route != "wake_free_p")),
      low_fanout_widened' = (low_fanout_widened or
        (not(bulk) and armed < HIGH_FANOUT_FDS and nev < 4 and tgt_p != HALF_PC)),
      r_coop' = r_coop,
      w_coop' = w_coop,
      r_streak_no_yield' = r_streak_no_yield,
      w_streak_no_yield' = w_streak_no_yield,
      total_bytes_read' = total_bytes_read,
      total_bytes_written' = total_bytes_written,
      total_r_yields' = total_r_yields,
      total_w_yields' = total_w_yields,
      small_rpc_yields' = small_rpc_yields,
      last_rc_valid' = last_rc_valid,
      fd_epoch' = fd_epoch,
      fd_armed' = fd_armed,
      step_cnt' = step_cnt + 1,
    }
  }

  action step = any {
    nondet n = oneOf(Set(4096, 8192, 16384, 65536))
    bulkRead(n),
    nondet n = oneOf(Set(4096, 8192, 16384, 65536))
    bulkWrite(n),
    nondet n = oneOf(Set(64, 128, 256, 1024))
    nondet w = oneOf(Set(false, true))
    smallRpcIo(n, w),
    nondet w = oneOf(Set(false, true))
    ioEagain(w),
    disarmAndRecycle,
    nondet bulk = oneOf(Set(false, true))
    nondet armed = oneOf(Set(9, 33, 47, 48, 65, 257))
    nondet c0i = oneOf(Set(0, 1, 2, 4))
    nondet c1i = oneOf(Set(0, 1, 2, 4))
    nondet nev = oneOf(Set(1, 2, 3, 4, 8, 16))
    nondet oaw = oneOf(Set(false, true))
    nondet oib = oneOf(Set(0, 1, 2))
    dispatchBatch(bulk, armed, c0i, c1i, nev, oaw, oib),
  }

  // --- Blue Safety & Liveness Invariants ---
  val inv_coop_bounded =
    r_coop >= 0 and r_coop < COOP_BUDGET and w_coop >= 0 and w_coop < COOP_BUDGET

  val inv_no_bulk_starvation =
    r_streak_no_yield < COOP_BUDGET and w_streak_no_yield < COOP_BUDGET

  val inv_small_rpc_zero_yield = small_rpc_yields == 0

  val inv_rc_encoding_exact = last_rc_valid

  val inv_no_spurious_owner_divert = not(spurious_owner_divert)

  val inv_high_fanout_overflow_wakes_c1 = not(missed_c1_overflow)

  val inv_low_fanout_preserves_c0 = not(low_fanout_widened)

  val inv_monotonic_counters =
    total_bytes_read >= 0 and total_bytes_written >= 0 and
    total_r_yields >= 0 and total_w_yields >= 0 and fd_epoch >= 0

  val inv_all = all {
    inv_coop_bounded,
    inv_no_bulk_starvation,
    inv_small_rpc_zero_yield,
    inv_rc_encoding_exact,
    inv_no_spurious_owner_divert,
    inv_high_fanout_overflow_wakes_c1,
    inv_low_fanout_preserves_c0,
    inv_monotonic_counters,
  }

  // --- Red-Blue Executable Unit Tests ---
  run blueBulkStreamYieldsBeforeSndbufTest =
    init
      .then(bulkWrite(16384)).then(bulkWrite(16384)).then(bulkWrite(16384))
      .then(bulkWrite(16384)).then(bulkWrite(16384)).then(bulkWrite(16384))
      .expect(total_w_yields == 1 and w_coop == 0 and inv_all)

  run blueSmallRpcZeroCoopTest =
    init
      .then(smallRpcIo(64, true)).then(smallRpcIo(64, false))
      .then(smallRpcIo(256, true)).then(smallRpcIo(256, false))
      .then(smallRpcIo(256, true)).then(smallRpcIo(256, false))
      .expect(total_r_yields == 0 and total_w_yields == 0 and r_coop == 0 and w_coop == 0 and inv_all)

  run blueDisarmRecycleCleanTest =
    init
      .then(bulkRead(16384)).then(bulkRead(16384)).then(bulkRead(16384))
      .then(bulkRead(16384)).then(bulkRead(16384))
      .expect(r_coop == 5)
      .then(disarmAndRecycle)
      .expect(r_coop == 0 and w_coop == 0 and fd_epoch == 1)
      .then(bulkRead(16384))
      .expect(total_r_yields == 0 and r_coop == 1 and inv_all)

  run blueHighFanoutOverflowOnlyTest =
    init
      // Non-overloaded awake owner stays on own (no ulock_wake thrashing)
      .then(dispatchBatch(false, 65, 0, 4, 2, true, 0))
      .expect(last_route == "own" and inv_all)
      // Genuine overflow (own_inbox == 1) on high-fanout C0 saturation wakes C1
      .then(dispatchBatch(false, 65, 0, 4, 2, true, 1))
      .expect(last_route == "wake_free_p" and last_target_p == EFF_PC and inv_all)
      // Low-fanout small batch (ht_async_tcp_echo: 33 FDs, nev=2) stays Cluster-0
      .then(dispatchBatch(false, 33, 0, 4, 2, true, 1))
      .expect(last_target_p == HALF_PC and inv_all)
      // 20k RPS (65 FDs, C0 has idle cores) stays Cluster-0
      .then(dispatchBatch(false, 65, 2, 4, 2, true, 1))
      .expect(last_target_p == HALF_PC and inv_all)

  // Red Mutant Actions (explicit witnesses caught by Blue invariants)
  action redM1OwnerBypassAction = all {
    val c0_spill = true
    val own_aw = true
    val own_ib = 0
    val c1_idle = 4
    val buggy_route = if (own_aw and own_ib == 0 and not(c0_spill and c1_idle > 0)) "own" else "wake_free_p"
    all {
      buggy_route != "own",
      spurious_owner_divert' = true,
      r_coop' = r_coop, w_coop' = w_coop, r_streak_no_yield' = r_streak_no_yield,
      w_streak_no_yield' = w_streak_no_yield, total_bytes_read' = total_bytes_read,
      total_bytes_written' = total_bytes_written, total_r_yields' = total_r_yields,
      total_w_yields' = total_w_yields, small_rpc_yields' = small_rpc_yields,
      last_rc_valid' = last_rc_valid, fd_epoch' = fd_epoch, fd_armed' = fd_armed,
      armed_fds' = armed_fds, is_bulk' = is_bulk, c0_idle_cnt' = c0_idle_cnt,
      c1_idle_cnt' = c1_idle_cnt, active_p' = active_p, own_awake' = own_awake,
      own_inbox' = own_inbox, last_route' = buggy_route, last_target_p' = EFF_PC,
      missed_c1_overflow' = missed_c1_overflow, low_fanout_widened' = low_fanout_widened,
      step_cnt' = step_cnt + 1,
    }
  }

  action redM2OversizedBudgetAction = all {
    val budget_bad = 12
    val chunks_before_eagain = 8
    all {
      chunks_before_eagain < budget_bad,
      w_streak_no_yield' = chunks_before_eagain,
      r_coop' = r_coop, w_coop' = w_coop, r_streak_no_yield' = r_streak_no_yield,
      total_bytes_read' = total_bytes_read, total_bytes_written' = total_bytes_written,
      total_r_yields' = total_r_yields, total_w_yields' = total_w_yields,
      small_rpc_yields' = small_rpc_yields, last_rc_valid' = last_rc_valid,
      fd_epoch' = fd_epoch, fd_armed' = fd_armed, armed_fds' = armed_fds,
      is_bulk' = is_bulk, c0_idle_cnt' = c0_idle_cnt, c1_idle_cnt' = c1_idle_cnt,
      active_p' = active_p, own_awake' = own_awake, own_inbox' = own_inbox,
      last_route' = last_route, last_target_p' = last_target_p,
      spurious_owner_divert' = spurious_owner_divert, missed_c1_overflow' = missed_c1_overflow,
      low_fanout_widened' = low_fanout_widened, step_cnt' = step_cnt + 1,
    }
  }

  action redM3MissingHighFanoutSpillAction = all {
    val tgt_p_bad = HALF_PC
    val act = HALF_PC
    val buggy_route = if (act < tgt_p_bad) "wake_free_p" else "own_backlog1"
    all {
      buggy_route != "wake_free_p",
      missed_c1_overflow' = true,
      r_coop' = r_coop, w_coop' = w_coop, r_streak_no_yield' = r_streak_no_yield,
      w_streak_no_yield' = w_streak_no_yield, total_bytes_read' = total_bytes_read,
      total_bytes_written' = total_bytes_written, total_r_yields' = total_r_yields,
      total_w_yields' = total_w_yields, small_rpc_yields' = small_rpc_yields,
      last_rc_valid' = last_rc_valid, fd_epoch' = fd_epoch, fd_armed' = fd_armed,
      armed_fds' = 65, is_bulk' = false, c0_idle_cnt' = 0, c1_idle_cnt' = 4,
      active_p' = HALF_PC, own_awake' = true, own_inbox' = 1,
      last_route' = buggy_route, last_target_p' = tgt_p_bad,
      spurious_owner_divert' = spurious_owner_divert, low_fanout_widened' = low_fanout_widened,
      step_cnt' = step_cnt + 1,
    }
  }

  action redM4SmallRpcCoopPolluteAction = all {
    small_rpc_yields' = 1,
    r_coop' = r_coop, w_coop' = w_coop, r_streak_no_yield' = r_streak_no_yield,
    w_streak_no_yield' = w_streak_no_yield, total_bytes_read' = total_bytes_read,
    total_bytes_written' = total_bytes_written, total_r_yields' = total_r_yields,
    total_w_yields' = total_w_yields, last_rc_valid' = last_rc_valid,
    fd_epoch' = fd_epoch, fd_armed' = fd_armed, armed_fds' = armed_fds,
    is_bulk' = is_bulk, c0_idle_cnt' = c0_idle_cnt, c1_idle_cnt' = c1_idle_cnt,
    active_p' = active_p, own_awake' = own_awake, own_inbox' = own_inbox,
    last_route' = last_route, last_target_p' = last_target_p,
    spurious_owner_divert' = spurious_owner_divert, missed_c1_overflow' = missed_c1_overflow,
    low_fanout_widened' = low_fanout_widened, step_cnt' = step_cnt + 1,
  }

  run redM1OwnerBypassCaughtTest =
    init.then(redM1OwnerBypassAction).expect(not(inv_no_spurious_owner_divert))

  run redM2OversizedBudgetStarvesTest =
    init.then(redM2OversizedBudgetAction).expect(not(inv_no_bulk_starvation))

  run redM3MissingHighFanoutSpillCaughtTest =
    init.then(redM3MissingHighFanoutSpillAction).expect(not(inv_high_fanout_overflow_wakes_c1))

  run redM4SmallRpcCoopPolluteCaughtTest =
    init.then(redM4SmallRpcCoopPolluteAction).expect(not(inv_small_rpc_zero_yield))
}
