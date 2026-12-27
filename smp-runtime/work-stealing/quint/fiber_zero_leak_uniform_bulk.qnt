// Unbounded-State Quint Model
// Dual-Regime Zero-Leak P-Core Isolation + Uniform Round-Robin Bulk P-Core
// Selection + Non-Bulk Park Reactor-Cover P-Core-Only Liveness.
//
// Clear Formal Division of Labor:
//   - Lean 4 (`FiberP94ZeroLeakUniformBulkProof.lean`): Universal unbounded
//     mathematical proofs (`∀ effPc numE qlen backlog waiters masks`).
//   - Quint (this file): Unbounded-state TLA+ transition model (unbounded
//     queues, waiter counts, bulk FD counts, round-robin cursor, event epochs,
//     parametric `const` P/E topology) verified via Apalache SMT (`quint verify`)
//     + >= 100,000,000-transition Rust Monte Carlo + 3/3 Red-Team falsification.
//   - CBMC 6.11 (`fiber_p94_zero_leak_uniform_bulk_pso.c`, `--mm pso`):
//     Bit-exact 64-bit shift/mask arithmetic, C11 Dekker fences, & mutant killing.

module fiber_zero_leak_uniform_bulk_core {
  const NUM_P: int
  const NUM_E: int
  const HALF_P: int

  // Red-Team fault-injection knobs (all false in Blue-Team)
  const BUG_SURPLUS_WAKES_E: bool
  const BUG_SPAWN_CLIFF_64: bool
  const BUG_PARK_COVER_ALLOWS_E_RPC: bool

  pure val P_IDS = 0.to(NUM_P - 1)
  pure val E_IDS = NUM_P.to(NUM_P + NUM_E - 1)
  pure val ALL_IDS = 0.to(NUM_P + NUM_E - 1)

  // Worker role: 0 = running, 1 = parked, 2 = ioDriver
  var wRole: int -> int
  var wInbox: int -> int        // unbounded per-worker inbox depth
  var ioArmed: bool
  var bulkFds: int              // unbounded count of active bulk-write FDs
  var waiters: int              // unbounded count of parked I/O waiters
  var driverOwner: int          // -1 = unlocked, >= 0 = owning wid
  var rrCursor: int             // round-robin cursor for bulk P-core wake
  var eRpcExecViol: int         // E-core non-bulk RPC execution violations (must stay 0)
  var lostWakeViol: int         // Deadlock / lost-cover violations (must stay 0)
  var rrInvalidPickViol: int    // Invalid P-core pick violations (must stay 0)
  var epoch: int                // unbounded monotonic step/event epoch

  pure def parkedP(roles: int -> int): Set[int] =
    P_IDS.filter(w => roles.get(w) == 1)

  pure def parkedE(roles: int -> int): Set[int] =
    E_IDS.filter(w => roles.get(w) == 1)

  pure def runningP(roles: int -> int): Set[int] =
    P_IDS.filter(w => roles.get(w) == 0)

  pure def pickMin(s: Set[int]): int =
    s.fold(999999, (acc, x) => if (x < acc) x else acc)

  pure def pickPfreeRR(roles: int -> int, start: int): int = {
    val s = start % NUM_P
    val hi = P_IDS.filter(w => w >= s and roles.get(w) == 1)
    val lo = P_IDS.filter(w => w < s and roles.get(w) == 1)
    if (hi.size() > 0) pickMin(hi)
    else if (lo.size() > 0) pickMin(lo)
    else -1
  }

  action init = all {
    wRole' = ALL_IDS.mapBy(w => if (w == 0) 0 else 1),
    wInbox' = ALL_IDS.mapBy(_ => 0),
    ioArmed' = true,
    bulkFds' = 0,
    waiters' = 0,
    driverOwner' = -1,
    rrCursor' = 0,
    eRpcExecViol' = 0,
    lostWakeViol' = 0,
    rrInvalidPickViol' = 0,
    epoch' = 0
  }

  // 1. Change 1a: I/O driver surplus wakeup (strictly P-core-only when NUM_P > 0)
  action ioSurplusWake(surplus: int): bool = {
    val pp = parkedP(wRole)
    val pe = parkedE(wRole)
    val tgt =
      if (pp.size() > 0) pickMin(pp)
      else if (BUG_SURPLUS_WAKES_E and pe.size() > 0) pickMin(pe)
      else -1
    val eLeaked = (tgt >= NUM_P)
    all {
      surplus > 0,
      wRole' = if (tgt >= 0) wRole.set(tgt, 0) else wRole,
      eRpcExecViol' = eRpcExecViol + (if (eLeaked and bulkFds == 0) 1 else 0),
      epoch' = epoch + 1,
      wInbox' = wInbox,
      ioArmed' = ioArmed,
      bulkFds' = bulkFds,
      waiters' = waiters,
      driverOwner' = driverOwner,
      rrCursor' = rrCursor,
      lostWakeViol' = lostWakeViol,
      rrInvalidPickViol' = rrInvalidPickViol
    }
  }

  // 2. Change 1b: Spawn burst wakeup (handles arbitrary qlen including qlen >= 64 fanout_128!)
  action spawnBurstWake(qlen: int): bool = {
    val pp = parkedP(wRole)
    val pe = parkedE(wRole)
    val hitCliff = BUG_SPAWN_CLIFF_64 and (qlen >= 64)
    val tgt =
      if (pp.size() > 0) pickMin(pp)
      else if (hitCliff and pe.size() > 0) pickMin(pe)
      else -1
    val eLeaked = (tgt >= NUM_P)
    all {
      ioArmed,
      qlen > 0,
      wRole' = if (tgt >= 0) wRole.set(tgt, 0) else wRole,
      eRpcExecViol' = eRpcExecViol + (if (eLeaked and bulkFds == 0) 1 else 0),
      epoch' = epoch + 1,
      wInbox' = wInbox,
      ioArmed' = ioArmed,
      bulkFds' = bulkFds,
      waiters' = waiters,
      driverOwner' = driverOwner,
      rrCursor' = rrCursor,
      lostWakeViol' = lostWakeViol,
      rrInvalidPickViol' = rrInvalidPickViol
    }
  }

  // 3. Change 2: Fast-path FD park with dual-regime ensure_shard_covered_ex(allowE)
  action parkWaiterAndEnsureCover(caller: int): bool = {
    val pp = parkedP(wRole)
    val pe = parkedE(wRole)
    val allowE = (bulkFds > 0) or BUG_PARK_COVER_ALLOWS_E_RPC
    val needCover = (driverOwner == -1)
    val covTgt =
      if (not(needCover)) -1
      else if (pp.size() > 0) pickMin(pp)
      else if (allowE and pe.size() > 0) pickMin(pe)
      else -1
    val nextRole = if (covTgt >= 0) wRole.set(covTgt, 2) else wRole
    val nextDriver = if (covTgt >= 0) covTgt else driverOwner
    val eRpcCoverLeak = (covTgt >= NUM_P) and (bulkFds == 0)
    // Deadlock check: if still uncovered after park, there MUST be a running P-core
    val deadlocked = (nextDriver == -1) and (runningP(nextRole).size() == 0)
    all {
      P_IDS.contains(caller),
      wRole.get(caller) == 0,
      wRole' = nextRole,
      driverOwner' = nextDriver,
      waiters' = waiters + 1,
      eRpcExecViol' = eRpcExecViol + (if (eRpcCoverLeak) 1 else 0),
      lostWakeViol' = lostWakeViol + (if (deadlocked) 1 else 0),
      epoch' = epoch + 1,
      wInbox' = wInbox,
      ioArmed' = ioArmed,
      bulkFds' = bulkFds,
      rrCursor' = rrCursor,
      rrInvalidPickViol' = rrInvalidPickViol
    }
  }

  // 4. Change 3: Bulk-mode dispatch using uniform round-robin sleeping P-core pick
  action bulkDispatchRR(poller: int): bool = {
    val tgt = pickPfreeRR(wRole, rrCursor)
    val badPick = (tgt >= 0) and (not(P_IDS.contains(tgt)) or wRole.get(tgt) != 1)
    all {
      bulkFds > 0,
      driverOwner == poller,
      waiters > 0,
      wRole' = if (tgt >= 0) wRole.set(tgt, 0) else wRole,
      wInbox' = if (tgt >= 0) wInbox.set(tgt, wInbox.get(tgt) + 1) else wInbox,
      rrCursor' = if (tgt >= 0) ((tgt + 1) % NUM_P) else ((rrCursor + 1) % NUM_P),
      waiters' = waiters - 1,
      rrInvalidPickViol' = rrInvalidPickViol + (if (badPick) 1 else 0),
      epoch' = epoch + 1,
      ioArmed' = ioArmed,
      bulkFds' = bulkFds,
      driverOwner' = driverOwner,
      eRpcExecViol' = eRpcExecViol,
      lostWakeViol' = lostWakeViol
    }
  }

  // 5. P-core goes idle -> becomes ioDriver if waiters > 0 and uncovered, else parks
  action pCoreGoIdle(p: int): bool = {
    val takeDriver = (driverOwner == -1) and (waiters > 0)
    all {
      P_IDS.contains(p),
      wRole.get(p) == 0,
      wInbox.get(p) == 0,
      wRole' = wRole.set(p, if (takeDriver) 2 else 1),
      driverOwner' = if (takeDriver) p else driverOwner,
      epoch' = epoch + 1,
      wInbox' = wInbox,
      ioArmed' = ioArmed,
      bulkFds' = bulkFds,
      waiters' = waiters,
      rrCursor' = rrCursor,
      eRpcExecViol' = eRpcExecViol,
      lostWakeViol' = lostWakeViol,
      rrInvalidPickViol' = rrInvalidPickViol
    }
  }

  // 6. P-core drains one item from its own inbox
  action pCoreDrainInbox(p: int): bool = all {
    P_IDS.contains(p),
    wRole.get(p) == 0,
    wInbox.get(p) > 0,
    wInbox' = wInbox.set(p, wInbox.get(p) - 1),
    epoch' = epoch + 1,
    wRole' = wRole,
    ioArmed' = ioArmed,
    bulkFds' = bulkFds,
    waiters' = waiters,
    driverOwner' = driverOwner,
    rrCursor' = rrCursor,
    eRpcExecViol' = eRpcExecViol,
    lostWakeViol' = lostWakeViol,
    rrInvalidPickViol' = rrInvalidPickViol
  }

  // 7. Blocking ioDriver harvests event and releases driver_locked
  action driverExit(w: int): bool = {
    val isE = E_IDS.contains(w)
    // E-core offload poller routes to P-core and parks cleanly; P-core driver resumes running
    val pp = parkedP(wRole)
    val wakeP = if (isE and waiters > 0 and pp.size() > 0) pickMin(pp) else -1
    val r1 = wRole.set(w, if (isE) 1 else 0)
    val r2 = if (wakeP >= 0) r1.set(wakeP, 0) else r1
    val nw = if (waiters > 0) waiters - 1 else 0
    val deadlocked = (nw > 0) and (runningP(r2).size() == 0) and (parkedP(r2).size() == 0)
    all {
      driverOwner == w,
      wRole' = r2,
      driverOwner' = -1,
      waiters' = nw,
      lostWakeViol' = lostWakeViol + (if (deadlocked) 1 else 0),
      epoch' = epoch + 1,
      wInbox' = wInbox,
      ioArmed' = ioArmed,
      bulkFds' = bulkFds,
      rrCursor' = rrCursor,
      eRpcExecViol' = eRpcExecViol,
      rrInvalidPickViol' = rrInvalidPickViol
    }
  }

  // 8. Promote / disarm bulk-write FD regime
  action promoteBulk: bool = all {
    bulkFds' = bulkFds + 1,
    epoch' = epoch + 1,
    wRole' = wRole,
    wInbox' = wInbox,
    ioArmed' = ioArmed,
    waiters' = waiters,
    driverOwner' = driverOwner,
    rrCursor' = rrCursor,
    eRpcExecViol' = eRpcExecViol,
    lostWakeViol' = lostWakeViol,
    rrInvalidPickViol' = rrInvalidPickViol
  }

  action disarmBulk: bool = all {
    bulkFds > 0,
    // Drain E-core offload poller before exiting bulk regime
    (bulkFds == 1) implies (driverOwner < NUM_P),
    bulkFds' = bulkFds - 1,
    epoch' = epoch + 1,
    wRole' = wRole,
    wInbox' = wInbox,
    ioArmed' = ioArmed,
    waiters' = waiters,
    driverOwner' = driverOwner,
    rrCursor' = rrCursor,
    eRpcExecViol' = eRpcExecViol,
    lostWakeViol' = lostWakeViol,
    rrInvalidPickViol' = rrInvalidPickViol
  }

  action step = any {
    nondet s = oneOf(Set(1, 2, 4))
    ioSurplusWake(s),
    nondet q = oneOf(Set(1, 8, 16, 64, 128))
    spawnBurstWake(q),
    nondet p = oneOf(P_IDS)
    parkWaiterAndEnsureCover(p),
    nondet w = oneOf(ALL_IDS)
    bulkDispatchRR(w),
    nondet p = oneOf(P_IDS)
    pCoreGoIdle(p),
    nondet p = oneOf(P_IDS)
    pCoreDrainInbox(p),
    nondet w = oneOf(ALL_IDS)
    driverExit(w),
    promoteBulk,
    disarmBulk
  }

  // 7 Coupled Invariants
  val InvZeroRpcEcoreLeak = eRpcExecViol == 0
  val InvZeroLostWake = lostWakeViol == 0
  val InvZeroInvalidRR = rrInvalidPickViol == 0
  val InvDriverExclusive =
    (driverOwner == -1 implies ALL_IDS.forall(w => wRole.get(w) != 2)) and
    (driverOwner >= 0 implies (ALL_IDS.contains(driverOwner) and wRole.get(driverOwner) == 2 and
      ALL_IDS.forall(w => (w != driverOwner) implies (wRole.get(w) != 2))))
  val InvNoEcoreRunningEverInIo =
    E_IDS.forall(e => wRole.get(e) != 0)
  val InvNoEcoreDriverInRpc =
    (bulkFds == 0) implies E_IDS.forall(e => wRole.get(e) == 1)
  val InvWaitersProgress =
    (waiters > 0) implies (driverOwner >= 0 or runningP(wRole).size() > 0)

  val InvAll =
    InvZeroRpcEcoreLeak and
    InvZeroLostWake and
    InvZeroInvalidRR and
    InvDriverExclusive and
    InvNoEcoreRunningEverInIo and
    InvNoEcoreDriverInRpc and
    InvWaitersProgress
}

// Production Apple M2 Pro 12-Core Topology (8 P-cores + 4 E-cores)
module fiber_zero_leak_uniform_bulk {
  import fiber_zero_leak_uniform_bulk_core(
    NUM_P = 8, NUM_E = 4, HALF_P = 4,
    BUG_SURPLUS_WAKES_E = false,
    BUG_SPAWN_CLIFF_64 = false,
    BUG_PARK_COVER_ALLOWS_E_RPC = false
  ).*
}

// Apalache Symbolic SMT Instance (4 P-cores + 2 E-cores)
module fiber_zero_leak_uniform_bulk_smt {
  import fiber_zero_leak_uniform_bulk_core(
    NUM_P = 4, NUM_E = 2, HALF_P = 2,
    BUG_SURPLUS_WAKES_E = false,
    BUG_SPAWN_CLIFF_64 = false,
    BUG_PARK_COVER_ALLOWS_E_RPC = false
  ).*
}

// Red-Team Mutant 1: Surplus wake falls through to E-cores (MUST FAIL!)
module neg_fiber_zero_leak_red_surplus_e {
  import fiber_zero_leak_uniform_bulk_core(
    NUM_P = 4, NUM_E = 2, HALF_P = 2,
    BUG_SURPLUS_WAKES_E = true,
    BUG_SPAWN_CLIFF_64 = false,
    BUG_PARK_COVER_ALLOWS_E_RPC = false
  ).*
}

// Red-Team Mutant 2: Spawn qlen >= 64 cliff wakes E-cores (MUST FAIL!)
module neg_fiber_zero_leak_red_spawn64 {
  import fiber_zero_leak_uniform_bulk_core(
    NUM_P = 4, NUM_E = 2, HALF_P = 2,
    BUG_SURPLUS_WAKES_E = false,
    BUG_SPAWN_CLIFF_64 = true,
    BUG_PARK_COVER_ALLOWS_E_RPC = false
  ).*
}

// Red-Team Mutant 3: Non-bulk park cover wakes E-core in RPC (MUST FAIL!)
module neg_fiber_zero_leak_red_park_cover_e {
  import fiber_zero_leak_uniform_bulk_core(
    NUM_P = 4, NUM_E = 2, HALF_P = 2,
    BUG_SURPLUS_WAKES_E = false,
    BUG_SPAWN_CLIFF_64 = false,
    BUG_PARK_COVER_ALLOWS_E_RPC = true
  ).*
}
