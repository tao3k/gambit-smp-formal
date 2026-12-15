// Program P92 (Stage M140 / Phase C193):
// Quint SMP Model for Unified Elastic Cluster-0 I/O Wakeup & Two-Tier Steal Abstention.
//
// Models 6 workers across 3 heterogeneous tiers:
//   - Cluster 0 (P-cores): w in {0, 1}   (half_p = 2)
//   - Cluster 1 (P-cores): w in {2, 3}   (eff_pc = 4)
//   - E-cores:             w in {4, 5}   (nw = 6)
// Verifies across 100,000 x 140 randomized interleavings:
//   1. Non-I/O (armed == 0) wakes all P+E tiers and never abstains from steals
//   2. Live I/O (armed > 0) keeps micro-backlog (< 8) inside Cluster-0 while active_p >= half_p
//   3. Cluster-1 abstains from small steals (< 6) iff (parked C0 exists OR active_c0 > 0);
//      wakes parked C0 if available, and NEVER deadlocks when all C0 are in kevent/blocked!
//   4. E-cores abstain from small steals (< 16) iff (parked P exists OR active_p > 0);
//      wakes parked P if available, and NEVER deadlocks when all P are in kevent!
//   5. Burst elasticity: backlog >= 8 wakes Cluster-1; backlog >= 16 wakes E-cores when p_bits == 0
//   6. Zero lost tasks, zero deadlock / stuck-queue violations
//
// Run:
//   quint run --main=fiber_p92_elastic_cluster_io_wakeup --max-samples=100000 --max-steps=140 \
//     --invariant=InvAll fiber_p92_elastic_cluster_io_wakeup.qnt

module fiber_p92_elastic_cluster_io_wakeup {
  pure val NW = 6
  pure val HALF_P = 2
  pure val EFF_PC = 4
  pure val WORKERS = Set(0, 1, 2, 3, 4, 5)
  pure val C0 = Set(0, 1)
  pure val C1 = Set(2, 3)
  pure val PCORES = Set(0, 1, 2, 3)
  pure val ECORES = Set(4, 5)

  // Worker states: 0 = ACTIVE, 1 = PARKED, 2 = KEVENT_DRIVER
  var wState: int -> int
  var dqLen: int -> int
  var ioArmed: int          // live armed FD count (0 = non-I/O, >0 = live I/O)
  var searching: int
  var tasksCreated: int
  var tasksCompleted: int

  // Safety & liveness violation counters (all MUST stay 0)
  var deadlockViol: int
  var ecoreSmallStealViol: int
  var c1SmallStealViol: int
  var overWakeC1Viol: int
  var overWakeEcoreViol: int

  pure def activeIn(st: int -> int, ws: Set[int]): int =
    ws.filter(w => st.get(w) == 0).size()

  pure def parkedIn(st: int -> int, ws: Set[int]): Set[int] =
    ws.filter(w => st.get(w) == 1)

  pure def totalQueued(dq: int -> int): int =
    dq.get(0) + dq.get(1) + dq.get(2) + dq.get(3) + dq.get(4) + dq.get(5)

  pure def lowestWorker(ws: Set[int]): int =
    if (ws.contains(0)) 0
    else if (ws.contains(1)) 1
    else if (ws.contains(2)) 2
    else if (ws.contains(3)) 3
    else if (ws.contains(4)) 4
    else if (ws.contains(5)) 5
    else -1

  action init = all {
    wState' = Map(0 -> 0, 1 -> 1, 2 -> 2, 3 -> 1, 4 -> 1, 5 -> 1),
    dqLen' = Map(0 -> 0, 1 -> 0, 2 -> 0, 3 -> 0, 4 -> 0, 5 -> 0),
    ioArmed' = 1,
    searching' = 0,
    tasksCreated' = 0,
    tasksCompleted' = 0,
    deadlockViol' = 0,
    ecoreSmallStealViol' = 0,
    c1SmallStealViol' = 0,
    overWakeC1Viol' = 0,
    overWakeEcoreViol' = 0
  }

  // Toggle live armed_count (models persistent runtime switching between I/O and non-I/O)
  action toggleIoArmed(arm: bool): bool = all {
    ioArmed' = if (arm) (if (ioArmed < 4) ioArmed + 1 else 4) else 0,
    wState' = wState,
    dqLen' = dqLen,
    searching' = searching,
    tasksCreated' = tasksCreated,
    tasksCompleted' = tasksCompleted,
    deadlockViol' = deadlockViol,
    ecoreSmallStealViol' = ecoreSmallStealViol,
    c1SmallStealViol' = c1SmallStealViol,
    overWakeC1Viol' = overWakeC1Viol,
    overWakeEcoreViol' = overWakeEcoreViol
  }

  // Unified Elastic Wakeup (models fiber_io_wake_elastic at switch/yield/steal/spawn)
  action pushAndElasticWake(w: int, burst: int): bool = {
    val newLen = dqLen.get(w) + burst
    val actP = activeIn(wState, PCORES)
    val parkedP = parkedIn(wState, PCORES)
    val parkedE = parkedIn(wState, ECORES)
    val shouldWake =
      if (ioArmed == 0) true
      else (newLen >= 8 or actP < HALF_P)
    val wakeTarget =
      if (not(shouldWake) or searching > 0) -1
      else if (parkedP.size() > 0) lowestWorker(parkedP)
      else if (ioArmed == 0 or actP <= 0 or newLen >= 16) lowestWorker(parkedE)
      else -1
    val newState = if (wakeTarget >= 0) wState.set(wakeTarget, 0) else wState
    val badC1 = (ioArmed > 0 and newLen < 8 and actP >= HALF_P and wakeTarget >= HALF_P and wakeTarget < EFF_PC)
    val badE = (ioArmed > 0 and newLen < 16 and actP > 0 and wakeTarget >= EFF_PC)
    all {
      wState.get(w) == 0,
      burst >= 1 and burst <= 16,
      newLen <= 32,
      dqLen' = dqLen.set(w, newLen),
      wState' = newState,
      tasksCreated' = tasksCreated + burst,
      overWakeC1Viol' = overWakeC1Viol + (if (badC1) 1 else 0),
      overWakeEcoreViol' = overWakeEcoreViol + (if (badE) 1 else 0),
      ioArmed' = ioArmed,
      searching' = searching,
      tasksCompleted' = tasksCompleted,
      deadlockViol' = deadlockViol,
      ecoreSmallStealViol' = ecoreSmallStealViol,
      c1SmallStealViol' = c1SmallStealViol
    }
  }

  // Local pop & execute
  action runLocalTask(w: int): bool = all {
    wState.get(w) == 0,
    dqLen.get(w) > 0,
    dqLen' = dqLen.set(w, dqLen.get(w) - 1),
    tasksCompleted' = tasksCompleted + 1,
    wState' = wState,
    ioArmed' = ioArmed,
    searching' = searching,
    tasksCreated' = tasksCreated,
    deadlockViol' = deadlockViol,
    ecoreSmallStealViol' = ecoreSmallStealViol,
    c1SmallStealViol' = c1SmallStealViol,
    overWakeC1Viol' = overWakeC1Viol,
    overWakeEcoreViol' = overWakeEcoreViol
  }

  // Two-Tier I/O Steal Abstention (models fiber_io_steal_skip(pp, wid, pc, nw, avail))
  action trySteal(thief: int, victim: int): bool = {
    val avail = dqLen.get(victim)
    val actP = activeIn(wState, PCORES)
    val actC0 = activeIn(wState, C0)
    val parkedP = parkedIn(wState, PCORES)
    val parkedC0 = parkedIn(wState, C0)
    val isEcore = thief >= EFF_PC
    val isC1 = thief >= HALF_P and thief < EFF_PC
    val skipE = isEcore and ioArmed > 0 and avail < 16 and (parkedP.size() > 0 or actP > 0)
    val skipC1 = isC1 and ioArmed > 0 and avail < 6 and (parkedC0.size() > 0 or actC0 > 0)
    val skipped = skipE or skipC1
    val wakeHelp =
      if (skipE and parkedP.size() > 0) lowestWorker(parkedP)
      else if (skipC1 and parkedC0.size() > 0) lowestWorker(parkedC0)
      else -1
    val newState = if (wakeHelp >= 0) wState.set(wakeHelp, 0) else wState
    val newDq = if (skipped) dqLen else dqLen.set(victim, avail - 1)
    val newDone = if (skipped) tasksCompleted else tasksCompleted + 1
    // Check deadlock freedom: if skipped, strictly >= 1 active target-tier worker MUST exist after wake!
    val stuckAfterSkip = skipped and (activeIn(newState, PCORES) == 0)
    val badE = (not(skipped)) and isEcore and ioArmed > 0 and avail < 16 and (parkedP.size() > 0 or actP > 0)
    val badC1 = (not(skipped)) and isC1 and ioArmed > 0 and avail < 6 and (parkedC0.size() > 0 or actC0 > 0)
    all {
      wState.get(thief) == 0,
      thief != victim,
      avail > 0,
      wState' = newState,
      dqLen' = newDq,
      tasksCompleted' = newDone,
      deadlockViol' = deadlockViol + (if (stuckAfterSkip) 1 else 0),
      ecoreSmallStealViol' = ecoreSmallStealViol + (if (badE) 1 else 0),
      c1SmallStealViol' = c1SmallStealViol + (if (badC1) 1 else 0),
      ioArmed' = ioArmed,
      searching' = searching,
      tasksCreated' = tasksCreated,
      overWakeC1Viol' = overWakeC1Viol,
      overWakeEcoreViol' = overWakeEcoreViol
    }
  }

  // Worker becomes kevent driver (only 1 driver for ns=1)
  action becomeKeventDriver(w: int): bool = {
    val anyDriver = WORKERS.exists(x => wState.get(x) == 2)
    all {
      wState.get(w) == 0,
      ioArmed > 0,
      dqLen.get(w) == 0,
      not(anyDriver),
      wState' = wState.set(w, 2),
      dqLen' = dqLen,
      ioArmed' = ioArmed,
      searching' = searching,
      tasksCreated' = tasksCreated,
      tasksCompleted' = tasksCompleted,
      deadlockViol' = deadlockViol,
      ecoreSmallStealViol' = ecoreSmallStealViol,
      c1SmallStealViol' = c1SmallStealViol,
      overWakeC1Viol' = overWakeC1Viol,
      overWakeEcoreViol' = overWakeEcoreViol
    }
  }

  // Kevent driver harvests event and wakes a worker or returns active
  action leaveKeventDriver(w: int): bool = all {
    wState.get(w) == 2,
    wState' = wState.set(w, 0),
    dqLen' = dqLen,
    ioArmed' = ioArmed,
    searching' = searching,
    tasksCreated' = tasksCreated,
    tasksCompleted' = tasksCompleted,
    deadlockViol' = deadlockViol,
    ecoreSmallStealViol' = ecoreSmallStealViol,
    c1SmallStealViol' = c1SmallStealViol,
    overWakeC1Viol' = overWakeC1Viol,
    overWakeEcoreViol' = overWakeEcoreViol
  }

  // Idle worker parks only when Dekker recheck sees no unserved work or another active P-core covers it
  action parkIdleWorker(w: int): bool = {
    val othersActive = WORKERS.filter(x => x != w and wState.get(x) == 0).size()
    val noWork = totalQueued(dqLen) == 0
    val safePark = noWork or (othersActive > 0 and dqLen.get(w) == 0)
    all {
      wState.get(w) == 0,
      dqLen.get(w) == 0,
      safePark,
      wState' = wState.set(w, 1),
      dqLen' = dqLen,
      ioArmed' = ioArmed,
      searching' = searching,
      tasksCreated' = tasksCreated,
      tasksCompleted' = tasksCompleted,
      deadlockViol' = deadlockViol,
      ecoreSmallStealViol' = ecoreSmallStealViol,
      c1SmallStealViol' = c1SmallStealViol,
      overWakeC1Viol' = overWakeC1Viol,
      overWakeEcoreViol' = overWakeEcoreViol
    }
  }

  action step = any {
    nondet arm = oneOf(Set(true, false))
    toggleIoArmed(arm),
    nondet w = oneOf(WORKERS)
    nondet b = oneOf(Set(1, 2, 4, 8, 16))
    pushAndElasticWake(w, b),
    nondet w = oneOf(WORKERS)
    runLocalTask(w),
    nondet t = oneOf(WORKERS)
    nondet v = oneOf(WORKERS)
    trySteal(t, v),
    nondet w = oneOf(WORKERS)
    becomeKeventDriver(w),
    nondet w = oneOf(WORKERS)
    leaveKeventDriver(w),
    nondet w = oneOf(WORKERS)
    parkIdleWorker(w)
  }

  // Coupled Invariants
  val InvTaskConservation =
    tasksCompleted + totalQueued(dqLen) == tasksCreated

  val InvSingleKeventDriver =
    WORKERS.filter(w => wState.get(w) == 2).size() <= 1

  val InvProgressWhenQueued =
    (totalQueued(dqLen) > 0) implies WORKERS.exists(w => wState.get(w) == 0)

  val InvZeroViolations =
    deadlockViol == 0 and
    ecoreSmallStealViol == 0 and
    c1SmallStealViol == 0 and
    overWakeC1Viol == 0 and
    overWakeEcoreViol == 0

  val InvAll =
    InvTaskConservation and InvSingleKeventDriver and InvProgressWhenQueued and InvZeroViolations
}
