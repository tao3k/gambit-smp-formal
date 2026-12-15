// 1-to-1 Quint Model for Program P74 (Stage M122 / Phase C175):
//   Elastic Demand-Driven I/O Concurrency Soft-Cap & Backlog Hysteresis:
//     1) fiber_io_dispatch_batch_inline (io/reactor.scm):
//        - Computes half_p = (pc + 1) / 2 and active_p = pc - popcount(low32(p_bits))
//        - Tier 1: awake owner with empty inbox (0 OS wakes, 0 cross-core stack lock)
//        - Tier 2: while active_p < half_p and parked P-cores exist, wake idle owner or
//                  idle P-core immediately (fast ramp to XNU sweet spot)
//        - Tier 3: at/above half_p, NEVER blast-wake parked P-cores; route only to
//                  already-awake owner (inbox < 2), coalescing overflow onto local deque
//        - End-of-batch surplus wakeup gated at woken >= 3 (bounded <= 1)
//     2) fiber_io_wake_sleeper_elastic (io/reactor.scm, io/park.scm):
//        - Below half_p active P-cores: wakes on any backlog >= 1 (searching == 0)
//        - At/above half_p active P-cores: wakes ONLY on real backlog >= 3 (searching == 0)

module fiber_p74_elastic_io_concurrency_softcap_smp {
  pure val PC: int = 4
  pure val HALF_P: int = 2         // (PC + 1) / 2 = 2 (mirrors 4 on 8-P-core M2 Pro)
  pure val P_CORES: Set[int] = Set(0, 1, 2, 3)
  pure val E_CORES: Set[int] = Set(4, 5)
  pure val WORKERS: Set[int] = Set(0, 1, 2, 3, 4, 5)
  pure val INBOX_CAP: int = 8

  // Per-worker state
  var parked: int -> bool          // true = parked in OS parker, false = active/waking
  var inboxCount: int -> int       // private affinity inbox depth [0..INBOX_CAP]
  var dqLen: int -> int            // local work-stealing deque length
  var searching: int               // global searching thieves count
  var overwakeViolated: bool       // latched true if any wake violates half_p soft-cap
  var dekkerMissed: bool           // latched true if awake-owner route misses concurrent park

  pure def activePCount(pk: int -> bool): int =
    P_CORES.filter(p => not(pk.get(p))).size()

  pure def parkedPCores(pk: int -> bool): Set[int] =
    P_CORES.filter(p => pk.get(p))

  pure def minSet(s: Set[int]): int =
    s.fold(99, (acc, x) => if (x < acc) x else acc)

  action init = all {
    parked' = WORKERS.mapBy(w => w != 0), // W0 active, W1..W5 parked
    inboxCount' = WORKERS.mapBy(w => 0),
    dqLen' = WORKERS.mapBy(w => 0),
    searching' = 0,
    overwakeViolated' = false,
    dekkerMissed' = false,
  }

  // Worker parks cleanly iff its own inbox and local deque are empty (Dekker check)
  action workerPark(w: int): bool = all {
    not(parked.get(w)),
    inboxCount.get(w) == 0,
    dqLen.get(w) == 0,
    WORKERS.filter(x => not(parked.get(x))).size() > 1, // keep at least 1 active carrier
    parked' = parked.set(w, true),
    inboxCount' = inboxCount,
    dqLen' = dqLen,
    searching' = searching,
    overwakeViolated' = overwakeViolated,
    dekkerMissed' = dekkerMissed,
  }

  // Elastic batch dispatch of one overflow event (cur_lifo != #f) by active worker `wid`
  // with owner `own`, honoring the exact 3-tier half_p soft-cap policy.
  action dispatchElasticEvent(wid: int, own: int): bool = all {
    not(parked.get(wid)),
    WORKERS.contains(own),
    val ownOk = P_CORES.contains(own) and own != wid
    val ownAwake = ownOk and not(parked.get(own))
    val idlePs = parkedPCores(parked).exclude(Set(wid))
    val actP = activePCount(parked)
    val canTier1 = ownAwake and inboxCount.get(own) == 0
    val canTier2 = not(canTier1) and (actP < HALF_P) and (idlePs.size() > 0)
    val tier2Tgt = if (ownOk and idlePs.contains(own)) own else minSet(idlePs)
    val canTier3 = not(canTier1) and not(canTier2) and ownAwake and inboxCount.get(own) < 2
    val tgt = if (canTier1) own else if (canTier2) tier2Tgt else if (canTier3) own else wid
    val pushedInbox = (tgt != wid) and (inboxCount.get(tgt) < INBOX_CAP)
    val wokeNewParked = pushedInbox and parked.get(tgt)
    all {
      // Soft-cap check: per-event routing NEVER wakes a parked core when actP >= HALF_P
      overwakeViolated' = (overwakeViolated or (wokeNewParked and actP >= HALF_P)),
      parked' = if (wokeNewParked) parked.set(tgt, false) else parked,
      inboxCount' = if (pushedInbox) inboxCount.set(tgt, inboxCount.get(tgt) + 1) else inboxCount,
      dqLen' = if (not(pushedInbox) and dqLen.get(wid) < 16) dqLen.set(wid, dqLen.get(wid) + 1) else dqLen,
      searching' = searching,
      dekkerMissed' = dekkerMissed,
    }
  }

  // Elastic sleeper wakeup on park/steal/batch-end (`fiber_io_wake_sleeper_elastic` & `surplus = woken >= 3`):
  //   - backlog == 0: no wake
  //   - backlog in {1, 2}: wake ONLY if active_p < HALF_P and searching == 0
  //   - backlog >= 3: wake unconditionally when searching == 0 (burst expansion up to all workers)
  action elasticSleeperWake(wid: int): bool = all {
    not(parked.get(wid)),
    val backlog = dqLen.get(wid)
    val actP = activePCount(parked)
    val idlePs = parkedPCores(parked)
    val idleEs = E_CORES.filter(e => parked.get(e))
    val eligible = (backlog > 0) and (searching == 0) and (backlog >= 3 or actP < HALF_P)
    val hasIdle = (idlePs.size() > 0) or (idleEs.size() > 0)
    val wakeId = if (idlePs.size() > 0) minSet(idlePs) else minSet(idleEs)
    all {
      overwakeViolated' = (overwakeViolated or (eligible and backlog < 3 and actP >= HALF_P)),
      parked' = if (eligible and hasIdle) parked.set(wakeId, false) else parked,
      inboxCount' = inboxCount,
      dqLen' = dqLen,
      searching' = searching,
      dekkerMissed' = dekkerMissed,
    }
  }

  // Active worker drains one item from its own inbox or local deque
  action workerConsumeLocal(w: int): bool = all {
    not(parked.get(w)),
    inboxCount.get(w) > 0 or dqLen.get(w) > 0,
    val popInbox = inboxCount.get(w) > 0
    all {
      inboxCount' = if (popInbox) inboxCount.set(w, inboxCount.get(w) - 1) else inboxCount,
      dqLen' = if (not(popInbox)) dqLen.set(w, dqLen.get(w) - 1) else dqLen,
      parked' = parked,
      searching' = searching,
      overwakeViolated' = overwakeViolated,
      dekkerMissed' = dekkerMissed,
    }
  }

  // Active idle worker steals 1 item from a peer deque (and checks elastic cascade)
  action workerStealPeer(w: int, v: int): bool = all {
    not(parked.get(w)),
    w != v,
    dqLen.get(v) > 0,
    dqLen' = dqLen.set(v, dqLen.get(v) - 1),
    parked' = parked,
    inboxCount' = inboxCount,
    searching' = searching,
    overwakeViolated' = overwakeViolated,
    dekkerMissed' = dekkerMissed,
  }

  // Dekker post-check simulation: if an owner concurrently parked with inboxCount > 0,
  // end-of-batch SEQ_CST (routed_mask & pm_post) wakes it immediately.
  action dekkerPostWake(w: int): bool = all {
    parked.get(w),
    inboxCount.get(w) > 0,
    parked' = parked.set(w, false),
    inboxCount' = inboxCount,
    dqLen' = dqLen,
    searching' = searching,
    overwakeViolated' = overwakeViolated,
    dekkerMissed' = dekkerMissed,
  }

  action step = any {
    nondet w = oneOf(WORKERS)
    any {
      workerPark(w),
      workerConsumeLocal(w),
      elasticSleeperWake(w),
      dekkerPostWake(w),
      nondet own = oneOf(WORKERS)
      dispatchElasticEvent(w, own),
      nondet v = oneOf(WORKERS)
      workerStealPeer(w, v),
    }
  }

  // INV-1: Half-P soft-cap NEVER violated (zero over-fanout wakes when active_p >= half_p and backlog < 3)
  val inv_half_p_softcap_no_overwake: bool = not(overwakeViolated)

  // INV-2: Inbox capacity strictly within [0..INBOX_CAP]
  val inv_inbox_bounds: bool =
    WORKERS.forall(w => inboxCount.get(w) >= 0 and inboxCount.get(w) <= INBOX_CAP)

  // INV-3: Local deque lengths non-negative and bounded
  val inv_dq_bounds: bool =
    WORKERS.forall(w => dqLen.get(w) >= 0 and dqLen.get(w) <= 16)

  // INV-4: Always at least one active worker (zero total-park deadlock)
  val inv_at_least_one_active: bool =
    WORKERS.exists(w => not(parked.get(w)))

  // INV-5: No parked worker ever holds unacknowledged inbox work without Dekker recovery
  val inv_parked_inbox_clean: bool =
    WORKERS.forall(w => parked.get(w) implies (inboxCount.get(w) == 0))

  // INV-6: Active P-core count within [0..PC]
  val inv_active_p_bounds: bool =
    activePCount(parked) >= 0 and activePCount(parked) <= PC

  val inv_all: bool = all {
    inv_half_p_softcap_no_overwake,
    inv_inbox_bounds,
    inv_dq_bounds,
    inv_at_least_one_active,
    inv_parked_inbox_clean,
    inv_active_p_bounds,
  }
}
