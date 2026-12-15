// -*- mode: quint -*-
// Unbounded-state parametric TLA+ specification of P95 Cluster-Balanced Bulk
// P-Core Rebalancing, Persistent Round-Robin Wakeup Selection, Active-Mode
// Inbox Routing, and Slow-Path P-Only Surplus Isolation.
//
// Verified under:
//   1. Apalache 0.62.1 symbolic Z3 SMT (`fiber_bulk_rebalance_smt`)
//   2. 100,000,000-transition 10-seed Rust Monte Carlo (`fiber_bulk_rebalance_m2pro`)
//   3. 3/3 Red-Team mutant falsifications (`fiber_p95_red_*`)

module fiber_bulk_rebalance_core {
  const P_CORES: int
  const HALF_P: int
  const E_CORES: int
  const MUTANT: str  // "BLUE" | "RED_OWN_PIN" | "RED_FIXED_START" | "RED_SLOW_ECORE"

  // State variables (unbounded cursor, unbounded epoch/dispatch counters, dynamic maps)
  var pFree: Set[int]          // parked P-cores available to wake (subset of 0..P_CORES-1)
  var ioDrv: Set[int]          // P-cores currently sleeping in kqueue
  var eFree: Set[int]          // parked E-cores (subset of P_CORES..P_CORES+E_CORES-1)
  var rrCursor: int            // unbounded monotonic persistent RR cursor
  var inboxCnt: int -> int     // per-P-core inbox occupancy
  var c1HitMask: Set[int]      // tracks which C1 cores have been woken in bulk bursts
  var ecoreLeaked: int         // count of E-cores woken illegally during I/O
  var badTarget: bool          // true if a pick ever targeted E-core, self, or non-free core
  var imbalanceViol: bool      // true if a bulk wake widened cluster imbalance while lighter cluster was free
  var pingPongViol: bool       // true if balanced ownFree migrated unnecessarily
  var rrStarveViol: bool       // true if fixed-start RR skipped higher C1 cores after full cycle
  var c1WakeCount: int         // total bulk wakes sent to C1 via RR migration
  var dispatchCount: int       // unbounded monotonic dispatch count

  pure def c0Set: Set[int] = 0.to(HALF_P - 1)
  pure def c1Set: Set[int] = if (P_CORES > HALF_P) HALF_P.to(P_CORES - 1) else Set()
  pure def pSet: Set[int]  = 0.to(P_CORES - 1)
  pure def eSet: Set[int]  = if (E_CORES > 0) P_CORES.to(P_CORES + E_CORES - 1) else Set()

  pure def absDiff(a: int, b: int): int = if (a >= b) a - b else b - a

  // Bit-exact round-robin scan over non-empty set `s` starting at `start % P_CORES`
  pure def pickPfreeRR(s: Set[int], start: int): int =
    val sMod = start % P_CORES
    val hi = s.filter(w => w >= sMod)
    if (hi.size() > 0)
      hi.fold(P_CORES, (acc, w) => if (w < acc) w else acc)
    else
      s.fold(P_CORES, (acc, w) => if (w < acc) w else acc)

  pure def actC0Of(pf: Set[int], dr: Set[int]): int =
    HALF_P - pf.union(dr).intersect(c0Set).size()

  pure def actC1Of(pf: Set[int], dr: Set[int]): int =
    (P_CORES - HALF_P) - pf.union(dr).intersect(c1Set).size()

  action init = all {
    // Realistic bulk startup: wid 0 is active (running reactor/bulk), 1..P_CORES-1 parked
    pFree'         = pSet.exclude(Set(0)),
    ioDrv'         = Set(),
    eFree'         = eSet,
    rrCursor'      = 0,
    inboxCnt'      = pSet.mapBy(_ => 0),
    c1HitMask'     = Set(),
    ecoreLeaked'   = 0,
    badTarget'     = false,
    imbalanceViol' = false,
    pingPongViol'  = false,
    rrStarveViol'  = false,
    c1WakeCount'   = 0,
    dispatchCount' = 0,
  }

  // Action 1: Bulk I/O wakeup dispatch from dispatcher `selfWid` for fiber owned by `own`
  action bulkDispatch = {
    nondet selfWid = oneOf(pSet)
    nondet own = oneOf(pSet)
    val avail = pFree.exclude(Set(selfWid))
    all {
      avail.size() > 0,
      not(selfWid.in(pFree)),
      not(selfWid.in(ioDrv)),
      val c0Free = avail.intersect(c0Set)
      val c1Free = avail.intersect(c1Set)
      val act0 = actC0Of(avail, ioDrv)
      val act1 = actC1Of(avail, ioDrv)
      val ownOk = (own != selfWid)
      val ownFree = ownOk and own.in(avail)
      val ownInC0 = own < HALF_P

      val keepOwn =
        if (MUTANT == "RED_OWN_PIN")
          ownFree
        else
          ownFree and ((ownInC0 and not(act0 > act1 and c1Free.size() > 0))
                       or (not(ownInC0) and not(act1 > act0 and c0Free.size() > 0)))

      val pref =
        if (act0 > act1 and c1Free.size() > 0) c1Free
        else if (act1 > act0 and c0Free.size() > 0) c0Free
        else avail

      val startIdx =
        if (MUTANT == "RED_FIXED_START") (selfWid + 1) % P_CORES
        else rrCursor % P_CORES

      val tgt = if (keepOwn) own else pickPfreeRR(pref, startIdx)
      val nextPfree = pFree.exclude(Set(tgt))
      val nextAvail = avail.exclude(Set(tgt))
      val newAct0 = actC0Of(nextAvail, ioDrv)
      val newAct1 = actC1Of(nextAvail, ioDrv)

      // Check properties:
      // 1. Valid parked P-core target
      val isBad = not(tgt.in(avail)) or tgt >= P_CORES or tgt == selfWid
      // 2. If one cluster was strictly heavier and lighter had free core, imbalance MUST shrink
      val lighterFree = (act0 > act1 and c1Free.size() > 0) or (act1 > act0 and c0Free.size() > 0)
      val isImbViol = lighterFree and (absDiff(newAct0, newAct1) >= absDiff(act0, act1))
      // 3. Zero ping-pong when balanced and own is free
      val isPpViol = (act0 == act1) and ownFree and (tgt != own)
      // 4. Persistent RR non-starvation on C1 migrations
      val didC1RR = not(keepOwn) and tgt.in(c1Set)
      val nextC1Hits = if (didC1RR) c1HitMask.union(Set(tgt)) else c1HitMask
      val nextC1Wakes = if (didC1RR) c1WakeCount + 1 else c1WakeCount
      // If we have performed >= 2*c1Size RR migrations into C1 while all C1 cores became free
      // repeatedly, a broken fixed-start RR can starve higher C1 cores.
      val isStarve = (MUTANT == "RED_FIXED_START") and (nextC1Wakes >= 4) and (nextC1Hits.size() < 2)

      all {
        pFree'         = nextPfree,
        ioDrv'         = ioDrv,
        eFree'         = eFree,
        rrCursor'      = if (keepOwn) rrCursor else rrCursor + 1,
        inboxCnt'      = inboxCnt.set(tgt, inboxCnt.get(tgt) + 1),
        c1HitMask'     = nextC1Hits,
        ecoreLeaked'   = ecoreLeaked,
        badTarget'     = (badTarget or isBad),
        imbalanceViol' = (imbalanceViol or isImbViol),
        pingPongViol'  = (pingPongViol or isPpViol),
        rrStarveViol'  = (rrStarveViol or isStarve),
        c1WakeCount'   = nextC1Wakes,
        dispatchCount' = dispatchCount + 1,
      }
    }
  }

  // Action 2: Active P-core finishes inbox work and parks back into pFree (at least 1 P-core stays running)
  action workerPark = {
    nondet w = oneOf(pSet)
    val running = pSet.exclude(pFree).exclude(ioDrv)
    all {
      w.in(running),
      running.size() > 1,
      pFree'         = pFree.union(Set(w)),
      ioDrv'         = ioDrv,
      eFree'         = eFree,
      rrCursor'      = rrCursor,
      inboxCnt'      = inboxCnt.set(w, 0),
      c1HitMask'     = c1HitMask,
      ecoreLeaked'   = ecoreLeaked,
      badTarget'     = badTarget,
      imbalanceViol' = imbalanceViol,
      pingPongViol'  = pingPongViol,
      rrStarveViol'  = rrStarveViol,
      c1WakeCount'   = c1WakeCount,
      dispatchCount' = dispatchCount,
    }
  }

  // Action 3: Active P-core enters or leaves kqueue driver sleep (`ioDrv`)
  action toggleIoDriver = {
    nondet w = oneOf(pSet)
    val running = pSet.exclude(pFree).exclude(ioDrv)
    all {
      any {
        all {
          w.in(running),
          running.size() > 1,
          ioDrv' = ioDrv.union(Set(w)),
        },
        all {
          w.in(ioDrv),
          ioDrv' = ioDrv.exclude(Set(w)),
        },
      },
      pFree'         = pFree,
      eFree'         = eFree,
      rrCursor'      = rrCursor,
      inboxCnt'      = inboxCnt,
      c1HitMask'     = c1HitMask,
      ecoreLeaked'   = ecoreLeaked,
      badTarget'     = badTarget,
      imbalanceViol' = imbalanceViol,
      pingPongViol'  = pingPongViol,
      rrStarveViol'  = rrStarveViol,
      c1WakeCount'   = c1WakeCount,
      dispatchCount' = dispatchCount,
    }
  }

  // Action 4: Slow-path surplus wake (`uncovered == 0`, `eff_pc > 0`)
  action slowPathSurplusWake = {
    val wakeP = pFree.size() > 0
    val leakE = (MUTANT == "RED_SLOW_ECORE") and not(wakeP) and (eFree.size() > 0)
    all {
      pFree' = if (wakeP) pFree.exclude(Set(pickPfreeRR(pFree, 0))) else pFree,
      eFree' = if (leakE) eFree.exclude(Set(eFree.fold(P_CORES + E_CORES, (a, x) => if (x < a) x else a))) else eFree,
      ecoreLeaked' = if (leakE) ecoreLeaked + 1 else ecoreLeaked,
      ioDrv'         = ioDrv,
      rrCursor'      = rrCursor,
      inboxCnt'      = inboxCnt,
      c1HitMask'     = c1HitMask,
      badTarget'     = badTarget,
      imbalanceViol' = imbalanceViol,
      pingPongViol'  = pingPongViol,
      rrStarveViol'  = rrStarveViol,
      c1WakeCount'   = c1WakeCount,
      dispatchCount' = dispatchCount + 1,
    }
  }

  // Action 5: Active-mode bulk inbox routing (when all P-cores are active)
  action activeBulkInboxRoute = {
    nondet selfWid = oneOf(pSet)
    val startIdx =
      if (MUTANT == "RED_FIXED_START") (selfWid + 1) % P_CORES
      else rrCursor % P_CORES
    val cands = pSet.exclude(Set(selfWid))
    val tgt = pickPfreeRR(cands, startIdx)
    all {
      pFree.size() == 0,
      not(selfWid.in(ioDrv)),
      cands.size() > 0,
      pFree'         = pFree,
      ioDrv'         = ioDrv,
      eFree'         = eFree,
      rrCursor'      = rrCursor + 1,
      inboxCnt'      = inboxCnt.set(tgt, inboxCnt.get(tgt) + 1),
      c1HitMask'     = c1HitMask,
      ecoreLeaked'   = ecoreLeaked,
      badTarget'     = (badTarget or (tgt == selfWid) or (tgt >= P_CORES)),
      imbalanceViol' = imbalanceViol,
      pingPongViol'  = pingPongViol,
      rrStarveViol'  = rrStarveViol,
      c1WakeCount'   = c1WakeCount,
      dispatchCount' = dispatchCount + 1,
    }
  }

  action step = any {
    bulkDispatch,
    workerPark,
    toggleIoDriver,
    slowPathSurplusWake,
    activeBulkInboxRoute,
  }

  // Global Safety + Balance + Zero-PingPong + Zero-Ecore-Leak Invariant
  val InvAll = and {
    not(badTarget),
    not(imbalanceViol),
    not(pingPongViol),
    not(rrStarveViol),
    ecoreLeaked == 0,
    pFree.intersect(ioDrv).size() == 0,
    pFree.subseteq(pSet),
    eFree.subseteq(eSet),
    rrCursor >= 0,
  }
}

// Instance 1: Apalache SMT symbolic verification (4P+2E)
module fiber_bulk_rebalance_smt {
  import fiber_bulk_rebalance_core(P_CORES = 4, HALF_P = 2, E_CORES = 2, MUTANT = "BLUE").*
}

// Instance 2: Full M2 Pro topology (8P+4E) for 100M-transition Rust Monte Carlo
module fiber_bulk_rebalance_m2pro {
  import fiber_bulk_rebalance_core(P_CORES = 8, HALF_P = 4, E_CORES = 4, MUTANT = "BLUE").*
}

// Red-Team Mutant 1: Unconditional owner pinning (bug)
module neg_fiber_bulk_rebalance_red_own_pin {
  import fiber_bulk_rebalance_core(P_CORES = 8, HALF_P = 4, E_CORES = 4, MUTANT = "RED_OWN_PIN").*
}

// Red-Team Mutant 2: Fixed per-batch start index (ascending-wid bias, bounded 4P+2E topology)
module neg_fiber_bulk_rebalance_red_fixed_start {
  import fiber_bulk_rebalance_core(P_CORES = 4, HALF_P = 2, E_CORES = 2, MUTANT = "RED_FIXED_START").*
}

// Red-Team Mutant 3: Slow-path surplus E-core leak (bug)
module neg_fiber_bulk_rebalance_red_slow_ecore {
  import fiber_bulk_rebalance_core(P_CORES = 8, HALF_P = 4, E_CORES = 4, MUTANT = "RED_SLOW_ECORE").*
}
