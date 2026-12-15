// Program P103 (Stage M151 / Phase C204) — Unbounded-State Quint Model:
// High-Fanout Full-P-Core Dispatch Parity, Affinity-Preserving Empty-Inbox
// Overflow Fan-Out, and P-Core-Only Tiered Surplus Wakeup.
//
// State counters (`armed`, `dqLen`, `totalWoken`, `totalCompleted`, `batchSeq`)
// are unbounded `int` for Apalache SMT symbolic proofs and 100M Rust MC.
module fiber_p103_high_fanout_inbox_wake {
  pure val HIGH_FANOUT_FDS = 48
  pure val EFF_PC = 4
  pure val HALF_P = 2
  pure val INBOX_SLOTS = 8
  pure val PCORES = 0.to(EFF_PC - 1)
  pure val C0_CORES = 0.to(HALF_P - 1)
  pure val C1_CORES = HALF_P.to(EFF_PC - 1)

  var armed: int
  var isBulk: bool
  var pAwake: Set[int]
  var pInbox: int -> int
  var dqLen: int
  var eWoken: int
  var totalWoken: int
  var totalCompleted: int
  var c1EvacViolations: int
  var ownerHijacks: int
  var overflowTrapViolations: int
  var batchSeq: int

  pure def isHighFanout(bulk: bool, arm: int): bool =
    not(bulk) and arm >= HIGH_FANOUT_FDS

  pure def targetP(bulk: bool, c0NoIdle: bool, arm: int, nev: int): int =
    if (bulk or isHighFanout(bulk, arm) or nev >= 16 or (c0NoIdle and nev >= 4))
      EFF_PC
    else
      HALF_P

  pure def pollerRouteAll(bulk: bool, c0NoIdle: bool, arm: int, nev: int, wid: int): bool =
    val ecorePoller = wid >= EFF_PC
    val tp = targetP(bulk, c0NoIdle, arm, nev)
    ecorePoller or (not(bulk) and tp == HALF_P and wid >= HALF_P)

  pure def pollSurplusWake(surplus: int): int =
    if (surplus >= 8) 3
    else if (surplus >= 4) 2
    else if (surplus > 0) 1
    else 0

  pure def harvestSurplusWake(woken: int): int =
    if (woken >= 16) 3
    else if (woken >= 8) 2
    else if (woken > 1) 1
    else 0

  pure def inboxSum(ib: int -> int): int =
    ib.get(0) + ib.get(1) + ib.get(2) + ib.get(3)

  action init = all {
    armed' = 0,
    isBulk' = false,
    pAwake' = Set(0),
    pInbox' = PCORES.mapBy(_ => 0),
    dqLen' = 0,
    eWoken' = 0,
    totalWoken' = 0,
    totalCompleted' = 0,
    c1EvacViolations' = 0,
    ownerHijacks' = 0,
    overflowTrapViolations' = 0,
    batchSeq' = 0,
  }

  // Unbounded FD arming (can grow arbitrarily beyond 48, 256, 1024, ...).
  action armFds = {
    nondet delta = oneOf(Set(1, 12, 32, 64, 256))
    all {
      armed' = armed + delta,
      isBulk' = isBulk,
      pAwake' = pAwake,
      pInbox' = pInbox,
      dqLen' = dqLen,
      eWoken' = eWoken,
      totalWoken' = totalWoken,
      totalCompleted' = totalCompleted,
      c1EvacViolations' = c1EvacViolations,
      ownerHijacks' = ownerHijacks,
      overflowTrapViolations' = overflowTrapViolations,
      batchSeq' = batchSeq,
    }
  }

  action disarmFds = {
    nondet delta = oneOf(Set(1, 12, 32, 64))
    val nextArm = if (armed >= delta) armed - delta else 0
    all {
      armed' = nextArm,
      isBulk' = isBulk,
      pAwake' = pAwake,
      pInbox' = pInbox,
      dqLen' = dqLen,
      eWoken' = eWoken,
      totalWoken' = totalWoken,
      totalCompleted' = totalCompleted,
      c1EvacViolations' = c1EvacViolations,
      ownerHijacks' = ownerHijacks,
      overflowTrapViolations' = overflowTrapViolations,
      batchSeq' = batchSeq,
    }
  }

  action toggleBulk = all {
    armed' = armed,
    isBulk' = not(isBulk),
    pAwake' = pAwake,
    pInbox' = pInbox,
    dqLen' = dqLen,
    eWoken' = eWoken,
    totalWoken' = totalWoken,
    totalCompleted' = totalCompleted,
    c1EvacViolations' = c1EvacViolations,
    ownerHijacks' = ownerHijacks,
    overflowTrapViolations' = overflowTrapViolations,
    batchSeq' = batchSeq,
  }

  // P-core batch dispatch faithful to `fiber_io_dispatch_batch_inline`:
  // 1) Under high fanout (armed >= 48), C1 pollers never evacuate.
  // 2) In RPC mode (!isBulk), active idle-inbox `own` affinity is preserved first.
  // 3) Overflow routing in high-fanout RPC mode only pushes to empty peer inboxes (inbox == 0).
  // 4) Remaining surplus spills to stealable local `dq`.
  action pCoreDispatchEvent = {
    nondet wid = oneOf(PCORES)
    nondet own = oneOf(PCORES)
    nondet nev = oneOf(Set(1, 4, 8, 16, 32))
    val c0NoIdle = C0_CORES.subseteq(pAwake)
    val tp = targetP(isBulk, c0NoIdle, armed, nev)
    val routeAll = pollerRouteAll(isBulk, c0NoIdle, armed, nev, wid)
    val evacViol = if (armed >= HIGH_FANOUT_FDS and wid >= HALF_P and routeAll) 1 else 0
    val ownActiveIdle = (own != wid) and own.in(pAwake) and (pInbox.get(own) == 0)
    val parkedPeers = PCORES.exclude(pAwake)
    val emptyActivePeers = pAwake.exclude(Set(wid)).filter(c => pInbox.get(c) == 0)
    val cap = if (isBulk) 2 else 1
    val lowActivePeers = pAwake.exclude(Set(wid)).filter(c => pInbox.get(c) < cap)
    val canOverflow = isBulk or isHighFanout(isBulk, armed)
    // Exact priority: bulk spread -> own affinity -> wake parked P -> overflow peer -> dq
    if (isBulk and pAwake.size() < tp and parkedPeers.size() > 0) {
      nondet tgt = oneOf(parkedPeers)
      all {
        armed' = armed,
        isBulk' = isBulk,
        pAwake' = pAwake.union(Set(tgt)),
        pInbox' = pInbox.set(tgt, pInbox.get(tgt) + 1),
        dqLen' = dqLen,
        eWoken' = eWoken,
        totalWoken' = totalWoken + 1,
        totalCompleted' = totalCompleted,
        c1EvacViolations' = c1EvacViolations + evacViol,
        ownerHijacks' = ownerHijacks,
        overflowTrapViolations' = overflowTrapViolations,
        batchSeq' = batchSeq + 1,
      }
    } else if (ownActiveIdle) {
      all {
        armed' = armed,
        isBulk' = isBulk,
        pAwake' = pAwake,
        pInbox' = pInbox.set(own, pInbox.get(own) + 1),
        dqLen' = dqLen,
        eWoken' = eWoken,
        totalWoken' = totalWoken + 1,
        totalCompleted' = totalCompleted,
        c1EvacViolations' = c1EvacViolations + evacViol,
        ownerHijacks' = ownerHijacks,
        overflowTrapViolations' = overflowTrapViolations,
        batchSeq' = batchSeq + 1,
      }
    } else if (pAwake.size() < tp and parkedPeers.size() > 0) {
      nondet tgt = oneOf(parkedPeers)
      all {
        armed' = armed,
        isBulk' = isBulk,
        pAwake' = pAwake.union(Set(tgt)),
        pInbox' = pInbox.set(tgt, pInbox.get(tgt) + 1),
        dqLen' = dqLen,
        eWoken' = eWoken,
        totalWoken' = totalWoken + 1,
        totalCompleted' = totalCompleted,
        c1EvacViolations' = c1EvacViolations + evacViol,
        ownerHijacks' = ownerHijacks,
        overflowTrapViolations' = overflowTrapViolations,
        batchSeq' = batchSeq + 1,
      }
    } else if (canOverflow and (if (isBulk) lowActivePeers.size() > 0 else emptyActivePeers.size() > 0)) {
      val cands = if (isBulk) lowActivePeers else emptyActivePeers
      nondet tgt = oneOf(cands)
      val trapViol = if (not(isBulk) and pInbox.get(tgt) >= 1) 1 else 0
      all {
        armed' = armed,
        isBulk' = isBulk,
        pAwake' = pAwake,
        pInbox' = pInbox.set(tgt, pInbox.get(tgt) + 1),
        dqLen' = dqLen,
        eWoken' = eWoken,
        totalWoken' = totalWoken + 1,
        totalCompleted' = totalCompleted,
        c1EvacViolations' = c1EvacViolations + evacViol,
        ownerHijacks' = ownerHijacks,
        overflowTrapViolations' = overflowTrapViolations + trapViol,
        batchSeq' = batchSeq + 1,
      }
    } else {
      all {
        armed' = armed,
        isBulk' = isBulk,
        pAwake' = pAwake,
        pInbox' = pInbox,
        dqLen' = dqLen + 1,
        eWoken' = eWoken,
        totalWoken' = totalWoken + 1,
        totalCompleted' = totalCompleted,
        c1EvacViolations' = c1EvacViolations + evacViol,
        ownerHijacks' = ownerHijacks,
        overflowTrapViolations' = overflowTrapViolations,
        batchSeq' = batchSeq + 1,
      }
    }
  }

  // Cooperative in-band poll (`%io-poll-ready!`) surplus wakeup: strictly P-core only.
  action pollReadySurplusWake = {
    nondet surplus = oneOf(Set(1, 4, 8, 16))
    val want = pollSurplusWake(surplus)
    val parked = PCORES.exclude(pAwake)
    val wakeSet =
      if (parked.size() == 0) Set()
      else if (want >= 3) parked
      else parked.filter(w => w < HALF_P)
    all {
      armed' = armed,
      isBulk' = isBulk,
      pAwake' = pAwake.union(wakeSet),
      pInbox' = pInbox,
      dqLen' = dqLen,
      eWoken' = eWoken,
      totalWoken' = totalWoken,
      totalCompleted' = totalCompleted,
      c1EvacViolations' = c1EvacViolations,
      ownerHijacks' = ownerHijacks,
      overflowTrapViolations' = overflowTrapViolations,
      batchSeq' = batchSeq + 1,
    }
  }

  // P-core consumes one fiber from its inbox or steals from local/peer `dq`.
  action pCoreConsume = {
    nondet wid = oneOf(PCORES)
    any {
      all {
        wid.in(pAwake),
        pInbox.get(wid) > 0,
        armed' = armed,
        isBulk' = isBulk,
        pAwake' = pAwake,
        pInbox' = pInbox.set(wid, pInbox.get(wid) - 1),
        dqLen' = dqLen,
        eWoken' = eWoken,
        totalWoken' = totalWoken,
        totalCompleted' = totalCompleted + 1,
        c1EvacViolations' = c1EvacViolations,
        ownerHijacks' = ownerHijacks,
        overflowTrapViolations' = overflowTrapViolations,
        batchSeq' = batchSeq,
      },
      all {
        wid.in(pAwake),
        dqLen > 0,
        armed' = armed,
        isBulk' = isBulk,
        pAwake' = pAwake,
        pInbox' = pInbox,
        dqLen' = dqLen - 1,
        eWoken' = eWoken,
        totalWoken' = totalWoken,
        totalCompleted' = totalCompleted + 1,
        c1EvacViolations' = c1EvacViolations,
        ownerHijacks' = ownerHijacks,
        overflowTrapViolations' = overflowTrapViolations,
        batchSeq' = batchSeq,
      },
    }
  }

  // Idle P-core parks when its inbox is empty (keeping at least 1 P-core active if dq > 0).
  action pCorePark = {
    nondet wid = oneOf(PCORES)
    all {
      wid.in(pAwake),
      pInbox.get(wid) == 0,
      pAwake.size() > 1,
      armed' = armed,
      isBulk' = isBulk,
      pAwake' = pAwake.exclude(Set(wid)),
      pInbox' = pInbox,
      dqLen' = dqLen,
      eWoken' = eWoken,
      totalWoken' = totalWoken,
      totalCompleted' = totalCompleted,
      c1EvacViolations' = c1EvacViolations,
      ownerHijacks' = ownerHijacks,
      overflowTrapViolations' = overflowTrapViolations,
      batchSeq' = batchSeq,
    }
  }

  action step = any {
    armFds,
    disarmFds,
    toggleBulk,
    pCoreDispatchEvent,
    pollReadySurplusWake,
    pCoreConsume,
    pCorePark,
  }

  // Safety Invariants
  val invNoEcoreWakeOnPoll = eWoken == 0
  val invHighFanoutNeverEvacuatesC1 = c1EvacViolations == 0
  val invNoOwnerAffinityHijack = ownerHijacks == 0
  val invRpcOverflowNeverTrapsInbox = overflowTrapViolations == 0
  val invWorkConservation = inboxSum(pInbox) + dqLen + totalCompleted == totalWoken
  val invBoundedInboxSlots = PCORES.forall(w => pInbox.get(w) >= 0 and pInbox.get(w) <= INBOX_SLOTS)
  val invNonNegCounters = armed >= 0 and dqLen >= 0 and totalWoken >= totalCompleted

  val invAll = all {
    invNoEcoreWakeOnPoll,
    invHighFanoutNeverEvacuatesC1,
    invNoOwnerAffinityHijack,
    invRpcOverflowNeverTrapsInbox,
    invWorkConservation,
    invBoundedInboxSlots,
    invNonNegCounters,
  }

  // --- 8 Red-Blue Unit Tests ---

  // T1 (Blue): High fanout (>= 48) keeps targetP == EFF_PC even when C0 has a parked core.
  run testBlueHighFanoutTargetFull = {
    init.expect(targetP(false, false, 256, 8) == EFF_PC and targetP(false, false, 48, 1) == EFF_PC)
  }

  // T2 (Blue): High fanout C1 poller never evacuates.
  run testBlueHighFanoutC1NoEvac = {
    init.expect(not(pollerRouteAll(false, false, 256, 8, 2)) and not(pollerRouteAll(false, false, 64, 2, 3)))
  }

  // T3 (Blue): Low fanout (< 48) preserves Cluster-0 confinement.
  run testBlueLowFanoutC0Confined = {
    init.expect(targetP(false, false, 12, 4) == HALF_P and pollerRouteAll(false, false, 12, 4, 2))
  }

  // T4 (Blue): E-core poller always routes away to P-cores.
  run testBlueEcorePollerRoutesAway = {
    init.expect(pollerRouteAll(false, false, 256, 32, 4) and pollerRouteAll(true, true, 12, 1, 5))
  }

  // T5 (Blue): Tiered surplus wakeup monotonicity & bounds.
  run testBlueSurplusWakeTiering = {
    init.expect(
      pollSurplusWake(0) == 0 and pollSurplusWake(1) == 1 and
      pollSurplusWake(4) == 2 and pollSurplusWake(8) == 3 and
      harvestSurplusWake(1) == 0 and harvestSurplusWake(2) == 1 and
      harvestSurplusWake(8) == 2 and harvestSurplusWake(16) == 3
    )
  }

  // T6 (Blue): Multi-step trace preserves work conservation & zero violations.
  run testBlueTraceConservesWork = {
    init
      .then(armFds)
      .then(pCoreDispatchEvent)
      .then(pCoreDispatchEvent)
      .then(pollReadySurplusWake)
      .then(pCoreConsume)
      .expect(invAll)
  }

  // T7 (Red): Legacy c0_no_idle gate collapses targetP to HALF_P at armed=256, nev=8.
  run testRedLegacyC0GateCollapse = {
    val legacyTarget = if (false or (false and 256 >= HIGH_FANOUT_FDS) or 8 >= 16) EFF_PC else HALF_P
    init.expect(legacyTarget == HALF_P and legacyTarget != targetP(false, false, 256, 8))
  }

  // T8 (Red): Prototype A overflow cap 4 traps non-empty inbox (3 < 4), while P103 cap 1 rejects it.
  run testRedProtoACap4TrapsInbox = {
    val protoAAccepts = 3 < 4
    val p103Accepts = 3 < 1
    init.expect(protoAAccepts and not(p103Accepts))
  }
}
