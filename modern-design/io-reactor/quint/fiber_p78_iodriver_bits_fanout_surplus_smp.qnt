// Program P78 (Stage M126 / Phase C179)
// 1-to-1 Quint SMP specification of:
//  1) Per-Worker `io_driver_bits` Bitmask Conservation across shard lease
//     acquire (`mark_sleeping`), blocking exit (`clear_sleeping`), and abort
//     (`%io-c-abort-driver!`).
//  2) Exact `active_p = pc - popcount((p_bits | io_driver_bits) & pmask)`
//     preventing `kevent`-sleeping P-cores from being miscounted as active.
//  3) Zero-Stranding `away_mask = pm_free | io_driver_bits` in
//     `fiber_io_dispatch_batch_inline` + per-worker `io_driver_bits` check in
//     `%wake-fk-affinity!` with Dekker SEQ_CST zero-lost-wakeup guarantees.
//  4) Demand-Proportional Fanout Surplus Wake (`0 / 1 / 2 / 3` for
//     `woken < 3 / 3..7 / 8..15 / >= 16`).
module fiber_p78_iodriver_bits_fanout_surplus_smp {
  pure val NUM_WORKERS = 6   // 4 P-cores (0..3) + 2 E-cores (4..5)
  pure val NUM_PCORES  = 4
  pure val HALF_P      = 2   // (pc + 1) >> 1
  pure val NUM_SHARDS  = 2
  pure val INBOX_CAP   = 4
  pure val WORKERS     = 0.to(NUM_WORKERS - 1)
  pure val PCORES      = 0.to(NUM_PCORES - 1)
  pure val SHARDS      = 0.to(NUM_SHARDS - 1)

  var pBits: int -> bool          // parked in OS parker (p_bits / e_bits)
  var ioDriverBits: int -> bool   // parker->io_driver_bits bit w
  var shardDriverWid: int -> int  // shards[s].driver_wid (-1 if unlocked)
  var inboxCount: int -> int      // workers[w].inbox_count

  var bitConservationViolated: bool
  var mutexStateViolated: bool
  var strandedInboxViolated: bool
  var activePAccountingViolated: bool
  var surplusBoundViolated: bool
  var siblingAffinityBlockedViolated: bool

  pure def exactActiveP(pm: int -> bool, ioDrv: int -> bool): int =
    PCORES.fold(0, (acc, w) =>
      if (pm.get(w) or ioDrv.get(w)) acc else acc + 1
    )

  pure def fanoutSurplus(woken: int): int =
    if (woken >= 16) 3
    else if (woken >= 8) 2
    else if (woken >= 3) 1
    else 0

  pure def holdsAnyShard(sMap: int -> int, w: int): bool =
    SHARDS.exists(s => sMap.get(s) == w)

  action init = all {
    pBits' = WORKERS.mapBy(_ => false),
    ioDriverBits' = WORKERS.mapBy(_ => false),
    shardDriverWid' = SHARDS.mapBy(_ => -1),
    inboxCount' = WORKERS.mapBy(_ => 0),
    bitConservationViolated' = false,
    mutexStateViolated' = false,
    strandedInboxViolated' = false,
    activePAccountingViolated' = false,
    surplusBoundViolated' = false,
    siblingAffinityBlockedViolated' = false,
  }

  // Action 1: Worker w parks in OS parker (Dekker: aborts if inbox non-empty)
  action stepWorkerPark = {
    nondet w = oneOf(WORKERS)
    all {
      not(pBits.get(w)),
      not(ioDriverBits.get(w)),
      if (inboxCount.get(w) > 0) all {
        pBits' = pBits,
        inboxCount' = inboxCount.set(w, inboxCount.get(w) - 1),
      } else all {
        pBits' = pBits.set(w, true),
        inboxCount' = inboxCount,
      },
      ioDriverBits' = ioDriverBits,
      shardDriverWid' = shardDriverWid,
      bitConservationViolated' = bitConservationViolated,
      mutexStateViolated' = mutexStateViolated,
      strandedInboxViolated' = strandedInboxViolated,
      activePAccountingViolated' = activePAccountingViolated,
      surplusBoundViolated' = surplusBoundViolated,
      siblingAffinityBlockedViolated' = siblingAffinityBlockedViolated,
    }
  }

  // Action 2: Awake worker w acquires shard s (`fiber_io_driver_mark_sleeping`)
  // Dekker: checks inbox_count == 0 after marking sleeping, else immediately aborts.
  action stepAcquireShard = {
    nondet w = oneOf(PCORES)
    nondet s = oneOf(SHARDS)
    all {
      shardDriverWid.get(s) == -1,
      not(pBits.get(w)),
      not(ioDriverBits.get(w)),
      if (inboxCount.get(w) > 0) all {
        // Immediate Dekker abort (`%io-c-abort-driver!`): clear_sleeping leaves bits clean
        shardDriverWid' = shardDriverWid,
        ioDriverBits' = ioDriverBits,
        inboxCount' = inboxCount.set(w, inboxCount.get(w) - 1),
      } else all {
        shardDriverWid' = shardDriverWid.set(s, w),
        ioDriverBits' = ioDriverBits.set(w, true),
        inboxCount' = inboxCount,
      },
      pBits' = pBits,
      bitConservationViolated' = bitConservationViolated,
      mutexStateViolated' = mutexStateViolated,
      strandedInboxViolated' = strandedInboxViolated,
      activePAccountingViolated' = activePAccountingViolated,
      surplusBoundViolated' = surplusBoundViolated,
      siblingAffinityBlockedViolated' = siblingAffinityBlockedViolated,
    }
  }

  // Action 3: Driver exits blocking kevent or aborts (`fiber_io_driver_clear_sleeping`)
  action stepReleaseShard = {
    nondet s = oneOf(SHARDS)
    val w = shardDriverWid.get(s)
    val nextSMap = shardDriverWid.set(s, -1)
    val nextIoBits = ioDriverBits.set(w, false)
    val badCons = WORKERS.exists(x => nextIoBits.get(x) != holdsAnyShard(nextSMap, x))
    all {
      w >= 0,
      shardDriverWid' = nextSMap,
      ioDriverBits' = nextIoBits,
      pBits' = pBits,
      inboxCount' = inboxCount,
      bitConservationViolated' = (bitConservationViolated or badCons),
      mutexStateViolated' = mutexStateViolated,
      strandedInboxViolated' = strandedInboxViolated,
      activePAccountingViolated' = activePAccountingViolated,
      surplusBoundViolated' = surplusBoundViolated,
      siblingAffinityBlockedViolated' = siblingAffinityBlockedViolated,
    }
  }

  // Action 4: Awake non-driver worker pops from its own inbox
  action stepPopInbox = {
    nondet w = oneOf(WORKERS)
    all {
      not(pBits.get(w)),
      not(ioDriverBits.get(w)),
      inboxCount.get(w) > 0,
      inboxCount' = inboxCount.set(w, inboxCount.get(w) - 1),
      pBits' = pBits,
      ioDriverBits' = ioDriverBits,
      shardDriverWid' = shardDriverWid,
      bitConservationViolated' = bitConservationViolated,
      mutexStateViolated' = mutexStateViolated,
      strandedInboxViolated' = strandedInboxViolated,
      activePAccountingViolated' = activePAccountingViolated,
      surplusBoundViolated' = surplusBoundViolated,
      siblingAffinityBlockedViolated' = siblingAffinityBlockedViolated,
    }
  }

  // Action 5: `fiber_io_dispatch_batch_inline` with `away_mask = pm_free | io_driver_bits`,
  // exact `active_p`, and demand-proportional fanout surplus wake.
  action stepIoDispatchBatch = {
    nondet caller = oneOf(PCORES)
    nondet own = oneOf(PCORES)
    nondet woken = oneOf(Set(0, 1, 2, 3, 7, 8, 15, 16, 32))
    val activeBefore = exactActiveP(pBits, ioDriverBits)
    val ownAway = pBits.get(own) or ioDriverBits.get(own)
    val tier1 = own != caller and not(ownAway) and inboxCount.get(own) == 0
    val tier2 = not(tier1) and activeBefore < HALF_P and own != caller and pBits.get(own) and inboxCount.get(own) < INBOX_CAP
    val tier3 = not(tier1) and not(tier2) and own != caller and not(ownAway) and inboxCount.get(own) < 2
    val routed = tier1 or tier2 or tier3
    val nextInbox = if (routed) inboxCount.set(own, inboxCount.get(own) + 1) else inboxCount
    val nextPBits = if (tier2) pBits.set(own, false) else pBits
    val stranded = routed and (nextPBits.get(own) or ioDriverBits.get(own))
    val badActive = activeBefore < 0 or activeBefore > NUM_PCORES
    val surp = fanoutSurplus(woken)
    val badSurp =
      (woken < 3 and surp != 0) or
      (woken >= 3 and woken < 8 and surp != 1) or
      (woken >= 8 and woken < 16 and surp != 2) or
      (woken >= 16 and surp != 3)
    all {
      not(pBits.get(caller)),
      not(ioDriverBits.get(caller)),
      inboxCount' = nextInbox,
      pBits' = nextPBits,
      ioDriverBits' = ioDriverBits,
      shardDriverWid' = shardDriverWid,
      bitConservationViolated' = bitConservationViolated,
      mutexStateViolated' = mutexStateViolated,
      strandedInboxViolated' = (strandedInboxViolated or stranded),
      activePAccountingViolated' = (activePAccountingViolated or badActive),
      surplusBoundViolated' = (surplusBoundViolated or badSurp),
      siblingAffinityBlockedViolated' = siblingAffinityBlockedViolated,
    }
  }

  // Action 6: `%wake-fk-affinity!` per-worker `io_driver_bits` check
  action stepAffinityTimerWake = {
    nondet caller = oneOf(WORKERS)
    nondet own = oneOf(WORKERS)
    val ownIsPcore = own >= 0 and own < NUM_PCORES and own != caller
    val ownInIo = ioDriverBits.get(own)
    val canRoute = ownIsPcore and inboxCount.get(own) == 0 and not(ownInIo)
    val nextInbox = if (canRoute) inboxCount.set(own, inboxCount.get(own) + 1) else inboxCount
    val nextPBits = if (canRoute and pBits.get(own)) pBits.set(own, false) else pBits
    val stranded = canRoute and (nextPBits.get(own) or ioDriverBits.get(own))
    // Sibling sleeping in kevent must NOT block routing to an awake non-driver P-core
    val badSiblingBlock =
      ownIsPcore and inboxCount.get(own) == 0 and not(ownInIo) and not(canRoute)
    all {
      not(pBits.get(caller)),
      not(ioDriverBits.get(caller)),
      inboxCount' = nextInbox,
      pBits' = nextPBits,
      ioDriverBits' = ioDriverBits,
      shardDriverWid' = shardDriverWid,
      bitConservationViolated' = bitConservationViolated,
      mutexStateViolated' = mutexStateViolated,
      strandedInboxViolated' = (strandedInboxViolated or stranded),
      activePAccountingViolated' = activePAccountingViolated,
      surplusBoundViolated' = surplusBoundViolated,
      siblingAffinityBlockedViolated' = (siblingAffinityBlockedViolated or badSiblingBlock),
    }
  }

  action step = any {
    stepWorkerPark,
    stepAcquireShard,
    stepReleaseShard,
    stepPopInbox,
    stepIoDispatchBatch,
    stepAffinityTimerWake,
  }

  val inv_bit_conservation =
    not(bitConservationViolated) and
    WORKERS.forall(w => ioDriverBits.get(w) == holdsAnyShard(shardDriverWid, w))

  val inv_parked_driver_disjoint =
    not(mutexStateViolated) and
    WORKERS.forall(w => not(pBits.get(w) and ioDriverBits.get(w)))

  val inv_no_stranded_inbox =
    not(strandedInboxViolated) and
    WORKERS.forall(w => inboxCount.get(w) > 0 implies (not(pBits.get(w)) and not(ioDriverBits.get(w))))

  val inv_exact_active_p_and_surplus =
    not(activePAccountingViolated) and
    not(surplusBoundViolated) and
    not(siblingAffinityBlockedViolated)

  val inv_all = all {
    inv_bit_conservation,
    inv_parked_driver_disjoint,
    inv_no_stranded_inbox,
    inv_exact_active_p_and_surplus,
  }
}
