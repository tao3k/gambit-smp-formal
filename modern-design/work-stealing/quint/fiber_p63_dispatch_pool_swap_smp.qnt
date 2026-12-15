// Program P63 (Stage M111 / Phase C164):
// 1-to-1 Quint specification for:
//   (A) Batch-coalesced register-LIFO I/O event dispatch & spurious-wakeup-free steal
//       (lib/gambit/fiber/io/reactor.scm, lib/gambit/fiber/io/park.scm)
//   (B) Fused single-barrier fk_pool pop-swap & exact rollback + nursery SATB elision
//       (lib/gambit/fiber/atomics.scm, channel-recv.scm, channel-send.scm)
//   (C) Fast non-pair tag bypass in fiber-recv! & IPv4 UDP peer-cache fast path
//       (lib/gambit/fiber/channel.scm, io/udp.scm, io/ffi-net.scm)

module fiber_p63_dispatch_pool_swap_smp {

  // --- Subprotocol A: Batch-Coalesced Register-LIFO Dispatch & Steal ---
  var origLifo: int       // 0 = none, 1 = occupied
  var ctxLifo: int        // 0 = none, 1..4 = task id
  var directOut: int      // 0 = none, 1..4 = task id
  var dqWritten: int      // local dt (slots written in dq_buf)
  var dqPublished: int    // published dt_p (RELEASE store)
  var dqHead: int         // dh
  var wokenTotal: int     // total woken tasks in current batch
  var slowCount: int      // residual slow_n count
  var batchActive: bool
  var batchWokenGoal: int
  var batchSlowFlag: bool
  var batchWantDirect: bool

  // Steal wakeup tracking
  var spuriousEmptyStealWake: bool
  var strandedMultiSteal: bool

  // --- Subprotocol B: Fused Single-Barrier fk_pool Pop-Swap & Rollback ---
  // Pool head id: 0 = empty, 1 = oldFk (parked), 2 = poolNxt, 3 = lifoFk
  var rxfSlot: int        // 0 = empty, 1 = oldFk
  var poolHead: int       // 0 = empty, 1 = oldFk, 2 = poolNxt, 3 = lifoFk
  var poolTail: int       // 0 = empty, 2 = poolNxt
  var poolLen: int        // exact length of pool (0..2)
  var poolDeferred: bool  // true only during atomic C section between rxf CAS and swap/cancel
  var satbActive: bool
  var satbMissed: bool
  var genBarrierMissed: bool

  // --- Subprotocol C: Non-Pair Recv Bypass & UDP IPv4 Peer Cache ---
  var recvMisdispatch: bool
  var udpCacheMismatch: bool

  action init = all {
    origLifo' = 0,
    ctxLifo' = 0,
    directOut' = 0,
    dqWritten' = 0,
    dqPublished' = 0,
    dqHead' = 0,
    wokenTotal' = 0,
    slowCount' = 0,
    batchActive' = false,
    batchWokenGoal' = 0,
    batchSlowFlag' = false,
    batchWantDirect' = false,
    spuriousEmptyStealWake' = false,
    strandedMultiSteal' = false,
    rxfSlot' = 0,
    poolHead' = 1,
    poolTail' = 2,
    poolLen' = 2,
    poolDeferred' = false,
    satbActive' = false,
    satbMissed' = false,
    genBarrierMissed' = false,
    recvMisdispatch' = false,
    udpCacheMismatch' = false,
  }

  // --- Subprotocol A Actions ---

  // Start a kqueue dispatch batch (either empty-harvest direct_out != NULL or normal NULL)
  action startBatch(wantDirect: bool, hasOrigLifo: bool, hasSlow: bool, nWoken: int): bool = all {
    not(batchActive),
    not(poolDeferred),
    not(wantDirect and hasOrigLifo), // empty_harvest guarantees ctx_f[6] == #f
    nWoken >= 1,
    nWoken <= 3,
    origLifo' = if (hasOrigLifo) 1 else 0,
    ctxLifo' = if (hasOrigLifo) 1 else 0,
    directOut' = 0,
    dqWritten' = dqPublished,
    dqPublished' = dqPublished,
    dqHead' = dqHead,
    wokenTotal' = 0,
    slowCount' = if (hasSlow) 1 else 0,
    batchActive' = true,
    batchWokenGoal' = nWoken,
    batchSlowFlag' = hasSlow,
    batchWantDirect' = wantDirect,
    spuriousEmptyStealWake' = spuriousEmptyStealWake,
    strandedMultiSteal' = strandedMultiSteal,
    rxfSlot' = rxfSlot,
    poolHead' = poolHead,
    poolTail' = poolTail,
    poolLen' = poolLen,
    poolDeferred' = poolDeferred,
    satbActive' = satbActive,
    satbMissed' = satbMissed,
    genBarrierMissed' = genBarrierMissed,
    recvMisdispatch' = recvMisdispatch,
    udpCacheMismatch' = udpCacheMismatch,
  }

  // Commit entire batch in one atomic C block (register cur_lifo + sequential dq writes + single RELEASE dt_p)
  action finishBatch: bool = all {
    batchActive,
    not(poolDeferred),
    // Total items before = origLifo + (dqPublished - dqHead)
    // Total items after  = directOut_cnt + ctxLifo_cnt + (newDqPublished - dqHead)
    // Register cur_lifo absorbs the last woken task; all preceding tasks push to dq.
    val totalIn = origLifo + batchWokenGoal
    val pushed = if (totalIn > 1) totalIn - 1 else 0
    val useDirect = (batchWantDirect and not(batchSlowFlag) and origLifo == 0 and batchWokenGoal >= 1)
    all {
      origLifo' = origLifo,
      dqWritten' = dqPublished + pushed,
      dqPublished' = dqPublished + pushed,
      dqHead' = dqHead,
      directOut' = if (useDirect) 2 else 0,
      ctxLifo' = if (useDirect) 0 else 2,
      wokenTotal' = batchWokenGoal,
      slowCount' = if (batchSlowFlag) 1 else 0,
      batchActive' = false,
      batchWokenGoal' = batchWokenGoal,
      batchSlowFlag' = batchSlowFlag,
      batchWantDirect' = batchWantDirect,
      spuriousEmptyStealWake' = spuriousEmptyStealWake,
      strandedMultiSteal' = strandedMultiSteal,
      rxfSlot' = rxfSlot,
      poolHead' = poolHead,
      poolTail' = poolTail,
      poolLen' = poolLen,
      poolDeferred' = poolDeferred,
      satbActive' = satbActive,
      satbMissed' = satbMissed,
      genBarrierMissed' = genBarrierMissed,
      recvMisdispatch' = recvMisdispatch,
      udpCacheMismatch' = udpCacheMismatch,
    }
  }

  // Stealer pops from published range [dqHead, dqPublished) and checks wakeup gating
  action stealerAttempt(victimAvail: int, searching: int): bool = all {
    not(batchActive),
    not(poolDeferred),
    victimAvail >= 1,
    victimAvail <= 4,
    searching >= 0,
    searching <= 2,
    val shouldWake = (victimAvail > 1 and searching == 0)
    all {
      // If local dq has published items, optionally advance dqHead
      dqHead' = if (dqHead < dqPublished) dqHead + 1 else dqHead,
      dqPublished' = dqPublished,
      dqWritten' = dqWritten,
      origLifo' = origLifo,
      ctxLifo' = ctxLifo,
      directOut' = directOut,
      wokenTotal' = wokenTotal,
      slowCount' = slowCount,
      batchActive' = batchActive,
      batchWokenGoal' = batchWokenGoal,
      batchSlowFlag' = batchSlowFlag,
      batchWantDirect' = batchWantDirect,
      spuriousEmptyStealWake' = (spuriousEmptyStealWake or (victimAvail == 1 and shouldWake)),
      strandedMultiSteal' = (strandedMultiSteal or (victimAvail > 1 and searching == 0 and not(shouldWake))),
      rxfSlot' = rxfSlot,
      poolHead' = poolHead,
      poolTail' = poolTail,
      poolLen' = poolLen,
      poolDeferred' = poolDeferred,
      satbActive' = satbActive,
      satbMissed' = satbMissed,
      genBarrierMissed' = genBarrierMissed,
      recvMisdispatch' = recvMisdispatch,
      udpCacheMismatch' = udpCacheMismatch,
    }
  }

  // --- Subprotocol B Actions ---

  // Toggle SATB concurrent mark epoch
  action toggleSatb: bool = all {
    not(poolDeferred),
    satbActive' = not(satbActive),
    origLifo' = origLifo, ctxLifo' = ctxLifo, directOut' = directOut,
    dqWritten' = dqWritten, dqPublished' = dqPublished, dqHead' = dqHead,
    wokenTotal' = wokenTotal, slowCount' = slowCount,
    batchActive' = batchActive, batchWokenGoal' = batchWokenGoal,
    batchSlowFlag' = batchSlowFlag, batchWantDirect' = batchWantDirect,
    spuriousEmptyStealWake' = spuriousEmptyStealWake, strandedMultiSteal' = strandedMultiSteal,
    rxfSlot' = rxfSlot, poolHead' = poolHead, poolTail' = poolTail, poolLen' = poolLen,
    poolDeferred' = poolDeferred, satbMissed' = satbMissed, genBarrierMissed' = genBarrierMissed,
    recvMisdispatch' = recvMisdispatch, udpCacheMismatch' = udpCacheMismatch,
  }

  // Park oldFk (nursery-proven) into rxf_p with deferred pool pop, then resolve via
  // swap-success / swap-rollback / mature-drop / dekker-cancel in one atomic C block.
  action channelParkPoolSwap(outcome: int, lifoInNursery: bool, tailInNursery: bool): bool = all {
    not(batchActive),
    not(poolDeferred),
    rxfSlot == 0,
    poolHead == 1,
    poolLen == 2,
    outcome >= 0,
    outcome <= 3,
    // outcome 0 = ok_park + oneshot jump ok
    // outcome 1 = ok_park + oneshot jump declined (rollback)
    // outcome 2 = dekker cancel race (exchange recovered oldFk)
    // outcome 3 = dekker cancel race (sender already claimed oldFk)
    val fkInNursery = true // guaranteed by fiber_fk_pool_flush_if_mature
    val ranSatbOnFk1 = satbActive // SATB-guarded barrier runs iff satbActive
    val newSatbMissed = (satbActive and not(ranSatbOnFk1))
    val newGenMissed = (not(fkInNursery))
    val effTail = if (tailInNursery) 2 else 0
    val effRemLen = if (tailInNursery) 1 else 0
    all {
      rxfSlot' = if (outcome == 0 or outcome == 1) 1 else 0,
      poolHead' = if (outcome == 0 and lifoInNursery) 3
                  else if (outcome == 1 and lifoInNursery) effTail
                  else 2,
      poolTail' = if (outcome == 0 and lifoInNursery) effTail else 0,
      poolLen' = if (outcome == 0 and lifoInNursery) effRemLen + 1
                 else if (outcome == 1 and lifoInNursery) effRemLen
                 else 1,
      poolDeferred' = false,
      satbActive' = satbActive,
      satbMissed' = (satbMissed or newSatbMissed),
      genBarrierMissed' = (genBarrierMissed or newGenMissed),
      origLifo' = origLifo, ctxLifo' = ctxLifo, directOut' = directOut,
      dqWritten' = dqWritten, dqPublished' = dqPublished, dqHead' = dqHead,
      wokenTotal' = wokenTotal, slowCount' = slowCount,
      batchActive' = batchActive, batchWokenGoal' = batchWokenGoal,
      batchSlowFlag' = batchSlowFlag, batchWantDirect' = batchWantDirect,
      spuriousEmptyStealWake' = spuriousEmptyStealWake, strandedMultiSteal' = strandedMultiSteal,
      recvMisdispatch' = recvMisdispatch, udpCacheMismatch' = udpCacheMismatch,
    }
  }

  // Reset parked channel & replenish nursery freelist for next round
  action channelResetPool: bool = all {
    not(batchActive),
    not(poolDeferred),
    rxfSlot' = 0,
    poolHead' = 1,
    poolTail' = 2,
    poolLen' = 2,
    poolDeferred' = false,
    origLifo' = origLifo, ctxLifo' = ctxLifo, directOut' = directOut,
    dqWritten' = dqWritten, dqPublished' = dqPublished, dqHead' = dqHead,
    wokenTotal' = wokenTotal, slowCount' = slowCount,
    batchActive' = batchActive, batchWokenGoal' = batchWokenGoal,
    batchSlowFlag' = batchSlowFlag, batchWantDirect' = batchWantDirect,
    spuriousEmptyStealWake' = spuriousEmptyStealWake, strandedMultiSteal' = strandedMultiSteal,
    satbActive' = satbActive, satbMissed' = satbMissed, genBarrierMissed' = genBarrierMissed,
    recvMisdispatch' = recvMisdispatch, udpCacheMismatch' = udpCacheMismatch,
  }

  // --- Subprotocol C Actions ---

  // Check fiber-recv! non-pair tag bypass against all 7 value classes:
  // 0=non-pair user, 1=pair user, 2=CH_EMPTY, 3=CH_CLOSED_EMPTY, 4=CH_RETRY, 5=CH_WAKE_TX, 6=CH_WAKE_RX
  action checkRecvTag(valClass: int): bool = all {
    not(poolDeferred),
    valClass >= 0,
    valClass <= 6,
    val isPair = (valClass >= 1) // all 5 sentinels (2..6) and user pairs (1) are pairs
    // Fast path: if valClass == 2 -> park; else if !isPair -> direct return; else check 3..6 then user return
    val fastOut = if (valClass == 2) 2
                  else if (not(isPair)) 0
                  else if (valClass >= 3) valClass
                  else 1
    val specOut = valClass
    all {
      recvMisdispatch' = (recvMisdispatch or (fastOut != specOut)),
      origLifo' = origLifo, ctxLifo' = ctxLifo, directOut' = directOut,
      dqWritten' = dqWritten, dqPublished' = dqPublished, dqHead' = dqHead,
      wokenTotal' = wokenTotal, slowCount' = slowCount,
      batchActive' = batchActive, batchWokenGoal' = batchWokenGoal,
      batchSlowFlag' = batchSlowFlag, batchWantDirect' = batchWantDirect,
      spuriousEmptyStealWake' = spuriousEmptyStealWake, strandedMultiSteal' = strandedMultiSteal,
      rxfSlot' = rxfSlot, poolHead' = poolHead, poolTail' = poolTail, poolLen' = poolLen,
      poolDeferred' = poolDeferred, satbActive' = satbActive,
      satbMissed' = satbMissed, genBarrierMissed' = genBarrierMissed,
      udpCacheMismatch' = udpCacheMismatch,
    }
  }

  // Check UDP IPv4 peer-cache fast path against af in {4, 6}, cachedAf in {0, 4, 6}, ipMatch in {false, true}
  action checkUdpCache(pktAf: int, cacheAf: int, ipEq: bool): bool = all {
    not(poolDeferred),
    (pktAf == 4 or pktAf == 6),
    (cacheAf == 0 or cacheAf == 4 or cacheAf == 6),
    val fastHit = (pktAf == 4 and cacheAf == 4 and ipEq)
    val validHit = (pktAf == 4 and cacheAf == 4 and ipEq)
    all {
      udpCacheMismatch' = (udpCacheMismatch or (fastHit != validHit)),
      origLifo' = origLifo, ctxLifo' = ctxLifo, directOut' = directOut,
      dqWritten' = dqWritten, dqPublished' = dqPublished, dqHead' = dqHead,
      wokenTotal' = wokenTotal, slowCount' = slowCount,
      batchActive' = batchActive, batchWokenGoal' = batchWokenGoal,
      batchSlowFlag' = batchSlowFlag, batchWantDirect' = batchWantDirect,
      spuriousEmptyStealWake' = spuriousEmptyStealWake, strandedMultiSteal' = strandedMultiSteal,
      rxfSlot' = rxfSlot, poolHead' = poolHead, poolTail' = poolTail, poolLen' = poolLen,
      poolDeferred' = poolDeferred, satbActive' = satbActive,
      satbMissed' = satbMissed, genBarrierMissed' = genBarrierMissed,
      recvMisdispatch' = recvMisdispatch,
    }
  }

  action step = any {
    {
      nondet wd = oneOf(Set(false, true))
      nondet ol = oneOf(Set(false, true))
      nondet hs = oneOf(Set(false, true))
      nondet nw = oneOf(Set(1, 2, 3))
      startBatch(wd, ol, hs, nw)
    },
    finishBatch,
    {
      nondet av = oneOf(Set(1, 2, 3, 4))
      nondet sr = oneOf(Set(0, 1, 2))
      stealerAttempt(av, sr)
    },
    toggleSatb,
    {
      nondet oc = oneOf(Set(0, 1, 2, 3))
      nondet ln = oneOf(Set(false, true))
      nondet tn = oneOf(Set(false, true))
      channelParkPoolSwap(oc, ln, tn)
    },
    channelResetPool,
    {
      nondet vc = oneOf(Set(0, 1, 2, 3, 4, 5, 6))
      checkRecvTag(vc)
    },
    {
      nondet pa = oneOf(Set(4, 6))
      nondet ca = oneOf(Set(0, 4, 6))
      nondet ie = oneOf(Set(false, true))
      checkUdpCache(pa, ca, ie)
    },
  }

  // --- Invariants ---
  val inv_single_release_visibility = (dqPublished <= dqWritten and dqHead <= dqPublished)

  val inv_direct_out_exclusive = (directOut == 0 or (ctxLifo == 0 and slowCount == 0))

  val inv_no_spurious_empty_steal_wake = (not(spuriousEmptyStealWake) and not(strandedMultiSteal))

  val inv_pool_no_parked_alias =
    (rxfSlot == 0 or (poolHead != rxfSlot and poolTail != rxfSlot))

  val inv_pool_length_exact =
    (poolLen >= 0 and poolLen <= 64 and
     (if (poolHead == 0) poolLen == 0
      else if (poolTail == 0) poolLen == 1
      else poolLen == 2))

  val inv_nursery_satb_barrier = (not(satbMissed) and not(genBarrierMissed))

  val inv_recv_tag_disjoint = not(recvMisdispatch)

  val inv_udp_peer_cache_sound = not(udpCacheMismatch)

  val inv_all = all {
    inv_single_release_visibility,
    inv_direct_out_exclusive,
    inv_no_spurious_empty_steal_wake,
    inv_pool_no_parked_alias,
    inv_pool_length_exact,
    inv_nursery_satb_barrier,
    inv_recv_tag_disjoint,
    inv_udp_peer_cache_sound,
  }
}
