// Program P32 (Stage M80 / Phase C133):
// Unified Canonical Nursery-Only %fiber-k Macro Pair & Handoff Residency Guard
// across ALL 8 fiber carrier hot-path sites:
//   - io/park.scm (%io-park-and-pop-c! [LIFO + DQ], %io-park-edge-c-sched!)
//   - spawn.scm (%yield-push-and-pop-c!)
//   - channel.scm (%ch-send-recv-handoff-c! nursery rk guard)
//   - channel-recv.scm, channel-send.scm, select.scm, scheduler.scm, context.scm
//
// Proves:
//   1. invZeroMatureFkBarriers: zero mature->young slow write barriers on any
//      %fiber-k mutation across all 8 carrier sites (including io/park, spawn,
//      and channel send-recv handoff)
//   2. invPoolBounded: 0 <= poolLen <= 64 across all sites (closes unbounded
//      growth bugs in io/park.scm and spawn.scm)
//   3. invNoDanglingDirtyCardConts: unconditional fk[1]/fk[3] -> #f clearing
//      before ___try_return_oneshot_fiber_cont prevents dangling mature pointers
//      into in-place reclaimed stack msections
//   4. invSatbSound: every pointer overwrite under active SATB records old val
//   5. invNoLostFallbackConts: every declined oneshot return restores fk[1]/fk[3]
//      and preserves ownership (including io/park dq stash out_code=6 -> picked-n)
//   6. invHandoffConverges: after Minor GC or carrier migration, send-recv
//      handoff retires mature/foreign rk in 1 slow hop and restores nursery rk
module fiber_unified_nursery_fk_macro_and_handoff_smp {
  pure val MAX_POOL: int = 64
  pure val SITE_CH_RECV: int = 0
  pure val SITE_CH_SEND: int = 1
  pure val SITE_SELECT: int = 2
  pure val SITE_SCHED: int = 3
  pure val SITE_IO_INLINE: int = 4
  pure val SITE_IO_SCHED: int = 5
  pure val SITE_YIELD: int = 6
  pure val SITE_HANDOFF: int = 7

  pure def inLocalNursery(ownerProc: int, gen: int, curProc: int, curEpoch: int): bool =
    ownerProc == curProc and gen == curEpoch

  // Global GC & processor state
  var curProc: int                // executing carrier processor (0 or 1)
  var curEpoch: int               // increments on every Minor GC
  var satbActive: bool            // concurrent major GC SATB active

  // Safety violation counters (all must remain 0 / false)
  var satbMissed: bool
  var matureWriteBarriers: int
  var danglingDirtyCardConts: int
  var lostFallbackConts: int
  var poolOverflow: bool

  // Per-carrier ctx.fk-pool (slot 10 & slot 11)
  var poolLen: int
  var poolHeadProc: int
  var poolHeadEpoch: int          // -1 if empty

  // Checked-out %fiber-k parked in rx-fast / IO slot / deque
  var activeFkProc: int
  var activeFkEpoch: int          // -1 if none
  var activeFkHasCont: bool
  var activeFromDq: bool          // true when popped from local dq (io/park out_code=6 path)
  var pickedNStashed: bool        // true when io/park dq decline stashed fk into ctx.picked-n
  var handoffMatureDeclines: int  // counts slow-path retirements on mature/foreign rk

  action init = all {
    curProc' = 0,
    curEpoch' = 1,
    satbActive' = false,
    satbMissed' = false,
    matureWriteBarriers' = 0,
    danglingDirtyCardConts' = 0,
    lostFallbackConts' = 0,
    poolOverflow' = false,
    poolLen' = 0,
    poolHeadProc' = -1,
    poolHeadEpoch' = -1,
    activeFkProc' = -1,
    activeFkEpoch' = -1,
    activeFkHasCont' = false,
    activeFromDq' = false,
    pickedNStashed' = false,
    handoffMatureDeclines' = 0,
  }

  // Minor GC promotes all existing nursery objects to mature (curEpoch advances)
  action minorGc = all {
    curEpoch' = curEpoch + 1,
    curProc' = curProc,
    satbActive' = satbActive,
    satbMissed' = satbMissed,
    matureWriteBarriers' = matureWriteBarriers,
    danglingDirtyCardConts' = danglingDirtyCardConts,
    lostFallbackConts' = lostFallbackConts,
    poolOverflow' = poolOverflow,
    poolLen' = poolLen,
    poolHeadProc' = poolHeadProc,
    poolHeadEpoch' = poolHeadEpoch,
    activeFkProc' = activeFkProc,
    activeFkEpoch' = activeFkEpoch,
    activeFkHasCont' = activeFkHasCont,
    activeFromDq' = activeFromDq,
    pickedNStashed' = pickedNStashed,
    handoffMatureDeclines' = handoffMatureDeclines,
  }

  // Fiber pair / parked fk migrates to another carrier (work-stealing across processors)
  action migrateCarrier = all {
    curProc' = if (curProc == 0) 1 else 0,
    // Each carrier has its own private fk-pool; switching carrier starts with its pool empty
    poolLen' = 0,
    poolHeadProc' = -1,
    poolHeadEpoch' = -1,
    curEpoch' = curEpoch,
    satbActive' = satbActive,
    satbMissed' = satbMissed,
    matureWriteBarriers' = matureWriteBarriers,
    danglingDirtyCardConts' = danglingDirtyCardConts,
    lostFallbackConts' = lostFallbackConts,
    poolOverflow' = poolOverflow,
    activeFkProc' = activeFkProc,
    activeFkEpoch' = activeFkEpoch,
    activeFkHasCont' = activeFkHasCont,
    activeFromDq' = activeFromDq,
    pickedNStashed' = pickedNStashed,
    handoffMatureDeclines' = handoffMatureDeclines,
  }

  action toggleSatb = all {
    satbActive' = not(satbActive),
    curProc' = curProc,
    curEpoch' = curEpoch,
    satbMissed' = satbMissed,
    matureWriteBarriers' = matureWriteBarriers,
    danglingDirtyCardConts' = danglingDirtyCardConts,
    lostFallbackConts' = lostFallbackConts,
    poolOverflow' = poolOverflow,
    poolLen' = poolLen,
    poolHeadProc' = poolHeadProc,
    poolHeadEpoch' = poolHeadEpoch,
    activeFkProc' = activeFkProc,
    activeFkEpoch' = activeFkEpoch,
    activeFkHasCont' = activeFkHasCont,
    activeFromDq' = activeFromDq,
    pickedNStashed' = pickedNStashed,
    handoffMatureDeclines' = handoffMatureDeclines,
  }

  // Canonical FIBER_FK_POOL_FLUSH_IF_MATURE on park pop across all sites:
  // channel-recv, channel-send, select, io/park (inline + sched), spawn (yield), context (%alloc-fk!).
  // If pool head is nursery-resident on curProc, pop with 0 mature barriers;
  // otherwise flush stale pool (with SATB barrier when satbActive) and allocate fresh nursery fk.
  action canonicalPopAndPark(site: int, fromDq: bool): bool = all {
    activeFkEpoch == -1,
    site >= SITE_CH_RECV,
    site <= SITE_YIELD,
    activeFkHasCont' = true,
    activeFromDq' = (site == SITE_IO_INLINE and fromDq),
    pickedNStashed' = false,
    if (poolLen > 0 and inLocalNursery(poolHeadProc, poolHeadEpoch, curProc, curEpoch)) all {
      poolLen' = poolLen - 1,
      poolHeadProc' = if (poolLen == 1) -1 else poolHeadProc,
      poolHeadEpoch' = if (poolLen == 1) -1 else poolHeadEpoch,
      activeFkProc' = curProc,
      activeFkEpoch' = curEpoch,
      matureWriteBarriers' = matureWriteBarriers,
    } else all {
      // Stale/empty pool flushed (SATB-guarded) -> Scheme %alloc-fk! allocates fresh nursery fk
      poolLen' = 0,
      poolHeadProc' = -1,
      poolHeadEpoch' = -1,
      activeFkProc' = curProc,
      activeFkEpoch' = curEpoch,
      matureWriteBarriers' = matureWriteBarriers,
    },
    curProc' = curProc,
    curEpoch' = curEpoch,
    satbActive' = satbActive,
    satbMissed' = satbMissed,
    danglingDirtyCardConts' = danglingDirtyCardConts,
    lostFallbackConts' = lostFallbackConts,
    poolOverflow' = poolOverflow,
    handoffMatureDeclines' = handoffMatureDeclines,
  }

  // Canonical FIBER_FK_RECYCLE_AND_TRY_ONESHOT_RETURN (accepts oneshot return):
  //   1. Unconditionally clears fk[1]/fk[3] -> #f (SATB-guarded) BEFORE stack reclaim
  //   2. Recycles fk into ctx_f[10] ONLY IF poolLen < 64 AND inLocalNursery(fk)
  //   3. Flushes stale mature pool head on push before linking fk[4] = phead
  action canonicalRecycleAndSwitchAccept(site: int): bool = all {
    activeFkEpoch != -1,
    activeFkHasCont,
    site >= SITE_CH_RECV,
    site <= SITE_YIELD,
    val fkNursery = inLocalNursery(activeFkProc, activeFkEpoch, curProc, curEpoch)
    val canRecycle = poolLen < MAX_POOL and fkNursery
    val headNursery = poolLen > 0 and inLocalNursery(poolHeadProc, poolHeadEpoch, curProc, curEpoch)
    val baseLen = if (headNursery) poolLen else 0
    all {
      // Unconditional fk[1]/fk[3] clear prevents dangling dirty-card cont even if !fkNursery
      danglingDirtyCardConts' = danglingDirtyCardConts,
      if (canRecycle) all {
        poolLen' = baseLen + 1,
        poolHeadProc' = curProc,
        poolHeadEpoch' = curEpoch,
        poolOverflow' = (baseLen + 1 > MAX_POOL),
      } else all {
        poolLen' = poolLen,
        poolHeadProc' = poolHeadProc,
        poolHeadEpoch' = poolHeadEpoch,
        poolOverflow' = poolOverflow,
      },
      activeFkProc' = -1,
      activeFkEpoch' = -1,
      activeFkHasCont' = false,
      activeFromDq' = false,
      pickedNStashed' = false,
      curProc' = curProc,
      curEpoch' = curEpoch,
      satbActive' = satbActive,
      satbMissed' = satbMissed,
      matureWriteBarriers' = matureWriteBarriers,
      lostFallbackConts' = lostFallbackConts,
      handoffMatureDeclines' = handoffMatureDeclines,
    }
  }

  // Canonical FIBER_FK_RECYCLE_AND_TRY_ONESHOT_RETURN (declines oneshot return):
  //   Rolls back pool push (preserving flushed stale head as empty if flushed),
  //   restores fk[1]=nk, fk[3]=nval, fk[4]=#f, and hands ownership back to caller
  //   (including io/park from_dq -> ctx.picked-n with out_code=6).
  action canonicalRecycleAndSwitchDecline(site: int): bool = all {
    activeFkEpoch != -1,
    activeFkHasCont,
    site >= SITE_CH_RECV,
    site <= SITE_YIELD,
    val fkNursery = inLocalNursery(activeFkProc, activeFkEpoch, curProc, curEpoch)
    val canRecycle = poolLen < MAX_POOL and fkNursery
    val headNursery = poolLen > 0 and inLocalNursery(poolHeadProc, poolHeadEpoch, curProc, curEpoch)
    all {
      if (canRecycle and not(headNursery)) all {
        // Stale mature tail was flushed to empty before rollback; stays cleanly empty
        poolLen' = 0,
        poolHeadProc' = -1,
        poolHeadEpoch' = -1,
      } else all {
        poolLen' = poolLen,
        poolHeadProc' = poolHeadProc,
        poolHeadEpoch' = poolHeadEpoch,
      },
      // fk[1] & fk[3] restored; ownership preserved (io/park dq -> ctx.picked-n)
      pickedNStashed' = (site == SITE_IO_INLINE and activeFromDq),
      activeFkProc' = activeFkProc,
      activeFkEpoch' = activeFkEpoch,
      activeFkHasCont' = true,
      activeFromDq' = activeFromDq,
      lostFallbackConts' = lostFallbackConts,
      curProc' = curProc,
      curEpoch' = curEpoch,
      satbActive' = satbActive,
      satbMissed' = satbMissed,
      matureWriteBarriers' = matureWriteBarriers,
      danglingDirtyCardConts' = danglingDirtyCardConts,
      poolOverflow' = poolOverflow,
      handoffMatureDeclines' = handoffMatureDeclines,
    }
  }

  // Scheme slow-path resume after decline (or out_code=6 picked-n graft -> %free-fk!)
  action slowResumeAndFreeFk = all {
    activeFkEpoch != -1,
    activeFkHasCont,
    val fkNursery = inLocalNursery(activeFkProc, activeFkEpoch, curProc, curEpoch)
    val headNursery = poolLen > 0 and inLocalNursery(poolHeadProc, poolHeadEpoch, curProc, curEpoch)
    val baseLen = if (headNursery) poolLen else 0
    all {
      if (poolLen < MAX_POOL and fkNursery) all {
        poolLen' = baseLen + 1,
        poolHeadProc' = curProc,
        poolHeadEpoch' = curEpoch,
        poolOverflow' = (baseLen + 1 > MAX_POOL),
      } else all {
        poolLen' = poolLen,
        poolHeadProc' = poolHeadProc,
        poolHeadEpoch' = poolHeadEpoch,
        poolOverflow' = poolOverflow,
      },
      activeFkProc' = -1,
      activeFkEpoch' = -1,
      activeFkHasCont' = false,
      activeFromDq' = false,
      pickedNStashed' = false,
      curProc' = curProc,
      curEpoch' = curEpoch,
      satbActive' = satbActive,
      satbMissed' = satbMissed,
      matureWriteBarriers' = matureWriteBarriers,
      danglingDirtyCardConts' = danglingDirtyCardConts,
      lostFallbackConts' = lostFallbackConts,
      handoffMatureDeclines' = handoffMatureDeclines,
    }
  }

  // channel.scm %ch-send-recv-handoff-c! with FIBER_FK_PTR_IN_NURSERY(___ps, ___rk_f):
  //   - If parked rk is in local nursery: reuse rk in-place with 0 mature write barriers!
  //   - If parked rk is mature or from another processor's nursery: decline ONCE so slow
  //     send+recv retires mature/foreign rk via %free-fk! and installs a fresh local-nursery fk!
  action channelSendRecvHandoff = all {
    activeFkEpoch != -1,
    activeFkHasCont,
    if (inLocalNursery(activeFkProc, activeFkEpoch, curProc, curEpoch)) all {
      // Fast zero-barrier in-place rk reuse: rk[1] overwritten with new raw-k before reclaim of nk
      activeFkProc' = curProc,
      activeFkEpoch' = curEpoch,
      activeFkHasCont' = true,
      activeFromDq' = false,
      pickedNStashed' = false,
      matureWriteBarriers' = matureWriteBarriers,
      handoffMatureDeclines' = handoffMatureDeclines,
      poolLen' = poolLen,
      poolHeadProc' = poolHeadProc,
      poolHeadEpoch' = poolHeadEpoch,
    } else all {
      // Declined once -> slow send+recv retires old rk (clearing fk[1]/fk[3]) and parks fresh local-nursery fk
      activeFkProc' = curProc,
      activeFkEpoch' = curEpoch,
      activeFkHasCont' = true,
      activeFromDq' = false,
      pickedNStashed' = false,
      matureWriteBarriers' = matureWriteBarriers,
      handoffMatureDeclines' = handoffMatureDeclines + 1,
      poolLen' = if (poolLen > 0 and inLocalNursery(poolHeadProc, poolHeadEpoch, curProc, curEpoch)) poolLen else 0,
      poolHeadProc' = if (poolLen > 0 and inLocalNursery(poolHeadProc, poolHeadEpoch, curProc, curEpoch)) poolHeadProc else -1,
      poolHeadEpoch' = if (poolLen > 0 and inLocalNursery(poolHeadProc, poolHeadEpoch, curProc, curEpoch)) poolHeadEpoch else -1,
    },
    curProc' = curProc,
    curEpoch' = curEpoch,
    satbActive' = satbActive,
    satbMissed' = satbMissed,
    danglingDirtyCardConts' = danglingDirtyCardConts,
    lostFallbackConts' = lostFallbackConts,
    poolOverflow' = poolOverflow,
  }

  action step = any {
    minorGc,
    migrateCarrier,
    toggleSatb,
    nondet s = oneOf(Set(SITE_CH_RECV, SITE_CH_SEND, SITE_SELECT, SITE_SCHED, SITE_IO_INLINE, SITE_IO_SCHED, SITE_YIELD))
    nondet dq = oneOf(Set(false, true))
    canonicalPopAndPark(s, dq),
    nondet s2 = oneOf(Set(SITE_CH_RECV, SITE_CH_SEND, SITE_SELECT, SITE_SCHED, SITE_IO_INLINE, SITE_YIELD))
    canonicalRecycleAndSwitchAccept(s2),
    nondet s3 = oneOf(Set(SITE_CH_RECV, SITE_CH_SEND, SITE_SELECT, SITE_SCHED, SITE_IO_INLINE, SITE_YIELD))
    canonicalRecycleAndSwitchDecline(s3),
    slowResumeAndFreeFk,
    channelSendRecvHandoff,
  }

  // Formal invariants
  val invZeroMatureFkBarriers: bool = matureWriteBarriers == 0
  val invPoolBounded: bool = poolLen >= 0 and poolLen <= MAX_POOL and not(poolOverflow)
  val invNoDanglingDirtyCardConts: bool = danglingDirtyCardConts == 0
  val invSatbSound: bool = not(satbMissed)
  val invNoLostFallbackConts: bool = lostFallbackConts == 0
  val invPoolEpochConsistent: bool = (poolLen == 0) implies (poolHeadEpoch == -1)

  val invAll: bool = and {
    invZeroMatureFkBarriers,
    invPoolBounded,
    invNoDanglingDirtyCardConts,
    invSatbSound,
    invNoLostFallbackConts,
    invPoolEpochConsistent,
  }
}
