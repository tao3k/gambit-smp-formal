// -*- mode: Bluespec; -*-
// Program P58 (Stage M106 / Phase C159):
// Formal SMP model for the two composed sched-k fast-path pillars:
//   Pillar 1: Lock-free rx-fast Dekker channel recv park on sched-k with exact
//             3-way ABA-free exchange cancel (self-reclaim vs ABA peer wake vs
//             already-claimed) and zero-graft empty dispatch.
//   Pillar 2: Fused empty-queue I/O edge park on sched-k with sticky-victim
//             direct 1-task %fiber-k steal (unconditional sleeper-only cascade
//             wake, 0 searching-counter RMW) strictly BEFORE home-shard
//             kevent(0) harvest, WHALF wake, zero-hop direct jump, and
//             %worker-dispatch(0) fallback when home shard is empty/busy.

module fiber_p58_sched_fastpark_ioharvest_smp {
  // === Pillar 1: Bounded Channel Lock-Free rx-fast on sched-k (2 receivers + 1 sender) ===
  var chHead: int
  var chTail: int
  var chRxWaitBit: bool
  var chRxf: int          // 0 = empty, 1 = r1, 2 = r2
  var r1State: int        // 0=IDLE, 1=CAS_INSTALLED, 3=CANCEL_EXCHANGE, 4=PARKED, 5=RESUMED_VAL, 6=RESUMED_RETRY
  var r2State: int
  var r1Wakes: int
  var r2Wakes: int
  var r1Reclaimed: bool
  var r2Reclaimed: bool
  var sState: int
  var chClosed: bool

  // === Pillar 2: Fused Empty-Queue I/O sched-k Steal + Home-Shard Harvest ===
  var ioParked: bool
  var ioPeerDqLen: int     // 0 = empty, 1 = small fk (<=12), 2 = large batch (>12)
  var ioGlobalPending: int
  var ioTicksMod16: int
  var ioCaller0Done: bool
  var ioKeventReady: int   // 0..4 ready events on home shard
  var ioSlowEvents: int    // 0..1 events requiring slow fallback
  var ioStolenDirect: bool
  var ioCascadeWake: bool
  var ioHarvested: bool
  var ioDeferredDispatch0: bool
  var ioDirectJump: bool
  var ioSlowDispatched: bool
  var ioWakeCount: int
  var ioViolationStealOrder: bool
  var ioViolationSlowDrop: bool

  action init = all {
    chHead' = 0,
    chTail' = 0,
    chRxWaitBit' = false,
    chRxf' = 0,
    r1State' = 0,
    r2State' = 0,
    r1Wakes' = 0,
    r2Wakes' = 0,
    r1Reclaimed' = false,
    r2Reclaimed' = false,
    sState' = 0,
    chClosed' = false,

    ioParked' = false,
    ioPeerDqLen' = 0,
    ioGlobalPending' = 0,
    ioTicksMod16' = 0,
    ioCaller0Done' = false,
    ioKeventReady' = 0,
    ioSlowEvents' = 0,
    ioStolenDirect' = false,
    ioCascadeWake' = false,
    ioHarvested' = false,
    ioDeferredDispatch0' = false,
    ioDirectJump' = false,
    ioSlowDispatched' = false,
    ioWakeCount' = 0,
    ioViolationStealOrder' = false,
    ioViolationSlowDrop' = false,
  }

  action r1Install = all {
    r1State == 0, chRxf == 0, chTail == chHead, not(chClosed),
    chRxf' = 1, r1State' = 1,
    chHead' = chHead, chTail' = chTail, chRxWaitBit' = chRxWaitBit,
    r2State' = r2State, r1Wakes' = r1Wakes, r2Wakes' = r2Wakes,
    r1Reclaimed' = r1Reclaimed, r2Reclaimed' = r2Reclaimed, sState' = sState, chClosed' = chClosed,
    ioParked' = ioParked, ioPeerDqLen' = ioPeerDqLen, ioGlobalPending' = ioGlobalPending,
    ioTicksMod16' = ioTicksMod16, ioCaller0Done' = ioCaller0Done,
    ioKeventReady' = ioKeventReady, ioSlowEvents' = ioSlowEvents,
    ioStolenDirect' = ioStolenDirect, ioCascadeWake' = ioCascadeWake,
    ioHarvested' = ioHarvested, ioDeferredDispatch0' = ioDeferredDispatch0,
    ioDirectJump' = ioDirectJump, ioSlowDispatched' = ioSlowDispatched,
    ioWakeCount' = ioWakeCount, ioViolationStealOrder' = ioViolationStealOrder,
    ioViolationSlowDrop' = ioViolationSlowDrop,
  }

  action r1Dekker = all {
    r1State == 1,
    chRxWaitBit' = true,
    if (not(chClosed) and chTail == chHead) { r1State' = 4 } else { r1State' = 3 },
    chHead' = chHead, chTail' = chTail, chRxf' = chRxf,
    r2State' = r2State, r1Wakes' = r1Wakes, r2Wakes' = r2Wakes,
    r1Reclaimed' = r1Reclaimed, r2Reclaimed' = r2Reclaimed, sState' = sState, chClosed' = chClosed,
    ioParked' = ioParked, ioPeerDqLen' = ioPeerDqLen, ioGlobalPending' = ioGlobalPending,
    ioTicksMod16' = ioTicksMod16, ioCaller0Done' = ioCaller0Done,
    ioKeventReady' = ioKeventReady, ioSlowEvents' = ioSlowEvents,
    ioStolenDirect' = ioStolenDirect, ioCascadeWake' = ioCascadeWake,
    ioHarvested' = ioHarvested, ioDeferredDispatch0' = ioDeferredDispatch0,
    ioDirectJump' = ioDirectJump, ioSlowDispatched' = ioSlowDispatched,
    ioWakeCount' = ioWakeCount, ioViolationStealOrder' = ioViolationStealOrder,
    ioViolationSlowDrop' = ioViolationSlowDrop,
  }

  action r1CancelExchange = all {
    r1State == 3,
    chRxf' = 0,
    if (chRxf == 1) {
      all { r1State' = 6, r1Wakes' = r1Wakes + 1, r1Reclaimed' = true, r2State' = r2State, r2Wakes' = r2Wakes }
    } else if (chRxf == 2) {
      all { r1State' = 4, r1Wakes' = r1Wakes, r1Reclaimed' = r1Reclaimed, r2State' = 6, r2Wakes' = r2Wakes + 1 }
    } else {
      all { r1State' = 4, r1Wakes' = r1Wakes, r1Reclaimed' = r1Reclaimed, r2State' = r2State, r2Wakes' = r2Wakes }
    },
    chHead' = chHead, chTail' = chTail, chRxWaitBit' = chRxWaitBit,
    r2Reclaimed' = r2Reclaimed, sState' = sState, chClosed' = chClosed,
    ioParked' = ioParked, ioPeerDqLen' = ioPeerDqLen, ioGlobalPending' = ioGlobalPending,
    ioTicksMod16' = ioTicksMod16, ioCaller0Done' = ioCaller0Done,
    ioKeventReady' = ioKeventReady, ioSlowEvents' = ioSlowEvents,
    ioStolenDirect' = ioStolenDirect, ioCascadeWake' = ioCascadeWake,
    ioHarvested' = ioHarvested, ioDeferredDispatch0' = ioDeferredDispatch0,
    ioDirectJump' = ioDirectJump, ioSlowDispatched' = ioSlowDispatched,
    ioWakeCount' = ioWakeCount, ioViolationStealOrder' = ioViolationStealOrder,
    ioViolationSlowDrop' = ioViolationSlowDrop,
  }

  action r2Install = all {
    r2State == 0, chRxf == 0, chTail == chHead, not(chClosed),
    chRxf' = 2, r2State' = 4, chRxWaitBit' = true,
    chHead' = chHead, chTail' = chTail,
    r1State' = r1State, r1Wakes' = r1Wakes, r2Wakes' = r2Wakes,
    r1Reclaimed' = r1Reclaimed, r2Reclaimed' = r2Reclaimed, sState' = sState, chClosed' = chClosed,
    ioParked' = ioParked, ioPeerDqLen' = ioPeerDqLen, ioGlobalPending' = ioGlobalPending,
    ioTicksMod16' = ioTicksMod16, ioCaller0Done' = ioCaller0Done,
    ioKeventReady' = ioKeventReady, ioSlowEvents' = ioSlowEvents,
    ioStolenDirect' = ioStolenDirect, ioCascadeWake' = ioCascadeWake,
    ioHarvested' = ioHarvested, ioDeferredDispatch0' = ioDeferredDispatch0,
    ioDirectJump' = ioDirectJump, ioSlowDispatched' = ioSlowDispatched,
    ioWakeCount' = ioWakeCount, ioViolationStealOrder' = ioViolationStealOrder,
    ioViolationSlowDrop' = ioViolationSlowDrop,
  }

  action senderSend = all {
    sState == 0, not(chClosed),
    if (chRxWaitBit and chRxf != 0 and chTail == chHead) {
      all {
        chRxf' = 0, chTail' = chTail, sState' = 1,
        if (chRxf == 1) {
          all { r1State' = 5, r1Wakes' = r1Wakes + 1, r2State' = r2State, r2Wakes' = r2Wakes }
        } else {
          all { r2State' = 5, r2Wakes' = r2Wakes + 1, r1State' = r1State, r1Wakes' = r1Wakes }
        }
      }
    } else {
      all {
        chTail' = chTail + 1, sState' = 1,
        if (chRxWaitBit and chRxf != 0) {
          all {
            chRxf' = 0,
            if (chRxf == 1) {
              all { r1State' = 6, r1Wakes' = r1Wakes + 1, r2State' = r2State, r2Wakes' = r2Wakes }
            } else {
              all { r2State' = 6, r2Wakes' = r2Wakes + 1, r1State' = r1State, r1Wakes' = r1Wakes }
            }
          }
        } else {
          all { chRxf' = chRxf, r1State' = r1State, r2State' = r2State, r1Wakes' = r1Wakes, r2Wakes' = r2Wakes }
        }
      }
    },
    chHead' = chHead, chRxWaitBit' = chRxWaitBit,
    r1Reclaimed' = r1Reclaimed, r2Reclaimed' = r2Reclaimed, chClosed' = chClosed,
    ioParked' = ioParked, ioPeerDqLen' = ioPeerDqLen, ioGlobalPending' = ioGlobalPending,
    ioTicksMod16' = ioTicksMod16, ioCaller0Done' = ioCaller0Done,
    ioKeventReady' = ioKeventReady, ioSlowEvents' = ioSlowEvents,
    ioStolenDirect' = ioStolenDirect, ioCascadeWake' = ioCascadeWake,
    ioHarvested' = ioHarvested, ioDeferredDispatch0' = ioDeferredDispatch0,
    ioDirectJump' = ioDirectJump, ioSlowDispatched' = ioSlowDispatched,
    ioWakeCount' = ioWakeCount, ioViolationStealOrder' = ioViolationStealOrder,
    ioViolationSlowDrop' = ioViolationSlowDrop,
  }

  action ioSetup(peerLen: int, globPend: int, tmod: int, c0Done: bool, kready: int, kslow: int): bool = all {
    not(ioParked),
    ioParked' = true,
    ioPeerDqLen' = peerLen,
    ioGlobalPending' = globPend,
    ioTicksMod16' = tmod,
    ioCaller0Done' = c0Done,
    ioKeventReady' = kready,
    ioSlowEvents' = kslow,
    ioStolenDirect' = false,
    ioCascadeWake' = false,
    ioHarvested' = false,
    ioDeferredDispatch0' = false,
    ioDirectJump' = false,
    ioSlowDispatched' = false,
    ioWakeCount' = 0,
    ioViolationStealOrder' = false,
    ioViolationSlowDrop' = false,
    chHead' = chHead, chTail' = chTail, chRxWaitBit' = chRxWaitBit, chRxf' = chRxf,
    r1State' = r1State, r2State' = r2State, r1Wakes' = r1Wakes, r2Wakes' = r2Wakes,
    r1Reclaimed' = r1Reclaimed, r2Reclaimed' = r2Reclaimed, sState' = sState, chClosed' = chClosed,
  }

  action ioSchedStep = all {
    ioParked, not(ioHarvested), not(ioStolenDirect), not(ioDeferredDispatch0),
    if (ioTicksMod16 == 15 or ioCaller0Done or ioGlobalPending > 0) {
      all {
        ioDeferredDispatch0' = true, ioStolenDirect' = false, ioCascadeWake' = false,
        ioHarvested' = false, ioDirectJump' = false, ioSlowDispatched' = false,
        ioWakeCount' = 0, ioViolationStealOrder' = false, ioViolationSlowDrop' = false,
      }
    } else if (ioPeerDqLen == 1) {
      // Sticky-victim direct 1-task %fiber-k steal with unconditional sleeper-only cascade wake
      all {
        ioStolenDirect' = true, ioCascadeWake' = true, ioDirectJump' = true,
        ioHarvested' = false, ioDeferredDispatch0' = false, ioSlowDispatched' = false,
        ioWakeCount' = 1, ioViolationStealOrder' = false, ioViolationSlowDrop' = false,
      }
    } else if (ioPeerDqLen > 1) {
      // Large batch (>12): defer to %worker-dispatch(0) for half-deque batch steal
      all {
        ioDeferredDispatch0' = true, ioStolenDirect' = false, ioCascadeWake' = false,
        ioHarvested' = false, ioDirectJump' = false, ioSlowDispatched' = false,
        ioWakeCount' = 0, ioViolationStealOrder' = false, ioViolationSlowDrop' = false,
      }
    } else {
      // All peer deques empty: home-shard non-blocking kevent(0) harvest
      all {
        ioHarvested' = true, ioStolenDirect' = false, ioCascadeWake' = false,
        ioViolationStealOrder' = (ioPeerDqLen > 0 or ioGlobalPending > 0 or ioTicksMod16 == 15 or ioCaller0Done),
        if (ioKeventReady > 0) {
          if (ioSlowEvents > 0) {
            all {
              ioDirectJump' = false, ioSlowDispatched' = true, ioDeferredDispatch0' = false,
              ioWakeCount' = if (ioKeventReady > 1) ioKeventReady / 2 else 0,
              ioViolationSlowDrop' = false,
            }
          } else {
            all {
              ioDirectJump' = true, ioSlowDispatched' = false, ioDeferredDispatch0' = false,
              ioWakeCount' = if (ioKeventReady > 1) ioKeventReady / 2 else 0,
              ioViolationSlowDrop' = false,
            }
          }
        } else {
          // Home shard empty/busy -> defer to %worker-dispatch(0) for full sibling-shard poll-mode=2
          all {
            ioDirectJump' = false, ioSlowDispatched' = false, ioDeferredDispatch0' = true,
            ioWakeCount' = 0, ioViolationSlowDrop' = false,
          }
        }
      }
    },
    ioParked' = ioParked, ioPeerDqLen' = ioPeerDqLen, ioGlobalPending' = ioGlobalPending,
    ioTicksMod16' = ioTicksMod16, ioCaller0Done' = ioCaller0Done,
    ioKeventReady' = ioKeventReady, ioSlowEvents' = ioSlowEvents,
    chHead' = chHead, chTail' = chTail, chRxWaitBit' = chRxWaitBit, chRxf' = chRxf,
    r1State' = r1State, r2State' = r2State, r1Wakes' = r1Wakes, r2Wakes' = r2Wakes,
    r1Reclaimed' = r1Reclaimed, r2Reclaimed' = r2Reclaimed, sState' = sState, chClosed' = chClosed,
  }

  action step = any {
    r1Install, r1Dekker, r1CancelExchange, r2Install, senderSend,
    nondet pl = oneOf(Set(0, 1, 2))
    nondet gp = oneOf(Set(0, 1))
    nondet tm = oneOf(Set(0, 14, 15))
    nondet cd = oneOf(Set(false, true))
    nondet kr = oneOf(Set(0, 1, 2, 4))
    nondet ks = oneOf(Set(0, 1))
    ioSetup(pl, gp, tm, cd, kr, ks),
    ioSchedStep,
  }

  val inv_p1_no_double_wake = r1Wakes <= 1 and r2Wakes <= 1
  val inv_p1_reclaim_exclusive =
    (r1Reclaimed implies r1State == 6 and r1Wakes == 1) and
    (r2Reclaimed implies r2State == 6 and r2Wakes == 1)
  val inv_p1_no_lost_wakeup =
    not(sState == 1 and r1State == 4 and r1Wakes == 0 and chTail > chHead and chRxf == 1)
  val inv_p2_steal_before_iopoll = not(ioViolationStealOrder) and
    (ioHarvested implies (ioPeerDqLen == 0 and ioGlobalPending == 0 and ioTicksMod16 != 15 and not(ioCaller0Done)))
  val inv_p2_cascade_and_whalf = not(ioViolationSlowDrop) and
    (ioStolenDirect implies (ioCascadeWake and ioDirectJump and ioPeerDqLen == 1)) and
    ((ioHarvested and ioKeventReady > 0 and ioSlowEvents > 0) implies (ioSlowDispatched and not(ioDirectJump))) and
    ((ioHarvested and ioKeventReady == 0) implies ioDeferredDispatch0) and
    (ioHarvested implies ioWakeCount <= ioKeventReady / 2)

  val inv = inv_p1_no_double_wake and inv_p1_reclaim_exclusive and inv_p1_no_lost_wakeup and
            inv_p2_steal_before_iopoll and inv_p2_cascade_and_whalf
}
