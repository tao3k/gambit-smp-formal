// Program P22 / Stage M70 / Phase C123 — Formal Specification
// Models:
//   (1) Lock-free single-select-waiter `sel-rxf` slot (`rx-waiters[2]`) across
//       2 bounded channels with 4-state atomic entry lifecycle
//       (0=REGISTERING, 1=PARKED, 2=CLAIMED, 3=EARLY_SIGNAL), Dekker seq_cst
//       ordering against `ch.tail` (pos + rx_wait + closed) and `ch.head`,
//       concurrent `fiber-channel-close!` drain, and locked `rx_wait` clear
//       with Dekker re-check of BOTH `rxf` and `sel-rxf`.
//   (2) Binary-tree steal-batch fan-out wakeup (`n >= 2` wakes up to 2 idle
//       carriers) + pre-eviction `dq` wakeup hint + reduced `pause-limit`
//       preserving zero-lost-wakeup quiescence under arbitrary interleaving.

module fiber_lockfree_select_and_steal_fanout_smp {
  // Two channels c0 (id=0) and c1 (id=1), plus one select consumer and two
  // concurrent senders / closers.
  //
  // Channel state per channel i in {0, 1}:
  //   tailPos[i]   : number of items pushed
  //   headPos[i]   : number of items popped
  //   closed[i]    : bool (bit 0 of tail)
  //   rxWait[i]    : bool (bit 1 of tail)
  //   selRxf[i]    : 0 (empty) or 1 (occupied by our select entry)
  //   rxf[i]       : bool (independent direct receiver slot occupying word 1)
  //   lockHeld[i]  : bool (ch.lock for slow-path rx_wait clear / fallback)
  //
  // Select entry state:
  //   selPhase     : 0=IDLE, 1=REG_C0, 2=REG_C1, 3=DEKKER_CHECK,
  //                  4=PARKED, 5=WOKEN, 6=ABORTED_ROLLBACK
  //   entryState   : 0=REGISTERING, 1=PARKED, 2=CLAIMED, 3=EARLY_SIGNAL
  //   wakeCount    : number of times fk was scheduled/woken (MUST be <= 1!)
  //   wokenByReady : bool (a sender or close committed visibility before/after park)
  //
  // Steal-fanout / parker state (2 carriers, 1 victim deque):
  //   dqItems      : items in carrier 0's local deque
  //   parkedMask   : number of parked carriers in {0, 1, 2}
  //   searching    : number of active searchers in {0, 1, 2}
  //   parkerSeq    : monotonic wakeup epoch

  var tailPos0: int
  var headPos0: int
  var closed0: bool
  var rxWait0: bool
  var selRxf0: bool

  var tailPos1: int
  var headPos1: int
  var closed1: bool
  var rxWait1: bool
  var selRxf1: bool

  var selPhase: int
  var entryState: int
  var wakeCount: int
  var hasArmedMask0: bool
  var hasArmedMask1: bool
  var pendingSendWake0: bool
  var pendingSendWake1: bool

  var dqItems: int
  var parkedWaiters: int
  var searching: int
  var parkerSeq: int
  var seenSeq: int
  var carrierAwakeWork: bool

  action init = all {
    tailPos0' = 0,
    headPos0' = 0,
    closed0' = false,
    rxWait0' = false,
    selRxf0' = false,
    tailPos1' = 0,
    headPos1' = 0,
    closed1' = false,
    rxWait1' = false,
    selRxf1' = false,
    selPhase' = 0,
    entryState' = 0,
    wakeCount' = 0,
    hasArmedMask0' = false,
    hasArmedMask1' = false,
    pendingSendWake0' = false,
    pendingSendWake1' = false,
    dqItems' = 0,
    parkedWaiters' = 0,
    searching' = 0,
    parkerSeq' = 0,
    seenSeq' = 0,
    carrierAwakeWork' = false,
  }

  pure def ch0Ready(t0: int, h0: int, cl0: bool): bool = cl0 or (t0 > h0)
  pure def ch1Ready(t1: int, h1: int, cl1: bool): bool = cl1 or (t1 > h1)

  // Consumer starts select-park (only when both channels initially observed empty/open)
  action selStartReg0 = all {
    selPhase == 0,
    not(selRxf0),
    // Lock-free CAS(selRxf0, false -> true) + seq_cst set rxWait0
    selRxf0' = true,
    rxWait0' = true,
    hasArmedMask0' = true,
    entryState' = 0,
    selPhase' = 1,
    tailPos0' = tailPos0, headPos0' = headPos0, closed0' = closed0,
    tailPos1' = tailPos1, headPos1' = headPos1, closed1' = closed1,
    rxWait1' = rxWait1, selRxf1' = selRxf1,
    wakeCount' = wakeCount, hasArmedMask1' = hasArmedMask1,
    pendingSendWake0' = pendingSendWake0, pendingSendWake1' = pendingSendWake1,
    dqItems' = dqItems, parkedWaiters' = parkedWaiters, searching' = searching,
    parkerSeq' = parkerSeq, seenSeq' = seenSeq, carrierAwakeWork' = carrierAwakeWork,
  }

  // Consumer checks ch0 readiness after reg0; if ready -> abort, else register ch1
  action selCheck0AndReg1 = all {
    selPhase == 1,
    if (ch0Ready(tailPos0, headPos0, closed0)) all {
      // Abort prefix: set state=3 (if not already 2) and rollback selRxf0
      entryState' = 3,
      selRxf0' = false,
      hasArmedMask0' = false,
      selPhase' = 6,
      rxWait1' = rxWait1, selRxf1' = selRxf1, hasArmedMask1' = hasArmedMask1,
    } else all {
      not(selRxf1),
      selRxf1' = true,
      rxWait1' = true,
      hasArmedMask1' = true,
      selPhase' = 2,
      entryState' = entryState,
      selRxf0' = selRxf0, hasArmedMask0' = hasArmedMask0,
    },
    tailPos0' = tailPos0, headPos0' = headPos0, closed0' = closed0, rxWait0' = rxWait0,
    tailPos1' = tailPos1, headPos1' = headPos1, closed1' = closed1,
    wakeCount' = wakeCount,
    pendingSendWake0' = pendingSendWake0, pendingSendWake1' = pendingSendWake1,
    dqItems' = dqItems, parkedWaiters' = parkedWaiters, searching' = searching,
    parkerSeq' = parkerSeq, seenSeq' = seenSeq, carrierAwakeWork' = carrierAwakeWork,
  }

  // Consumer Dekker re-check across c0 and c1, then CAS(entryState, 0 -> 1)
  action selDekkerAndCommitPark = all {
    selPhase == 2,
    if (ch0Ready(tailPos0, headPos0, closed0) or ch1Ready(tailPos1, headPos1, closed1) or entryState != 0) all {
      // Abort cleanly: CAS/store EARLY_SIGNAL(3) and clear fast-mask slots
      entryState' = if (entryState == 0) 3 else entryState,
      selRxf0' = false,
      selRxf1' = false,
      hasArmedMask0' = false,
      hasArmedMask1' = false,
      selPhase' = 6,
    } else all {
      // Atomic CAS(entryState, 0 -> 1) commits PARKED
      entryState' = 1,
      selPhase' = 4,
      selRxf0' = selRxf0, selRxf1' = selRxf1,
      hasArmedMask0' = hasArmedMask0, hasArmedMask1' = hasArmedMask1,
    },
    tailPos0' = tailPos0, headPos0' = headPos0, closed0' = closed0, rxWait0' = rxWait0,
    tailPos1' = tailPos1, headPos1' = headPos1, closed1' = closed1, rxWait1' = rxWait1,
    wakeCount' = wakeCount,
    pendingSendWake0' = pendingSendWake0, pendingSendWake1' = pendingSendWake1,
    dqItems' = dqItems, parkedWaiters' = parkedWaiters, searching' = searching,
    parkerSeq' = parkerSeq, seenSeq' = seenSeq, carrierAwakeWork' = carrierAwakeWork,
  }

  // Sender pushes item on ch0 (atomic release on tailPos0) and reads rxWait0
  action sendCh0 = all {
    not(closed0),
    tailPos0 < 4,
    tailPos0' = tailPos0 + 1,
    // If rxWait0 was set at push time, sender MUST check selRxf0
    pendingSendWake0' = (pendingSendWake0 or rxWait0),
    headPos0' = headPos0, closed0' = closed0, rxWait0' = rxWait0, selRxf0' = selRxf0,
    tailPos1' = tailPos1, headPos1' = headPos1, closed1' = closed1, rxWait1' = rxWait1, selRxf1' = selRxf1,
    selPhase' = selPhase, entryState' = entryState, wakeCount' = wakeCount,
    hasArmedMask0' = hasArmedMask0, hasArmedMask1' = hasArmedMask1,
    pendingSendWake1' = pendingSendWake1,
    dqItems' = dqItems, parkedWaiters' = parkedWaiters, searching' = searching,
    parkerSeq' = parkerSeq, seenSeq' = seenSeq, carrierAwakeWork' = carrierAwakeWork,
  }

  // Sender pushes item on ch1
  action sendCh1 = all {
    not(closed1),
    tailPos1 < 4,
    tailPos1' = tailPos1 + 1,
    pendingSendWake1' = (pendingSendWake1 or rxWait1),
    tailPos0' = tailPos0, headPos0' = headPos0, closed0' = closed0, rxWait0' = rxWait0, selRxf0' = selRxf0,
    headPos1' = headPos1, closed1' = closed1, rxWait1' = rxWait1, selRxf1' = selRxf1,
    selPhase' = selPhase, entryState' = entryState, wakeCount' = wakeCount,
    hasArmedMask0' = hasArmedMask0, hasArmedMask1' = hasArmedMask1,
    pendingSendWake0' = pendingSendWake0,
    dqItems' = dqItems, parkedWaiters' = parkedWaiters, searching' = searching,
    parkerSeq' = parkerSeq, seenSeq' = seenSeq, carrierAwakeWork' = carrierAwakeWork,
  }

  // Sender/close claims selRxf0 atomically and transitions entryState (0->3 or 1->2)
  action wakeSelCh0 = all {
    pendingSendWake0,
    pendingSendWake0' = false,
    if (selRxf0) all {
      selRxf0' = false,
      if (entryState == 1) all {
        entryState' = 2,
        wakeCount' = wakeCount + 1,
        selPhase' = 5,
      } else if (entryState == 0) all {
        entryState' = 3,
        wakeCount' = wakeCount,
        selPhase' = selPhase,
      } else all {
        entryState' = entryState,
        wakeCount' = wakeCount,
        selPhase' = selPhase,
      },
    } else all {
      selRxf0' = selRxf0,
      entryState' = entryState,
      wakeCount' = wakeCount,
      selPhase' = selPhase,
    },
    tailPos0' = tailPos0, headPos0' = headPos0, closed0' = closed0, rxWait0' = rxWait0,
    tailPos1' = tailPos1, headPos1' = headPos1, closed1' = closed1, rxWait1' = rxWait1, selRxf1' = selRxf1,
    hasArmedMask0' = hasArmedMask0, hasArmedMask1' = hasArmedMask1,
    pendingSendWake1' = pendingSendWake1,
    dqItems' = dqItems, parkedWaiters' = parkedWaiters, searching' = searching,
    parkerSeq' = parkerSeq, seenSeq' = seenSeq, carrierAwakeWork' = carrierAwakeWork,
  }

  // Sender/close claims selRxf1 atomically and transitions entryState (0->3 or 1->2)
  action wakeSelCh1 = all {
    pendingSendWake1,
    pendingSendWake1' = false,
    if (selRxf1) all {
      selRxf1' = false,
      if (entryState == 1) all {
        entryState' = 2,
        wakeCount' = wakeCount + 1,
        selPhase' = 5,
      } else if (entryState == 0) all {
        entryState' = 3,
        wakeCount' = wakeCount,
        selPhase' = selPhase,
      } else all {
        entryState' = entryState,
        wakeCount' = wakeCount,
        selPhase' = selPhase,
      },
    } else all {
      selRxf1' = selRxf1,
      entryState' = entryState,
      wakeCount' = wakeCount,
      selPhase' = selPhase,
    },
    tailPos0' = tailPos0, headPos0' = headPos0, closed0' = closed0, rxWait0' = rxWait0, selRxf0' = selRxf0,
    tailPos1' = tailPos1, headPos1' = headPos1, closed1' = closed1, rxWait1' = rxWait1,
    hasArmedMask0' = hasArmedMask0, hasArmedMask1' = hasArmedMask1,
    pendingSendWake0' = pendingSendWake0,
    dqItems' = dqItems, parkedWaiters' = parkedWaiters, searching' = searching,
    parkerSeq' = parkerSeq, seenSeq' = seenSeq, carrierAwakeWork' = carrierAwakeWork,
  }

  // Close ch0: seals closed0=true with seq_cst and triggers selRxf0 drain
  action closeCh0 = all {
    not(closed0),
    closed0' = true,
    pendingSendWake0' = true,
    tailPos0' = tailPos0, headPos0' = headPos0, rxWait0' = rxWait0, selRxf0' = selRxf0,
    tailPos1' = tailPos1, headPos1' = headPos1, closed1' = closed1, rxWait1' = rxWait1, selRxf1' = selRxf1,
    selPhase' = selPhase, entryState' = entryState, wakeCount' = wakeCount,
    hasArmedMask0' = hasArmedMask0, hasArmedMask1' = hasArmedMask1,
    pendingSendWake1' = pendingSendWake1,
    dqItems' = dqItems, parkedWaiters' = parkedWaiters, searching' = searching,
    parkerSeq' = parkerSeq, seenSeq' = seenSeq, carrierAwakeWork' = carrierAwakeWork,
  }

  // Locked rx_wait clear on ch0 with Dekker re-check of selRxf0
  action clearRxWait0Dekker = all {
    rxWait0,
    not(selRxf0),
    // Clear rxWait0 only when selRxf0 is empty; re-check happens atomically here
    rxWait0' = selRxf0,
    tailPos0' = tailPos0, headPos0' = headPos0, closed0' = closed0, selRxf0' = selRxf0,
    tailPos1' = tailPos1, headPos1' = headPos1, closed1' = closed1, rxWait1' = rxWait1, selRxf1' = selRxf1,
    selPhase' = selPhase, entryState' = entryState, wakeCount' = wakeCount,
    hasArmedMask0' = hasArmedMask0, hasArmedMask1' = hasArmedMask1,
    pendingSendWake0' = pendingSendWake0, pendingSendWake1' = pendingSendWake1,
    dqItems' = dqItems, parkedWaiters' = parkedWaiters, searching' = searching,
    parkerSeq' = parkerSeq, seenSeq' = seenSeq, carrierAwakeWork' = carrierAwakeWork,
  }

  // Consumer woken (phase 5): unregisters remaining fast-mask slots lock-free
  action consumerUnregAfterWake = all {
    selPhase == 5,
    selRxf0' = false,
    selRxf1' = false,
    hasArmedMask0' = false,
    hasArmedMask1' = false,
    selPhase' = 6,
    tailPos0' = tailPos0, headPos0' = headPos0, closed0' = closed0, rxWait0' = rxWait0,
    tailPos1' = tailPos1, headPos1' = headPos1, closed1' = closed1, rxWait1' = rxWait1,
    entryState' = entryState, wakeCount' = wakeCount,
    pendingSendWake0' = pendingSendWake0, pendingSendWake1' = pendingSendWake1,
    dqItems' = dqItems, parkedWaiters' = parkedWaiters, searching' = searching,
    parkerSeq' = parkerSeq, seenSeq' = seenSeq, carrierAwakeWork' = carrierAwakeWork,
  }

  // Steal-fanout & parker protocol: carrier publishes work to dq and wakes peers
  action publishDqAndWake = all {
    dqItems < 4,
    dqItems' = dqItems + 1,
    if (searching == 0 and parkedWaiters > 0) all {
      parkerSeq' = parkerSeq + 1,
      // Binary-tree wake: up to 2 waiters if dqItems >= 1
      parkedWaiters' = if (dqItems >= 1 and parkedWaiters >= 2) parkedWaiters - 2 else parkedWaiters - 1,
      carrierAwakeWork' = true,
    } else all {
      parkerSeq' = parkerSeq,
      parkedWaiters' = parkedWaiters,
      carrierAwakeWork' = true,
    },
    searching' = searching, seenSeq' = seenSeq,
    tailPos0' = tailPos0, headPos0' = headPos0, closed0' = closed0, rxWait0' = rxWait0, selRxf0' = selRxf0,
    tailPos1' = tailPos1, headPos1' = headPos1, closed1' = closed1, rxWait1' = rxWait1, selRxf1' = selRxf1,
    selPhase' = selPhase, entryState' = entryState, wakeCount' = wakeCount,
    hasArmedMask0' = hasArmedMask0, hasArmedMask1' = hasArmedMask1,
    pendingSendWake0' = pendingSendWake0, pendingSendWake1' = pendingSendWake1,
  }

  // Idle carrier executes Dekker park (waiters++, seq_cst re-check dqItems==0)
  action idleCarrierPark = all {
    parkedWaiters < 2,
    dqItems == 0,
    parkedWaiters' = parkedWaiters + 1,
    seenSeq' = parkerSeq,
    carrierAwakeWork' = false,
    dqItems' = dqItems, searching' = searching, parkerSeq' = parkerSeq,
    tailPos0' = tailPos0, headPos0' = headPos0, closed0' = closed0, rxWait0' = rxWait0, selRxf0' = selRxf0,
    tailPos1' = tailPos1, headPos1' = headPos1, closed1' = closed1, rxWait1' = rxWait1, selRxf1' = selRxf1,
    selPhase' = selPhase, entryState' = entryState, wakeCount' = wakeCount,
    hasArmedMask0' = hasArmedMask0, hasArmedMask1' = hasArmedMask1,
    pendingSendWake0' = pendingSendWake0, pendingSendWake1' = pendingSendWake1,
  }

  // Thief steals from dq
  action stealDq = all {
    dqItems > 0,
    dqItems' = dqItems - 1,
    carrierAwakeWork' = true,
    parkedWaiters' = parkedWaiters, searching' = searching, parkerSeq' = parkerSeq, seenSeq' = seenSeq,
    tailPos0' = tailPos0, headPos0' = headPos0, closed0' = closed0, rxWait0' = rxWait0, selRxf0' = selRxf0,
    tailPos1' = tailPos1, headPos1' = headPos1, closed1' = closed1, rxWait1' = rxWait1, selRxf1' = selRxf1,
    selPhase' = selPhase, entryState' = entryState, wakeCount' = wakeCount,
    hasArmedMask0' = hasArmedMask0, hasArmedMask1' = hasArmedMask1,
    pendingSendWake0' = pendingSendWake0, pendingSendWake1' = pendingSendWake1,
  }

  action step = any {
    selStartReg0,
    selCheck0AndReg1,
    selDekkerAndCommitPark,
    sendCh0,
    sendCh1,
    wakeSelCh0,
    wakeSelCh1,
    closeCh0,
    clearRxWait0Dekker,
    consumerUnregAfterWake,
    publishDqAndWake,
    idleCarrierPark,
    stealDq,
  }

  // INV-1: At-most-once resumption — fk is NEVER woken more than once across channels!
  val invAtMostOnceWake: bool = wakeCount <= 1

  // INV-2: Zero lost wakeup on ch0/ch1 — if consumer is PARKED (phase=4, state=1)
  // and either channel is ready or closed, then either a sender wakeup is still
  // in flight (pendingSendWake0/1) OR selRxf is still armed with rxWait set!
  val invNoLostSelectWakeup: bool =
    (selPhase == 4 and entryState == 1 and ch0Ready(tailPos0, headPos0, closed0))
      implies (pendingSendWake0 or (selRxf0 and rxWait0))

  val invNoLostSelectWakeup1: bool =
    (selPhase == 4 and entryState == 1 and ch1Ready(tailPos1, headPos1, closed1))
      implies (pendingSendWake1 or (selRxf1 and rxWait1))

  // INV-3: rxWait bit integrity — whenever selRxf is armed, rxWait bit MUST be set
  val invRxWaitBitSound: bool =
    (selRxf0 implies rxWait0) and (selRxf1 implies rxWait1)

  // INV-4: Clean teardown — after consumer finishes abort/unreg (phase 6), no dangling selRxf slots
  val invCleanUnreg: bool =
    (selPhase == 6) implies (not(selRxf0) and not(selRxf1))

  // INV-5: Zero lost carrier wakeup — if dq has work and all 2 carriers were parked,
  // parkerSeq must have advanced past seenSeq OR a carrier was already woken
  val invNoLostCarrierWake: bool =
    (dqItems > 0 and parkedWaiters == 2) implies (parkerSeq > seenSeq or carrierAwakeWork)

  val invAll: bool =
    invAtMostOnceWake and
    invNoLostSelectWakeup and
    invNoLostSelectWakeup1 and
    invRxWaitBitSound and
    invCleanUnreg and
    invNoLostCarrierWake
}
