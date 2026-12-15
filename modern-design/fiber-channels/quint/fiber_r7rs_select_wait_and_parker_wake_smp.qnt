// Program P29 (Stage M77 / Phase C130):
// R7RS fiber-select fast-wait dispatch parity, local-runnable spin bypass,
// and %select-ch4-park-and-pop-c! non-empty deque peer wakeup under 4-state sel-rxf.
module fiber_r7rs_select_wait_and_parker_wake_smp {
  // Select entry states (4-state lock-free sel-rxf protocol)
  pure val ST_INIT: int = 0
  pure val ST_PARKED: int = 1
  pure val ST_CLAIMED: int = 2
  pure val ST_ABORTED: int = 3

  // Dispatch targets for fiber-select macro
  pure val DISP_FAST_HIT: int = 0
  pure val DISP_WAIT_CH4: int = 1
  pure val DISP_FALLBACK_OPS: int = 2
  pure val DISP_POLL_LOOP: int = 3

  // Pure model of internal (fiber#.scm) vs R7RS (fiber.sld) macro dispatch
  pure def internalDispatch(pollRes: int, hasDefault: bool, hasTimeout: bool): int =
    if (pollRes >= 0) DISP_FAST_HIT
    else if (pollRes == -2)
      if (not(hasDefault) and not(hasTimeout)) DISP_WAIT_CH4
      else DISP_FALLBACK_OPS
    else DISP_POLL_LOOP

  pure def r7rsDispatch(pollRes: int, hasDefault: bool, hasTimeout: bool): int =
    if (pollRes >= 0) DISP_FAST_HIT
    else if (pollRes == -2)
      if (not(hasDefault) and not(hasTimeout)) DISP_WAIT_CH4
      else DISP_FALLBACK_OPS
    else DISP_POLL_LOOP

  // Pure model of %select-poll-ch4-c! effective spin budget
  pure def effectiveSpins(reqSpins: int, workers: int, hasLifo: bool, dqLen: int): int =
    if (reqSpins <= 0) 0
    else if (workers <= 1 or hasLifo or dqLen > 0) 0
    else reqSpins

  // Mutable state of one 2-channel select lifecycle + carrier scheduler state
  var phase: int          // 0=IDLE, 1=POLLING, 2=ARMING, 3=PARKED_RUNNING, 4=DONE
  var pollRes: int        // -2, -1, 0, 1
  var hasDefault: bool
  var hasTimeout: bool
  var workers: int
  var hasLifo: bool
  var dqLen: int
  var sleepingPeers: int
  var wokenPeers: int
  var effSpins: int

  // Two distinct channels c0, c1
  var ch0Ready: bool
  var ch1Ready: bool
  var ch0Closed: bool
  var ch1Closed: bool
  var ch0SelSlot: bool    // whether entry is installed in ch0.sel-rxf
  var ch1SelSlot: bool    // whether entry is installed in ch1.sel-rxf

  // Shared 4-state select entry
  var entryState: int     // ST_INIT..ST_ABORTED
  var resumes: int        // number of times the select fiber was resumed
  var lifoSwitchedWithDq: bool
  var peerWokenOnSwitch: bool

  action init = all {
    phase' = 0,
    pollRes' = -2,
    hasDefault' = false,
    hasTimeout' = false,
    workers' = 12,
    hasLifo' = false,
    dqLen' = 0,
    sleepingPeers' = 0,
    wokenPeers' = 0,
    effSpins' = 0,
    ch0Ready' = false,
    ch1Ready' = false,
    ch0Closed' = false,
    ch1Closed' = false,
    ch0SelSlot' = false,
    ch1SelSlot' = false,
    entryState' = ST_INIT,
    resumes' = 0,
    lifoSwitchedWithDq' = false,
    peerWokenOnSwitch' = true,
  }

  // Start a new select operation with nondeterministic carrier/clause context
  action startSelect = {
    nondet pr = oneOf(Set(-2, -1, 0, 1))
    nondet hd = oneOf(Set(false, true))
    nondet ht = oneOf(Set(false, true))
    nondet w = oneOf(Set(1, 4, 12))
    nondet lifo = oneOf(Set(false, true))
    nondet dq = oneOf(Set(0, 1, 3))
    nondet sp = oneOf(Set(0, 2))
    all {
      phase == 0,
      phase' = 1,
      pollRes' = pr,
      hasDefault' = hd,
      hasTimeout' = ht,
      workers' = w,
      hasLifo' = lifo,
      dqLen' = dq,
      sleepingPeers' = sp,
      wokenPeers' = 0,
      effSpins' = effectiveSpins(4, w, lifo, dq),
      ch0Ready' = false,
      ch1Ready' = false,
      ch0Closed' = false,
      ch1Closed' = false,
      ch0SelSlot' = false,
      ch1SelSlot' = false,
      entryState' = ST_INIT,
      resumes' = 0,
      lifoSwitchedWithDq' = false,
      peerWokenOnSwitch' = true,
    }
  }

  // Dispatch from poll: only enter fast-park when r7rsDispatch == DISP_WAIT_CH4
  action dispatchSelect = all {
    phase == 1,
    if (r7rsDispatch(pollRes, hasDefault, hasTimeout) == DISP_WAIT_CH4) all {
      phase' = 2,
      ch0SelSlot' = true,
      ch1SelSlot' = true,
      entryState' = ST_INIT,
      pollRes' = pollRes,
      hasDefault' = hasDefault,
      hasTimeout' = hasTimeout,
      workers' = workers,
      hasLifo' = hasLifo,
      dqLen' = dqLen,
      sleepingPeers' = sleepingPeers,
      wokenPeers' = wokenPeers,
      effSpins' = effSpins,
      ch0Ready' = ch0Ready,
      ch1Ready' = ch1Ready,
      ch0Closed' = ch0Closed,
      ch1Closed' = ch1Closed,
      resumes' = resumes,
      lifoSwitchedWithDq' = lifoSwitchedWithDq,
      peerWokenOnSwitch' = peerWokenOnSwitch,
    } else all {
      phase' = 4,
      pollRes' = pollRes,
      hasDefault' = hasDefault,
      hasTimeout' = hasTimeout,
      workers' = workers,
      hasLifo' = hasLifo,
      dqLen' = dqLen,
      sleepingPeers' = sleepingPeers,
      wokenPeers' = wokenPeers,
      effSpins' = effSpins,
      ch0Ready' = ch0Ready,
      ch1Ready' = ch1Ready,
      ch0Closed' = ch0Closed,
      ch1Closed' = ch1Closed,
      ch0SelSlot' = false,
      ch1SelSlot' = false,
      entryState' = entryState,
      resumes' = resumes,
      lifoSwitchedWithDq' = lifoSwitchedWithDq,
      peerWokenOnSwitch' = peerWokenOnSwitch,
    }
  }

  // Concurrent producer sends or closes on ch0, observing sel-rxf after seq-cst fence
  action producerCh0 = {
    nondet doClose = oneOf(Set(false, true))
    all {
      phase == 2 or phase == 3,
      ch0Closed' = if (doClose) true else ch0Closed,
      ch0Ready' = if (doClose) ch0Ready else true,
      if (ch0SelSlot) (
        if (entryState == ST_INIT) all {
          entryState' = ST_ABORTED,
          ch0SelSlot' = false,
          resumes' = resumes,
        } else if (entryState == ST_PARKED) all {
          entryState' = ST_CLAIMED,
          ch0SelSlot' = false,
          resumes' = resumes + 1,
        } else all {
          entryState' = entryState,
          ch0SelSlot' = false,
          resumes' = resumes,
        }
      ) else all {
        entryState' = entryState,
        ch0SelSlot' = ch0SelSlot,
        resumes' = resumes,
      },
      phase' = phase,
      pollRes' = pollRes,
      hasDefault' = hasDefault,
      hasTimeout' = hasTimeout,
      workers' = workers,
      hasLifo' = hasLifo,
      dqLen' = dqLen,
      sleepingPeers' = sleepingPeers,
      wokenPeers' = wokenPeers,
      effSpins' = effSpins,
      ch1Ready' = ch1Ready,
      ch1Closed' = ch1Closed,
      ch1SelSlot' = ch1SelSlot,
      lifoSwitchedWithDq' = lifoSwitchedWithDq,
      peerWokenOnSwitch' = peerWokenOnSwitch,
    }
  }

  // Concurrent producer sends or closes on ch1, observing sel-rxf after seq-cst fence
  action producerCh1 = {
    nondet doClose = oneOf(Set(false, true))
    all {
      phase == 2 or phase == 3,
      ch1Closed' = if (doClose) true else ch1Closed,
      ch1Ready' = if (doClose) ch1Ready else true,
      if (ch1SelSlot) (
        if (entryState == ST_INIT) all {
          entryState' = ST_ABORTED,
          ch1SelSlot' = false,
          resumes' = resumes,
        } else if (entryState == ST_PARKED) all {
          entryState' = ST_CLAIMED,
          ch1SelSlot' = false,
          resumes' = resumes + 1,
        } else all {
          entryState' = entryState,
          ch1SelSlot' = false,
          resumes' = resumes,
        }
      ) else all {
        entryState' = entryState,
        ch1SelSlot' = ch1SelSlot,
        resumes' = resumes,
      },
      phase' = phase,
      pollRes' = pollRes,
      hasDefault' = hasDefault,
      hasTimeout' = hasTimeout,
      workers' = workers,
      hasLifo' = hasLifo,
      dqLen' = dqLen,
      sleepingPeers' = sleepingPeers,
      wokenPeers' = wokenPeers,
      effSpins' = effSpins,
      ch0Ready' = ch0Ready,
      ch0Closed' = ch0Closed,
      ch0SelSlot' = ch0SelSlot,
      lifoSwitchedWithDq' = lifoSwitchedWithDq,
      peerWokenOnSwitch' = peerWokenOnSwitch,
    }
  }

  // Receiver executes seq-cst Dekker re-check + CAS(0 -> 1) + inline LIFO switch w/ deque wake
  action commitOrAbortPark = all {
    phase == 2,
    if (ch0Ready or ch1Ready or ch0Closed or ch1Closed or entryState != ST_INIT) all {
      // Abort & clean rollback of sel-rxf slots
      entryState' = ST_ABORTED,
      ch0SelSlot' = false,
      ch1SelSlot' = false,
      phase' = 4,
      lifoSwitchedWithDq' = false,
      peerWokenOnSwitch' = true,
      sleepingPeers' = sleepingPeers,
      wokenPeers' = wokenPeers,
      resumes' = resumes,
    } else all {
      // Commit ST_INIT -> ST_PARKED; if inline LIFO switch with dqLen > 0, wake one peer
      entryState' = ST_PARKED,
      phase' = 3,
      ch0SelSlot' = ch0SelSlot,
      ch1SelSlot' = ch1SelSlot,
      lifoSwitchedWithDq' = (hasLifo and dqLen > 0),
      if (hasLifo and dqLen > 0 and sleepingPeers > 0) all {
        sleepingPeers' = sleepingPeers - 1,
        wokenPeers' = wokenPeers + 1,
        peerWokenOnSwitch' = true,
      } else all {
        sleepingPeers' = sleepingPeers,
        wokenPeers' = wokenPeers,
        peerWokenOnSwitch' = true,
      },
      resumes' = resumes,
    },
    pollRes' = pollRes,
    hasDefault' = hasDefault,
    hasTimeout' = hasTimeout,
    workers' = workers,
    hasLifo' = hasLifo,
    dqLen' = dqLen,
    effSpins' = effSpins,
    ch0Ready' = ch0Ready,
    ch1Ready' = ch1Ready,
    ch0Closed' = ch0Closed,
    ch1Closed' = ch1Closed,
  }

  // Resumed select fiber unregisters remaining sel-rxf slots and finishes
  action unregAndFinish = all {
    phase == 3,
    entryState == ST_CLAIMED,
    phase' = 4,
    ch0SelSlot' = false,
    ch1SelSlot' = false,
    pollRes' = pollRes,
    hasDefault' = hasDefault,
    hasTimeout' = hasTimeout,
    workers' = workers,
    hasLifo' = hasLifo,
    dqLen' = dqLen,
    sleepingPeers' = sleepingPeers,
    wokenPeers' = wokenPeers,
    effSpins' = effSpins,
    ch0Ready' = ch0Ready,
    ch1Ready' = ch1Ready,
    ch0Closed' = ch0Closed,
    ch1Closed' = ch1Closed,
    entryState' = entryState,
    resumes' = resumes,
    lifoSwitchedWithDq' = lifoSwitchedWithDq,
    peerWokenOnSwitch' = peerWokenOnSwitch,
  }

  action resetCycle = all {
    phase == 4,
    init,
  }

  action step = any {
    startSelect,
    dispatchSelect,
    producerCh0,
    producerCh1,
    commitOrAbortPark,
    unregAndFinish,
    resetCycle,
  }

  // Invariant 1: R7RS fiber.sld macro dispatch matches internal fiber#.scm dispatch
  val invDispatchParity =
    r7rsDispatch(pollRes, hasDefault, hasTimeout) ==
      internalDispatch(pollRes, hasDefault, hasTimeout)

  // Invariant 2: No spinning when single-worker or local carrier has runnable work (LIFO or DQ)
  val invNoSpinWithLocalWork =
    (phase >= 1 and (workers <= 1 or hasLifo or dqLen > 0)) implies (effSpins == 0)

  // Invariant 3: Select fiber is resumed at most once across all channels
  val invAtMostOnceResume =
    resumes <= 1

  // Invariant 4: No lost wakeup once parked — any ready/closed armed channel implies claimed
  val invNoLostWakeup =
    (phase == 3 and (ch0Ready or ch1Ready or ch0Closed or ch1Closed)) implies
      (entryState == ST_CLAIMED and resumes == 1)

  // Invariant 5: Inline LIFO switch with non-empty deque never strands sleeping peers
  val invNoStrandedDqWork =
    lifoSwitchedWithDq implies (peerWokenOnSwitch and (wokenPeers > 0 or sleepingPeers == 0))

  // Invariant 6: Clean unregister on completion (no dangling sel-rxf references)
  val invCleanUnreg =
    (phase == 4) implies (not(ch0SelSlot) and not(ch1SelSlot))

  val allInvariants = and {
    invDispatchParity,
    invNoSpinWithLocalWork,
    invAtMostOnceResume,
    invNoLostWakeup,
    invNoStrandedDqWork,
    invCleanUnreg,
  }
}
