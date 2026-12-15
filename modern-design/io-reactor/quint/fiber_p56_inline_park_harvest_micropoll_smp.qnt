// Quint SMP model for Program P56 (Stage M104 / Phase C157):
//   1. Inline park-then-harvest-then-direct-switch on sched-k (%io-park-edge-c-sched!)
//      with slow_n > 0 direct-jump suppression (returns 10 + slow_n) and
//      try_oneshot_return decline rollback to ctx.lifo.
//   2. Bounded P-core adaptive micro-poll in fiber_io_reactor_acquire_or_poll
//      with immediate abort on stop / caller_done / global_pending releasing
//      driver_locked = 0 cleanly and preserving SEQ_CST driver_sleeping Dekker.

module fiber_p56_inline_park_harvest_micropoll_smp {
  // Shard 0 state
  var driverLocked: int     // 0=free, 1=worker1, 2=worker2
  var driverSleeping: int   // 0=awake, 1=sleeping, 2=woken
  var nowaitLocked: bool
  var microPolls: int       // bounded [0..4]
  var shardEvents: int      // pending kernel ready events (0=none, 1=fastB, 2=fastB+slowC)

  // Scheduler / carrier 1 state
  var ctxLifo: int          // 0=empty, 2=peerB
  var peerBState: str       // "PARKED" | "QUEUED" | "RUNNING" | "DONE"
  var slowCState: str       // "IDLE" | "PARKED" | "PENDING_SLOW" | "DONE"
  var peerBWakes: int
  var slowCWakes: int
  var callerDone: bool
  var globalPending: int
  var parkedWaiters: int
  var wakingCount: int
  var badSlowSkip: int
  var badLeaseLeak: int
  var badSpinPolicy: int

  // Worker 1 phase: "IDLE" | "PARKED_A_INLINE" | "SLOW_RETURNED" | "MICROPOLL" | "BLOCKING"
  var w1Phase: str

  action init = all {
    driverLocked' = 0,
    driverSleeping' = 0,
    nowaitLocked' = false,
    microPolls' = 0,
    shardEvents' = 0,
    ctxLifo' = 0,
    peerBState' = "PARKED",
    slowCState' = "PARKED",
    peerBWakes' = 0,
    slowCWakes' = 0,
    callerDone' = false,
    globalPending' = 0,
    parkedWaiters' = 2,
    wakingCount' = 0,
    badSlowSkip' = 0,
    badLeaseLeak' = 0,
    badSpinPolicy' = 0,
    w1Phase' = "IDLE",
  }

  // Kernel delivers fast event (peer B) or mixed fast+slow event (peer B + slow C)
  action kernelDeliverFast = all {
    shardEvents == 0,
    peerBState == "PARKED",
    shardEvents' = 1,
    driverLocked' = driverLocked,
    driverSleeping' = driverSleeping,
    nowaitLocked' = nowaitLocked,
    microPolls' = microPolls,
    ctxLifo' = ctxLifo,
    peerBState' = peerBState,
    slowCState' = slowCState,
    peerBWakes' = peerBWakes,
    slowCWakes' = slowCWakes,
    callerDone' = callerDone,
    globalPending' = globalPending,
    parkedWaiters' = parkedWaiters,
    wakingCount' = wakingCount,
    badSlowSkip' = badSlowSkip,
    badLeaseLeak' = badLeaseLeak,
    badSpinPolicy' = badSpinPolicy,
    w1Phase' = w1Phase,
  }

  action kernelDeliverMixed = all {
    shardEvents == 0,
    peerBState == "PARKED",
    slowCState == "PARKED",
    shardEvents' = 2,
    driverLocked' = driverLocked,
    driverSleeping' = driverSleeping,
    nowaitLocked' = nowaitLocked,
    microPolls' = microPolls,
    ctxLifo' = ctxLifo,
    peerBState' = peerBState,
    slowCState' = slowCState,
    peerBWakes' = peerBWakes,
    slowCWakes' = slowCWakes,
    callerDone' = callerDone,
    globalPending' = globalPending,
    parkedWaiters' = parkedWaiters,
    wakingCount' = wakingCount,
    badSlowSkip' = badSlowSkip,
    badLeaseLeak' = badLeaseLeak,
    badSpinPolicy' = badSpinPolicy,
    w1Phase' = w1Phase,
  }

  // Part 1: Carrier 1 parks Fiber A on sched-k with empty lifo/dq/global and
  // immediately harvests shard 0 inline when driverSleeping == 0 && !nowaitLocked.
  // Case 1a: pure fast event (slow_n == 0) -> direct oneshot jump into peerB!
  action w1InlineParkHarvestFastJump = all {
    w1Phase == "IDLE",
    ctxLifo == 0,
    globalPending == 0,
    driverSleeping == 0,
    not(nowaitLocked),
    shardEvents == 1,
    peerBState == "PARKED",
    shardEvents' = 0,
    peerBState' = "DONE",
    peerBWakes' = peerBWakes + 1,
    ctxLifo' = 0,
    w1Phase' = "IDLE",
    driverLocked' = driverLocked,
    driverSleeping' = driverSleeping,
    nowaitLocked' = nowaitLocked,
    microPolls' = microPolls,
    slowCState' = slowCState,
    slowCWakes' = slowCWakes,
    callerDone' = callerDone,
    globalPending' = globalPending,
    parkedWaiters' = parkedWaiters,
    wakingCount' = wakingCount,
    badSlowSkip' = badSlowSkip,
    badLeaseLeak' = badLeaseLeak,
    badSpinPolicy' = badSpinPolicy,
  }

  // Case 1b: pure fast event, but try_oneshot_return declines -> restores ctxLifo = peerB!
  action w1InlineParkHarvestDeclineRollback = all {
    w1Phase == "IDLE",
    ctxLifo == 0,
    globalPending == 0,
    driverSleeping == 0,
    not(nowaitLocked),
    shardEvents == 1,
    peerBState == "PARKED",
    shardEvents' = 0,
    peerBState' = "QUEUED",
    ctxLifo' = 2,
    w1Phase' = "IDLE",
    driverLocked' = driverLocked,
    driverSleeping' = driverSleeping,
    nowaitLocked' = nowaitLocked,
    microPolls' = microPolls,
    slowCState' = slowCState,
    peerBWakes' = peerBWakes,
    slowCWakes' = slowCWakes,
    callerDone' = callerDone,
    globalPending' = globalPending,
    parkedWaiters' = parkedWaiters,
    wakingCount' = wakingCount,
    badSlowSkip' = badSlowSkip,
    badLeaseLeak' = badLeaseLeak,
    badSpinPolicy' = badSpinPolicy,
  }

  // Case 1c: mixed fast+slow event (slow_n == 1) -> MUST NOT direct-jump!
  // Queues peerB onto ctxLifo, returns 10 + slow_n so slowC is dispatched in Scheme.
  action w1InlineParkHarvestMixedReturnsSlow = all {
    w1Phase == "IDLE",
    ctxLifo == 0,
    globalPending == 0,
    driverSleeping == 0,
    not(nowaitLocked),
    shardEvents == 2,
    peerBState == "PARKED",
    slowCState == "PARKED",
    shardEvents' = 0,
    peerBState' = "QUEUED",
    ctxLifo' = 2,
    slowCState' = "PENDING_SLOW",
    w1Phase' = "SLOW_RETURNED",
    driverLocked' = driverLocked,
    driverSleeping' = driverSleeping,
    nowaitLocked' = nowaitLocked,
    microPolls' = microPolls,
    peerBWakes' = peerBWakes,
    slowCWakes' = slowCWakes,
    callerDone' = callerDone,
    globalPending' = globalPending,
    parkedWaiters' = parkedWaiters,
    wakingCount' = wakingCount,
    badSlowSkip' = badSlowSkip,
    badLeaseLeak' = badLeaseLeak,
    badSpinPolicy' = badSpinPolicy,
  }

  // Scheme fallback loop drains slowC after 10 + slow_n return
  action w1DrainSlowReturned = all {
    w1Phase == "SLOW_RETURNED",
    slowCState == "PENDING_SLOW",
    slowCState' = "DONE",
    slowCWakes' = slowCWakes + 1,
    w1Phase' = "IDLE",
    driverLocked' = driverLocked,
    driverSleeping' = driverSleeping,
    nowaitLocked' = nowaitLocked,
    microPolls' = microPolls,
    shardEvents' = shardEvents,
    ctxLifo' = ctxLifo,
    peerBState' = peerBState,
    peerBWakes' = peerBWakes,
    callerDone' = callerDone,
    globalPending' = globalPending,
    parkedWaiters' = parkedWaiters,
    wakingCount' = wakingCount,
    badSlowSkip' = badSlowSkip,
    badLeaseLeak' = badLeaseLeak,
    badSpinPolicy' = badSpinPolicy,
  }

  // Carrier 1 consumes queued peerB from ctxLifo
  action w1RunLifoPeerB = all {
    w1Phase == "IDLE",
    ctxLifo == 2,
    peerBState == "QUEUED",
    ctxLifo' = 0,
    peerBState' = "DONE",
    peerBWakes' = peerBWakes + 1,
    driverLocked' = driverLocked,
    driverSleeping' = driverSleeping,
    nowaitLocked' = nowaitLocked,
    microPolls' = microPolls,
    shardEvents' = shardEvents,
    slowCState' = slowCState,
    slowCWakes' = slowCWakes,
    callerDone' = callerDone,
    globalPending' = globalPending,
    parkedWaiters' = parkedWaiters,
    wakingCount' = wakingCount,
    badSlowSkip' = badSlowSkip,
    badLeaseLeak' = badLeaseLeak,
    badSpinPolicy' = badSpinPolicy,
    w1Phase' = "IDLE",
  }

  // Part 2: P-core enters fiber_io_reactor_acquire_or_poll (acquires driverLocked = 1)
  action w1AcquireShardForMicroPoll = all {
    w1Phase == "IDLE",
    driverLocked == 0,
    ctxLifo == 0,
    not(callerDone),
    globalPending == 0,
    driverLocked' = 1,
    driverSleeping' = 0,
    microPolls' = 0,
    w1Phase' = "MICROPOLL",
    nowaitLocked' = nowaitLocked,
    shardEvents' = shardEvents,
    ctxLifo' = ctxLifo,
    peerBState' = peerBState,
    slowCState' = slowCState,
    peerBWakes' = peerBWakes,
    slowCWakes' = slowCWakes,
    callerDone' = callerDone,
    globalPending' = globalPending,
    parkedWaiters' = parkedWaiters,
    wakingCount' = wakingCount,
    badSlowSkip' = badSlowSkip,
    badLeaseLeak' = badLeaseLeak,
    badSpinPolicy' = badSpinPolicy,
  }

  // Micro-poll catches an event synchronously (0 blocking FFI!) and releases driverLocked = 0
  action w1MicroPollHit = all {
    w1Phase == "MICROPOLL",
    driverLocked == 1,
    shardEvents == 1,
    peerBState == "PARKED",
    shardEvents' = 0,
    peerBState' = "QUEUED",
    ctxLifo' = 2,
    driverLocked' = 0,
    driverSleeping' = 0,
    microPolls' = 0,
    w1Phase' = "IDLE",
    // Wake 1 sleeper for uncovered shard handoff
    wakingCount' = if (parkedWaiters > wakingCount) wakingCount + 1 else wakingCount,
    nowaitLocked' = nowaitLocked,
    slowCState' = slowCState,
    peerBWakes' = peerBWakes,
    slowCWakes' = slowCWakes,
    callerDone' = callerDone,
    globalPending' = globalPending,
    parkedWaiters' = parkedWaiters,
    badSlowSkip' = badSlowSkip,
    badLeaseLeak' = badLeaseLeak,
    badSpinPolicy' = badSpinPolicy,
  }

  // Micro-poll misses once (bounded < 2) when no abort condition is set
  action w1MicroPollStep = all {
    w1Phase == "MICROPOLL",
    driverLocked == 1,
    shardEvents == 0,
    not(callerDone),
    globalPending == 0,
    microPolls < 2,
    microPolls' = microPolls + 1,
    driverLocked' = driverLocked,
    driverSleeping' = driverSleeping,
    nowaitLocked' = nowaitLocked,
    shardEvents' = shardEvents,
    ctxLifo' = ctxLifo,
    peerBState' = peerBState,
    slowCState' = slowCState,
    peerBWakes' = peerBWakes,
    slowCWakes' = slowCWakes,
    callerDone' = callerDone,
    globalPending' = globalPending,
    parkedWaiters' = parkedWaiters,
    wakingCount' = wakingCount,
    badSlowSkip' = badSlowSkip,
    badLeaseLeak' = badLeaseLeak,
    badSpinPolicy' = badSpinPolicy,
    w1Phase' = w1Phase,
  }

  // Micro-poll aborts immediately on callerDone or globalPending > 0, releasing driverLocked = 0
  action w1MicroPollEarlyAbort = all {
    w1Phase == "MICROPOLL",
    driverLocked == 1,
    or { callerDone, globalPending > 0 },
    driverLocked' = 0,
    driverSleeping' = 0,
    microPolls' = 0,
    w1Phase' = "IDLE",
    nowaitLocked' = nowaitLocked,
    shardEvents' = shardEvents,
    ctxLifo' = ctxLifo,
    peerBState' = peerBState,
    slowCState' = slowCState,
    peerBWakes' = peerBWakes,
    slowCWakes' = slowCWakes,
    callerDone' = callerDone,
    globalPending' = globalPending,
    parkedWaiters' = parkedWaiters,
    wakingCount' = wakingCount,
    badSlowSkip' = badSlowSkip,
    badLeaseLeak' = badLeaseLeak,
    badSpinPolicy' = badSpinPolicy,
  }

  // Micro-poll exhausts bound (== 2) -> publishes driverSleeping = 1 (SEQ_CST) and enters blocking FFI
  action w1MicroPollToBlocking = all {
    w1Phase == "MICROPOLL",
    driverLocked == 1,
    shardEvents == 0,
    microPolls == 2,
    driverSleeping' = 1,
    w1Phase' = "BLOCKING",
    driverLocked' = driverLocked,
    nowaitLocked' = nowaitLocked,
    microPolls' = microPolls,
    shardEvents' = shardEvents,
    ctxLifo' = ctxLifo,
    peerBState' = peerBState,
    slowCState' = slowCState,
    peerBWakes' = peerBWakes,
    slowCWakes' = slowCWakes,
    callerDone' = callerDone,
    globalPending' = globalPending,
    parkedWaiters' = parkedWaiters,
    wakingCount' = wakingCount,
    badSlowSkip' = badSlowSkip,
    badLeaseLeak' = badLeaseLeak,
    badSpinPolicy' = badSpinPolicy,
  }

  // Blocking driver finishes and releases driverSleeping = 0, driverLocked = 0
  action w1BlockingFinish = all {
    w1Phase == "BLOCKING",
    driverLocked == 1,
    driverSleeping' = 0,
    driverLocked' = 0,
    microPolls' = 0,
    w1Phase' = "IDLE",
    nowaitLocked' = nowaitLocked,
    shardEvents' = shardEvents,
    ctxLifo' = ctxLifo,
    peerBState' = peerBState,
    slowCState' = slowCState,
    peerBWakes' = peerBWakes,
    slowCWakes' = slowCWakes,
    callerDone' = callerDone,
    globalPending' = globalPending,
    parkedWaiters' = parkedWaiters,
    wakingCount' = wakingCount,
    badSlowSkip' = badSlowSkip,
    badLeaseLeak' = badLeaseLeak,
    badSpinPolicy' = badSpinPolicy,
  }

  // External global work or caller-done signal arrives
  action envSignalAbort = all {
    not(callerDone),
    callerDone' = true,
    driverLocked' = driverLocked,
    driverSleeping' = driverSleeping,
    nowaitLocked' = nowaitLocked,
    microPolls' = microPolls,
    shardEvents' = shardEvents,
    ctxLifo' = ctxLifo,
    peerBState' = peerBState,
    slowCState' = slowCState,
    peerBWakes' = peerBWakes,
    slowCWakes' = slowCWakes,
    globalPending' = globalPending,
    parkedWaiters' = parkedWaiters,
    wakingCount' = wakingCount,
    badSlowSkip' = badSlowSkip,
    badLeaseLeak' = badLeaseLeak,
    badSpinPolicy' = badSpinPolicy,
    w1Phase' = w1Phase,
  }

  action step = any {
    kernelDeliverFast,
    kernelDeliverMixed,
    w1InlineParkHarvestFastJump,
    w1InlineParkHarvestDeclineRollback,
    w1InlineParkHarvestMixedReturnsSlow,
    w1DrainSlowReturned,
    w1RunLifoPeerB,
    w1AcquireShardForMicroPoll,
    w1MicroPollHit,
    w1MicroPollStep,
    w1MicroPollEarlyAbort,
    w1MicroPollToBlocking,
    w1BlockingFinish,
    envSignalAbort,
  }

  val inv_no_double_wake = peerBWakes <= 1 and slowCWakes <= 1
  val inv_no_lost_slow = (w1Phase == "IDLE" implies slowCState != "PENDING_SLOW") and badSlowSkip == 0
  val inv_lease_sound = (w1Phase == "IDLE" implies (driverLocked == 0 and driverSleeping == 0)) and badLeaseLeak == 0
  val inv_micropoll_bounded = microPolls >= 0 and microPolls <= 2 and badSpinPolicy == 0
  val inv_sleep_requires_lock = (driverSleeping != 0 implies driverLocked != 0)
  val inv_parker_bounds = wakingCount >= 0 and wakingCount <= parkedWaiters
  val inv_lifo_consistent = (ctxLifo == 2 iff peerBState == "QUEUED")

  val inv_all = and {
    inv_no_double_wake,
    inv_no_lost_slow,
    inv_lease_sound,
    inv_micropoll_bounded,
    inv_sleep_requires_lock,
    inv_parker_bounds,
    inv_lifo_consistent,
  }
}
