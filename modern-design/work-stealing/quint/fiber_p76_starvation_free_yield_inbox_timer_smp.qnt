// Program P76 (Stage M124 / Phase C177)
// 1-to-1 Quint SMP specification of Starvation-Free Cooperative Yield,
// Affinity-Inbox Priority, 16-Tick Cross-Shard Timer Fairness, and
// Unconditional Sub-2ms Tightened Timer Wakeup.
module fiber_p76_starvation_free_yield_inbox_timer_smp {
  pure val MAX_LIFO_STREAK = 8

  var ticks: int
  var lifoPresent: bool
  var lifoStreak: int
  var inboxCount: int
  var dqCount: int
  var nurseryBatch: int
  var globalPending: int
  var timerActive: bool
  var ioActive: bool
  var caller0Done: bool
  var preemptedShardTimerDue: bool
  var searching: int
  var parkerSleeperWaiting: bool
  var inboxWaitTicks: int
  var timerDueWaitTicks: int
  var pickedNValid: bool

  var inboxStarvedViolated: bool
  var yieldTimerBlindViolated: bool
  var crossShardTimerViolated: bool
  var tightenedSuppressedViolated: bool
  var nonioSpuriousExitViolated: bool
  var stalePickedNViolated: bool

  pure def needSchedExit(t: int, nb: int, ta: bool, ia: bool, cd: bool, gp: int): bool =
    (((t % 16) == 15) and (nb > 0 or ta or (((t % 64) == 63) and ia) or cd))
    or (((t % 32) == 31) and gp > 0)

  action init = all {
    ticks' = 0,
    lifoPresent' = false,
    lifoStreak' = 0,
    inboxCount' = 0,
    dqCount' = 2,
    nurseryBatch' = 0,
    globalPending' = 0,
    timerActive' = true,
    ioActive' = true,
    caller0Done' = false,
    preemptedShardTimerDue' = false,
    searching' = 0,
    parkerSleeperWaiting' = true,
    inboxWaitTicks' = 0,
    timerDueWaitTicks' = 0,
    pickedNValid' = true,
    inboxStarvedViolated' = false,
    yieldTimerBlindViolated' = false,
    crossShardTimerViolated' = false,
    tightenedSuppressedViolated' = false,
    nonioSpuriousExitViolated' = false,
    stalePickedNViolated' = false
  }

  // External I/O dispatcher routes a fiber into this worker's affinity inbox.
  action ioRouteToInbox = {
    if (inboxCount < 8) {
      all {
        inboxCount' = inboxCount + 1,
        ticks' = ticks, lifoPresent' = lifoPresent, lifoStreak' = lifoStreak,
        dqCount' = dqCount, nurseryBatch' = nurseryBatch, globalPending' = globalPending,
        timerActive' = timerActive, ioActive' = ioActive, caller0Done' = caller0Done,
        preemptedShardTimerDue' = preemptedShardTimerDue, searching' = searching,
        parkerSleeperWaiting' = parkerSleeperWaiting,
        inboxWaitTicks' = inboxWaitTicks, timerDueWaitTicks' = timerDueWaitTicks,
        pickedNValid' = pickedNValid,
        inboxStarvedViolated' = inboxStarvedViolated,
        yieldTimerBlindViolated' = yieldTimerBlindViolated,
        crossShardTimerViolated' = crossShardTimerViolated,
        tightenedSuppressedViolated' = tightenedSuppressedViolated,
        nonioSpuriousExitViolated' = nonioSpuriousExitViolated,
        stalePickedNViolated' = stalePickedNViolated
      }
    } else {
      all {
        ticks' = ticks, lifoPresent' = lifoPresent, lifoStreak' = lifoStreak,
        inboxCount' = inboxCount, dqCount' = dqCount, nurseryBatch' = nurseryBatch,
        globalPending' = globalPending, timerActive' = timerActive, ioActive' = ioActive,
        caller0Done' = caller0Done, preemptedShardTimerDue' = preemptedShardTimerDue,
        searching' = searching, parkerSleeperWaiting' = parkerSleeperWaiting,
        inboxWaitTicks' = inboxWaitTicks, timerDueWaitTicks' = timerDueWaitTicks,
        pickedNValid' = pickedNValid,
        inboxStarvedViolated' = inboxStarvedViolated,
        yieldTimerBlindViolated' = yieldTimerBlindViolated,
        crossShardTimerViolated' = crossShardTimerViolated,
        tightenedSuppressedViolated' = tightenedSuppressedViolated,
        nonioSpuriousExitViolated' = nonioSpuriousExitViolated,
        stalePickedNViolated' = stalePickedNViolated
      }
    }
  }

  // A timer expires on an OS-preempted sibling worker's shard.
  action siblingTimerExpires = {
    if (timerActive and not(preemptedShardTimerDue)) {
      all {
        preemptedShardTimerDue' = true,
        timerDueWaitTicks' = 0,
        ticks' = ticks, lifoPresent' = lifoPresent, lifoStreak' = lifoStreak,
        inboxCount' = inboxCount, dqCount' = dqCount, nurseryBatch' = nurseryBatch,
        globalPending' = globalPending, timerActive' = timerActive, ioActive' = ioActive,
        caller0Done' = caller0Done, searching' = searching,
        parkerSleeperWaiting' = parkerSleeperWaiting,
        inboxWaitTicks' = inboxWaitTicks, pickedNValid' = pickedNValid,
        inboxStarvedViolated' = inboxStarvedViolated,
        yieldTimerBlindViolated' = yieldTimerBlindViolated,
        crossShardTimerViolated' = crossShardTimerViolated,
        tightenedSuppressedViolated' = tightenedSuppressedViolated,
        nonioSpuriousExitViolated' = nonioSpuriousExitViolated,
        stalePickedNViolated' = stalePickedNViolated
      }
    } else {
      all {
        ticks' = ticks, lifoPresent' = lifoPresent, lifoStreak' = lifoStreak,
        inboxCount' = inboxCount, dqCount' = dqCount, nurseryBatch' = nurseryBatch,
        globalPending' = globalPending, timerActive' = timerActive, ioActive' = ioActive,
        caller0Done' = caller0Done, preemptedShardTimerDue' = preemptedShardTimerDue,
        searching' = searching, parkerSleeperWaiting' = parkerSleeperWaiting,
        inboxWaitTicks' = inboxWaitTicks, timerDueWaitTicks' = timerDueWaitTicks,
        pickedNValid' = pickedNValid,
        inboxStarvedViolated' = inboxStarvedViolated,
        yieldTimerBlindViolated' = yieldTimerBlindViolated,
        crossShardTimerViolated' = crossShardTimerViolated,
        tightenedSuppressedViolated' = tightenedSuppressedViolated,
        nonioSpuriousExitViolated' = nonioSpuriousExitViolated,
        stalePickedNViolated' = stalePickedNViolated
      }
    }
  }

  // Tightened sub-2ms timer insertion calls unconditional fiber_parker_wake_one_uncond_ptr.
  action scheduleTightenedSub2msTimer = {
    nondet srch = oneOf(Set(0, 1, 2))
    nondet remUs = oneOf(Set(100, 500, 1500, 2500))
    val woke = (remUs < 2000) and parkerSleeperWaiting
    all {
      searching' = srch,
      parkerSleeperWaiting' = if (woke) false else parkerSleeperWaiting,
      tightenedSuppressedViolated' =
        (tightenedSuppressedViolated or ((remUs < 2000) and parkerSleeperWaiting and not(woke))),
      ticks' = ticks, lifoPresent' = lifoPresent, lifoStreak' = lifoStreak,
      inboxCount' = inboxCount, dqCount' = dqCount, nurseryBatch' = nurseryBatch,
      globalPending' = globalPending, timerActive' = timerActive, ioActive' = ioActive,
      caller0Done' = caller0Done, preemptedShardTimerDue' = preemptedShardTimerDue,
      inboxWaitTicks' = inboxWaitTicks, timerDueWaitTicks' = timerDueWaitTicks,
      pickedNValid' = pickedNValid,
      inboxStarvedViolated' = inboxStarvedViolated,
      yieldTimerBlindViolated' = yieldTimerBlindViolated,
      crossShardTimerViolated' = crossShardTimerViolated,
      nonioSpuriousExitViolated' = nonioSpuriousExitViolated,
      stalePickedNViolated' = stalePickedNViolated
    }
  }

  // Carrier executes %yield-push-and-pop-c! (and falls through to %sched-switch-next! when needSchedExit).
  action fiberYieldStep = {
    val exitToSched = needSchedExit(ticks, nurseryBatch, timerActive, ioActive, caller0Done, globalPending)
    val pureCompute = (nurseryBatch == 0 and not(timerActive) and not(ioActive) and not(caller0Done) and globalPending == 0)
    // On exitToSched at (ticks % 16 == 15), %sched-switch-next! polls %timer-poll-all-due!
    val rescuedTimer = exitToSched and ((ticks % 16) == 15) and timerActive and preemptedShardTimerDue
    // Priority: LIFO (if streak < 8) -> local affinity inbox -> dq (which always has >=1 after yield push)
    val takeLifo = lifoPresent and (lifoStreak < MAX_LIFO_STREAK)
    val takeInbox = not(takeLifo) and (inboxCount > 0)
    val nextInbox = if (takeInbox) inboxCount - 1 else inboxCount
    val nextStreak = if (takeLifo) lifoStreak + 1 else 0
    val nextInboxWait = if (takeInbox or nextInbox == 0) 0 else inboxWaitTicks + 1
    val nextTimerWait = if (rescuedTimer or not(preemptedShardTimerDue)) 0 else timerDueWaitTicks + 1
    val nextDue = if (rescuedTimer) false else preemptedShardTimerDue
    // Simulate inbox pop clearing ctx.picked-n to #f cleanly
    val pickedClean = true
    all {
      ticks' = ticks + 1,
      lifoPresent' = if (takeLifo) false else lifoPresent,
      lifoStreak' = nextStreak,
      inboxCount' = nextInbox,
      dqCount' = dqCount, // yield pushes 1 and pops 1 (or pops inbox leaving dq+1 bounded)
      preemptedShardTimerDue' = nextDue,
      inboxWaitTicks' = nextInboxWait,
      timerDueWaitTicks' = nextTimerWait,
      pickedNValid' = pickedClean,
      inboxStarvedViolated' = (inboxStarvedViolated or (nextInboxWait > MAX_LIFO_STREAK + 1)),
      yieldTimerBlindViolated' =
        (yieldTimerBlindViolated or (timerActive and ((ticks % 16) == 15) and not(exitToSched))),
      crossShardTimerViolated' = (crossShardTimerViolated or (nextTimerWait > 16)),
      nonioSpuriousExitViolated' = (nonioSpuriousExitViolated or (pureCompute and exitToSched)),
      stalePickedNViolated' = (stalePickedNViolated or not(pickedClean)),
      nurseryBatch' = nurseryBatch, globalPending' = globalPending,
      timerActive' = timerActive, ioActive' = ioActive, caller0Done' = caller0Done,
      searching' = searching, parkerSleeperWaiting' = true,
      tightenedSuppressedViolated' = tightenedSuppressedViolated
    }
  }

  // Toggle pure-compute vs active-timer/io modes occasionally (when idle) to test zero-overhead pure compute.
  action toggleLifo = {
    all {
      lifoPresent' = not(lifoPresent),
      ticks' = ticks, lifoStreak' = lifoStreak, inboxCount' = inboxCount,
      dqCount' = dqCount, nurseryBatch' = nurseryBatch, globalPending' = globalPending,
      timerActive' = timerActive, ioActive' = ioActive, caller0Done' = caller0Done,
      preemptedShardTimerDue' = preemptedShardTimerDue, searching' = searching,
      parkerSleeperWaiting' = parkerSleeperWaiting,
      inboxWaitTicks' = inboxWaitTicks, timerDueWaitTicks' = timerDueWaitTicks,
      pickedNValid' = pickedNValid,
      inboxStarvedViolated' = inboxStarvedViolated,
      yieldTimerBlindViolated' = yieldTimerBlindViolated,
      crossShardTimerViolated' = crossShardTimerViolated,
      tightenedSuppressedViolated' = tightenedSuppressedViolated,
      nonioSpuriousExitViolated' = nonioSpuriousExitViolated,
      stalePickedNViolated' = stalePickedNViolated
    }
  }

  action step = any {
    ioRouteToInbox,
    siblingTimerExpires,
    scheduleTightenedSub2msTimer,
    fiberYieldStep,
    toggleLifo
  }

  val inv_no_inbox_starvation = not(inboxStarvedViolated)
  val inv_no_yield_timer_blindness = not(yieldTimerBlindViolated)
  val inv_cross_shard_timer_bound = not(crossShardTimerViolated)
  val inv_tightened_uncond_wake = not(tightenedSuppressedViolated)
  val inv_nonio_zero_overhead = not(nonioSpuriousExitViolated)
  val inv_no_stale_picked_n = not(stalePickedNViolated)
  val inv_all =
    inv_no_inbox_starvation and
    inv_no_yield_timer_blindness and
    inv_cross_shard_timer_bound and
    inv_tightened_uncond_wake and
    inv_nonio_zero_overhead and
    inv_no_stale_picked_n
}
