// -*- mode: Bluespec; -*-
// Program P25 / Stage M73 / Phase C126
// Formal SMP Model: Decoupled Blocking/Non-Blocking Sharded OS I/O Harvest
// with EVFILT_USER Wake Forwarding + Channel Inline-LIFO Non-Empty Deque Wakeup.
//
// Proves:
//   1. Exclusive sh->wait_fds ownership via blocking_locked (<= 1 blocking driver/shard).
//   2. Bounded non-blocking poll concurrency via nowait_locked (<= 1 nowait poller/shard).
//   3. At-most-once fiber resumption even when blocking & nowait concurrently harvest same FD.
//   4. Zero lost shutdown/work wake when nowait steals EVFILT_USER (wake-forwarding restores it).
//   5. No stranded stacked channel pair: inline LIFO switch with dq > 0 always ensures
//      an awake/waking carrier exists to steal the queued pair.

module fiber_decoupled_io_harvest_and_ch_dq_wake_smp {
  pure val W: int = 3
  pure val WORKERS: Set[int] = 0.to(W - 1)

  // Shard state (1 shard modeled with concurrent blocking + nowait access)
  var blocking_owner: int       // -1 or carrier wid owning sh->wait_fds & kevent(2ms)
  var nowait_owner: int         // -1 or carrier wid running kevent(0)
  var driver_sleeping: int      // 0=not sleeping, 1=sleeping, 2=woken
  var ev_user_pending: bool     // EVFILT_USER NOTE_TRIGGER queued in kernel kqueue
  var fd_event_pending: bool    // EVFILT_READ EV_CLEAR queued in kernel kqueue
  var shutdown: bool

  // Per-FD Dekker & waiter state (1 FD)
  var r_gen: int
  var has_waiter: bool
  var r_fast_present: bool      // parked fiber installed in slot[6]
  var waiter_resumes: int       // number of times the single parked fiber was resumed

  // Carrier & channel stacked-pair state
  // carrier_state: 0=ACTIVE, 1=SLEEPING_ULOCK, 2=BLOCKING_KEVENT
  var c_state: int -> int
  var dq_cnt: int -> int
  var lifo_has: int -> bool
  var saved_seq: int -> int
  var seq: int
  var waiters: int
  var waking: int

  // Track if a blocking driver holds an un-dispatched harvested fd event in wait_fds
  var blocking_has_ev: bool
  var nowait_has_ev: bool

  // One-shot continuation publication & break-link safety state (No-Dangling-Break-Link)
  // cont_life: 0=IDLE, 1=CAPTURED_UNPUBLISHED, 2=PUBLISHED, 3=RECLAIMED
  var cont_life: int
  var brk_links_rawk: int -> bool
  var poll_corrupted: bool

  action init = all {
    blocking_owner' = -1,
    nowait_owner' = -1,
    driver_sleeping' = 0,
    ev_user_pending' = false,
    fd_event_pending' = false,
    shutdown' = false,
    r_gen' = 0,
    has_waiter' = false,
    r_fast_present' = false,
    waiter_resumes' = 0,
    c_state' = WORKERS.mapBy(_ => 0),
    dq_cnt' = WORKERS.mapBy(_ => 0),
    lifo_has' = WORKERS.mapBy(_ => false),
    saved_seq' = WORKERS.mapBy(_ => 0),
    seq' = 0,
    waiters' = 0,
    waking' = 0,
    blocking_has_ev' = false,
    nowait_has_ev' = false,
    cont_life' = 0,
    brk_links_rawk' = WORKERS.mapBy(_ => false),
    poll_corrupted' = false,
  }

  // 1a. Capture one-shot raw-k on carrier w's stack (unpublished: safe across polls!)
  action captureCont(w: int): bool = all {
    c_state.get(w) == 0,
    cont_life == 0,
    not(r_fast_present),
    waiter_resumes == 0,
    not(fd_event_pending),
    cont_life' = 1,
    brk_links_rawk' = brk_links_rawk.set(w, true),
    poll_corrupted' = poll_corrupted,
    r_fast_present' = r_fast_present,
    has_waiter' = has_waiter,
    blocking_owner' = blocking_owner,
    nowait_owner' = nowait_owner,
    driver_sleeping' = driver_sleeping,
    ev_user_pending' = ev_user_pending,
    fd_event_pending' = fd_event_pending,
    shutdown' = shutdown,
    r_gen' = r_gen,
    waiter_resumes' = waiter_resumes,
    c_state' = c_state,
    dq_cnt' = dq_cnt,
    lifo_has' = lifo_has,
    saved_seq' = saved_seq,
    seq' = seq,
    waiters' = waiters,
    waking' = waking,
    blocking_has_ev' = blocking_has_ev,
    nowait_has_ev' = nowait_has_ev,
  }

  // 1b. Publish raw-k to FD slot via Protocol A (graft-before-publish) OR
  //     Protocol B (atomic no-poll C publish + inline switch/no-poll-graft).
  //     Both sever brk_links_rawk[w] atomically before any post-publish poll!
  action parkIoWaiter(w: int): bool = all {
    c_state.get(w) == 0,
    cont_life == 1,
    brk_links_rawk.get(w),
    not(r_fast_present),
    waiter_resumes == 0,
    not(fd_event_pending),
    cont_life' = 2,
    brk_links_rawk' = brk_links_rawk.set(w, false),
    poll_corrupted' = poll_corrupted,
    r_fast_present' = true,
    has_waiter' = true,
    blocking_owner' = blocking_owner,
    nowait_owner' = nowait_owner,
    driver_sleeping' = driver_sleeping,
    ev_user_pending' = ev_user_pending,
    fd_event_pending' = fd_event_pending,
    shutdown' = shutdown,
    r_gen' = r_gen,
    waiter_resumes' = 0,
    c_state' = c_state,
    dq_cnt' = dq_cnt,
    lifo_has' = lifo_has,
    saved_seq' = saved_seq,
    seq' = seq,
    waiters' = waiters,
    waking' = waking,
    blocking_has_ev' = blocking_has_ev,
    nowait_has_ev' = nowait_has_ev,
  }

  // 1c. Any active carrier executes a GC / stack-limit poll: MUST NEVER observe
  //     a reclaimed one-shot span still linked from its active break frame!
  action carrierGcPoll(w: int): bool = all {
    c_state.get(w) == 0,
    poll_corrupted' = (poll_corrupted or (brk_links_rawk.get(w) and (cont_life == 2 or cont_life == 3))),
    cont_life' = cont_life,
    brk_links_rawk' = brk_links_rawk,
    r_fast_present' = r_fast_present,
    has_waiter' = has_waiter,
    blocking_owner' = blocking_owner,
    nowait_owner' = nowait_owner,
    driver_sleeping' = driver_sleeping,
    ev_user_pending' = ev_user_pending,
    fd_event_pending' = fd_event_pending,
    shutdown' = shutdown,
    r_gen' = r_gen,
    waiter_resumes' = waiter_resumes,
    c_state' = c_state,
    dq_cnt' = dq_cnt,
    lifo_has' = lifo_has,
    saved_seq' = saved_seq,
    seq' = seq,
    waiters' = waiters,
    waking' = waking,
    blocking_has_ev' = blocking_has_ev,
    nowait_has_ev' = nowait_has_ev,
  }

  // 2. Kernel delivers a ready edge on the FD
  action osFdEdgeArrives = all {
    not(fd_event_pending),
    fd_event_pending' = true,
    // If blocking driver is sleeping, kernel wakes it too
    driver_sleeping' = if (driver_sleeping == 1) 2 else driver_sleeping,
    blocking_owner' = blocking_owner,
    nowait_owner' = nowait_owner,
    ev_user_pending' = ev_user_pending,
    shutdown' = shutdown,
    r_gen' = r_gen,
    has_waiter' = has_waiter,
    r_fast_present' = r_fast_present,
    waiter_resumes' = waiter_resumes,
    c_state' = c_state,
    dq_cnt' = dq_cnt,
    lifo_has' = lifo_has,
    saved_seq' = saved_seq,
    seq' = seq,
    waiters' = waiters,
    waking' = waking,
    blocking_has_ev' = blocking_has_ev,
    nowait_has_ev' = nowait_has_ev,
    cont_life' = cont_life,
    brk_links_rawk' = brk_links_rawk,
    poll_corrupted' = poll_corrupted,
  }

  // 3. Idle active carrier acquires blocking_locked and enters kevent(2ms)
  action enterBlockingDriver(w: int): bool = all {
    not(shutdown),
    c_state.get(w) == 0,
    blocking_owner == -1,
    nowait_owner != w,
    blocking_owner' = w,
    driver_sleeping' = if (fd_event_pending or ev_user_pending) 2 else 1,
    c_state' = c_state.set(w, 2),
    nowait_owner' = nowait_owner,
    ev_user_pending' = ev_user_pending,
    fd_event_pending' = fd_event_pending,
    shutdown' = shutdown,
    r_gen' = r_gen,
    has_waiter' = has_waiter,
    r_fast_present' = r_fast_present,
    waiter_resumes' = waiter_resumes,
    dq_cnt' = dq_cnt,
    lifo_has' = lifo_has,
    saved_seq' = saved_seq,
    seq' = seq,
    waiters' = waiters,
    waking' = waking,
    blocking_has_ev' = false,
    nowait_has_ev' = nowait_has_ev,
    cont_life' = cont_life,
    brk_links_rawk' = brk_links_rawk,
    poll_corrupted' = poll_corrupted,
  }

  // 4. Active carrier acquires nowait_locked EVEN WHILE blocking_owner != -1!
  //    Consumes fd_event_pending and/or ev_user_pending.
  //    CRITICAL: if it consumes ev_user_pending while driver_sleeping != 0,
  //    it IMMEDIATELY re-triggers ev_user_pending' = true (wake-forwarding)!
  action runNowaitPoll(w: int): bool = all {
    c_state.get(w) == 0,
    nowait_owner == -1,
    blocking_owner != w,
    not(nowait_has_ev),
    val got_fd = fd_event_pending
    val got_wake = ev_user_pending
    all {
      nowait_owner' = w,
      fd_event_pending' = false,
      // Wake-forwarding invariant: re-trigger EVFILT_USER if driver_sleeping != 0!
      ev_user_pending' = if (got_wake and driver_sleeping != 0) true else ev_user_pending,
      r_gen' = if (got_fd) r_gen + 1 else r_gen,
      nowait_has_ev' = (got_fd and has_waiter),
      blocking_owner' = blocking_owner,
      driver_sleeping' = if (got_wake and driver_sleeping == 1) 2 else driver_sleeping,
      shutdown' = shutdown,
      has_waiter' = has_waiter,
      r_fast_present' = r_fast_present,
      waiter_resumes' = waiter_resumes,
      c_state' = c_state,
      dq_cnt' = dq_cnt,
      lifo_has' = lifo_has,
      saved_seq' = saved_seq,
      seq' = seq,
      waiters' = waiters,
      waking' = waking,
      blocking_has_ev' = blocking_has_ev,
      cont_life' = cont_life,
      brk_links_rawk' = brk_links_rawk,
      poll_corrupted' = poll_corrupted,
    }
  }

  // 5. Nowait poller releases nowait_locked and dispatches under stripe lock (atomic pop of r_fast)
  action finishNowaitDispatch(w: int): bool = all {
    nowait_owner == w,
    nowait_owner' = -1,
    nowait_has_ev' = false,
    if (nowait_has_ev and r_fast_present) {
      all {
        r_fast_present' = false,
        has_waiter' = false,
        waiter_resumes' = waiter_resumes + 1,
        cont_life' = 3,
      }
    } else {
      all {
        r_fast_present' = r_fast_present,
        has_waiter' = has_waiter,
        waiter_resumes' = waiter_resumes,
        cont_life' = cont_life,
      }
    },
    blocking_owner' = blocking_owner,
    driver_sleeping' = driver_sleeping,
    ev_user_pending' = ev_user_pending,
    fd_event_pending' = fd_event_pending,
    shutdown' = shutdown,
    r_gen' = r_gen,
    c_state' = c_state,
    dq_cnt' = dq_cnt,
    lifo_has' = lifo_has,
    saved_seq' = saved_seq,
    seq' = seq,
    waiters' = waiters,
    waking' = waking,
    blocking_has_ev' = blocking_has_ev,
    brk_links_rawk' = brk_links_rawk,
    poll_corrupted' = poll_corrupted,
  }

  // 6. Blocking driver wakes from kevent(2ms) on fd event, EVFILT_USER, or shutdown
  action wakeBlockingDriver(w: int): bool = all {
    blocking_owner == w,
    c_state.get(w) == 2,
    not(blocking_has_ev),
    driver_sleeping == 2 or fd_event_pending or ev_user_pending or shutdown,
    val got_fd = fd_event_pending
    all {
      fd_event_pending' = false,
      ev_user_pending' = false,
      driver_sleeping' = 0,
      r_gen' = if (got_fd) r_gen + 1 else r_gen,
      blocking_has_ev' = (got_fd and has_waiter),
      blocking_owner' = blocking_owner,
      nowait_owner' = nowait_owner,
      shutdown' = shutdown,
      has_waiter' = has_waiter,
      r_fast_present' = r_fast_present,
      waiter_resumes' = waiter_resumes,
      c_state' = c_state,
      dq_cnt' = dq_cnt,
      lifo_has' = lifo_has,
      saved_seq' = saved_seq,
      seq' = seq,
      waiters' = waiters,
      waking' = waking,
      nowait_has_ev' = nowait_has_ev,
      cont_life' = cont_life,
      brk_links_rawk' = brk_links_rawk,
      poll_corrupted' = poll_corrupted,
    }
  }

  // 7. Blocking driver finishes dispatch under stripe lock and releases blocking_owner
  action finishBlockingDispatch(w: int): bool = all {
    blocking_owner == w,
    c_state.get(w) == 2,
    driver_sleeping == 0,
    blocking_owner' = -1,
    blocking_has_ev' = false,
    c_state' = c_state.set(w, 0),
    if (blocking_has_ev and r_fast_present) {
      all {
        r_fast_present' = false,
        has_waiter' = false,
        waiter_resumes' = waiter_resumes + 1,
        cont_life' = 3,
      }
    } else {
      all {
        r_fast_present' = r_fast_present,
        has_waiter' = has_waiter,
        waiter_resumes' = waiter_resumes,
        cont_life' = cont_life,
      }
    },
    nowait_owner' = nowait_owner,
    driver_sleeping' = 0,
    ev_user_pending' = ev_user_pending,
    fd_event_pending' = fd_event_pending,
    shutdown' = shutdown,
    r_gen' = r_gen,
    dq_cnt' = dq_cnt,
    lifo_has' = lifo_has,
    saved_seq' = saved_seq,
    seq' = seq,
    waiters' = waiters,
    waking' = waking,
    nowait_has_ev' = nowait_has_ev,
    brk_links_rawk' = brk_links_rawk,
    poll_corrupted' = poll_corrupted,
  }

  // 8. Reset resumed waiter cycle (fiber completed its read and is ready for next park)
  action completeResumedWaiter = all {
    waiter_resumes == 1,
    not(r_fast_present),
    not(blocking_has_ev),
    not(nowait_has_ev),
    waiter_resumes' = 0,
    cont_life' = 0,
    brk_links_rawk' = brk_links_rawk,
    poll_corrupted' = poll_corrupted,
    blocking_owner' = blocking_owner,
    nowait_owner' = nowait_owner,
    driver_sleeping' = driver_sleeping,
    ev_user_pending' = ev_user_pending,
    fd_event_pending' = fd_event_pending,
    shutdown' = shutdown,
    r_gen' = r_gen,
    has_waiter' = has_waiter,
    r_fast_present' = r_fast_present,
    c_state' = c_state,
    dq_cnt' = dq_cnt,
    lifo_has' = lifo_has,
    saved_seq' = saved_seq,
    seq' = seq,
    waiters' = waiters,
    waking' = waking,
    blocking_has_ev' = blocking_has_ev,
    nowait_has_ev' = nowait_has_ev,
  }

  // 9. Channel inline LIFO switch with non-empty dq -> coalesced wake_one!
  action chInlineLifoSwitchWithDq(w: int): bool = all {
    c_state.get(w) == 0,
    lifo_has.get(w),
    dq_cnt.get(w) > 0,
    // Keep lifo hot (partner bounces back into lifo), wake 1 sleeping peer for dq!
    if (waiters > 0 and waking == 0) {
      all {
        waking' = 1,
        seq' = seq + 1,
      }
    } else {
      all {
        waking' = waking,
        seq' = seq,
      }
    },
    blocking_owner' = blocking_owner,
    nowait_owner' = nowait_owner,
    driver_sleeping' = driver_sleeping,
    ev_user_pending' = ev_user_pending,
    fd_event_pending' = fd_event_pending,
    shutdown' = shutdown,
    r_gen' = r_gen,
    has_waiter' = has_waiter,
    r_fast_present' = r_fast_present,
    waiter_resumes' = waiter_resumes,
    c_state' = c_state,
    dq_cnt' = dq_cnt,
    lifo_has' = lifo_has,
    saved_seq' = saved_seq,
    waiters' = waiters,
    blocking_has_ev' = blocking_has_ev,
    nowait_has_ev' = nowait_has_ev,
    cont_life' = cont_life,
    brk_links_rawk' = brk_links_rawk,
    poll_corrupted' = poll_corrupted,
  }

  // 10. Push stacked channel pair onto carrier w
  action stackChannelPair(w: int): bool = all {
    c_state.get(w) == 0,
    dq_cnt.get(w) < 2,
    dq_cnt' = dq_cnt.set(w, dq_cnt.get(w) + 1),
    lifo_has' = lifo_has.set(w, true),
    // Also trigger coalesced wake_one when stacking into dq
    if (waiters > 0 and waking == 0) {
      all { waking' = 1, seq' = seq + 1 }
    } else {
      all { waking' = waking, seq' = seq }
    },
    blocking_owner' = blocking_owner,
    nowait_owner' = nowait_owner,
    driver_sleeping' = driver_sleeping,
    ev_user_pending' = ev_user_pending,
    fd_event_pending' = fd_event_pending,
    shutdown' = shutdown,
    r_gen' = r_gen,
    has_waiter' = has_waiter,
    r_fast_present' = r_fast_present,
    waiter_resumes' = waiter_resumes,
    c_state' = c_state,
    saved_seq' = saved_seq,
    waiters' = waiters,
    blocking_has_ev' = blocking_has_ev,
    nowait_has_ev' = nowait_has_ev,
    cont_life' = cont_life,
    brk_links_rawk' = brk_links_rawk,
    poll_corrupted' = poll_corrupted,
  }

  // 11. Idle carrier parks in ulock_wait (only when no dq work visible)
  action parkCarrierUlock(w: int): bool = all {
    not(shutdown),
    c_state.get(w) == 0,
    nowait_owner != w,
    WORKERS.forall(u => dq_cnt.get(u) == 0),
    c_state' = c_state.set(w, 1),
    saved_seq' = saved_seq.set(w, seq),
    waiters' = waiters + 1,
    waking' = waking,
    seq' = seq,
    blocking_owner' = blocking_owner,
    nowait_owner' = nowait_owner,
    driver_sleeping' = driver_sleeping,
    ev_user_pending' = ev_user_pending,
    fd_event_pending' = fd_event_pending,
    shutdown' = shutdown,
    r_gen' = r_gen,
    has_waiter' = has_waiter,
    r_fast_present' = r_fast_present,
    waiter_resumes' = waiter_resumes,
    dq_cnt' = dq_cnt,
    lifo_has' = lifo_has,
    blocking_has_ev' = blocking_has_ev,
    nowait_has_ev' = nowait_has_ev,
    cont_life' = cont_life,
    brk_links_rawk' = brk_links_rawk,
    poll_corrupted' = poll_corrupted,
  }

  // 12. Sleeping carrier wakes on seq != saved_seq and steals queued pair
  action wakeCarrierAndSteal(w: int, v: int): bool = all {
    c_state.get(w) == 1,
    saved_seq.get(w) != seq,
    c_state' = c_state.set(w, 0),
    waiters' = waiters - 1,
    waking' = if (waking > 0) (if (waking - 1 > waiters - 1) waiters - 1 else waking - 1) else 0,
    dq_cnt' = if (dq_cnt.get(v) > 0) dq_cnt.set(v, dq_cnt.get(v) - 1) else dq_cnt,
    blocking_owner' = blocking_owner,
    nowait_owner' = nowait_owner,
    driver_sleeping' = driver_sleeping,
    ev_user_pending' = ev_user_pending,
    fd_event_pending' = fd_event_pending,
    shutdown' = shutdown,
    r_gen' = r_gen,
    has_waiter' = has_waiter,
    r_fast_present' = r_fast_present,
    waiter_resumes' = waiter_resumes,
    lifo_has' = lifo_has,
    saved_seq' = saved_seq,
    seq' = seq,
    blocking_has_ev' = blocking_has_ev,
    nowait_has_ev' = nowait_has_ev,
    cont_life' = cont_life,
    brk_links_rawk' = brk_links_rawk,
    poll_corrupted' = poll_corrupted,
  }

  // 13. Shutdown: sets shutdown=true, triggers EVFILT_USER, wakes all ulock sleepers
  action triggerShutdown = all {
    not(shutdown),
    shutdown' = true,
    ev_user_pending' = true,
    driver_sleeping' = if (driver_sleeping == 1) 2 else driver_sleeping,
    seq' = seq + 1,
    waking' = waiters,
    blocking_owner' = blocking_owner,
    nowait_owner' = nowait_owner,
    fd_event_pending' = fd_event_pending,
    r_gen' = r_gen,
    has_waiter' = has_waiter,
    r_fast_present' = r_fast_present,
    waiter_resumes' = waiter_resumes,
    c_state' = c_state,
    dq_cnt' = dq_cnt,
    lifo_has' = lifo_has,
    saved_seq' = saved_seq,
    waiters' = waiters,
    blocking_has_ev' = blocking_has_ev,
    nowait_has_ev' = nowait_has_ev,
    cont_life' = cont_life,
    brk_links_rawk' = brk_links_rawk,
    poll_corrupted' = poll_corrupted,
  }

  action step = any {
    osFdEdgeArrives,
    completeResumedWaiter,
    triggerShutdown,
    nondet w = oneOf(WORKERS)
    any {
      captureCont(w),
      parkIoWaiter(w),
      carrierGcPoll(w),
      enterBlockingDriver(w),
      runNowaitPoll(w),
      finishNowaitDispatch(w),
      wakeBlockingDriver(w),
      finishBlockingDispatch(w),
      chInlineLifoSwitchWithDq(w),
      stackChannelPair(w),
      parkCarrierUlock(w),
      nondet v = oneOf(WORKERS)
      wakeCarrierAndSteal(w, v),
    },
  }

  // ===== Safety & Liveness Invariants =====

  val invWaiterAtMostOnce: bool = waiter_resumes <= 1

  val invDisjointOwners: bool =
    blocking_owner == -1 or nowait_owner != blocking_owner

  val invNoStrandedShutdownDriver: bool =
    (shutdown and driver_sleeping == 1) implies ev_user_pending

  val invWakingBounds: bool =
    0 <= waking and waking <= waiters and waiters <= W

  val invStackedPairWakesPeer: bool =
    (WORKERS.exists(w => dq_cnt.get(w) > 0) and waiters > 0) implies
      (waking > 0 or WORKERS.exists(u => c_state.get(u) == 1 and saved_seq.get(u) != seq))

  val invNoDanglingBreakLink: bool =
    not(poll_corrupted) and
    WORKERS.forall(w => brk_links_rawk.get(w) implies (cont_life == 1))

  val invAll: bool =
    invWaiterAtMostOnce and invDisjointOwners and
    invNoStrandedShutdownDriver and invWakingBounds and
    invStackedPairWakesPeer and invNoDanglingBreakLink
}
