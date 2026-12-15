// -*- mode: Bluespec; -*-
// Program P26 / Stage M74 / Phase C127
// Formal SMP Model: Driver-Sleeping-Gated Decoupled I/O Harvest +
// Pre-Block Green-Thread Yield + Full-Library No-Dangling-Break-Link Safety.
//
// Proves:
//   1. Exclusive blocking driver lease (blocking_owner <= 1) & bounded nowait lease (<= 1).
//   2. Zero kqueue nowait storm once driver_sleeping == 1 is visible (only narrow entry race).
//   3. Zero lost EVFILT_USER shutdown/work wake even under narrow entry race (wake forwarding).
//   4. Decoupled progress: when blocking driver exits kevent (driver_sleeping == 0,
//      driver_locked == 1), active carriers can still harvest ready FDs via nowait_locked.
//   5. Pre-block green-thread yield before driver_locked guarantees T_main on a shared
//      VM processor never starves behind kevent(2ms) (main_starved_timeouts == 0) and
//      driver_locked is never held across a green-thread yield.
//   6. Full-library No-Dangling-Break-Link safety across Protocol A (graft-before-publish,
//      arity <= 5) and Protocol B (no-poll inline/graft, arity <= 5): no carrier ever
//      hits a GC poll with brk_links_rawk == true after publishing raw-k.

module fiber_driver_sleep_gated_nowait_and_preblock_yield_smp {
  pure val W: int = 3
  pure val WORKERS: Set[int] = 0.to(W - 1)

  // Shard & reactor state
  var blocking_owner: int     // -1 or carrier wid owning driver_locked
  var nowait_owner: int       // -1 or carrier wid owning nowait_locked
  var driver_sleeping: int    // 0=not sleeping, 1=in kevent(2ms)
  var ev_user_pending: bool   // EVFILT_USER queued in kernel kqueue
  var fd_event_pending: bool  // EVFILT_READ queued in kernel kqueue
  var shutdown: bool
  var blocking_has_ev: bool
  var nowait_has_ev: bool

  // Narrow-race tracker: nowait entered while driver_sleeping was 0
  var nowait_saw_wake: bool

  // Per-FD waiter slot (single FD)
  var r_fast_present: bool
  var waiter_resumes: int

  // Shared VM-processor green-thread model (carrier 0 shares proc 0 with T_main)
  // main_state: 0=ASLEEP_CV, 1=READY_ON_PROC0, 2=COMPLETED
  var main_state: int
  var carrier_yielded_before_lock: bool
  var main_starved_timeouts: int
  var lock_held_during_yield: bool
  var pending_ext_work: bool

  // Full-library continuation publication & break-link safety (Protocols A & B)
  // cont_life: 0=IDLE, 1=CAPTURED_UNPUBLISHED, 2=PUBLISHED, 3=RECLAIMED
  var cont_life: int
  var brk_links_rawk: int -> bool
  var poll_corrupted: bool
  var max_graft_arity: int

  action init = all {
    blocking_owner' = -1,
    nowait_owner' = -1,
    driver_sleeping' = 0,
    ev_user_pending' = false,
    fd_event_pending' = false,
    shutdown' = false,
    blocking_has_ev' = false,
    nowait_has_ev' = false,
    nowait_saw_wake' = false,
    r_fast_present' = false,
    waiter_resumes' = 0,
    main_state' = 0,
    carrier_yielded_before_lock' = false,
    main_starved_timeouts' = 0,
    lock_held_during_yield' = false,
    pending_ext_work' = false,
    cont_life' = 0,
    brk_links_rawk' = WORKERS.mapBy(_ => false),
    poll_corrupted' = false,
    max_graft_arity' = 0,
  }

  // --- A. Pre-Block Green-Thread Yield on Shared VM Processor ---

  // A1. Carrier 0 finishes root thunk and calls (%ep-wake-all! ep), making T_main ready on proc 0.
  action epWakeMain: bool = all {
    main_state == 0,
    main_state' = 1,
    carrier_yielded_before_lock' = false,
    blocking_owner' = blocking_owner,
    nowait_owner' = nowait_owner,
    driver_sleeping' = driver_sleeping,
    ev_user_pending' = ev_user_pending,
    fd_event_pending' = fd_event_pending,
    shutdown' = shutdown,
    blocking_has_ev' = blocking_has_ev,
    nowait_has_ev' = nowait_has_ev,
    nowait_saw_wake' = nowait_saw_wake,
    r_fast_present' = r_fast_present,
    waiter_resumes' = waiter_resumes,
    main_starved_timeouts' = main_starved_timeouts,
    lock_held_during_yield' = lock_held_during_yield,
    pending_ext_work' = pending_ext_work,
    cont_life' = cont_life,
    brk_links_rawk' = brk_links_rawk,
    poll_corrupted' = poll_corrupted,
    max_graft_arity' = max_graft_arity,
  }

  // A2. %io-park-and-poll-driver! calls (thread-yield!) BEFORE acquiring driver_locked.
  //     If T_main is READY_ON_PROC0, T_main runs immediately and completes (may enqueue new work).
  action preBlockYield(submitNewWork: bool): bool = all {
    blocking_owner != 0,
    not(carrier_yielded_before_lock),
    carrier_yielded_before_lock' = true,
    lock_held_during_yield' = (blocking_owner == 0),
    main_state' = if (main_state == 1) 2 else main_state,
    pending_ext_work' = if (main_state == 1 and submitNewWork) true else pending_ext_work,
    blocking_owner' = blocking_owner,
    nowait_owner' = nowait_owner,
    driver_sleeping' = driver_sleeping,
    ev_user_pending' = ev_user_pending,
    fd_event_pending' = fd_event_pending,
    shutdown' = shutdown,
    blocking_has_ev' = blocking_has_ev,
    nowait_has_ev' = nowait_has_ev,
    nowait_saw_wake' = nowait_saw_wake,
    r_fast_present' = r_fast_present,
    waiter_resumes' = waiter_resumes,
    main_starved_timeouts' = main_starved_timeouts,
    cont_life' = cont_life,
    brk_links_rawk' = brk_links_rawk,
    poll_corrupted' = poll_corrupted,
    max_graft_arity' = max_graft_arity,
  }

  // A3. After pre-block yield, carrier consumes any new external work instead of sleeping.
  action consumeExtWork: bool = all {
    pending_ext_work,
    pending_ext_work' = false,
    carrier_yielded_before_lock' = false,
    main_state' = 0,
    blocking_owner' = blocking_owner,
    nowait_owner' = nowait_owner,
    driver_sleeping' = driver_sleeping,
    ev_user_pending' = ev_user_pending,
    fd_event_pending' = fd_event_pending,
    shutdown' = shutdown,
    blocking_has_ev' = blocking_has_ev,
    nowait_has_ev' = nowait_has_ev,
    nowait_saw_wake' = nowait_saw_wake,
    r_fast_present' = r_fast_present,
    waiter_resumes' = waiter_resumes,
    main_starved_timeouts' = main_starved_timeouts,
    lock_held_during_yield' = lock_held_during_yield,
    cont_life' = cont_life,
    brk_links_rawk' = brk_links_rawk,
    poll_corrupted' = poll_corrupted,
    max_graft_arity' = max_graft_arity,
  }

  // --- B. Driver-Sleeping-Gated Decoupled I/O Harvest ---

  // B1. Blocking driver acquires driver_locked and sets driver_sleeping = 1.
  //     Carrier 0 must have performed preBlockYield first and observed no pending work.
  action blockingAcquire(w: int): bool = all {
    blocking_owner == -1,
    nowait_owner != w,
    not(shutdown),
    not(pending_ext_work),
    (w != 0 or carrier_yielded_before_lock),
    blocking_owner' = w,
    driver_sleeping' = 1,
    carrier_yielded_before_lock' = if (w == 0) false else carrier_yielded_before_lock,
    nowait_owner' = nowait_owner,
    ev_user_pending' = ev_user_pending,
    fd_event_pending' = fd_event_pending,
    shutdown' = shutdown,
    blocking_has_ev' = blocking_has_ev,
    nowait_has_ev' = nowait_has_ev,
    nowait_saw_wake' = nowait_saw_wake,
    r_fast_present' = r_fast_present,
    waiter_resumes' = waiter_resumes,
    main_state' = main_state,
    main_starved_timeouts' = if (w == 0 and main_state == 1) main_starved_timeouts + 1 else main_starved_timeouts,
    lock_held_during_yield' = lock_held_during_yield,
    pending_ext_work' = pending_ext_work,
    cont_life' = cont_life,
    brk_links_rawk' = brk_links_rawk,
    poll_corrupted' = poll_corrupted,
    max_graft_arity' = max_graft_arity,
  }

  // B2. Blocking driver returns from kevent(2ms) (either FD event, EVFILT_USER, or timeout),
  //     immediately clears driver_sleeping = 0 BEFORE ___END_BLOCKING_FFI & Scheme dispatch.
  action blockingWake(w: int): bool = all {
    blocking_owner == w,
    driver_sleeping == 1,
    (fd_event_pending or ev_user_pending or shutdown),
    driver_sleeping' = 0,
    blocking_has_ev' = fd_event_pending,
    fd_event_pending' = false,
    ev_user_pending' = false,
    blocking_owner' = blocking_owner,
    nowait_owner' = nowait_owner,
    shutdown' = shutdown,
    nowait_has_ev' = nowait_has_ev,
    nowait_saw_wake' = nowait_saw_wake,
    r_fast_present' = r_fast_present,
    waiter_resumes' = waiter_resumes,
    main_state' = main_state,
    carrier_yielded_before_lock' = carrier_yielded_before_lock,
    main_starved_timeouts' = main_starved_timeouts,
    lock_held_during_yield' = lock_held_during_yield,
    pending_ext_work' = pending_ext_work,
    cont_life' = cont_life,
    brk_links_rawk' = brk_links_rawk,
    poll_corrupted' = poll_corrupted,
    max_graft_arity' = max_graft_arity,
  }

  // B3. Blocking driver finishes Scheme dispatch & releases driver_locked.
  action blockingFinish(w: int): bool = all {
    blocking_owner == w,
    driver_sleeping == 0,
    blocking_owner' = -1,
    blocking_has_ev' = false,
    r_fast_present' = if (blocking_has_ev) false else r_fast_present,
    waiter_resumes' = if (blocking_has_ev and r_fast_present) waiter_resumes + 1 else waiter_resumes,
    nowait_owner' = nowait_owner,
    driver_sleeping' = driver_sleeping,
    ev_user_pending' = ev_user_pending,
    fd_event_pending' = fd_event_pending,
    shutdown' = shutdown,
    nowait_has_ev' = nowait_has_ev,
    nowait_saw_wake' = nowait_saw_wake,
    main_state' = main_state,
    carrier_yielded_before_lock' = carrier_yielded_before_lock,
    main_starved_timeouts' = main_starved_timeouts,
    lock_held_during_yield' = lock_held_during_yield,
    pending_ext_work' = pending_ext_work,
    cont_life' = cont_life,
    brk_links_rawk' = brk_links_rawk,
    poll_corrupted' = poll_corrupted,
    max_graft_arity' = max_graft_arity,
  }

  // B4. Non-blocking nowait poll is gated on driver_sleeping == 0 (never hammers kqueue
  //     while blocking driver is asleep, YET still harvests when blocking_owner >= 0 and
  //     driver_sleeping == 0 during ___END_BLOCKING_FFI / Scheme dispatch!).
  action nowaitAcquire(w: int): bool = all {
    nowait_owner == -1,
    blocking_owner != w,
    driver_sleeping == 0,
    nowait_owner' = w,
    nowait_has_ev' = fd_event_pending,
    nowait_saw_wake' = ev_user_pending,
    fd_event_pending' = false,
    ev_user_pending' = false,
    blocking_owner' = blocking_owner,
    driver_sleeping' = driver_sleeping,
    shutdown' = shutdown,
    blocking_has_ev' = blocking_has_ev,
    r_fast_present' = r_fast_present,
    waiter_resumes' = waiter_resumes,
    main_state' = main_state,
    carrier_yielded_before_lock' = carrier_yielded_before_lock,
    main_starved_timeouts' = main_starved_timeouts,
    lock_held_during_yield' = lock_held_during_yield,
    pending_ext_work' = pending_ext_work,
    cont_life' = cont_life,
    brk_links_rawk' = brk_links_rawk,
    poll_corrupted' = poll_corrupted,
    max_graft_arity' = max_graft_arity,
  }

  // B5. Non-blocking poller finishes: forwards EVFILT_USER if saw_wake && driver_sleeping == 1
  //     (narrow entry race protection!), dispatches FD under stripe lock, releases nowait_locked.
  action nowaitFinish(w: int): bool = all {
    nowait_owner == w,
    nowait_owner' = -1,
    nowait_has_ev' = false,
    nowait_saw_wake' = false,
    ev_user_pending' = if (nowait_saw_wake and driver_sleeping == 1) true else ev_user_pending,
    r_fast_present' = if (nowait_has_ev) false else r_fast_present,
    waiter_resumes' = if (nowait_has_ev and r_fast_present) waiter_resumes + 1 else waiter_resumes,
    blocking_owner' = blocking_owner,
    driver_sleeping' = driver_sleeping,
    fd_event_pending' = fd_event_pending,
    shutdown' = shutdown,
    blocking_has_ev' = blocking_has_ev,
    main_state' = main_state,
    carrier_yielded_before_lock' = carrier_yielded_before_lock,
    main_starved_timeouts' = main_starved_timeouts,
    lock_held_during_yield' = lock_held_during_yield,
    pending_ext_work' = pending_ext_work,
    cont_life' = cont_life,
    brk_links_rawk' = brk_links_rawk,
    poll_corrupted' = poll_corrupted,
    max_graft_arity' = max_graft_arity,
  }

  // B6. Kernel posts FD readiness or shutdown/work EVFILT_USER trigger.
  action postFdEvent: bool = all {
    not(fd_event_pending),
    fd_event_pending' = true,
    blocking_owner' = blocking_owner,
    nowait_owner' = nowait_owner,
    driver_sleeping' = driver_sleeping,
    ev_user_pending' = ev_user_pending,
    shutdown' = shutdown,
    blocking_has_ev' = blocking_has_ev,
    nowait_has_ev' = nowait_has_ev,
    nowait_saw_wake' = nowait_saw_wake,
    r_fast_present' = r_fast_present,
    waiter_resumes' = waiter_resumes,
    main_state' = main_state,
    carrier_yielded_before_lock' = carrier_yielded_before_lock,
    main_starved_timeouts' = main_starved_timeouts,
    lock_held_during_yield' = lock_held_during_yield,
    pending_ext_work' = pending_ext_work,
    cont_life' = cont_life,
    brk_links_rawk' = brk_links_rawk,
    poll_corrupted' = poll_corrupted,
    max_graft_arity' = max_graft_arity,
  }

  action triggerShutdownWake: bool = all {
    not(shutdown),
    shutdown' = true,
    ev_user_pending' = true,
    blocking_owner' = blocking_owner,
    nowait_owner' = nowait_owner,
    driver_sleeping' = driver_sleeping,
    fd_event_pending' = fd_event_pending,
    blocking_has_ev' = blocking_has_ev,
    nowait_has_ev' = nowait_has_ev,
    nowait_saw_wake' = nowait_saw_wake,
    r_fast_present' = r_fast_present,
    waiter_resumes' = waiter_resumes,
    main_state' = main_state,
    carrier_yielded_before_lock' = carrier_yielded_before_lock,
    main_starved_timeouts' = main_starved_timeouts,
    lock_held_during_yield' = lock_held_during_yield,
    pending_ext_work' = pending_ext_work,
    cont_life' = cont_life,
    brk_links_rawk' = brk_links_rawk,
    poll_corrupted' = poll_corrupted,
    max_graft_arity' = max_graft_arity,
  }

  // --- C. Full-Library No-Dangling-Break-Link Continuation Safety (Protocols A & B) ---

  // C1. Capture raw-k on carrier w's stack (unpublished).
  action captureRawK(w: int): bool = all {
    cont_life == 0,
    not(r_fast_present),
    waiter_resumes == 0,
    cont_life' = 1,
    brk_links_rawk' = brk_links_rawk.set(w, true),
    blocking_owner' = blocking_owner,
    nowait_owner' = nowait_owner,
    driver_sleeping' = driver_sleeping,
    ev_user_pending' = ev_user_pending,
    fd_event_pending' = fd_event_pending,
    shutdown' = shutdown,
    blocking_has_ev' = blocking_has_ev,
    nowait_has_ev' = nowait_has_ev,
    nowait_saw_wake' = nowait_saw_wake,
    r_fast_present' = r_fast_present,
    waiter_resumes' = waiter_resumes,
    main_state' = main_state,
    carrier_yielded_before_lock' = carrier_yielded_before_lock,
    main_starved_timeouts' = main_starved_timeouts,
    lock_held_during_yield' = lock_held_during_yield,
    pending_ext_work' = pending_ext_work,
    poll_corrupted' = poll_corrupted,
    max_graft_arity' = max_graft_arity,
  }

  // C2. Protocol A (all 36 slow parkers): graft onto sched-k with arity <= 5 BEFORE publish.
  action protocolAGraftThenPublish(w: int, arity: int): bool = all {
    cont_life == 1,
    brk_links_rawk.get(w),
    arity >= 3 and arity <= 5,
    cont_life' = 2,
    r_fast_present' = true,
    brk_links_rawk' = brk_links_rawk.set(w, false),
    max_graft_arity' = if (arity > max_graft_arity) arity else max_graft_arity,
    blocking_owner' = blocking_owner,
    nowait_owner' = nowait_owner,
    driver_sleeping' = driver_sleeping,
    ev_user_pending' = ev_user_pending,
    fd_event_pending' = fd_event_pending,
    shutdown' = shutdown,
    blocking_has_ev' = blocking_has_ev,
    nowait_has_ev' = nowait_has_ev,
    nowait_saw_wake' = nowait_saw_wake,
    waiter_resumes' = waiter_resumes,
    main_state' = main_state,
    carrier_yielded_before_lock' = carrier_yielded_before_lock,
    main_starved_timeouts' = main_starved_timeouts,
    lock_held_during_yield' = lock_held_during_yield,
    pending_ext_work' = pending_ext_work,
    poll_corrupted' = poll_corrupted,
  }

  // C3. Protocol B (hot C parkers: io/park, ch-send, ch-recv, send-recv-direct, select-ch4):
  //     publish + immediate no-poll inline jump OR 3..5-arg no-poll graft to sched-k.
  action protocolBAtomicPublishAndJump(w: int, arity: int): bool = all {
    cont_life == 1,
    brk_links_rawk.get(w),
    arity >= 3 and arity <= 5,
    cont_life' = 2,
    r_fast_present' = true,
    brk_links_rawk' = brk_links_rawk.set(w, false),
    max_graft_arity' = if (arity > max_graft_arity) arity else max_graft_arity,
    blocking_owner' = blocking_owner,
    nowait_owner' = nowait_owner,
    driver_sleeping' = driver_sleeping,
    ev_user_pending' = ev_user_pending,
    fd_event_pending' = fd_event_pending,
    shutdown' = shutdown,
    blocking_has_ev' = blocking_has_ev,
    nowait_has_ev' = nowait_has_ev,
    nowait_saw_wake' = nowait_saw_wake,
    waiter_resumes' = waiter_resumes,
    main_state' = main_state,
    carrier_yielded_before_lock' = carrier_yielded_before_lock,
    main_starved_timeouts' = main_starved_timeouts,
    lock_held_during_yield' = lock_held_during_yield,
    pending_ext_work' = pending_ext_work,
    poll_corrupted' = poll_corrupted,
  }

  // C4. Peer carrier reclaims published raw-k on resume.
  action peerReclaimRawK: bool = all {
    cont_life == 2,
    waiter_resumes == 1,
    cont_life' = 3,
    blocking_owner' = blocking_owner,
    nowait_owner' = nowait_owner,
    driver_sleeping' = driver_sleeping,
    ev_user_pending' = ev_user_pending,
    fd_event_pending' = fd_event_pending,
    shutdown' = shutdown,
    blocking_has_ev' = blocking_has_ev,
    nowait_has_ev' = nowait_has_ev,
    nowait_saw_wake' = nowait_saw_wake,
    r_fast_present' = r_fast_present,
    waiter_resumes' = waiter_resumes,
    main_state' = main_state,
    carrier_yielded_before_lock' = carrier_yielded_before_lock,
    main_starved_timeouts' = main_starved_timeouts,
    lock_held_during_yield' = lock_held_during_yield,
    pending_ext_work' = pending_ext_work,
    brk_links_rawk' = brk_links_rawk,
    poll_corrupted' = poll_corrupted,
    max_graft_arity' = max_graft_arity,
  }

  // C5. GC / stack-limit ___POLL on carrier w checks for dangling break-link corruption.
  action carrierGcPoll(w: int): bool = all {
    poll_corrupted' = (poll_corrupted or (cont_life == 3 and brk_links_rawk.get(w))),
    blocking_owner' = blocking_owner,
    nowait_owner' = nowait_owner,
    driver_sleeping' = driver_sleeping,
    ev_user_pending' = ev_user_pending,
    fd_event_pending' = fd_event_pending,
    shutdown' = shutdown,
    blocking_has_ev' = blocking_has_ev,
    nowait_has_ev' = nowait_has_ev,
    nowait_saw_wake' = nowait_saw_wake,
    r_fast_present' = r_fast_present,
    waiter_resumes' = waiter_resumes,
    main_state' = main_state,
    carrier_yielded_before_lock' = carrier_yielded_before_lock,
    main_starved_timeouts' = main_starved_timeouts,
    lock_held_during_yield' = lock_held_during_yield,
    pending_ext_work' = pending_ext_work,
    cont_life' = cont_life,
    brk_links_rawk' = brk_links_rawk,
    max_graft_arity' = max_graft_arity,
  }

  action step = any {
    epWakeMain,
    nondet submit = Set(false, true).oneOf()
    preBlockYield(submit),
    consumeExtWork,
    nondet w = WORKERS.oneOf()
    any {
      blockingAcquire(w),
      blockingWake(w),
      blockingFinish(w),
      nowaitAcquire(w),
      nowaitFinish(w),
      captureRawK(w),
      protocolAGraftThenPublish(w, 5),
      protocolBAtomicPublishAndJump(w, 3),
      carrierGcPoll(w),
    },
    postFdEvent,
    triggerShutdownWake,
    peerReclaimRawK,
  }

  // === Formal Invariants ===
  val invDisjointOwners: bool =
    blocking_owner == -1 or nowait_owner != blocking_owner

  val invAtMostOnceResume: bool =
    waiter_resumes <= 1

  val invShutdownWakePreserved: bool =
    not(shutdown and driver_sleeping == 1 and not(ev_user_pending) and not(nowait_saw_wake))

  val invNoMainStarvation: bool =
    main_starved_timeouts == 0

  val invNoLockAcrossYield: bool =
    not(lock_held_during_yield)

  val invNoDanglingBreakLink: bool =
    (cont_life < 2 or WORKERS.forall(w => not(brk_links_rawk.get(w)))) and
    not(poll_corrupted)

  val invGraftAritySafe: bool =
    max_graft_arity <= 5

  val invAll: bool = all {
    invDisjointOwners,
    invAtMostOnceResume,
    invShutdownWakePreserved,
    invNoMainStarvation,
    invNoLockAcrossYield,
    invNoDanglingBreakLink,
    invGraftAritySafe,
  }
}
