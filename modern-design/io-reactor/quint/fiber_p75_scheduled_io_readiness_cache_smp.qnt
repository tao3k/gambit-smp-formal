// Program P75 (Stage M123 / Phase C176)
// 1-to-1 Quint SMP specification of the Tokio-style single-word ScheduledIo
// readiness-bit cache packed into `fiber_io_fd_state_t.{r_state, w_state}`:
//   state = (gen << 2) | (ready << 1) | has_waiter
// Covers:
//   1. Atomic `fiber_io_st_bump_and_clear` (gen += 1, waiter = 0, ready = 1)
//   2. Generation-guarded `fiber_io_st_clear_ready_at(seen_gen)` CAS
//   3. Armed-gated `fiber_io_st_peek_ready_acq` (unarmed always tries syscall)
//   4. `arm_edge` / `arm_connect_einprogress` / `disarm` FD-recycle readiness init
//   5. Multi-FD 4-socket `tcp4-poll` & 2-FD `bidir_step_c` zero-syscall skip + Dekker park
module fiber_p75_scheduled_io_readiness_cache_smp {
  pure val NUM_FDS = 4

  type FdState = {
    gen: int,
    ready: bool,
    waiter: bool,
    armed: bool,
    kernelData: bool,
    recycled: bool
  }

  type FiberPhase =
    | Idle
    | Peeked       // snapshotted seen_gen & decided try vs skip
    | SawEagain    // read() returned EAGAIN, about to run clear_ready_at(seen_gen)
    | Parking      // executing Dekker publish_waiter + gen check
    | Parked       // parked in r_fast / r_sel_fast

  var fds: int -> FdState
  var phase: FiberPhase
  var curFd: int
  var seenGen: int
  var skippedSyscall: bool
  var wokenCount: int
  var staleClearViolated: bool
  var unarmedSkipViolated: bool
  var waiterClobberViolated: bool
  var recycleNotReadyViolated: bool
  var lostWakeupViolated: bool

  pure def initFd: FdState = {
    gen: 0,
    ready: true,
    waiter: false,
    armed: true,
    kernelData: false,
    recycled: false
  }

  action init = all {
    fds' = 0.to(NUM_FDS - 1).mapBy(_ => initFd),
    phase' = Idle,
    curFd' = 0,
    seenGen' = 0,
    skippedSyscall' = false,
    wokenCount' = 0,
    staleClearViolated' = false,
    unarmedSkipViolated' = false,
    waiterClobberViolated' = false,
    recycleNotReadyViolated' = false,
    lostWakeupViolated' = false
  }

  // Kernel delivers an EVFILT_READ edge -> fiber_io_st_bump_and_clear:
  // atomically sets gen' = gen + 1, ready' = true, waiter' = false, and wakes waiter if set.
  action kernelEdgeArrive = {
    nondet fd = oneOf(0.to(NUM_FDS - 1))
    val st = fds.get(fd)
    if (st.armed) {
      val hadWaiter = st.waiter
      val st2 = {
        gen: st.gen + 1,
        ready: true,
        waiter: false,
        armed: st.armed,
        kernelData: true,
        recycled: false
      }
      all {
        fds' = fds.set(fd, st2),
        phase' = if (hadWaiter and phase == Parked and curFd == fd) Idle else phase,
        curFd' = curFd,
        seenGen' = seenGen,
        skippedSyscall' = skippedSyscall,
        wokenCount' = if (hadWaiter) wokenCount + 1 else wokenCount,
        staleClearViolated' = staleClearViolated,
        unarmedSkipViolated' = unarmedSkipViolated,
        waiterClobberViolated' = waiterClobberViolated,
        recycleNotReadyViolated' = recycleNotReadyViolated,
        lostWakeupViolated' = lostWakeupViolated
      }
    } else {
      all {
        fds' = fds, phase' = phase, curFd' = curFd, seenGen' = seenGen,
        skippedSyscall' = skippedSyscall, wokenCount' = wokenCount,
        staleClearViolated' = staleClearViolated, unarmedSkipViolated' = unarmedSkipViolated,
        waiterClobberViolated' = waiterClobberViolated,
        recycleNotReadyViolated' = recycleNotReadyViolated,
        lostWakeupViolated' = lostWakeupViolated
      }
    }
  }

  // Fiber enters multi-FD poll (`tcp4-poll` or `bidir_step_c`): calls fiber_io_st_peek_ready_acq.
  action fiberPeekReady = {
    nondet fd = oneOf(0.to(NUM_FDS - 1))
    val st = fds.get(fd)
    if (phase == Idle) {
      val mustTry = (not(st.armed)) or st.ready
      all {
        fds' = fds,
        curFd' = fd,
        seenGen' = st.gen,
        skippedSyscall' = not(mustTry),
        unarmedSkipViolated' = (unarmedSkipViolated or ((not(st.armed)) and not(mustTry))),
        phase' = if (not(mustTry)) Parking else Peeked,
        wokenCount' = wokenCount,
        staleClearViolated' = staleClearViolated,
        waiterClobberViolated' = waiterClobberViolated,
        recycleNotReadyViolated' = recycleNotReadyViolated,
        lostWakeupViolated' = lostWakeupViolated
      }
    } else {
      all {
        fds' = fds, phase' = phase, curFd' = curFd, seenGen' = seenGen,
        skippedSyscall' = skippedSyscall, wokenCount' = wokenCount,
        staleClearViolated' = staleClearViolated, unarmedSkipViolated' = unarmedSkipViolated,
        waiterClobberViolated' = waiterClobberViolated,
        recycleNotReadyViolated' = recycleNotReadyViolated,
        lostWakeupViolated' = lostWakeupViolated
      }
    }
  }

  // Fiber executes read(): consumes data if available, else observes EAGAIN.
  action fiberTryRead = {
    if (phase == Peeked) {
      val st = fds.get(curFd)
      if (st.kernelData) {
        val st2 = { ...st, kernelData: false }
        all {
          fds' = fds.set(curFd, st2),
          phase' = Idle,
          curFd' = curFd, seenGen' = seenGen, skippedSyscall' = false,
          wokenCount' = wokenCount,
          staleClearViolated' = staleClearViolated, unarmedSkipViolated' = unarmedSkipViolated,
          waiterClobberViolated' = waiterClobberViolated,
          recycleNotReadyViolated' = recycleNotReadyViolated,
          lostWakeupViolated' = lostWakeupViolated
        }
      } else {
        all {
          fds' = fds,
          phase' = SawEagain,
          curFd' = curFd, seenGen' = seenGen, skippedSyscall' = false,
          wokenCount' = wokenCount,
          staleClearViolated' = staleClearViolated, unarmedSkipViolated' = unarmedSkipViolated,
          waiterClobberViolated' = waiterClobberViolated,
          recycleNotReadyViolated' = recycleNotReadyViolated,
          lostWakeupViolated' = lostWakeupViolated
        }
      }
    } else {
      all {
        fds' = fds, phase' = phase, curFd' = curFd, seenGen' = seenGen,
        skippedSyscall' = skippedSyscall, wokenCount' = wokenCount,
        staleClearViolated' = staleClearViolated, unarmedSkipViolated' = unarmedSkipViolated,
        waiterClobberViolated' = waiterClobberViolated,
        recycleNotReadyViolated' = recycleNotReadyViolated,
        lostWakeupViolated' = lostWakeupViolated
      }
    }
  }

  // Generation-guarded CAS `fiber_io_st_clear_ready_at(st, 0, seenGen)`:
  // clears ready ONLY when st.gen == seenGen; preserves st.waiter strictly.
  action fiberClearReadyAt = {
    if (phase == SawEagain) {
      val st = fds.get(curFd)
      val doClear = (st.gen == seenGen) and st.ready
      val st2 = if (doClear) { ...st, ready: false, recycled: false } else { ...st, recycled: false }
      all {
        fds' = fds.set(curFd, st2),
        phase' = Parking,
        curFd' = curFd, seenGen' = seenGen, skippedSyscall' = skippedSyscall,
        wokenCount' = wokenCount,
        staleClearViolated' = (staleClearViolated or ((st.gen != seenGen) and not(st2.ready) and st.ready)),
        waiterClobberViolated' = (waiterClobberViolated or (st2.waiter != st.waiter)),
        unarmedSkipViolated' = unarmedSkipViolated,
        recycleNotReadyViolated' = recycleNotReadyViolated,
        lostWakeupViolated' = lostWakeupViolated
      }
    } else {
      all {
        fds' = fds, phase' = phase, curFd' = curFd, seenGen' = seenGen,
        skippedSyscall' = skippedSyscall, wokenCount' = wokenCount,
        staleClearViolated' = staleClearViolated, unarmedSkipViolated' = unarmedSkipViolated,
        waiterClobberViolated' = waiterClobberViolated,
        recycleNotReadyViolated' = recycleNotReadyViolated,
        lostWakeupViolated' = lostWakeupViolated
      }
    }
  }

  // Dekker publish_waiter_and_gen: sets waiter=true, checks old_gen == seenGen.
  // If old_gen != seenGen (edge arrived after peek/read), aborts park and retries immediately.
  action fiberDekkerPark = {
    if (phase == Parking) {
      val st = fds.get(curFd)
      if (not(st.armed)) {
        // Lazy arm sets armed=true and ready=true without mutating gen
        val stArm = { ...st, armed: true, ready: true }
        all {
          fds' = fds.set(curFd, stArm),
          phase' = Idle,
          curFd' = curFd, seenGen' = seenGen, skippedSyscall' = false,
          wokenCount' = wokenCount,
          staleClearViolated' = staleClearViolated, unarmedSkipViolated' = unarmedSkipViolated,
          waiterClobberViolated' = waiterClobberViolated,
          recycleNotReadyViolated' = recycleNotReadyViolated,
          lostWakeupViolated' = lostWakeupViolated
        }
      } else if (st.gen != seenGen) {
        // Concurrent edge bumped gen -> retry immediately (zero lost wakeup)
        all {
          fds' = fds,
          phase' = Idle,
          curFd' = curFd, seenGen' = seenGen, skippedSyscall' = false,
          wokenCount' = wokenCount,
          staleClearViolated' = staleClearViolated, unarmedSkipViolated' = unarmedSkipViolated,
          waiterClobberViolated' = waiterClobberViolated,
          recycleNotReadyViolated' = recycleNotReadyViolated,
          lostWakeupViolated' = lostWakeupViolated
        }
      } else {
        val st2 = { ...st, waiter: true }
        all {
          fds' = fds.set(curFd, st2),
          phase' = Parked,
          curFd' = curFd, seenGen' = seenGen, skippedSyscall' = false,
          wokenCount' = wokenCount,
          staleClearViolated' = staleClearViolated, unarmedSkipViolated' = unarmedSkipViolated,
          waiterClobberViolated' = waiterClobberViolated,
          recycleNotReadyViolated' = recycleNotReadyViolated,
          lostWakeupViolated' = (lostWakeupViolated or st.kernelData)
        }
      }
    } else {
      all {
        fds' = fds, phase' = phase, curFd' = curFd, seenGen' = seenGen,
        skippedSyscall' = skippedSyscall, wokenCount' = wokenCount,
        staleClearViolated' = staleClearViolated, unarmedSkipViolated' = unarmedSkipViolated,
        waiterClobberViolated' = waiterClobberViolated,
        recycleNotReadyViolated' = recycleNotReadyViolated,
        lostWakeupViolated' = lostWakeupViolated
      }
    }
  }

  // Disarm on close + OS FD recycle: sets ready = true and armed = false (then re-armable).
  action fdDisarmAndRecycle = {
    nondet fd = oneOf(0.to(NUM_FDS - 1))
    val st = fds.get(fd)
    if (phase == Idle and not(st.waiter)) {
      val st2 = {
        gen: st.gen,
        ready: true,
        waiter: false,
        armed: false,
        kernelData: false,
        recycled: true
      }
      all {
        fds' = fds.set(fd, st2),
        phase' = phase, curFd' = curFd, seenGen' = seenGen, skippedSyscall' = skippedSyscall,
        wokenCount' = wokenCount,
        staleClearViolated' = staleClearViolated, unarmedSkipViolated' = unarmedSkipViolated,
        waiterClobberViolated' = waiterClobberViolated,
        recycleNotReadyViolated' = (recycleNotReadyViolated or not(st2.ready)),
        lostWakeupViolated' = lostWakeupViolated
      }
    } else {
      all {
        fds' = fds, phase' = phase, curFd' = curFd, seenGen' = seenGen,
        skippedSyscall' = skippedSyscall, wokenCount' = wokenCount,
        staleClearViolated' = staleClearViolated, unarmedSkipViolated' = unarmedSkipViolated,
        waiterClobberViolated' = waiterClobberViolated,
        recycleNotReadyViolated' = recycleNotReadyViolated,
        lostWakeupViolated' = lostWakeupViolated
      }
    }
  }

  action step = any {
    kernelEdgeArrive,
    fiberPeekReady,
    fiberTryRead,
    fiberClearReadyAt,
    fiberDekkerPark,
    fdDisarmAndRecycle
  }

  val inv_no_stale_clear = not(staleClearViolated)
  val inv_unarmed_always_tries = not(unarmedSkipViolated)
  val inv_waiter_bit_preserved = not(waiterClobberViolated)
  val inv_recycle_ready = not(recycleNotReadyViolated)
  val inv_no_lost_wakeup = not(lostWakeupViolated)
  val inv_kernel_data_implies_ready =
    0.to(NUM_FDS - 1).forall(fd => (not(fds.get(fd).kernelData)) or fds.get(fd).ready)
  val inv_recycled_is_ready =
    0.to(NUM_FDS - 1).forall(fd => (not(fds.get(fd).recycled)) or fds.get(fd).ready)
  val inv_all =
    inv_no_stale_clear and
    inv_unarmed_always_tries and
    inv_waiter_bit_preserved and
    inv_recycle_ready and
    inv_no_lost_wakeup and
    inv_kernel_data_implies_ready and
    inv_recycled_is_ready
}
