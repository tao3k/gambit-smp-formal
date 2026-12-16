module idle_park_root_liveness {
  // Formal state-machine model of idle/I/O-parked processor root hygiene:
  //   - Thread T runs on P0, blocks via ___THREAD_SAVE (leaving its captured
  //     continuation link on both T.cont and P0.stack_break and leaving stale
  //     objects in caller-clobbered GVM registers r[1..4]).
  //   - Work-stealing migrates T to P1 where T completes and exits.
  //   - P0 enters idle park (##vm-work-park-wait-if-unchanged! / ##os-condvar-select!)
  //     with CURRENTTHREAD == None: it scrubs r[1..4], shades any prior
  //     stack_break frame if Concurrent SATB is active, and detaches
  //     stack_break[-BREAK_FRAME_NEXT] to END_OF_CONT.
  //
  // Three calibrated adversarial mutants verify that dropping ANY guard
  // violates `safe`.

  type State = {
    // Thread T lifecycle: 0=RunningOnP0, 1=Blocked, 2=RunningOnP1, 3=Exited
    tState: int,
    // P0 state: 0=RunningT, 1=IdleUnparked, 2=IdleParked
    p0State: int,
    // Root slots on P0
    p0StackBreakHasFrame: bool,
    p0DeadRegsHaveObj: bool,
    // Concurrent SATB mark active when P0 detaches stack_break
    satbActive: bool,
    satbShadedFrame: bool,
    // Full GC observation after T exited and P0 parked
    gcRanAfterExit: bool,
    // Safety violation latches
    deadFramePinnedByIdleP0: bool,
    deadRegPinnedByIdleP0: bool,
    satbLostFrameOnDetach: bool
  }

  var s: State

  action init = {
    s' = {
      tState: 0,
      p0State: 0,
      p0StackBreakHasFrame: false,
      p0DeadRegsHaveObj: true,
      satbActive: false,
      satbShadedFrame: false,
      gcRanAfterExit: false,
      deadFramePinnedByIdleP0: false,
      deadRegPinnedByIdleP0: false,
      satbLostFrameOnDetach: false
    }
  }

  // Concurrent SATB Initial Mark may arm SATB at any time before P0 parks.
  action arm_satb = all {
    not(s.satbActive),
    s.p0State < 2,
    s' = { ...s, satbActive: true }
  }

  // T blocks on P0 via ___THREAD_SAVE: leaves continuation frame on P0.stack_break
  // and sets P0 CURRENTTHREAD = None (p0State = 1).
  action t_block_on_p0 = all {
    s.tState == 0,
    s.p0State == 0,
    s' = { ...s, tState: 1, p0State: 1, p0StackBreakHasFrame: true, p0DeadRegsHaveObj: true }
  }

  // P1 steals blocked/woken T and executes T to exit.
  action p1_steal_and_run_t = all {
    s.tState == 1,
    s' = { ...s, tState: 2 }
  }

  action t_exit_on_p1 = all {
    s.tState == 2,
    s' = { ...s, tState: 3 }
  }

  // Safe idle park on P0: scrub dead GVM registers, SATB-shade prior stack_break
  // frame if SATB is active, and detach stack_break to END_OF_CONT.
  action p0_park_safe = all {
    s.p0State == 1,
    s' = {
      ...s,
      p0State: 2,
      p0DeadRegsHaveObj: false,
      satbShadedFrame: s.satbShadedFrame or (s.satbActive and s.p0StackBreakHasFrame),
      p0StackBreakHasFrame: false
    }
  }

  // Full GC runs once T has exited and P0 is parked: checks zero dead-root pinning
  // and SATB soundness.
  action full_gc_check = all {
    s.tState == 3,
    s.p0State == 2,
    s' = {
      ...s,
      gcRanAfterExit: true,
      deadFramePinnedByIdleP0: s.deadFramePinnedByIdleP0 or s.p0StackBreakHasFrame,
      deadRegPinnedByIdleP0: s.deadRegPinnedByIdleP0 or s.p0DeadRegsHaveObj
    }
  }

  action step = any {
    arm_satb,
    t_block_on_p0,
    p1_steal_and_run_t,
    t_exit_on_p1,
    p0_park_safe,
    full_gc_check
  }

  val safe =
    not(s.deadFramePinnedByIdleP0) and
    not(s.deadRegPinnedByIdleP0) and
    not(s.satbLostFrameOnDetach)

  // --- Calibrated Adversarial Mutants (each MUST violate `safe`) ---

  // Mutant 1: P0 parks without detaching stack_break[-BREAK_FRAME_NEXT].
  action p0_park_mutant_skip_detach = all {
    s.p0State == 1,
    s' = {
      ...s,
      p0State: 2,
      p0DeadRegsHaveObj: false
    }
  }

  action step_mutant_skip_stack_break_detach = any {
    arm_satb,
    t_block_on_p0,
    p1_steal_and_run_t,
    t_exit_on_p1,
    p0_park_mutant_skip_detach,
    full_gc_check
  }

  // Mutant 2: P0 parks without scrubbing dead GVM registers r[1..4].
  action p0_park_mutant_skip_reg_scrub = all {
    s.p0State == 1,
    s' = {
      ...s,
      p0State: 2,
      satbShadedFrame: s.satbShadedFrame or (s.satbActive and s.p0StackBreakHasFrame),
      p0StackBreakHasFrame: false
    }
  }

  action step_mutant_skip_reg_scrub = any {
    arm_satb,
    t_block_on_p0,
    p1_steal_and_run_t,
    t_exit_on_p1,
    p0_park_mutant_skip_reg_scrub,
    full_gc_check
  }

  // Mutant 3: P0 detaches stack_break during active SATB without shading prior frame.
  action p0_park_mutant_skip_satb = all {
    s.p0State == 1,
    s' = {
      ...s,
      p0State: 2,
      p0DeadRegsHaveObj: false,
      satbLostFrameOnDetach: s.satbLostFrameOnDetach or (s.satbActive and s.p0StackBreakHasFrame),
      p0StackBreakHasFrame: false
    }
  }

  action step_mutant_skip_satb_before_detach = any {
    arm_satb,
    t_block_on_p0,
    p1_steal_and_run_t,
    t_exit_on_p1,
    p0_park_mutant_skip_satb,
    full_gc_check
  }
}
