// Transactional Native Continuation-Barrier Frame (SMP)
// Models Phase C60: replacing dynamic-wind in call-with-continuation-barrier
// with a native transactional barrier frame (zero dynamic-wind churn, zero
// duplicate barrier push on composable/resume/generator replay, zero before-thunk
// barrier bypass, and transactional inner dynamic-wind unwinding on exceptions).

module transactional_continuation_barrier_smp {

  type ThreadId = int
  type BarrierId = int

  type ThreadState = {
    barriers: List[BarrierId],
    activeBarriers: int,
    nextTok: int,
    inPrompt: bool,
    outerEscapingEh: bool,
    barrierUsesCleanupEh: bool,
    inReplay: bool,
    inBeforeThunk: bool,
    innerDwActive: bool,
    bypassOccurred: bool,
    afterSawBarrierLost: bool,
    postExitPoisoned: bool
  }

  var threads: ThreadId -> ThreadState

  pure def emptyThread: ThreadState = {
    barriers: [],
    activeBarriers: 0,
    nextTok: 1,
    inPrompt: false,
    outerEscapingEh: true,
    barrierUsesCleanupEh: false,
    inReplay: false,
    inBeforeThunk: false,
    innerDwActive: false,
    bypassOccurred: false,
    afterSawBarrierLost: false,
    postExitPoisoned: false
  }

  pure def hasDuplicates(xs: List[BarrierId]): bool =
    xs.indices().exists(i =>
      xs.indices().exists(j => i != j and xs[i] == xs[j])
    )

  pure def isEscapingEh(st: ThreadState): bool =
    if (st.barrierUsesCleanupEh) st.outerEscapingEh else st.outerEscapingEh

  action init = {
    threads' = Map(0 -> emptyThread, 1 -> emptyThread)
  }

  // Enter outer prompt (sets trampoline exception handler)
  action enterPrompt(tid: ThreadId): bool = all {
    val st = threads.get(tid)
    all {
      not(st.inPrompt),
      not(st.inReplay),
      st.activeBarriers == 0,
      threads' = threads.set(tid, { ...st, inPrompt: true })
    }
  }

  // Enter native continuation barrier (NO dynamic-wind frame!)
  action enterBarrier(tid: ThreadId): bool = all {
    val st = threads.get(tid)
    val tok = st.nextTok
    all {
      st.activeBarriers < 2,
      not(st.inReplay),
      threads' = threads.set(tid, {
        ...st,
        barriers: st.barriers.append(tok),
        activeBarriers: st.activeBarriers + 1,
        nextTok: tok + 1,
        barrierUsesCleanupEh: not(st.inPrompt)
      })
    }
  }

  // Start replaying a composable continuation / effect resume / generator inside barrier,
  // entering target dynamic-wind before-thunk. Because native barrier has NO dynamic-wind,
  // st.barriers stays intact throughout the before-thunk!
  action startReplayBeforeThunk(tid: ThreadId): bool = all {
    val st = threads.get(tid)
    all {
      st.activeBarriers > 0,
      not(st.inReplay),
      threads' = threads.set(tid, {
        ...st,
        inReplay: true,
        inBeforeThunk: true
      })
    }
  }

  // Attempt cross-barrier capture during target before-thunk: MUST be blocked
  // because st.barriers is non-empty!
  action attemptCaptureInBeforeThunk(tid: ThreadId): bool = all {
    val st = threads.get(tid)
    val allowed = st.barriers.length() == 0
    all {
      st.inReplay,
      st.inBeforeThunk,
      threads' = threads.set(tid, {
        ...st,
        inBeforeThunk: false,
        bypassOccurred: st.bypassOccurred or allowed
      })
    }
  }

  // Return normally from composable replay inside barrier: restores uframe.barriers
  // WITHOUT re-entering any barrier before-thunk -> exact length preserved!
  action finishReplayNormal(tid: ThreadId): bool = all {
    val st = threads.get(tid)
    all {
      st.inReplay,
      not(st.inBeforeThunk),
      threads' = threads.set(tid, {
        ...st,
        inReplay: false
      })
    }
  }

  // Exception raised inside replayed k (with inner dynamic-wind) caught OUTSIDE barrier:
  // inner dynamic-wind after-thunk observes barrier live, then barrier cleanup pops all
  // active barrier tokens cleanly.
  action raiseInReplayCaughtOutside(tid: ThreadId): bool = all {
    val st = threads.get(tid)
    val barrierLiveDuringAfter = st.barriers.length() == st.activeBarriers and st.activeBarriers > 0
    all {
      st.inReplay,
      st.outerEscapingEh,
      threads' = threads.set(tid, {
        ...st,
        barriers: [],
        activeBarriers: 0,
        inPrompt: false,
        barrierUsesCleanupEh: false,
        inReplay: false,
        inBeforeThunk: false,
        innerDwActive: false,
        afterSawBarrierLost: st.afterSawBarrierLost or not(barrierLiveDuringAfter)
      })
    }
  }

  // Exception raised inside replayed k caught INSIDE barrier:
  // st.barriers stays equal to activeBarriers (no duplication!).
  action raiseInReplayCaughtInside(tid: ThreadId): bool = all {
    val st = threads.get(tid)
    all {
      st.inReplay,
      st.activeBarriers > 0,
      threads' = threads.set(tid, {
        ...st,
        inReplay: false,
        inBeforeThunk: false
      })
    }
  }

  // Exit one active native barrier normally: pops topmost barrier token cleanly.
  action exitBarrierNormal(tid: ThreadId): bool = all {
    val st = threads.get(tid)
    val n = st.barriers.length()
    all {
      st.activeBarriers > 0,
      not(st.inReplay),
      n > 0,
      threads' = threads.set(tid, {
        ...st,
        barriers: st.barriers.slice(0, n - 1),
        activeBarriers: st.activeBarriers - 1,
        barrierUsesCleanupEh: if (st.activeBarriers == 1) false else st.barrierUsesCleanupEh
      })
    }
  }

  // Post-barrier capture up to outer prompt: MUST succeed when activeBarriers == 0!
  action postBarrierCapture(tid: ThreadId): bool = all {
    val st = threads.get(tid)
    val poisoned = st.barriers.length() > 0
    all {
      st.inPrompt,
      st.activeBarriers == 0,
      not(st.inReplay),
      threads' = threads.set(tid, {
        ...st,
        postExitPoisoned: st.postExitPoisoned or poisoned
      })
    }
  }

  // Non-local escape (abort / call/1cc / non-comp) out of barrier to outer prompt
  action nonLocalEscapeOutOfBarrier(tid: ThreadId): bool = all {
    val st = threads.get(tid)
    all {
      st.activeBarriers > 0,
      not(st.inReplay),
      threads' = threads.set(tid, {
        ...st,
        barriers: [],
        activeBarriers: 0,
        barrierUsesCleanupEh: false
      })
    }
  }

  action step = {
    nondet tid = oneOf(Set(0, 1))
    any {
      enterPrompt(tid),
      enterBarrier(tid),
      startReplayBeforeThunk(tid),
      attemptCaptureInBeforeThunk(tid),
      finishReplayNormal(tid),
      raiseInReplayCaughtOutside(tid),
      raiseInReplayCaughtInside(tid),
      exitBarrierNormal(tid),
      postBarrierCapture(tid),
      nonLocalEscapeOutOfBarrier(tid)
    }
  }

  // Invariants
  val invExactBarrierLinearity =
    Set(0, 1).forall(tid => {
      val st = threads.get(tid)
      st.barriers.length() == st.activeBarriers and not(hasDuplicates(st.barriers))
    })

  val invNoBeforeThunkBypass =
    Set(0, 1).forall(tid => not(threads.get(tid).bypassOccurred))

  val invNoAfterThunkPrematurePop =
    Set(0, 1).forall(tid => not(threads.get(tid).afterSawBarrierLost))

  val invNoPostBarrierPoison =
    Set(0, 1).forall(tid => not(threads.get(tid).postExitPoisoned))

  val invZeroLeakWhenIdle =
    Set(0, 1).forall(tid => {
      val st = threads.get(tid)
      (st.activeBarriers == 0) implies (st.barriers.length() == 0)
    })

  val allInvs = and {
    invExactBarrierLinearity,
    invNoBeforeThunkBypass,
    invNoAfterThunkPrematurePop,
    invNoPostBarrierPoison,
    invZeroLeakWhenIdle
  }

  // 5 Unit Tests
  run composableInsideBarrierNoLeakTest =
    init
      .then(enterPrompt(0))
      .then(enterBarrier(0))
      .then(startReplayBeforeThunk(0))
      .then(attemptCaptureInBeforeThunk(0))
      .then(finishReplayNormal(0))
      .then(exitBarrierNormal(0))
      .then(postBarrierCapture(0))
      .expect(allInvs and threads.get(0).barriers.length() == 0)

  run nestedBarriersDoubleReplayTest =
    init
      .then(enterBarrier(0))
      .then(enterBarrier(0))
      .then(startReplayBeforeThunk(0))
      .then(attemptCaptureInBeforeThunk(0))
      .then(finishReplayNormal(0))
      .then(startReplayBeforeThunk(0))
      .then(attemptCaptureInBeforeThunk(0))
      .then(finishReplayNormal(0))
      .then(exitBarrierNormal(0))
      .then(exitBarrierNormal(0))
      .expect(allInvs and threads.get(0).barriers.length() == 0)

  run replayExceptionCaughtOutsideTest =
    init
      .then(enterBarrier(0))
      .then(startReplayBeforeThunk(0))
      .then(raiseInReplayCaughtOutside(0))
      .expect(allInvs and threads.get(0).barriers.length() == 0)

  run replayExceptionCaughtInsideTest =
    init
      .then(enterBarrier(0))
      .then(startReplayBeforeThunk(0))
      .then(raiseInReplayCaughtInside(0))
      .expect(allInvs and threads.get(0).barriers.length() == 1)
      .then(exitBarrierNormal(0))
      .expect(allInvs and threads.get(0).barriers.length() == 0)

  run smpIndependentThreadsBarrierTest =
    init
      .then(enterPrompt(0))
      .then(enterBarrier(0))
      .then(enterBarrier(1))
      .then(startReplayBeforeThunk(0))
      .then(startReplayBeforeThunk(1))
      .then(attemptCaptureInBeforeThunk(0))
      .then(raiseInReplayCaughtOutside(1))
      .then(finishReplayNormal(0))
      .then(exitBarrierNormal(0))
      .then(postBarrierCapture(0))
      .expect(allInvs and threads.get(0).barriers.length() == 0 and threads.get(1).barriers.length() == 0)

  // LeanPoo.Quint.Loader master invariant alias (full conjunction)
  val invAll = allInvs
}
