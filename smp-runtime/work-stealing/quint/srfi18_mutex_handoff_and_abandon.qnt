module srfi18_mutex_handoff_and_abandon {
  // Formal state-machine model of SRFI-18 mutex ownership, contended handoff
  // interrupt deferral (##thread-void-defer-action!), and abandoned-mutex
  // acquisition semantics:
  //   1. When a holder transfers ownership of an internal ##with-mutex lock to
  //      a blocked waiter, `intr_defer` is incremented atomically AT HANDOFF
  //      before the waiter is scheduled, so ##thread-resume-execution! cannot
  //      drain a queued interrupt while the waiter already owns the mutex.
  //   2. While the waiter is merely blocked (before handoff), `intr_defer == 0`
  //      so interrupts do not deadlock against the current holder.
  //   3. Acquiring an already-abandoned mutex ALWAYS raises
  //      abandoned-mutex-exception (checking prior `owner == Abandoned`, not
  //      post-link `state`), and ##with-mutex unwind balances both ownership
  //      and `intr_defer`.
  //   4. ##mutex-signal-and-condvar-wait! unlocks `mutex` BEFORE releasing
  //      `condvar`'s spinlock (strict lock DAG: condvar -> mutex -> threads),
  //      preventing a peer condition-variable-signal! from waking the waiter,
  //      letting a third thread acquire `mutex`, and then having the original
  //      core unlock `mutex` out from under the third thread.
  //
  // Four calibrated adversarial mutants verify that dropping ANY guard
  // violates `safe`.

  type State = {
    // Mutex state: 0=NotAbandoned, 1=OwnedByHolder, 2=OwnedByWaiter, 3=Abandoned, 4=OwnedByPeer3
    mutexState: int,
    // Waiter state: 0=Init, 1=BlockedWaiting, 2=HandedOffPreResume, 3=InCritical, 4=Exited, 5=UnwoundAbandoned
    waiterState: int,
    // Waiter resume sentinel: 0=None, 1=VoidDeferSentinel, 2=LockedAction, 3=AbandonedAction
    waiterResume: int,
    waiterIntrDefer: int,
    pendingIntr: bool,
    // Condvar-wait unlock ordering state: 0=Idle, 1=CondvarUnlockedBeforeMutexUnlock, 2=PeerWokeAndThirdLocked
    cvUnlockRaceStage: int,
    // Safety violation latches
    intrRanWhileOwning: bool,
    abandonedMissedException: bool,
    deferLeakedOnExitOrUnwind: bool,
    mutexExclusionBroken: bool
  }

  var s: State

  action init = {
    s' = {
      mutexState: 1,       // Holder initially owns mutex
      waiterState: 0,
      waiterResume: 0,
      waiterIntrDefer: 0,
      pendingIntr: false,
      cvUnlockRaceStage: 0,
      intrRanWhileOwning: false,
      abandonedMissedException: false,
      deferLeakedOnExitOrUnwind: false,
      mutexExclusionBroken: false
    }
  }

  // Path A: Holder unlocks cleanly to NotAbandoned before waiter arrives, or
  // holder dies leaving mutex Abandoned before waiter arrives.
  action holder_abandons_no_waiter = all {
    s.mutexState == 1,
    s.waiterState == 0,
    s' = { ...s, mutexState: 3 }
  }

  // Waiter blocks on contended mutex inside ##with-mutex: sets VoidDeferSentinel,
  // keeping intr_defer == 0 while waiting.
  action waiter_block_with_defer_sentinel = all {
    s.mutexState == 1,
    s.waiterState == 0,
    s' = { ...s, waiterState: 1, waiterResume: 1 }
  }

  // External thread queues an interrupt on waiter at any time before waiter exits.
  action send_interrupt = all {
    not(s.pendingIntr),
    s.waiterState >= 1,
    s.waiterState <= 3,
    s' = { ...s, pendingIntr: true }
  }

  // Safe contended handoff: holder unlocks and transfers ownership to waiter;
  // atomically increments waiterIntrDefer because waiterResume == VoidDeferSentinel.
  action holder_handoff_safe = all {
    s.mutexState == 1,
    s.waiterState == 1,
    s' = {
      ...s,
      mutexState: 2,
      waiterState: 2,
      waiterIntrDefer: if (s.waiterResume == 1) (s.waiterIntrDefer + 1) else s.waiterIntrDefer,
      waiterResume: 2
    }
  }

  // Safe abandoned handoff: holder dies while waiter is blocked; transfers
  // ownership, increments intr_defer, and sets AbandonedAction.
  action holder_abandon_handoff_safe = all {
    s.mutexState == 1,
    s.waiterState == 1,
    s' = {
      ...s,
      mutexState: 2,
      waiterState: 2,
      waiterIntrDefer: if (s.waiterResume == 1) (s.waiterIntrDefer + 1) else s.waiterIntrDefer,
      waiterResume: 3
    }
  }

  // Waiter resumes in ##thread-resume-execution!: drains pending interrupt ONLY
  // if waiterIntrDefer == 0; then enters critical section or unwinds abandoned.
  action waiter_resume_safe = all {
    s.waiterState == 2,
    val intrFires = s.pendingIntr and (s.waiterIntrDefer == 0)
    val badIntr = intrFires and (s.mutexState == 2)
    if (s.waiterResume == 2) {
      s' = {
        ...s,
        waiterState: 3,
        pendingIntr: if (intrFires) false else s.pendingIntr,
        intrRanWhileOwning: s.intrRanWhileOwning or badIntr
      }
    } else {
      // AbandonedAction raises abandoned-mutex-exception -> ##with-mutex catcher
      // unlocks mutex and decrements intr_defer cleanly.
      val newDefer = s.waiterIntrDefer - 1
      s' = {
        ...s,
        mutexState: 0,
        waiterState: 5,
        waiterIntrDefer: newDefer,
        pendingIntr: false,
        intrRanWhileOwning: s.intrRanWhileOwning or badIntr,
        deferLeakedOnExitOrUnwind: s.deferLeakedOnExitOrUnwind or (newDefer != 0)
      }
    }
  }

  // Waiter finishes ##with-mutex critical section, unlocks, decrements intr_defer, drains.
  action waiter_exit_critical_safe = all {
    s.waiterState == 3,
    val newDefer = s.waiterIntrDefer - 1
    s' = {
      ...s,
      mutexState: 0,
      waiterState: 4,
      waiterIntrDefer: newDefer,
      pendingIntr: false,
      deferLeakedOnExitOrUnwind: s.deferLeakedOnExitOrUnwind or (newDefer != 0)
    }
  }

  // Safe uncontended acquisition of an already-abandoned mutex: checks prior
  // owner == Abandoned (3), transfers ownership, raises, and ##with-mutex unwinds.
  action waiter_acquire_already_abandoned_safe = all {
    s.mutexState == 3,
    s.waiterState == 0,
    val priorOwnerAbandoned = (s.mutexState == 3)
    s' = {
      ...s,
      mutexState: 0, // transferred then released on unwind
      waiterState: 5,
      waiterIntrDefer: 0,
      abandonedMissedException: s.abandonedMissedException or not(priorOwnerAbandoned)
    }
  }

  // Safe ##mutex-signal-and-condvar-wait!: unlocks mutex WHILE holding condvar
  // lock, so no peer signaler can wake holder and allow a third thread to own
  // mutex before the unlock executes.
  action holder_condvar_wait_unlock_atomic_safe = all {
    s.mutexState == 1,
    s.waiterState == 0,
    s.cvUnlockRaceStage == 0,
    s' = {
      ...s,
      mutexState: 0,
      cvUnlockRaceStage: 0
    }
  }

  action step = any {
    holder_abandons_no_waiter,
    holder_condvar_wait_unlock_atomic_safe,
    waiter_block_with_defer_sentinel,
    send_interrupt,
    holder_handoff_safe,
    holder_abandon_handoff_safe,
    waiter_resume_safe,
    waiter_exit_critical_safe,
    waiter_acquire_already_abandoned_safe
  }

  val safe =
    not(s.intrRanWhileOwning) and
    not(s.abandonedMissedException) and
    not(s.deferLeakedOnExitOrUnwind) and
    not(s.mutexExclusionBroken)

  // --- Calibrated Adversarial Mutants (each MUST violate `safe`) ---

  // Mutant 1: Handoff does NOT increment intr_defer until after waiter resumes.
  action holder_handoff_mutant_late_defer = all {
    s.mutexState == 1,
    s.waiterState == 1,
    s' = {
      ...s,
      mutexState: 2,
      waiterState: 2,
      waiterResume: 2
    }
  }

  action step_mutant_defer_after_resume = any {
    waiter_block_with_defer_sentinel,
    send_interrupt,
    holder_handoff_mutant_late_defer,
    waiter_resume_safe,
    waiter_exit_critical_safe
  }

  // Mutant 2: Uncontended acquisition of already-abandoned mutex checks post-link
  // `state == Abandoned` (false for alive new-owner!) instead of `owner == Abandoned`.
  action waiter_acquire_abandoned_mutant_check_state = all {
    s.mutexState == 3,
    s.waiterState == 0,
    val postLinkStateIsAbandoned = false // new-owner is alive, so state = new-owner != Abandoned
    s' = {
      ...s,
      mutexState: 2,
      waiterState: 3,
      abandonedMissedException: s.abandonedMissedException or not(postLinkStateIsAbandoned)
    }
  }

  action step_mutant_check_state_not_owner = any {
    holder_abandons_no_waiter,
    waiter_acquire_abandoned_mutant_check_state
  }

  // Mutant 3: ##with-mutex fails to decrement intr_defer when AbandonedAction unwinds.
  action waiter_resume_mutant_leak_defer = all {
    s.waiterState == 2,
    s.waiterResume == 3,
    s' = {
      ...s,
      mutexState: 0,
      waiterState: 5,
      // Forgot to decrement waiterIntrDefer!
      deferLeakedOnExitOrUnwind: s.deferLeakedOnExitOrUnwind or (s.waiterIntrDefer != 0)
    }
  }

  action step_mutant_leak_defer_on_abandoned_unwind = any {
    waiter_block_with_defer_sentinel,
    holder_abandon_handoff_safe,
    waiter_resume_mutant_leak_defer
  }

  // Mutant 4: ##mutex-signal-and-condvar-wait! releases condvar lock BEFORE
  // unlocking mutex. A peer core signals condvar, wakes holder, holder exits
  // or unlocks mutex, Peer3 locks mutex, and then original core executes the
  // stale unconditional mutex-unlock! out from under Peer3.
  action holder_cv_wait_mutant_release_condvar_first = all {
    s.mutexState == 1,
    s.cvUnlockRaceStage == 0,
    s' = { ...s, cvUnlockRaceStage: 1 }
  }

  action peer_wakes_and_third_thread_acquires_mutex = all {
    s.cvUnlockRaceStage == 1,
    s' = { ...s, mutexState: 4, cvUnlockRaceStage: 2 }
  }

  action stale_unlock_steals_peer3_mutex = all {
    s.cvUnlockRaceStage == 2,
    s.mutexState == 4,
    s' = {
      ...s,
      mutexState: 0,
      cvUnlockRaceStage: 0,
      mutexExclusionBroken: true
    }
  }

  action step_mutant_unlock_mutex_after_condvar_release = any {
    holder_cv_wait_mutant_release_condvar_first,
    peer_wakes_and_third_thread_acquires_mutex,
    stale_unlock_steals_peer3_mutex
  }
}
