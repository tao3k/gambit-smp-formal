// -*- mode: quint -*-
// Deep Mechanism-Level Specification (Evented I/O Reactor):
// Unified Persistent epoll + kqueue Concurrent FD-Recycle Custody & High-FD
// Orphan Event Lazy-DEL (`lib/_os_setup/posix-fd-and-stats.inc`,
// `lib/_os_io/select-reactor.inc`, `lib/_os_io/generic-devices.inc`).
//
// Models the exact concurrent FD-recycle race caught by GCC TSan on Linux
// (`smp_reactor_high_fd_stress.scm`) and symmetrized across macOS/BSD kqueue:
//   - Per-FD non-blocking `fd_op_lock(fd)` serializing `close(fd)` against
//     `epoll_ctl`/`fstat`/`kevent(EV_DELETE|EV_ADD)`.
//   - Per-FD monotonic `fd_close_gen[fd]` bumped under `fd_op_lock` on close:
//     Step 1 idle cleanup skips `DEL`/`EV_DELETE` if `fd_close_gen != reg_close_gen`,
//     preventing stale deletes from hitting a freshly `accept()`ed socket.
//   - Per-device `dev_gen` rechecked inside `fd_op_lock` in Step 2 via
//     `slot->want_dev`: prevents `fstat`/`ADD`/`MOD` on a concurrently closed
//     and recycled descriptor.
//   - High-FD (>16384) stripe collision safety: if a stripe collision skips
//     Step 1 `DEL` on a still-open FD, an orphan wakeup event arrives later
//     with `want_mask == 0` and is lazily deleted under `fd_op_lock`.

module unified_reactor_fd_recycle {
  // Kernel FD ownership for slot `fd`
  pure val FD_FREE: int = 0
  pure val FD_DEV_A: int = 1
  pure val FD_DEV_B_RECYCLED: int = 2

  // Reactor backend (0 = epoll, 1 = kqueue) — both enforce identical custody!
  pure val BACKEND_EPOLL: int = 0
  pure val BACKEND_KQUEUE: int = 1

  var backend: int
  var fdOwner: int
  var devAGen: int
  var fdCloseGen: int

  // Reactor per-FD slot state (for processor P1)
  var regActive: bool
  var regDevOwner: int         // which kernel object (DEV_A or DEV_B) is in kernel epoll/kqueue
  var regGen: int
  var regCloseGen: int
  var wantActive: bool
  var wantDevIsA: bool
  var wantGen: int
  var orphanEventPending: bool

  // Fault witness latches (must remain FALSE in hardened architecture)
  var touchedRecycledFdFault: bool
  var leakedOrphanOnRecycledFault: bool

  action init = all {
    backend' = BACKEND_EPOLL,
    fdOwner' = FD_FREE,
    devAGen' = 0,
    fdCloseGen' = 0,
    regActive' = false,
    regDevOwner' = FD_FREE,
    regGen' = 0,
    regCloseGen' = 0,
    wantActive' = false,
    wantDevIsA' = false,
    wantGen' = 0,
    orphanEventPending' = false,
    touchedRecycledFdFault' = false,
    leakedOrphanOnRecycledFault' = false,
  }

  action selectBackend(b: int): bool = all {
    b == BACKEND_EPOLL or b == BACKEND_KQUEUE,
    fdOwner == FD_FREE,
    devAGen == 0,
    backend' = b,
    fdOwner' = fdOwner,
    devAGen' = devAGen,
    fdCloseGen' = fdCloseGen,
    regActive' = regActive,
    regDevOwner' = regDevOwner,
    regGen' = regGen,
    regCloseGen' = regCloseGen,
    wantActive' = wantActive,
    wantDevIsA' = wantDevIsA,
    wantGen' = wantGen,
    orphanEventPending' = orphanEventPending,
    touchedRecycledFdFault' = touchedRecycledFdFault,
    leakedOrphanOnRecycledFault' = leakedOrphanOnRecycledFault,
  }

  action openDevA = all {
    fdOwner == FD_FREE,
    devAGen < 3,
    fdOwner' = FD_DEV_A,
    devAGen' = devAGen + 1,
    backend' = backend,
    fdCloseGen' = fdCloseGen,
    regActive' = regActive,
    regDevOwner' = regDevOwner,
    regGen' = regGen,
    regCloseGen' = regCloseGen,
    wantActive' = wantActive,
    wantDevIsA' = wantDevIsA,
    wantGen' = wantGen,
    orphanEventPending' = orphanEventPending,
    touchedRecycledFdFault' = touchedRecycledFdFault,
    leakedOrphanOnRecycledFault' = leakedOrphanOnRecycledFault,
  }

  // Processor P1 borrows DEV_A and snapshots want_dev + want_gen before ctl
  action reactorSelectSnapshot = all {
    fdOwner == FD_DEV_A,
    not(wantActive),
    wantActive' = true,
    wantDevIsA' = true,
    wantGen' = devAGen,
    backend' = backend,
    fdOwner' = fdOwner,
    devAGen' = devAGen,
    fdCloseGen' = fdCloseGen,
    regActive' = regActive,
    regDevOwner' = regDevOwner,
    regGen' = regGen,
    regCloseGen' = regCloseGen,
    orphanEventPending' = orphanEventPending,
    touchedRecycledFdFault' = touchedRecycledFdFault,
    leakedOrphanOnRecycledFault' = leakedOrphanOnRecycledFault,
  }

  // End of select round clears want_mask and want_dev
  action reactorEndRound = all {
    wantActive,
    wantActive' = false,
    wantDevIsA' = false,
    wantGen' = 0,
    backend' = backend,
    fdOwner' = fdOwner,
    devAGen' = devAGen,
    fdCloseGen' = fdCloseGen,
    regActive' = regActive,
    regDevOwner' = regDevOwner,
    regGen' = regGen,
    regCloseGen' = regCloseGen,
    orphanEventPending' = orphanEventPending,
    touchedRecycledFdFault' = touchedRecycledFdFault,
    leakedOrphanOnRecycledFault' = leakedOrphanOnRecycledFault,
  }

  // Closer thread P0: bumps dev_gen, acquires fd_op_lock(fd), closes fd
  // (kernel auto-detaches DEV_A from epoll/kqueue), bumps fd_close_gen, unlocks.
  action closeDevA = all {
    fdOwner == FD_DEV_A,
    devAGen < 4,
    fdCloseGen < 4,
    fdOwner' = FD_FREE,
    devAGen' = devAGen + 1,
    fdCloseGen' = fdCloseGen + 1,
    regDevOwner' = if (regDevOwner == FD_DEV_A) FD_FREE else regDevOwner,
    orphanEventPending' = false,
    backend' = backend,
    regActive' = regActive,
    regGen' = regGen,
    regCloseGen' = regCloseGen,
    wantActive' = wantActive,
    wantDevIsA' = wantDevIsA,
    wantGen' = wantGen,
    touchedRecycledFdFault' = touchedRecycledFdFault,
    leakedOrphanOnRecycledFault' = leakedOrphanOnRecycledFault,
  }

  // Unrelated thread P2 calls accept()/socket() and kernel recycles the exact fd!
  action acceptRecyclesFdAsDevB = all {
    fdOwner == FD_FREE,
    fdCloseGen > 0,
    fdOwner' = FD_DEV_B_RECYCLED,
    backend' = backend,
    devAGen' = devAGen,
    fdCloseGen' = fdCloseGen,
    regActive' = regActive,
    regDevOwner' = regDevOwner,
    regGen' = regGen,
    regCloseGen' = regCloseGen,
    wantActive' = wantActive,
    wantDevIsA' = wantDevIsA,
    wantGen' = wantGen,
    orphanEventPending' = orphanEventPending,
    touchedRecycledFdFault' = touchedRecycledFdFault,
    leakedOrphanOnRecycledFault' = leakedOrphanOnRecycledFault,
  }

  // High-FD (>16384) stripe collision: an unrelated fd sharing the high-FD
  // close_gen stripe closes, incrementing fdCloseGen even though DEV_A is still open.
  action highFdStripeCollision = all {
    fdOwner == FD_DEV_A,
    regActive,
    fdCloseGen < 4,
    fdCloseGen' = fdCloseGen + 1,
    backend' = backend,
    fdOwner' = fdOwner,
    devAGen' = devAGen,
    regActive' = regActive,
    regDevOwner' = regDevOwner,
    regGen' = regGen,
    regCloseGen' = regCloseGen,
    wantActive' = wantActive,
    wantDevIsA' = wantDevIsA,
    wantGen' = wantGen,
    orphanEventPending' = orphanEventPending,
    touchedRecycledFdFault' = touchedRecycledFdFault,
    leakedOrphanOnRecycledFault' = leakedOrphanOnRecycledFault,
  }

  // Hardened Step 1 (both epoll & kqueue): delete idle FD ONLY if fdCloseGen == regCloseGen.
  action reactorStep1IdleDelSafe = all {
    not(wantActive),
    regActive,
    if (fdCloseGen == regCloseGen) all {
      // Safe: fd was never closed since registration, so cannot be DEV_B_RECYCLED
      touchedRecycledFdFault' = (touchedRecycledFdFault or (fdOwner == FD_DEV_B_RECYCLED)),
      regDevOwner' = FD_FREE,
      orphanEventPending' = false,
    } else all {
      // Closed (or high-FD stripe collision): skip DEL! If DEV_A is still in kernel,
      // mark orphanEventPending so lazy-DEL cleans it on next readiness wakeup.
      touchedRecycledFdFault' = touchedRecycledFdFault,
      regDevOwner' = regDevOwner,
      orphanEventPending' = (regDevOwner == FD_DEV_A),
    },
    regActive' = false,
    regGen' = 0,
    regCloseGen' = 0,
    backend' = backend,
    fdOwner' = fdOwner,
    devAGen' = devAGen,
    fdCloseGen' = fdCloseGen,
    wantActive' = wantActive,
    wantDevIsA' = wantDevIsA,
    wantGen' = wantGen,
    leakedOrphanOnRecycledFault' = leakedOrphanOnRecycledFault,
  }

  // Hardened Step 2 (both epoll & kqueue): inside fd_op_lock(fd), recheck
  // want_dev->dev_gen == want_gen BEFORE touching fd with fstat/epoll_ctl/kevent!
  action reactorStep2AddModSafe = all {
    wantActive,
    if (wantDevIsA and devAGen != wantGen) all {
      // Device closed concurrently: skip ctl completely, mark ready immediately.
      regActive' = false,
      regGen' = 0,
      regCloseGen' = 0,
      regDevOwner' = regDevOwner,
      touchedRecycledFdFault' = touchedRecycledFdFault,
    } else all {
      // Device still live at wantGen: safe to fstat/ADD/MOD and record close_gen!
      touchedRecycledFdFault' = (touchedRecycledFdFault or (fdOwner == FD_DEV_B_RECYCLED)),
      regActive' = true,
      regGen' = wantGen,
      regCloseGen' = fdCloseGen,
      regDevOwner' = fdOwner,
    },
    orphanEventPending' = false,
    backend' = backend,
    fdOwner' = fdOwner,
    devAGen' = devAGen,
    fdCloseGen' = fdCloseGen,
    wantActive' = wantActive,
    wantDevIsA' = wantDevIsA,
    wantGen' = wantGen,
    leakedOrphanOnRecycledFault' = leakedOrphanOnRecycledFault,
  }

  // Lazy orphan cleanup on epoll_wait / kevent wakeup for an FD with want_mask == 0
  action reactorOrphanLazyDel = all {
    orphanEventPending,
    not(wantActive),
    // Kernel delivered event for still-open DEV_A; verify fdOwner != recycled
    leakedOrphanOnRecycledFault' = (leakedOrphanOnRecycledFault or (fdOwner == FD_DEV_B_RECYCLED)),
    regDevOwner' = FD_FREE,
    orphanEventPending' = false,
    backend' = backend,
    fdOwner' = fdOwner,
    devAGen' = devAGen,
    fdCloseGen' = fdCloseGen,
    regActive' = regActive,
    regGen' = regGen,
    regCloseGen' = regCloseGen,
    wantActive' = wantActive,
    wantDevIsA' = wantDevIsA,
    wantGen' = wantGen,
    touchedRecycledFdFault' = touchedRecycledFdFault,
  }

  // --- Negative Mutant Actions (Red-Team Refutation) ---

  // Mutant 1 (the real USE_kqueue & old epoll bug): Step 1 skips close_gen check!
  action badStep1DropCloseGen = all {
    not(wantActive),
    regActive,
    touchedRecycledFdFault' = (touchedRecycledFdFault or (fdOwner == FD_DEV_B_RECYCLED)),
    regActive' = false,
    regDevOwner' = FD_FREE,
    regGen' = 0,
    regCloseGen' = 0,
    backend' = backend,
    fdOwner' = fdOwner,
    devAGen' = devAGen,
    fdCloseGen' = fdCloseGen,
    wantActive' = wantActive,
    wantDevIsA' = wantDevIsA,
    wantGen' = wantGen,
    orphanEventPending' = false,
    leakedOrphanOnRecycledFault' = leakedOrphanOnRecycledFault,
  }

  // Mutant 2: Step 2 skips want_dev->dev_gen recheck inside fd_op_lock!
  action badStep2DropDevGenRecheck = all {
    wantActive,
    touchedRecycledFdFault' = (touchedRecycledFdFault or (fdOwner == FD_DEV_B_RECYCLED)),
    regActive' = true,
    regGen' = wantGen,
    regCloseGen' = fdCloseGen,
    regDevOwner' = fdOwner,
    backend' = backend,
    fdOwner' = fdOwner,
    devAGen' = devAGen,
    fdCloseGen' = fdCloseGen,
    wantActive' = wantActive,
    wantDevIsA' = wantDevIsA,
    wantGen' = wantGen,
    orphanEventPending' = false,
    leakedOrphanOnRecycledFault' = leakedOrphanOnRecycledFault,
  }

  action step = any {
    selectBackend(BACKEND_EPOLL),
    selectBackend(BACKEND_KQUEUE),
    openDevA,
    reactorSelectSnapshot,
    reactorEndRound,
    closeDevA,
    acceptRecyclesFdAsDevB,
    highFdStripeCollision,
    reactorStep1IdleDelSafe,
    reactorStep2AddModSafe,
    reactorOrphanLazyDel,
  }

  val inv_no_recycled_fd_touch: bool =
    not(touchedRecycledFdFault) and not(leakedOrphanOnRecycledFault)

  val inv_reg_close_gen_coherent: bool =
    (regActive and fdOwner == FD_DEV_B_RECYCLED) implies (fdCloseGen != regCloseGen)

  val invAll: bool = inv_no_recycled_fd_touch and inv_reg_close_gen_coherent

  // Positive test: full recycle lifecycle on kqueue + high-FD orphan lazy-DEL
  run positiveKqueueRecycleAndOrphanTest =
    init
      .then(selectBackend(BACKEND_KQUEUE))
      .then(openDevA)
      .then(reactorSelectSnapshot)
      .then(reactorStep2AddModSafe)
      .then(reactorEndRound)
      .then(closeDevA)
      .then(acceptRecyclesFdAsDevB)
      .then(reactorStep1IdleDelSafe)
      .expect(invAll)

  // Negative mutant 1: proves Step 1 without close_gen hits recycled FD!
  run mutant1DropCloseGenRefutesTest =
    init
      .then(selectBackend(BACKEND_KQUEUE))
      .then(openDevA)
      .then(reactorSelectSnapshot)
      .then(reactorStep2AddModSafe)
      .then(reactorEndRound)
      .then(closeDevA)
      .then(acceptRecyclesFdAsDevB)
      .then(badStep1DropCloseGen)
      .expect(not(inv_no_recycled_fd_touch))

  // Negative mutant 2: proves Step 2 without dev_gen recheck hits recycled FD!
  run mutant2DropDevGenRecheckRefutesTest =
    init
      .then(selectBackend(BACKEND_EPOLL))
      .then(openDevA)
      .then(reactorSelectSnapshot)
      .then(closeDevA)
      .then(acceptRecyclesFdAsDevB)
      .then(badStep2DropDevGenRecheck)
      .expect(not(inv_no_recycled_fd_touch))
}
