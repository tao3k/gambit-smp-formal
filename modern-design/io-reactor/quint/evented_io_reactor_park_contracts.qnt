module evented_io_reactor_park_contracts {
  // Formal model for kqueue / epoll Evented SMP I/O Reactor + Persistent FD-Generation
  // Custody + Blocking-FFI Park/Unpark + Full-Sync Wakeup + Mature Atomic-Box Barrier:
  //   1. Parked kevent/epoll_wait never stalls STW GC
  //   2. Multi-borrower reference-counted FD custody + rejection during CLOSING_DRAIN
  //   3. Dekker-paired EVFILT_USER / eventfd wakeup preventing lost wakeups
  //   4. Mature atomic-box write fires generational card barrier alongside release store

  type ReactorState = str // "ACTIVE_SCHEME" | "PARKED_KEVENT"
  type FdState = str      // "OPEN" | "CLOSING_DRAIN" | "CLOSED_KERNEL"

  type State = {
    reactor: ReactorState,
    reactorEpoch: int,
    gcEpoch: int,
    gcCountWhileParked: int,
    fdState: FdState,
    fdGen: int,
    borrowers: int,
    borrowedGen: int,
    wakeRequested: bool,
    wakePendingInKernel: bool,
    kernelRegistered: bool,
    regGen: int,
    fullSyncWaiting: bool,
    matureAtomicBoxHasYoung: bool,
    atomicBoxCardMarked: bool,
    fdReuseAbaBug: bool,
    closeStarvationAdmitBug: bool,
    heapAccessWhileParkedBug: bool,
    staleEpochAfterUnparkBug: bool,
    lostWakeupBug: bool,
    atomicBoxMissedBarrierBug: bool,
    staleKernelInterestHangBug: bool,
    fullSyncDeadlockBug: bool
  }

  var s: State

  action init = {
    s' = {
      reactor: "ACTIVE_SCHEME",
      reactorEpoch: 1,
      gcEpoch: 1,
      gcCountWhileParked: 0,
      fdState: "OPEN",
      fdGen: 1,
      borrowers: 0,
      borrowedGen: 0,
      wakeRequested: false,
      wakePendingInKernel: false,
      kernelRegistered: false,
      regGen: 0,
      fullSyncWaiting: false,
      matureAtomicBoxHasYoung: false,
      atomicBoxCardMarked: false,
      fdReuseAbaBug: false,
      closeStarvationAdmitBug: false,
      heapAccessWhileParkedBug: false,
      staleEpochAfterUnparkBug: false,
      lostWakeupBug: false,
      atomicBoxMissedBarrierBug: false,
      staleKernelInterestHangBug: false,
      fullSyncDeadlockBug: false
    }
  }

  action safeAcquireFdAndPark = all {
    s.reactor == "ACTIVE_SCHEME",
    s.fdState == "OPEN",
    not(s.fullSyncWaiting),
    s.borrowers < 2,
    s' = {
      ...s,
      reactor: "PARKED_KEVENT",
      borrowers: s.borrowers + 1,
      borrowedGen: s.fdGen,
      kernelRegistered: true,
      regGen: s.fdGen
    }
  }

  action safePeerBorrowOpenFd = all {
    s.fdState == "OPEN",
    s.borrowers < 2,
    s' = { ...s, borrowers: s.borrowers + 1, borrowedGen: s.fdGen }
  }

  action safePeerReleaseFdBorrow = all {
    s.borrowers > (if (s.reactor == "PARKED_KEVENT") 1 else 0),
    s' = { ...s, borrowers: s.borrowers - 1 }
  }

  action safePeerRunStwGcWhileParked = {
    val barrierOk = not(s.matureAtomicBoxHasYoung) or s.atomicBoxCardMarked
    all {
      s.reactor == "PARKED_KEVENT",
      s.gcCountWhileParked < 2,
      s' = {
        ...s,
        gcEpoch: s.gcEpoch + 1,
        gcCountWhileParked: s.gcCountWhileParked + 1,
        atomicBoxMissedBarrierBug: s.atomicBoxMissedBarrierBug or not(barrierOk),
        matureAtomicBoxHasYoung: false,
        atomicBoxCardMarked: false
      }
    }
  }

  action safePeerBeginCloseFd = all {
    s.fdState == "OPEN",
    s' = {
      ...s,
      fdState: "CLOSING_DRAIN",
      wakeRequested: true,
      wakePendingInKernel: true
    }
  }

  action safeReactorWakeAndUnpark = all {
    s.reactor == "PARKED_KEVENT",
    s.borrowers >= 1,
    s' = {
      ...s,
      reactor: "ACTIVE_SCHEME",
      borrowers: s.borrowers - 1,
      wakePendingInKernel: false,
      reactorEpoch: s.gcEpoch
    }
  }

  action safePeerCompleteKernelClose = all {
    s.fdState == "CLOSING_DRAIN",
    s.borrowers == 0,
    s' = { ...s, fdState: "CLOSED_KERNEL", borrowedGen: 0, kernelRegistered: false }
  }

  action safeOsReuseFdNewGen = all {
    s.fdState == "CLOSED_KERNEL",
    s.fdGen < 3,
    s' = { ...s, fdState: "OPEN", fdGen: s.fdGen + 1, wakeRequested: false }
  }

  action safeFullSyncRequestAndWake = all {
    not(s.fullSyncWaiting),
    s.reactor == "PARKED_KEVENT",
    s' = {
      ...s,
      fullSyncWaiting: true,
      wakeRequested: true,
      wakePendingInKernel: true
    }
  }

  action safeFullSyncComplete = all {
    s.fullSyncWaiting,
    s.reactor == "ACTIVE_SCHEME",
    s' = { ...s, fullSyncWaiting: false }
  }

  action safeSrfi230AtomicBoxSetYoung = all {
    not(s.matureAtomicBoxHasYoung),
    s' = { ...s, matureAtomicBoxHasYoung: true, atomicBoxCardMarked: true }
  }

  action step = any {
    safeAcquireFdAndPark,
    safePeerBorrowOpenFd,
    safePeerReleaseFdBorrow,
    safePeerRunStwGcWhileParked,
    safePeerBeginCloseFd,
    safeReactorWakeAndUnpark,
    safePeerCompleteKernelClose,
    safeOsReuseFdNewGen,
    safeFullSyncRequestAndWake,
    safeFullSyncComplete,
    safeSrfi230AtomicBoxSetYoung
  }

  val noBorrowOnClosedOrReused =
    (s.borrowers == 0) or (s.fdState != "CLOSED_KERNEL" and s.borrowedGen == s.fdGen)

  val activeEpochConsistent =
    (s.reactor != "ACTIVE_SCHEME") or (s.reactorEpoch == s.gcEpoch)

  val parkedHasValidKernelRegistration =
    (s.reactor != "PARKED_KEVENT") or (s.kernelRegistered and s.regGen == s.fdGen)

  val fullSyncAlwaysWakesParked =
    not(s.fullSyncWaiting and s.reactor == "PARKED_KEVENT") or s.wakePendingInKernel

  val inv_all =
    not(s.fdReuseAbaBug) and
    not(s.closeStarvationAdmitBug) and
    not(s.heapAccessWhileParkedBug) and
    not(s.staleEpochAfterUnparkBug) and
    not(s.lostWakeupBug) and
    not(s.atomicBoxMissedBarrierBug) and
    not(s.staleKernelInterestHangBug) and
    not(s.fullSyncDeadlockBug) and
    noBorrowOnClosedOrReused and
    activeEpochConsistent and
    parkedHasValidKernelRegistration and
    fullSyncAlwaysWakesParked

  // --- 8 Adversarial Mutant Killers ---

  action buggyCloseWithoutCustodyDrain = all {
    s.fdState == "CLOSING_DRAIN",
    s.borrowers > 0,
    s' = { ...s, fdState: "CLOSED_KERNEL", fdReuseAbaBug: true }
  }

  action buggyAdmitBorrowDuringClosing = all {
    s.fdState == "CLOSING_DRAIN",
    s' = { ...s, borrowers: s.borrowers + 1, closeStarvationAdmitBug: true }
  }

  action buggyTouchHeapWhileParked = all {
    s.reactor == "PARKED_KEVENT",
    s' = { ...s, heapAccessWhileParkedBug: true }
  }

  action buggyUnparkWithoutEpochReload = all {
    s.reactor == "PARKED_KEVENT",
    s.reactorEpoch != s.gcEpoch,
    s' = { ...s, reactor: "ACTIVE_SCHEME", borrowers: s.borrowers - 1, staleEpochAfterUnparkBug: true }
  }

  action buggyCloseWithoutWakeup = all {
    s.fdState == "OPEN",
    s.reactor == "PARKED_KEVENT",
    s' = { ...s, fdState: "CLOSING_DRAIN", wakeRequested: true, wakePendingInKernel: false, lostWakeupBug: true }
  }

  action buggyAtomicBoxSetWithoutBarrier = all {
    s' = { ...s, matureAtomicBoxHasYoung: true, atomicBoxCardMarked: false }
  }

  action buggySkipReRegisterOnReusedFdGen = all {
    s.reactor == "ACTIVE_SCHEME",
    s.fdState == "OPEN",
    s.regGen != s.fdGen,
    not(s.kernelRegistered),
    s' = {
      ...s,
      reactor: "PARKED_KEVENT",
      borrowers: s.borrowers + 1,
      borrowedGen: s.fdGen,
      staleKernelInterestHangBug: true
    }
  }

  action buggyFullSyncWaitWithoutWakeup = all {
    not(s.fullSyncWaiting),
    s.reactor == "PARKED_KEVENT",
    not(s.wakePendingInKernel),
    s' = {
      ...s,
      fullSyncWaiting: true,
      fullSyncDeadlockBug: true
    }
  }

  run parkGcMultiBorrowerCloseAndSrfi230Test =
    init
      .then(safeSrfi230AtomicBoxSetYoung)
      .then(safeAcquireFdAndPark)
      .then(safePeerBorrowOpenFd)
      .then(safePeerRunStwGcWhileParked)
      .then(safeFullSyncRequestAndWake)
      .then(safeReactorWakeAndUnpark)
      .then(safeFullSyncComplete)
      .then(safeAcquireFdAndPark)
      .then(safePeerBeginCloseFd)
      .then(safePeerReleaseFdBorrow)
      .then(safeReactorWakeAndUnpark)
      .then(safePeerCompleteKernelClose)
      .then(safeOsReuseFdNewGen)
      .then(safeAcquireFdAndPark)
      .expect(
        inv_all and
        s.gcCountWhileParked == 1 and
        s.fdGen == 2 and
        s.regGen == 2 and
        s.kernelRegistered and
        s.borrowers == 1 and
        s.reactorEpoch == s.gcEpoch
      )

  run mutant1CloseWithoutDrainKilledTest =
    init.then(safeAcquireFdAndPark).then(safePeerBeginCloseFd)
      .then(buggyCloseWithoutCustodyDrain).expect(not(inv_all))

  run mutant2AdmitDuringClosingKilledTest =
    init.then(safeAcquireFdAndPark).then(safePeerBeginCloseFd)
      .then(buggyAdmitBorrowDuringClosing).expect(not(inv_all))

  run mutant3HeapAccessWhileParkedKilledTest =
    init.then(safeAcquireFdAndPark).then(buggyTouchHeapWhileParked).expect(not(inv_all))

  run mutant4UnparkNoReloadKilledTest =
    init.then(safeAcquireFdAndPark).then(safePeerRunStwGcWhileParked)
      .then(buggyUnparkWithoutEpochReload).expect(not(inv_all))

  run mutant5LostWakeupKilledTest =
    init.then(safeAcquireFdAndPark).then(buggyCloseWithoutWakeup).expect(not(inv_all))

  run mutant6AtomicBoxMissingBarrierKilledTest =
    init.then(buggyAtomicBoxSetWithoutBarrier).then(safeAcquireFdAndPark)
      .then(safePeerRunStwGcWhileParked).expect(not(inv_all))

  run mutant7StaleKernelInterestOnFdReuseKilledTest =
    init
      .then(safeAcquireFdAndPark)
      .then(safePeerBeginCloseFd)
      .then(safeReactorWakeAndUnpark)
      .then(safePeerCompleteKernelClose)
      .then(safeOsReuseFdNewGen)
      .then(buggySkipReRegisterOnReusedFdGen)
      .expect(not(inv_all))

  run mutant8FullSyncDeadlockOnParkedReactorKilledTest =
    init
      .then(safeAcquireFdAndPark)
      .then(buggyFullSyncWaitWithoutWakeup)
      .expect(not(inv_all))
}
