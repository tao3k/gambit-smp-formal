// Writer-Fair Lock-Free Fiber RWLock & Structured
// fiber-race / fiber-join-all Formal Protocol Model.

module fiber_rwlock_and_race_smp {
  // RWLock state:
  //   rwState == 0  : FREE
  //   rwState > 0   : active reader count
  //   rwState == -1 : exclusive writer holds lock
  var rwState: int
  var activeReaders: int
  var activeWriters: int
  var readWaiters: int
  var writeWaiters: int

  // Structured fiber-race state across N = 3 branches:
  var raceWon: int         // 0 or 1 (at most one winner via CAS 0 -> 1)
  var raceWinners: int     // ghost count of branches that claimed win
  var raceCancelled: bool  // nursery-cancel! invoked once winner claims
  var raceFailed: int      // count of branches that failed
  var raceFinished: int    // total finished branches (0..3)

  val N_RACE: int = 3

  action init: bool = all {
    rwState' = 0,
    activeReaders' = 0,
    activeWriters' = 0,
    readWaiters' = 0,
    writeWaiters' = 0,
    raceWon' = 0,
    raceWinners' = 0,
    raceCancelled' = false,
    raceFailed' = 0,
    raceFinished' = 0,
  }

  // Fast/slow reader acquire: writer-fair (only acquires if rwState >= 0 and writeWaiters == 0)
  action rwReadLock: bool = all {
    activeReaders + readWaiters < 4,
    if (rwState >= 0 and writeWaiters == 0) all {
      rwState' = rwState + 1,
      activeReaders' = activeReaders + 1,
      activeWriters' = activeWriters,
      readWaiters' = readWaiters,
      writeWaiters' = writeWaiters,
    } else all {
      rwState' = rwState,
      activeReaders' = activeReaders,
      activeWriters' = activeWriters,
      readWaiters' = readWaiters + 1,
      writeWaiters' = writeWaiters,
    },
    raceWon' = raceWon,
    raceWinners' = raceWinners,
    raceCancelled' = raceCancelled,
    raceFailed' = raceFailed,
    raceFinished' = raceFinished,
  }

  // Reader unlock: if last reader (rwState == 1) and waiting writer exists, direct handoff (-1);
  // else if waiting readers exist, wake all queued readers.
  action rwReadUnlock: bool = all {
    rwState > 0,
    if (rwState > 1) all {
      rwState' = rwState - 1,
      activeReaders' = activeReaders - 1,
      activeWriters' = activeWriters,
      readWaiters' = readWaiters,
      writeWaiters' = writeWaiters,
    } else if (writeWaiters > 0) all {
      // Direct writer handoff
      rwState' = -1,
      activeReaders' = 0,
      activeWriters' = 1,
      readWaiters' = readWaiters,
      writeWaiters' = writeWaiters - 1,
    } else if (readWaiters > 0) all {
      // Wake all queued readers
      rwState' = readWaiters,
      activeReaders' = readWaiters,
      activeWriters' = 0,
      readWaiters' = 0,
      writeWaiters' = 0,
    } else all {
      rwState' = 0,
      activeReaders' = 0,
      activeWriters' = 0,
      readWaiters' = 0,
      writeWaiters' = 0,
    },
    raceWon' = raceWon,
    raceWinners' = raceWinners,
    raceCancelled' = raceCancelled,
    raceFailed' = raceFailed,
    raceFinished' = raceFinished,
  }

  // Writer acquire: acquires iff rwState == 0, else queues in writeWaiters
  action rwWriteLock: bool = all {
    activeWriters + writeWaiters < 3,
    if (rwState == 0) all {
      rwState' = -1,
      activeReaders' = 0,
      activeWriters' = 1,
      readWaiters' = readWaiters,
      writeWaiters' = writeWaiters,
    } else all {
      rwState' = rwState,
      activeReaders' = activeReaders,
      activeWriters' = activeWriters,
      readWaiters' = readWaiters,
      writeWaiters' = writeWaiters + 1,
    },
    raceWon' = raceWon,
    raceWinners' = raceWinners,
    raceCancelled' = raceCancelled,
    raceFailed' = raceFailed,
    raceFinished' = raceFinished,
  }

  // Writer unlock: writer-fair priority — hand off to next queued writer first,
  // otherwise broadcast-wake all queued readers, otherwise release to 0.
  action rwWriteUnlock: bool = all {
    rwState == -1,
    if (writeWaiters > 0) all {
      rwState' = -1,
      activeReaders' = 0,
      activeWriters' = 1,
      readWaiters' = readWaiters,
      writeWaiters' = writeWaiters - 1,
    } else if (readWaiters > 0) all {
      rwState' = readWaiters,
      activeReaders' = readWaiters,
      activeWriters' = 0,
      readWaiters' = 0,
      writeWaiters' = 0,
    } else all {
      rwState' = 0,
      activeReaders' = 0,
      activeWriters' = 0,
      readWaiters' = 0,
      writeWaiters' = 0,
    },
    raceWon' = raceWon,
    raceWinners' = raceWinners,
    raceCancelled' = raceCancelled,
    raceFailed' = raceFailed,
    raceFinished' = raceFinished,
  }

  // Race branch succeeds: atomic CAS(raceWon, 0 -> 1) claims unique winner and cancels siblings
  action raceBranchSucceed: bool = all {
    raceFinished < N_RACE,
    rwState' = rwState,
    activeReaders' = activeReaders,
    activeWriters' = activeWriters,
    readWaiters' = readWaiters,
    writeWaiters' = writeWaiters,
    raceFinished' = raceFinished + 1,
    raceFailed' = raceFailed,
    if (raceWon == 0) all {
      raceWon' = 1,
      raceWinners' = raceWinners + 1,
      raceCancelled' = true,
    } else all {
      raceWon' = raceWon,
      raceWinners' = raceWinners,
      raceCancelled' = raceCancelled,
    },
  }

  // Race branch fails: records failure without aborting healthy siblings
  action raceBranchFail: bool = all {
    raceFinished < N_RACE,
    rwState' = rwState,
    activeReaders' = activeReaders,
    activeWriters' = activeWriters,
    readWaiters' = readWaiters,
    writeWaiters' = writeWaiters,
    raceWon' = raceWon,
    raceWinners' = raceWinners,
    raceCancelled' = raceCancelled,
    raceFailed' = raceFailed + 1,
    raceFinished' = raceFinished + 1,
  }

  action step: bool = any {
    rwReadLock,
    rwReadUnlock,
    rwWriteLock,
    rwWriteUnlock,
    raceBranchSucceed,
    raceBranchFail,
  }

  // Core Safety Invariants
  val invRwExclusion: bool =
    not (activeReaders > 0 and activeWriters > 0) and
    activeWriters <= 1 and
    ((rwState == -1) implies (activeWriters == 1 and activeReaders == 0)) and
    ((rwState >= 0) implies (activeWriters == 0 and activeReaders == rwState))

  val invRwZeroLostWakeup: bool =
    not (rwState == 0 and (readWaiters > 0 or writeWaiters > 0))

  val invRaceUniqueWinnerAndCancel: bool =
    raceWinners <= 1 and
    raceWinners == raceWon and
    ((raceWon == 1) implies raceCancelled) and
    raceFailed <= raceFinished and
    raceFinished <= N_RACE

  val invAll: bool = and {
    invRwExclusion,
    invRwZeroLostWakeup,
    invRaceUniqueWinnerAndCancel,
  }

  // 5 Unit Tests
  run concurrentReadersAndWriterHandoffTest = {
    init
      .then(rwReadLock)
      .then(rwReadLock)
      .then(rwWriteLock)       // queues writer while 2 readers active
      .then(rwReadLock)        // writer-fair: new reader queues instead of starving writer
      .then(rwReadUnlock)      // 1 reader left
      .then(rwReadUnlock)      // last reader hands off directly to writer (-1)
      .then(all { assert(rwState == -1 and activeWriters == 1 and readWaiters == 1), init })
  }

  run writerUnlockBroadcastReadersTest = {
    init
      .then(rwWriteLock)
      .then(rwReadLock)
      .then(rwReadLock)
      .then(rwWriteUnlock)     // wakes both queued readers simultaneously
      .then(all { assert(rwState == 2 and activeReaders == 2 and readWaiters == 0), init })
  }

  run writerToWriterPriorityHandoffTest = {
    init
      .then(rwWriteLock)
      .then(rwReadLock)
      .then(rwWriteLock)
      .then(rwWriteUnlock)     // writer priority: wakes queued writer before reader
      .then(all { assert(rwState == -1 and activeWriters == 1 and readWaiters == 1), init })
  }

  run raceFirstWinnerCancelsSiblingsTest = {
    init
      .then(raceBranchFail)
      .then(raceBranchSucceed)
      .then(raceBranchSucceed)
      .then(all { assert(raceWon == 1 and raceWinners == 1 and raceCancelled), init })
  }

  run raceAllFailPreservesNoWinnerTest = {
    init
      .then(raceBranchFail)
      .then(raceBranchFail)
      .then(raceBranchFail)
      .then(all { assert(raceWon == 0 and raceFailed == N_RACE and not(raceCancelled)), init })
  }
}
