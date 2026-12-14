// Protocol (Protocol): Fiber Mutex (Strict Mutual Exclusion + Direct Handoff),
// Reusable Multi-Generation Fiber Barrier (Unique Leader per Generation), and
// Structured Timeout Scope (with-nursery-timeout).

module fiber_mutex_barrier_and_timeout_scope {

  pure val PARTIES = 3

  // --- Part A: fiber-mutex state ---
  var mtxLocked: bool
  var mtxHolders: int     // must ALWAYS be <= 1
  var mtxWaiters: int
  var mtxExclusionBug: bool

  // --- Part B: reusable multi-generation fiber-barrier state ---
  var barRemaining: int   // 1..PARTIES
  var barParked: int      // 0..PARTIES-1
  var barGen: int
  var barTotalLeaders: int // must ALWAYS equal barGen!

  // --- Part C: with-nursery-timeout scope state ---
  var scopeActive: bool
  var scopeTimerArmed: bool
  var scopeCancelled: bool
  var leakedTimerBug: bool

  action init = all {
    mtxLocked' = false,
    mtxHolders' = 0,
    mtxWaiters' = 0,
    mtxExclusionBug' = false,
    barRemaining' = PARTIES,
    barParked' = 0,
    barGen' = 0,
    barTotalLeaders' = 0,
    scopeActive' = true,
    scopeTimerArmed' = true,
    scopeCancelled' = false,
    leakedTimerBug' = false,
  }

  // Lock-free mutex acquire fast path (CAS 0 -> 1)
  action mtxLockFast = all {
    not(mtxLocked),
    mtxLocked' = true,
    mtxHolders' = mtxHolders + 1,
    mtxWaiters' = mtxWaiters,
    mtxExclusionBug' = (mtxExclusionBug or (mtxHolders + 1 > 1)),
    barRemaining' = barRemaining,
    barParked' = barParked,
    barGen' = barGen,
    barTotalLeaders' = barTotalLeaders,
    scopeActive' = scopeActive,
    scopeTimerArmed' = scopeTimerArmed,
    scopeCancelled' = scopeCancelled,
    leakedTimerBug' = leakedTimerBug,
  }

  // Mutex acquire parks when already locked
  action mtxLockPark = all {
    mtxLocked,
    mtxWaiters < 3,
    mtxLocked' = mtxLocked,
    mtxHolders' = mtxHolders,
    mtxWaiters' = mtxWaiters + 1,
    mtxExclusionBug' = mtxExclusionBug,
    barRemaining' = barRemaining,
    barParked' = barParked,
    barGen' = barGen,
    barTotalLeaders' = barTotalLeaders,
    scopeActive' = scopeActive,
    scopeTimerArmed' = scopeTimerArmed,
    scopeCancelled' = scopeCancelled,
    leakedTimerBug' = leakedTimerBug,
  }

  // Mutex unlock: direct handoff to parked waiter (locked stays true, holders stays 1),
  // else releases lock (locked -> false, holders -> 0)
  action mtxUnlock = all {
    mtxLocked,
    mtxHolders == 1,
    mtxLocked' = (mtxWaiters > 0),
    mtxHolders' = if (mtxWaiters > 0) 1 else 0,
    mtxWaiters' = if (mtxWaiters > 0) (mtxWaiters - 1) else 0,
    mtxExclusionBug' = mtxExclusionBug,
    barRemaining' = barRemaining,
    barParked' = barParked,
    barGen' = barGen,
    barTotalLeaders' = barTotalLeaders,
    scopeActive' = scopeActive,
    scopeTimerArmed' = scopeTimerArmed,
    scopeCancelled' = scopeCancelled,
    leakedTimerBug' = leakedTimerBug,
  }

  // Barrier arrival: non-last fiber parks (remaining > 1)
  action barArriveWait = all {
    barRemaining > 1,
    mtxLocked' = mtxLocked,
    mtxHolders' = mtxHolders,
    mtxWaiters' = mtxWaiters,
    mtxExclusionBug' = mtxExclusionBug,
    barRemaining' = barRemaining - 1,
    barParked' = barParked + 1,
    barGen' = barGen,
    barTotalLeaders' = barTotalLeaders,
    scopeActive' = scopeActive,
    scopeTimerArmed' = scopeTimerArmed,
    scopeCancelled' = scopeCancelled,
    leakedTimerBug' = leakedTimerBug,
  }

  // Barrier arrival: last fiber (leader) resets generation and wakes all PARTIES-1 waiters
  action barArriveLeader = all {
    barRemaining == 1,
    mtxLocked' = mtxLocked,
    mtxHolders' = mtxHolders,
    mtxWaiters' = mtxWaiters,
    mtxExclusionBug' = mtxExclusionBug,
    barRemaining' = PARTIES,
    barParked' = 0,
    barGen' = barGen + 1,
    barTotalLeaders' = barTotalLeaders + 1,
    scopeActive' = scopeActive,
    scopeTimerArmed' = scopeTimerArmed,
    scopeCancelled' = scopeCancelled,
    leakedTimerBug' = leakedTimerBug,
  }

  // Timeout scope timer fires -> cancels nursery cleanly
  action timeoutScopeExpire = all {
    scopeActive,
    scopeTimerArmed,
    mtxLocked' = mtxLocked,
    mtxHolders' = mtxHolders,
    mtxWaiters' = mtxWaiters,
    mtxExclusionBug' = mtxExclusionBug,
    barRemaining' = barRemaining,
    barParked' = barParked,
    barGen' = barGen,
    barTotalLeaders' = barTotalLeaders,
    scopeActive' = scopeActive,
    scopeTimerArmed' = false,
    scopeCancelled' = true,
    leakedTimerBug' = leakedTimerBug,
  }

  // Timeout scope finishes cleanly (cancels timer in O(1) via with-finally)
  action timeoutScopeFinish = all {
    scopeActive,
    mtxLocked' = mtxLocked,
    mtxHolders' = mtxHolders,
    mtxWaiters' = mtxWaiters,
    mtxExclusionBug' = mtxExclusionBug,
    barRemaining' = barRemaining,
    barParked' = barParked,
    barGen' = barGen,
    barTotalLeaders' = barTotalLeaders,
    scopeActive' = false,
    scopeTimerArmed' = false,
    scopeCancelled' = scopeCancelled,
    leakedTimerBug' = leakedTimerBug,
  }

  action step = any {
    mtxLockFast,
    mtxLockPark,
    mtxUnlock,
    barArriveWait,
    barArriveLeader,
    timeoutScopeExpire,
    timeoutScopeFinish,
  }

  val inv = and {
    not(mtxExclusionBug),
    mtxHolders <= 1,
    mtxHolders == (if (mtxLocked) 1 else 0),
    not(not(mtxLocked) and mtxWaiters > 0),
    barRemaining >= 1,
    barRemaining <= PARTIES,
    barRemaining + barParked == PARTIES,
    barTotalLeaders == barGen,
    not(leakedTimerBug),
    (not(scopeActive) implies not(scopeTimerArmed)),
  }

  // 5 Unit Tests
  run mutexDirectHandoffNoLostWakeupTest =
    init
      .then(mtxLockFast)
      .then(mtxLockPark)
      .then(mtxLockPark)
      .then(mtxUnlock) // hands off to waiter 1
      .then(mtxUnlock) // hands off to waiter 2
      .then(mtxUnlock) // releases mutex completely
      .then(all {
        assert(not(mtxLocked)),
        assert(mtxHolders == 0),
        assert(mtxWaiters == 0),
        assert(inv),
        timeoutScopeFinish,
      })

  run barrierMultiGenerationUniqueLeaderTest =
    init
      .then(barArriveWait)
      .then(barArriveWait)
      .then(barArriveLeader) // gen 1, 1 leader
      .then(barArriveWait)
      .then(barArriveWait)
      .then(barArriveLeader) // gen 2, 2 total leaders
      .then(all {
        assert(barGen == 2),
        assert(barTotalLeaders == 2),
        assert(barRemaining == PARTIES),
        assert(barParked == 0),
        assert(inv),
        timeoutScopeFinish,
      })

  run timeoutScopeEarlyExitCancelsTimerTest =
    init
      .then(timeoutScopeFinish)
      .then(all {
        assert(not(scopeActive)),
        assert(not(scopeTimerArmed)),
        assert(not(scopeCancelled)),
        assert(inv),
        mtxLockFast,
      })

  run timeoutScopeExpiryCancelsNurseryTest =
    init
      .then(timeoutScopeExpire)
      .then(timeoutScopeFinish)
      .then(all {
        assert(scopeCancelled),
        assert(not(scopeTimerArmed)),
        assert(inv),
        mtxLockFast,
      })

  run combinedMutexBarrierCycleTest =
    init
      .then(mtxLockFast)
      .then(barArriveWait)
      .then(mtxUnlock)
      .then(barArriveWait)
      .then(barArriveLeader)
      .then(all {
        assert(not(mtxLocked)),
        assert(barGen == 1),
        assert(inv),
        timeoutScopeFinish,
      })
}
