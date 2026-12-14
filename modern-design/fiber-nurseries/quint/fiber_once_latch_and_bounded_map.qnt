// Protocol (Protocol): Poison-Free fiber-once, Countdown fiber-latch &
// Bounded-Concurrency fiber-map / fiber-for-each Formal Model.

module fiber_once_latch_and_bounded_map {
  // fiber-once states: 0 = UNINIT, 1 = RUNNING, 2 = DONE
  var onceState: int
  var onceRunning: int     // ghost count of concurrent initializers (MUST be <= 1)
  var onceCommitted: int   // ghost count of successful commits (MUST be <= 1)
  var onceWaiters: int     // parked waiters

  // fiber-latch state: count in 0..3, closed iff count == 0
  var latchCount: int
  var latchClosed: bool
  var latchZeroCrossings: int // ghost count of >0 -> 0 transitions (MUST be <= 1)

  // bounded fiber-map concurrency cap (limit = 2, total items = 4)
  var mapActive: int
  var mapDone: int
  val MAP_LIMIT: int = 2
  val MAP_TOTAL: int = 4

  action init: bool = all {
    onceState' = 0,
    onceRunning' = 0,
    onceCommitted' = 0,
    onceWaiters' = 0,
    latchCount' = 3,
    latchClosed' = false,
    latchZeroCrossings' = 0,
    mapActive' = 0,
    mapDone' = 0,
  }

  // fiber-once: claim CAS 0 -> 1
  action onceStart: bool = all {
    onceState == 0,
    onceState' = 1,
    onceRunning' = onceRunning + 1,
    onceCommitted' = onceCommitted,
    onceWaiters' = onceWaiters,
    latchCount' = latchCount,
    latchClosed' = latchClosed,
    latchZeroCrossings' = latchZeroCrossings,
    mapActive' = mapActive,
    mapDone' = mapDone,
  }

  // fiber-once: waiter parks while state == 1
  action oncePark: bool = all {
    onceState == 1,
    onceWaiters < 3,
    onceState' = onceState,
    onceRunning' = onceRunning,
    onceCommitted' = onceCommitted,
    onceWaiters' = onceWaiters + 1,
    latchCount' = latchCount,
    latchClosed' = latchClosed,
    latchZeroCrossings' = latchZeroCrossings,
    mapActive' = mapActive,
    mapDone' = mapDone,
  }

  // fiber-once: initializer succeeds -> state = 2, wakes all waiters
  action onceCommit: bool = all {
    onceState == 1,
    onceRunning == 1,
    onceState' = 2,
    onceRunning' = 0,
    onceCommitted' = onceCommitted + 1,
    onceWaiters' = 0,
    latchCount' = latchCount,
    latchClosed' = latchClosed,
    latchZeroCrossings' = latchZeroCrossings,
    mapActive' = mapActive,
    mapDone' = mapDone,
  }

  // fiber-once: initializer raises/unwinds -> poison-free rollback 1 -> 0, wakes all waiters
  action onceRollback: bool = all {
    onceState == 1,
    onceRunning == 1,
    onceState' = 0,
    onceRunning' = 0,
    onceCommitted' = onceCommitted,
    onceWaiters' = 0,
    latchCount' = latchCount,
    latchClosed' = latchClosed,
    latchZeroCrossings' = latchZeroCrossings,
    mapActive' = mapActive,
    mapDone' = mapDone,
  }

  // fiber-latch: count-down by 1 (clamped at 0, idempotent once 0)
  action latchCountDown: bool = all {
    if (latchCount > 0) all {
      latchCount' = latchCount - 1,
      latchClosed' = (latchCount == 1),
      latchZeroCrossings' = if (latchCount == 1) latchZeroCrossings + 1 else latchZeroCrossings,
    } else all {
      latchCount' = 0,
      latchClosed' = true,
      latchZeroCrossings' = latchZeroCrossings,
    },
    onceState' = onceState,
    onceRunning' = onceRunning,
    onceCommitted' = onceCommitted,
    onceWaiters' = onceWaiters,
    mapActive' = mapActive,
    mapDone' = mapDone,
  }

  // bounded fiber-map: acquire semaphore permit and start item
  action mapEnter: bool = all {
    mapActive < MAP_LIMIT,
    mapActive + mapDone < MAP_TOTAL,
    mapActive' = mapActive + 1,
    mapDone' = mapDone,
    onceState' = onceState,
    onceRunning' = onceRunning,
    onceCommitted' = onceCommitted,
    onceWaiters' = onceWaiters,
    latchCount' = latchCount,
    latchClosed' = latchClosed,
    latchZeroCrossings' = latchZeroCrossings,
  }

  // bounded fiber-map: finish item and release semaphore permit
  action mapFinish: bool = all {
    mapActive > 0,
    mapActive' = mapActive - 1,
    mapDone' = mapDone + 1,
    onceState' = onceState,
    onceRunning' = onceRunning,
    onceCommitted' = onceCommitted,
    onceWaiters' = onceWaiters,
    latchCount' = latchCount,
    latchClosed' = latchClosed,
    latchZeroCrossings' = latchZeroCrossings,
  }

  action step: bool = any {
    onceStart,
    oncePark,
    onceCommit,
    onceRollback,
    latchCountDown,
    mapEnter,
    mapFinish,
  }

  // Safety Invariants
  val invOnceSingleInitAndPoisonFree: bool =
    onceRunning <= 1 and
    onceCommitted <= 1 and
    ((onceState == 0) implies (onceRunning == 0 and onceCommitted == 0 and onceWaiters == 0)) and
    ((onceState == 1) implies (onceRunning == 1 and onceCommitted == 0)) and
    ((onceState == 2) implies (onceRunning == 0 and onceCommitted == 1 and onceWaiters == 0))

  val invLatchMonotonicAndUniqueClose: bool =
    latchCount >= 0 and
    (latchClosed == (latchCount == 0)) and
    latchZeroCrossings <= 1 and
    ((latchCount == 0) implies (latchZeroCrossings == 1))

  val invMapBounded: bool =
    mapActive <= MAP_LIMIT and
    mapActive + mapDone <= MAP_TOTAL

  val invAll: bool = and {
    invOnceSingleInitAndPoisonFree,
    invLatchMonotonicAndUniqueClose,
    invMapBounded,
  }

  // 5 Unit Tests
  run onceRollbackAllowsRetryTest = {
    init
      .then(onceStart)
      .then(oncePark)
      .then(onceRollback)   // initializer threw -> rolls back to 0 and wakes waiter
      .then(onceStart)      // next caller succeeds
      .then(onceCommit)
      .then(all { assert(onceState == 2 and onceCommitted == 1 and onceWaiters == 0), init })
  }

  run onceCommitWakesAllWaitersTest = {
    init
      .then(onceStart)
      .then(oncePark)
      .then(oncePark)
      .then(onceCommit)
      .then(all { assert(onceState == 2 and onceWaiters == 0 and onceCommitted == 1), init })
  }

  run latchReachesZeroAndStaysIdempotentTest = {
    init
      .then(latchCountDown)
      .then(latchCountDown)
      .then(latchCountDown)
      .then(latchCountDown) // extra count-down is a safe no-op
      .then(all { assert(latchCount == 0 and latchClosed and latchZeroCrossings == 1), init })
  }

  run mapRespectsConcurrencyCapTest = {
    init
      .then(mapEnter)
      .then(mapEnter)
      .then(mapFinish)
      .then(mapEnter)
      .then(all { assert(mapActive == 2 and mapDone == 1), init })
  }

  run mapCompletesAllItemsTest = {
    init
      .then(mapEnter).then(mapFinish)
      .then(mapEnter).then(mapFinish)
      .then(mapEnter).then(mapFinish)
      .then(mapEnter).then(mapFinish)
      .then(all { assert(mapActive == 0 and mapDone == MAP_TOTAL), init })
  }
}
