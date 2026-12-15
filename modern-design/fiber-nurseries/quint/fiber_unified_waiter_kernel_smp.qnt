// Stage M49 (Phase C102): Unified 5-State Waiter, Timed-Handoff & Mixed Queue Wake Kernel
// Models lib/gambit/fiber/waiter.scm:
//   1. Shared 5-state timed waiter state machine:
//      0=ARMING, 1=PARKED, 2=WOKEN, 3=EARLY_WOKEN, 4=TIMED_OUT
//   2. Concurrent waiter park vs producer claim vs timer timeout + early payload handoff
//   3. Mixed FIFO wait-queue drain (%fiber-k + %timed-entry + 4-state select)

module fiber_unified_waiter_kernel_smp {
  // -------------------------------------------------------------------------
  // 1. 5-State Timed Waiter Entry State
  // -------------------------------------------------------------------------
  var est: int               // 0=ARMING, 1=PARKED, 2=WOKEN, 3=EARLY_WOKEN, 4=TIMED_OUT
  var waiterDone: bool       // waiter finished %timed-entry-park! (either parked or returned immediately)
  var waiterResumed: int     // count of immediate returns + async wakes of this waiter
  var producerClaimed: bool  // producer won claim (1->2 or 0->3)
  var timerWon: bool         // timer won timeout (1->4 or 0->4)
  var payloadWritten: bool   // producer wrote early handoff payload before/at 0->3
  var payloadSeenOk: bool    // waiter observed payload when resuming via EARLY_WOKEN

  // -------------------------------------------------------------------------
  // 2. Mixed Queue Drain State (%drain-mixed-waiters! + %wake-waiter-list!)
  // -------------------------------------------------------------------------
  var qRawFk: int            // live raw %fiber-k waiters queued
  var qTimedLive: int        // live parked %timed-entry waiters queued
  var qTimedDead: int        // already-timed-out %timed-entry waiters queued
  var qSelect: int           // 4-state select waiters queued
  var drainedLive: int       // live waiters claimed & woken
  var drainedDead: int       // dead timed entries skipped
  var drainedSelect: int     // select entries woken
  var totalEnqueued: int     // monotonic sum of all enqueued items

  action init = all {
    est' = 0,
    waiterDone' = false,
    waiterResumed' = 0,
    producerClaimed' = false,
    timerWon' = false,
    payloadWritten' = false,
    payloadSeenOk' = true,
    qRawFk' = 0,
    qTimedLive' = 0,
    qTimedDead' = 0,
    qSelect' = 0,
    drainedLive' = 0,
    drainedDead' = 0,
    drainedSelect' = 0,
    totalEnqueued' = 0,
  }

  // Producer executes %timed-entry-claim!
  action producerClaim = all {
    not(producerClaimed),
    if (est == 1) all {
      // CAS 1 -> 2 (WOKEN): wake parked waiter directly
      est' = 2,
      producerClaimed' = true,
      payloadWritten' = true,
      waiterResumed' = waiterResumed + 1,
      waiterDone' = waiterDone,
      timerWon' = timerWon,
      payloadSeenOk' = payloadSeenOk,
    } else if (est == 0) all {
      // CAS 0 -> 3 (EARLY_WOKEN): publish payload, do NOT wake fk (waiter self-resumes in park!)
      est' = 3,
      producerClaimed' = true,
      payloadWritten' = true,
      waiterResumed' = waiterResumed,
      waiterDone' = waiterDone,
      timerWon' = timerWon,
      payloadSeenOk' = payloadSeenOk,
    } else all {
      // Already woken/early/timed-out: claim returns #f
      est' = est,
      producerClaimed' = producerClaimed,
      payloadWritten' = payloadWritten,
      waiterResumed' = waiterResumed,
      waiterDone' = waiterDone,
      timerWon' = timerWon,
      payloadSeenOk' = payloadSeenOk,
    },
    qRawFk' = qRawFk, qTimedLive' = qTimedLive, qTimedDead' = qTimedDead,
    qSelect' = qSelect, drainedLive' = drainedLive, drainedDead' = drainedDead,
    drainedSelect' = drainedSelect, totalEnqueued' = totalEnqueued,
  }

  // Timer executes %timed-entry-timeout!
  action timerFire = all {
    not(timerWon),
    if (est == 1) all {
      // CAS 1 -> 4 (TIMED_OUT): wake parked waiter with timeout-val
      est' = 4,
      timerWon' = true,
      waiterResumed' = waiterResumed + 1,
      waiterDone' = waiterDone,
      producerClaimed' = producerClaimed,
      payloadWritten' = payloadWritten,
      payloadSeenOk' = payloadSeenOk,
    } else if (est == 0) all {
      // CAS 0 -> 4 (TIMED_OUT): waiter will see 4 in %timed-entry-park! and self-resume
      est' = 4,
      timerWon' = true,
      waiterResumed' = waiterResumed,
      waiterDone' = waiterDone,
      producerClaimed' = producerClaimed,
      payloadWritten' = payloadWritten,
      payloadSeenOk' = payloadSeenOk,
    } else all {
      // Already claimed: timer is a no-op
      est' = est,
      timerWon' = timerWon,
      waiterResumed' = waiterResumed,
      waiterDone' = waiterDone,
      producerClaimed' = producerClaimed,
      payloadWritten' = payloadWritten,
      payloadSeenOk' = payloadSeenOk,
    },
    qRawFk' = qRawFk, qTimedLive' = qTimedLive, qTimedDead' = qTimedDead,
    qSelect' = qSelect, drainedLive' = drainedLive, drainedDead' = drainedDead,
    drainedSelect' = drainedSelect, totalEnqueued' = totalEnqueued,
  }

  // Waiter executes %timed-entry-park!
  action waiterPark = all {
    not(waiterDone),
    if (est == 0) all {
      // CAS 0 -> 1 (PARKED)
      est' = 1,
      waiterDone' = true,
      waiterResumed' = waiterResumed,
      payloadSeenOk' = payloadSeenOk,
    } else if (est == 3) all {
      // Observed EARLY_WOKEN: acquire visibility of producer payload, resume immediately
      est' = 3,
      waiterDone' = true,
      waiterResumed' = waiterResumed + 1,
      payloadSeenOk' = (payloadSeenOk and payloadWritten),
    } else all {
      // Observed TIMED_OUT (4): resume immediately with timeout-val
      est' = est,
      waiterDone' = true,
      waiterResumed' = waiterResumed + 1,
      payloadSeenOk' = payloadSeenOk,
    },
    producerClaimed' = producerClaimed,
    timerWon' = timerWon,
    payloadWritten' = payloadWritten,
    qRawFk' = qRawFk, qTimedLive' = qTimedLive, qTimedDead' = qTimedDead,
    qSelect' = qSelect, drainedLive' = drainedLive, drainedDead' = drainedDead,
    drainedSelect' = drainedSelect, totalEnqueued' = totalEnqueued,
  }

  // Reset timed-entry cycle once terminal & resumed (simulates multiple sequential timed waits)
  action resetEntry = all {
    waiterDone,
    est >= 2,
    waiterResumed == 1,
    est' = 0,
    waiterDone' = false,
    waiterResumed' = 0,
    producerClaimed' = false,
    timerWon' = false,
    payloadWritten' = false,
    payloadSeenOk' = payloadSeenOk,
    qRawFk' = qRawFk, qTimedLive' = qTimedLive, qTimedDead' = qTimedDead,
    qSelect' = qSelect, drainedLive' = drainedLive, drainedDead' = drainedDead,
    drainedSelect' = drainedSelect, totalEnqueued' = totalEnqueued,
  }

  // Enqueue mixed waiter items
  action enqMixed(r: int, tl: int, td: int, sel: int): bool = all {
    r >= 0, tl >= 0, td >= 0, sel >= 0,
    qRawFk + qTimedLive + qTimedDead + qSelect < 12,
    qRawFk' = qRawFk + r,
    qTimedLive' = qTimedLive + tl,
    qTimedDead' = qTimedDead + td,
    qSelect' = qSelect + sel,
    totalEnqueued' = totalEnqueued + r + tl + td + sel,
    drainedLive' = drainedLive,
    drainedDead' = drainedDead,
    drainedSelect' = drainedSelect,
    est' = est, waiterDone' = waiterDone, waiterResumed' = waiterResumed,
    producerClaimed' = producerClaimed, timerWon' = timerWon,
    payloadWritten' = payloadWritten, payloadSeenOk' = payloadSeenOk,
  }

  // Unified %drain-mixed-waiters! + %wake-waiter-list!
  action drainMixedAll = all {
    qRawFk + qTimedLive + qTimedDead + qSelect > 0,
    drainedLive' = drainedLive + qRawFk + qTimedLive,
    drainedDead' = drainedDead + qTimedDead,
    drainedSelect' = drainedSelect + qSelect,
    qRawFk' = 0,
    qTimedLive' = 0,
    qTimedDead' = 0,
    qSelect' = 0,
    totalEnqueued' = totalEnqueued,
    est' = est, waiterDone' = waiterDone, waiterResumed' = waiterResumed,
    producerClaimed' = producerClaimed, timerWon' = timerWon,
    payloadWritten' = payloadWritten, payloadSeenOk' = payloadSeenOk,
  }

  action step = any {
    producerClaim,
    timerFire,
    waiterPark,
    resetEntry,
    enqMixed(1, 1, 1, 1),
    enqMixed(0, 1, 2, 0),
    drainMixedAll,
  }

  // -------------------------------------------------------------------------
  // Global Invariants
  // -------------------------------------------------------------------------
  val timedEntrySafetyInv = and {
    est >= 0 and est <= 4,
    not(producerClaimed and timerWon),
    waiterResumed <= 1,
    (est == 2) implies (producerClaimed and waiterDone and waiterResumed == 1),
    (est == 3) implies (producerClaimed and payloadWritten and (if (waiterDone) waiterResumed == 1 else waiterResumed == 0)),
    (est == 4) implies (timerWon and (if (waiterDone) waiterResumed == 1 else waiterResumed == 0)),
    payloadSeenOk,
  }

  val mixedDrainConservationInv = and {
    qRawFk + qTimedLive + qTimedDead + qSelect + drainedLive + drainedDead + drainedSelect == totalEnqueued,
  }

  val allInv = and { timedEntrySafetyInv, mixedDrainConservationInv }

  // -------------------------------------------------------------------------
  // 6 Deterministic Scenario Tests
  // -------------------------------------------------------------------------
  run normalParkThenClaimTest =
    init.then(waiterPark).then(producerClaim).then(timerFire).then(all {
      assert(est == 2),
      assert(producerClaimed and not(timerWon)),
      assert(waiterResumed == 1),
      assert(allInv),
      init,
    })

  run normalParkThenTimeoutTest =
    init.then(waiterPark).then(timerFire).then(producerClaim).then(all {
      assert(est == 4),
      assert(timerWon and not(producerClaimed)),
      assert(waiterResumed == 1),
      assert(allInv),
      init,
    })

  run earlyClaimBeforeParkTest =
    init.then(producerClaim).then(timerFire).then(waiterPark).then(all {
      assert(est == 3),
      assert(producerClaimed and not(timerWon)),
      assert(waiterResumed == 1),
      assert(payloadSeenOk),
      assert(allInv),
      init,
    })

  run earlyTimeoutBeforeParkTest =
    init.then(timerFire).then(producerClaim).then(waiterPark).then(all {
      assert(est == 4),
      assert(timerWon and not(producerClaimed)),
      assert(waiterResumed == 1),
      assert(allInv),
      init,
    })

  run mixedDrainSkipsDeadPreservesLiveTest =
    init.then(enqMixed(2, 1, 3, 2)).then(drainMixedAll).then(all {
      assert(drainedLive == 3),
      assert(drainedDead == 3),
      assert(drainedSelect == 2),
      assert(allInv),
      init,
    })

  run multiCycleResetTest =
    init.then(producerClaim).then(waiterPark).then(resetEntry)
        .then(waiterPark).then(timerFire).then(resetEntry)
        .then(timerFire).then(waiterPark).then(all {
      assert(est == 4),
      assert(waiterResumed == 1),
      assert(allInv),
      init,
    })
}
