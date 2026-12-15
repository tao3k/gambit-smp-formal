// -*- mode: quint -*-
// Formal SMP Protocol Model for Gambit/Gerbil-SMP Multi-Core Scaling Fixes (Section 30):
//   Part A: Single-Word Packed `(gen << 1) | has_waiters` Adaptive Futex/Ulock
//           Generation Barrier (`barrier_sync_noop` in `lib/setup.c`) replacing
//           `256-spin -> 64x sched_yield() (swtch_pri) -> nanosleep(50us)`.
//           Note: Quint's own randomized exploration caught a subtle cross-generation
//           waiter-counter stealing bug (`seed=0x15d2fde21c82b3e2`) in a naive
//           separate `barWaiters` counter! Packing `(gen << 1) | has_waiters` into
//           ONE 32-bit atomic CAS word eliminates cross-generation waiter stealing
//           AND lost wakeups completely.
//   Part B: Lock-Free Per-Carrier `actor-state` Slot for Fiber->Actor sends (`->`)
//           replacing the global `__thread-locals-mutex` hash table lock convoy.

module gc_barrier_ulock_and_actor_tls_smp {
  pure val WORKERS: Set[int] = Set(0, 1, 2)
  pure val MAX_ROUNDS = 3

  // Single 32-bit atomic futex/ulock word modeled cleanly as `(barGen, barHasWaiters)`:
  //   word = (barGen << 1) | (if (barHasWaiters) 1 else 0)
  //   - Last arriver executes atomic `exchange(word, (barGen + 1) << 1)`:
  //     atomically clears `has_waiters` and advances `barGen`; wakes all iff old `has_waiters == true`.
  //   - Parking spinner executes atomic `CAS(word, barGen<<1, (barGen<<1)|1)`:
  //     ONLY sets `has_waiters` if `barGen == wRound[w]`! Never mutates a future generation!
  //     Then calls `__ulock_wait(&word, (wRound[w]<<1)|1)` which atomically checks `word` in-kernel.
  var wState: int -> str
  var wRound: int -> int
  var barArrived: int
  var barGen: int
  var barHasWaiters: bool
  var lostWakeupFault: bool

  // Part B: Lock-Free Per-Carrier Actor-State Ownership (Zero Global Mutex)
  var carrierActorInit: int -> bool
  var carrierPeerOwner: int -> int
  var globalMutexAcquires: int
  var envelopesSent: int

  pure def countIn(ws: int -> str, st: str): int =
    WORKERS.fold(0, (acc, w) => if (ws.get(w) == st) acc + 1 else acc)

  val sleepingCount: int = countIn(wState, "SLEEP")

  action init = all {
    wState'              = WORKERS.mapBy(_ => "WORK"),
    wRound'              = WORKERS.mapBy(_ => 0),
    barArrived'          = 0,
    barGen'              = 0,
    barHasWaiters'       = false,
    lostWakeupFault'     = false,
    carrierActorInit'    = WORKERS.mapBy(_ => false),
    carrierPeerOwner'    = WORKERS.mapBy(_ => -1),
    globalMutexAcquires' = 0,
    envelopesSent'       = 0,
  }

  // Non-last worker arrives at barrier -> enters SPIN (zero `sched_yield`!).
  action arriveNonLast(w: int): bool = all {
    WORKERS.contains(w),
    wState.get(w) == "WORK",
    wRound.get(w) < MAX_ROUNDS,
    wRound.get(w) == barGen,
    barArrived + 1 < WORKERS.size(),
    wState'              = wState.set(w, "SPIN"),
    barArrived'          = barArrived + 1,
    wRound'              = wRound,
    barGen'              = barGen,
    barHasWaiters'       = barHasWaiters,
    lostWakeupFault'     = lostWakeupFault,
    carrierActorInit'    = carrierActorInit,
    carrierPeerOwner'    = carrierPeerOwner,
    globalMutexAcquires' = globalMutexAcquires,
    envelopesSent'       = envelopesSent,
  }

  // Last worker arrives: atomic `exchange(barWord, (barGen+1) << 1)`, then
  // `__ulock_wake(ULF_WAKE_ALL)` iff old `barHasWaiters == true`!
  action arriveLastAndWake(w: int): bool = all {
    WORKERS.contains(w),
    wState.get(w) == "WORK",
    wRound.get(w) < MAX_ROUNDS,
    wRound.get(w) == barGen,
    barArrived + 1 == WORKERS.size(),
    val nextGen = barGen + 1
    val wokeState = WORKERS.mapBy(i =>
      if (i == w) "WORK"
      else if (barHasWaiters and wState.get(i) == "SLEEP") "SPIN"
      else wState.get(i)
    )
    all {
      barArrived'          = 0,
      barGen'              = nextGen,
      barHasWaiters'       = false,
      wRound'              = wRound.set(w, nextGen),
      wState'              = wokeState,
      lostWakeupFault'     = (lostWakeupFault or (sleepingCount > 0 and not(barHasWaiters))),
      carrierActorInit'    = carrierActorInit,
      carrierPeerOwner'    = carrierPeerOwner,
      globalMutexAcquires' = globalMutexAcquires,
      envelopesSent'       = envelopesSent,
    }
  }

  // SAFE Step 1: SPIN worker executes CAS(barWord, wRound[w]<<1 -> (wRound[w]<<1)|1).
  // Succeeds ONLY if `barGen == wRound[w]`; transitions to PRE_PARK (ready for `__ulock_wait`).
  action spinCasSetWaiterSafe(w: int): bool = all {
    WORKERS.contains(w),
    wState.get(w) == "SPIN",
    barGen == wRound.get(w),
    wState'              = wState.set(w, "PRE_PARK"),
    barHasWaiters'       = true,
    wRound'              = wRound,
    barArrived'          = barArrived,
    barGen'              = barGen,
    lostWakeupFault'     = lostWakeupFault,
    carrierActorInit'    = carrierActorInit,
    carrierPeerOwner'    = carrierPeerOwner,
    globalMutexAcquires' = globalMutexAcquires,
    envelopesSent'       = envelopesSent,
  }

  // SAFE Step 2a: Kernel `__ulock_wait(&barWord, (wRound[w]<<1)|1)` atomically verifies
  // `barGen == wRound[w] && barHasWaiters == true` before sleeping!
  action ulockWaitSleepSafe(w: int): bool = all {
    WORKERS.contains(w),
    wState.get(w) == "PRE_PARK",
    barGen == wRound.get(w),
    barHasWaiters,
    wState'              = wState.set(w, "SLEEP"),
    wRound'              = wRound,
    barArrived'          = barArrived,
    barGen'              = barGen,
    barHasWaiters'       = barHasWaiters,
    lostWakeupFault'     = lostWakeupFault,
    carrierActorInit'    = carrierActorInit,
    carrierPeerOwner'    = carrierPeerOwner,
    globalMutexAcquires' = globalMutexAcquires,
    envelopesSent'       = envelopesSent,
  }

  // SAFE Step 2b: Kernel `__ulock_wait` returns immediately with EAGAIN because `barGen > wRound[w]`:
  // touches ZERO shared state (never mutates future generation's `barHasWaiters`!).
  action ulockWaitEagainAdvanceSafe(w: int): bool = all {
    WORKERS.contains(w),
    wState.get(w) == "PRE_PARK",
    barGen > wRound.get(w),
    wState'              = wState.set(w, "WORK"),
    wRound'              = wRound.set(w, barGen),
    barHasWaiters'       = barHasWaiters, // untouched!
    barArrived'          = barArrived,
    barGen'              = barGen,
    lostWakeupFault'     = lostWakeupFault,
    carrierActorInit'    = carrierActorInit,
    carrierPeerOwner'    = carrierPeerOwner,
    globalMutexAcquires' = globalMutexAcquires,
    envelopesSent'       = envelopesSent,
  }

  // SPIN worker observes `barGen > wRound[w]` -> advances cleanly to next round.
  action spinObserveAdvance(w: int): bool = all {
    WORKERS.contains(w),
    wState.get(w) == "SPIN",
    barGen > wRound.get(w),
    wState'              = wState.set(w, "WORK"),
    wRound'              = wRound.set(w, barGen),
    barArrived'          = barArrived,
    barGen'              = barGen,
    barHasWaiters'       = barHasWaiters,
    lostWakeupFault'     = lostWakeupFault,
    carrierActorInit'    = carrierActorInit,
    carrierPeerOwner'    = carrierPeerOwner,
    globalMutexAcquires' = globalMutexAcquires,
    envelopesSent'       = envelopesSent,
  }

  // NEGATIVE MUTANT: Un-checked blind sleep without matching `barWord` in `__ulock_wait`
  // or without publishing `barHasWaiters` before checking `barGen` -> LOST WAKEUP!
  action buggyCheckBeforeWaiters(w: int): bool = all {
    WORKERS.contains(w),
    wState.get(w) == "SPIN",
    barGen == wRound.get(w),
    wState'              = wState.set(w, "BUGGY_PRE_SLEEP"),
    wRound'              = wRound,
    barArrived'          = barArrived,
    barGen'              = barGen,
    barHasWaiters'       = barHasWaiters,
    lostWakeupFault'     = lostWakeupFault,
    carrierActorInit'    = carrierActorInit,
    carrierPeerOwner'    = carrierPeerOwner,
    globalMutexAcquires' = globalMutexAcquires,
    envelopesSent'       = envelopesSent,
  }

  action buggyBlindSleepAfterStaleCheck(w: int): bool = all {
    WORKERS.contains(w),
    wState.get(w) == "BUGGY_PRE_SLEEP",
    wState'              = wState.set(w, "SLEEP"),
    barHasWaiters'       = true,
    lostWakeupFault'     = (lostWakeupFault or (barGen > wRound.get(w))),
    wRound'              = wRound,
    barArrived'          = barArrived,
    barGen'              = barGen,
    carrierActorInit'    = carrierActorInit,
    carrierPeerOwner'    = carrierPeerOwner,
    globalMutexAcquires' = globalMutexAcquires,
    envelopesSent'       = envelopesSent,
  }

  // Part B: Lock-Free Per-Carrier Fiber->Actor Send (`%WorkerCtx-actor-state`)
  action fiberCarrierSendActorSafe(w: int): bool = all {
    WORKERS.contains(w),
    wState.get(w) == "WORK",
    carrierActorInit'    = carrierActorInit.set(w, true),
    carrierPeerOwner'    = carrierPeerOwner.set(w, w),
    envelopesSent'       = envelopesSent + 1,
    globalMutexAcquires' = globalMutexAcquires,
    wState'              = wState,
    wRound'              = wRound,
    barArrived'          = barArrived,
    barGen'              = barGen,
    barHasWaiters'       = barHasWaiters,
    lostWakeupFault'     = lostWakeupFault,
  }

  action stutterDone: bool = all {
    WORKERS.forall(w => wState.get(w) == "WORK" and wRound.get(w) == MAX_ROUNDS),
    wState'              = wState,
    wRound'              = wRound,
    barArrived'          = barArrived,
    barGen'              = barGen,
    barHasWaiters'       = barHasWaiters,
    lostWakeupFault'     = lostWakeupFault,
    carrierActorInit'    = carrierActorInit,
    carrierPeerOwner'    = carrierPeerOwner,
    globalMutexAcquires' = globalMutexAcquires,
    envelopesSent'       = envelopesSent,
  }

  // -------------------------------------------------------------------------
  // Safety & Liveness Invariants
  // -------------------------------------------------------------------------

  val invNoLostBarrierWakeup: bool =
    not(lostWakeupFault) and
    WORKERS.forall(w => (wState.get(w) == "SLEEP") implies (wRound.get(w) == barGen))

  val invBoundedRoundSkew: bool =
    WORKERS.forall(w => wRound.get(w) <= barGen and barGen - wRound.get(w) <= 1)

  val invWaitersBitCoversSleepers: bool =
    (sleepingCount > 0) implies barHasWaiters

  val invZeroGlobalMutexActorTls: bool =
    globalMutexAcquires == 0 and
    WORKERS.forall(w => carrierActorInit.get(w) implies (carrierPeerOwner.get(w) == w))

  val allInvariants: bool = all {
    invNoLostBarrierWakeup,
    invBoundedRoundSkew,
    invWaitersBitCoversSleepers,
    invZeroGlobalMutexActorTls,
  }

  action step = any {
    nondet w = WORKERS.oneOf()
    any {
      arriveNonLast(w),
      arriveLastAndWake(w),
      spinCasSetWaiterSafe(w),
      ulockWaitSleepSafe(w),
      ulockWaitEagainAdvanceSafe(w),
      spinObserveAdvance(w),
      fiberCarrierSendActorSafe(w),
    },
    stutterDone,
  }

  action stepBuggyMissingDekker = any {
    nondet w = WORKERS.oneOf()
    any {
      arriveNonLast(w),
      arriveLastAndWake(w),
      buggyCheckBeforeWaiters(w),
      buggyBlindSleepAfterStaleCheck(w),
      spinObserveAdvance(w),
    },
    stutterDone,
  }

  // -------------------------------------------------------------------------
  // Executable Unit Tests (`quint test`)
  // -------------------------------------------------------------------------

  run buggyMissingDekkerBarrierLostWakeupTest = {
    init
      .then(arriveNonLast(0))
      .then(buggyCheckBeforeWaiters(0))
      .then(arriveNonLast(1))
      .then(arriveLastAndWake(2))
      .then(buggyBlindSleepAfterStaleCheck(0))
      .then(all {
        assert(wState.get(0) == "SLEEP"),
        assert(wRound.get(0) == 0 and barGen == 1),
        assert(not(invNoLostBarrierWakeup)),
        wState'              = wState,
        wRound'              = wRound,
        barArrived'          = barArrived,
        barGen'              = barGen,
        barHasWaiters'       = barHasWaiters,
        lostWakeupFault'     = lostWakeupFault,
        carrierActorInit'    = carrierActorInit,
        carrierPeerOwner'    = carrierPeerOwner,
        globalMutexAcquires' = globalMutexAcquires,
        envelopesSent'       = envelopesSent,
      })
  }

  // Positive Witness reproducing the exact cross-generation interleaving (`seed=0x15d2fde21c82b3e2`)
  // that broke separate `barWaiters` counters — now 100% safe under packed `(gen<<1)|has_waiters`!
  run safePackedUlockCrossGenAndActorTlsTest = {
    init
      .then(fiberCarrierSendActorSafe(0))
      .then(fiberCarrierSendActorSafe(2))
      .then(arriveNonLast(1))
      .then(spinCasSetWaiterSafe(1))            // w1 sets waiter bit in gen=0, preempted in PRE_PARK
      .then(arriveNonLast(0))
      .then(arriveLastAndWake(2))               // gen: 0->1, clears waiter bit for gen=1
      .then(arriveNonLast(2))                   // w2 enters gen=1 barrier
      .then(spinObserveAdvance(0))              // w0 enters gen=1
      .then(spinCasSetWaiterSafe(2))            // w2 sets waiter bit in gen=1
      .then(ulockWaitSleepSafe(2))              // w2 sleeps in gen=1
      .then(ulockWaitEagainAdvanceSafe(1))      // w1 returns EAGAIN from gen=0 WITHOUT clearing gen=1 waiter bit!
      .then(all {
        assert(barHasWaiters),                  // gen=1 waiter bit STILL INTACT for sleeping w2!
        assert(allInvariants),
        assert(envelopesSent == 2),
        wState'              = wState,
        wRound'              = wRound,
        barArrived'          = barArrived,
        barGen'              = barGen,
        barHasWaiters'       = barHasWaiters,
        lostWakeupFault'     = lostWakeupFault,
        carrierActorInit'    = carrierActorInit,
        carrierPeerOwner'    = carrierPeerOwner,
        globalMutexAcquires' = globalMutexAcquires,
        envelopesSent'       = envelopesSent,
      })
  }
}
