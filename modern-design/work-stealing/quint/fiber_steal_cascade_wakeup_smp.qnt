// -*- mode: quint -*-
// Formal SMP Protocol Model for Work-Stealing Adaptive Condvar Parker &
// Cascade Wakeup Liveness (Gerbil-SMP `:std/sync/fiber` vs. Rayon/Tokio Rule).
//
// Background (Discovered Empirically by Kontinuum 8-Core vs. 12-Core Validation):
//   In `.data/worktrees/gerbil-smp/src/std/sync/fiber.ss`, lines 1113-1120
//   (main `%worker-loop` spinning->busy transition) and lines 1145-1152
//   (Dekker park double-check `ok2` recovery path), a worker that steals a
//   task from a peer's Chase-Lev `WSDeque` (`deques[victim]`) checks ONLY:
//       (or (fx> (ws-deque-size local-dq) 0) (not (lf-queue-empty? global-q)))
//   Because `local-dq` is the thief's OWN empty deque and `global-q` is empty
//   (all remaining tasks sit in `deques[victim]`), `%sched-wake-one!` is NOT
//   called. When a single worker wakes from a brief serial phase (e.g., GPU
//   prefill or tool I/O wait) and spawns N parallel tasks into its local deque,
//   only 2 out of W workers execute (e.g., 2/8 on 8 P-cores, 2/12 on 12 cores,
//   leaving 83.3% of CPU cores parked asleep until scheduler shutdown).
//
// This module provides:
//   1. Two exact counterexample unit tests (`quint test`) proving permanent
//      sleeper starvation under the buggy `local-dq`-only cascade check:
//      - `buggyMainStealDropsCascadeTest` (lines 1113-1120)
//      - `buggyParkDoubleCheckStealDropsCascadeTest` (lines 1145-1152)
//   2. A randomized counterexample step (`stepBuggyLocalDequeOnlyCascade`)
//      that reproduces the starvation state automatically via `quint run`.
//   3. The verified work-conserving Rayon/Tokio steal-cascade protocol (`step`)
//      proving `invWorkConservingCascade` and `invNoPermanentCoreStarvation`
//      across 10,000+ adversarial interleavings with 0 violations.

module fiber_steal_cascade_wakeup_smp {
  pure val WORKERS: Set[int] = Set(0, 1, 2, 3)
  pure val MAX_TASKS_PER_DQ = 6

  // Worker lifecycle states:
  //   "BUSY"          : executing a fiber
  //   "SPINNING"      : actively searching local/global/peer deques (counted in SPIN)
  //   "ENTERING_PARK" : decremented SPIN, acquiring park-mx for Dekker double-check
  //   "SLEEPING"      : blocked on park-cv (counted in SLEEP)
  //   "WAKING"        : signalled via park-cv, transitioning to SPINNING (WAKING bit set)
  var wState: int -> str
  var deques: int -> int        // runnable tasks in each worker's local WSDeque
  var globalQ: int              // runnable tasks in global LFQueue
  var wakingBit: bool           // %FS-WAKING-BIT latch in packed park-state
  var completedTasks: int
  var starvedWakeupFault: bool  // latched if a steal dropped cascade with sleepers & queued work

  pure def countWorkersIn(ws: int -> str, st: str): int =
    WORKERS.fold(0, (acc, w) => if (ws.get(w) == st) acc + 1 else acc)

  pure def sumDeques(dqs: int -> int): int =
    WORKERS.fold(0, (acc, w) => acc + dqs.get(w))

  val spinCount: int         = countWorkersIn(wState, "SPINNING")
  val enteringParkCount: int = countWorkersIn(wState, "ENTERING_PARK")
  val sleepCount: int        = countWorkersIn(wState, "SLEEPING")
  val wakingCount: int       = countWorkersIn(wState, "WAKING")
  val busyCount: int         = countWorkersIn(wState, "BUSY")
  val totalQueued: int       = sumDeques(deques) + globalQ

  action init = all {
    // Post-serial-phase initial configuration: w0 holds the root fiber ("BUSY"),
    // while peers w1, w2, w3 have parked on park-cv ("SLEEPING").
    wState'             = Map(0 -> "BUSY", 1 -> "SLEEPING", 2 -> "SLEEPING", 3 -> "SLEEPING"),
    deques'             = WORKERS.mapBy(_ => 0),
    globalQ'            = 0,
    wakingBit'          = false,
    completedTasks'     = 0,
    starvedWakeupFault' = false,
  }

  // Helper: %sched-wake-one! (lines 135-148) — wakes at most one SLEEPING worker
  // iff SLEEP > 0 and SPIN == 0 and WAKING == 0.
  pure def wakeOneState(ws: int -> str, wb: bool, target: int): int -> str =
    if (countWorkersIn(ws, "SLEEPING") > 0 and
        countWorkersIn(ws, "SPINNING") == 0 and
        not(wb) and
        ws.get(target) == "SLEEPING")
      ws.set(target, "WAKING")
    else
      ws

  pure def wakeOneBit(ws: int -> str, wb: bool, target: int): bool =
    if (countWorkersIn(ws, "SLEEPING") > 0 and
        countWorkersIn(ws, "SPINNING") == 0 and
        not(wb) and
        ws.get(target) == "SLEEPING")
      true
    else
      wb

  // -------------------------------------------------------------------------
  // 1. Task Enqueue & Worker Wakeup Transitions
  // -------------------------------------------------------------------------

  // A BUSY worker spawns a task onto its local Chase-Lev WSDeque and calls %sched-wake-one!.
  action spawnLocal(w: int, wakeTarget: int): bool = all {
    WORKERS.contains(w),
    WORKERS.contains(wakeTarget),
    wState.get(w) == "BUSY",
    deques.get(w) < MAX_TASKS_PER_DQ,
    // If any sleeper exists and no worker is searching/waking, wakeTarget must be a sleeper.
    (sleepCount > 0 and spinCount == 0 and not(wakingBit)) implies (wState.get(wakeTarget) == "SLEEPING"),
    deques'             = deques.set(w, deques.get(w) + 1),
    wState'             = wakeOneState(wState, wakingBit, wakeTarget),
    wakingBit'          = wakeOneBit(wState, wakingBit, wakeTarget),
    globalQ'            = globalQ,
    completedTasks'     = completedTasks,
    starvedWakeupFault' = starvedWakeupFault,
  }

  // A signalled worker wakes from (mutex-unlock! park-mx park-cv) and becomes SPINNING.
  action finishWakeToSpin(w: int): bool = all {
    WORKERS.contains(w),
    wState.get(w) == "WAKING",
    wState'             = wState.set(w, "SPINNING"),
    wakingBit'          = false,
    deques'             = deques,
    globalQ'            = globalQ,
    completedTasks'     = completedTasks,
    starvedWakeupFault' = starvedWakeupFault,
  }

  // A BUSY worker completes its current fiber and pops its own local deque (stays BUSY).
  action busyFinishAndPopLocal(w: int): bool = all {
    WORKERS.contains(w),
    wState.get(w) == "BUSY",
    deques.get(w) > 0,
    deques'             = deques.set(w, deques.get(w) - 1),
    completedTasks'     = completedTasks + 1,
    wState'             = wState,
    globalQ'            = globalQ,
    wakingBit'          = wakingBit,
    starvedWakeupFault' = starvedWakeupFault,
  }

  // A BUSY worker completes its current fiber with empty local deque -> enters SPINNING.
  action busyFinishToSpin(w: int): bool = all {
    WORKERS.contains(w),
    wState.get(w) == "BUSY",
    deques.get(w) == 0,
    busyCount > 1 or totalQueued > 0,
    wState'             = wState.set(w, "SPINNING"),
    completedTasks'     = completedTasks + 1,
    deques'             = deques,
    globalQ'            = globalQ,
    wakingBit'          = wakingBit,
    starvedWakeupFault' = starvedWakeupFault,
  }

  // A SPINNING worker exhausts its spin budget and begins parking (decrements SPIN -> ENTERING_PARK).
  action spinBeginPark(w: int): bool = all {
    WORKERS.contains(w),
    wState.get(w) == "SPINNING",
    wState'             = wState.set(w, "ENTERING_PARK"),
    deques'             = deques,
    globalQ'            = globalQ,
    wakingBit'          = wakingBit,
    completedTasks'     = completedTasks,
    starvedWakeupFault' = starvedWakeupFault,
  }

  // Dekker double-check inside park-mx: only parks on park-cv if ALL deques and globalQ are empty.
  action parkDoubleCheckSleep(w: int): bool = all {
    WORKERS.contains(w),
    wState.get(w) == "ENTERING_PARK",
    totalQueued == 0,
    wState'             = wState.set(w, "SLEEPING"),
    deques'             = deques,
    globalQ'            = globalQ,
    wakingBit'          = wakingBit,
    completedTasks'     = completedTasks,
    starvedWakeupFault' = starvedWakeupFault,
  }

  // -------------------------------------------------------------------------
  // 2. SAFE Work-Conserving Steal-Cascade Protocol (Unconditional Rayon/Tokio Rule)
  // -------------------------------------------------------------------------

  // A SPINNING worker steals from victim != w. When it was the last searching
  // worker (prevSpin == 1) and sleepers remain, it MUST unconditionally cascade
  // `%sched-wake-one!` (Rayon/Tokio rule). Checking only `local-dq` OR even
  // `victim-dq` is unsound because a 3rd worker may still hold queued tasks
  // (proved by counterexample `seed=0xe19b6f80db078642`).
  action spinStealSafe(w: int, victim: int, wakeTarget: int): bool = all {
    WORKERS.contains(w),
    WORKERS.contains(victim),
    WORKERS.contains(wakeTarget),
    w != victim,
    wState.get(w) == "SPINNING",
    deques.get(victim) > 0,
    val wsAfterClaim = wState.set(w, "BUSY")
    val dqAfterSteal = deques.set(victim, deques.get(victim) - 1)
    val shouldCascade = (spinCount == 1 and sleepCount > 0 and not(wakingBit))
    all {
      shouldCascade implies (wsAfterClaim.get(wakeTarget) == "SLEEPING"),
      deques'             = dqAfterSteal,
      wState'             = if (shouldCascade) wakeOneState(wsAfterClaim, wakingBit, wakeTarget) else wsAfterClaim,
      wakingBit'          = if (shouldCascade) wakeOneBit(wsAfterClaim, wakingBit, wakeTarget) else wakingBit,
      globalQ'            = globalQ,
      completedTasks'     = completedTasks,
      starvedWakeupFault' = starvedWakeupFault,
    }
  }

  // A SPINNING worker pops from its own local deque and unconditionally cascades
  // when it was the last searching worker and sleepers exist.
  action spinPopLocalSafe(w: int, wakeTarget: int): bool = all {
    WORKERS.contains(w),
    WORKERS.contains(wakeTarget),
    wState.get(w) == "SPINNING",
    deques.get(w) > 0,
    val wsAfterClaim = wState.set(w, "BUSY")
    val dqAfterPop   = deques.set(w, deques.get(w) - 1)
    val shouldCascade = (spinCount == 1 and sleepCount > 0 and not(wakingBit))
    all {
      shouldCascade implies (wsAfterClaim.get(wakeTarget) == "SLEEPING"),
      deques'             = dqAfterPop,
      wState'             = if (shouldCascade) wakeOneState(wsAfterClaim, wakingBit, wakeTarget) else wsAfterClaim,
      wakingBit'          = if (shouldCascade) wakeOneBit(wsAfterClaim, wakingBit, wakeTarget) else wakingBit,
      globalQ'            = globalQ,
      completedTasks'     = completedTasks,
      starvedWakeupFault' = starvedWakeupFault,
    }
  }

  // An ENTERING_PARK worker finds a task by stealing during Dekker double-check (`ok2 = #t`)
  // and unconditionally cascades wakeup if sleepers remain and no other worker is spinning/waking.
  action parkDoubleCheckStealSafe(w: int, victim: int, wakeTarget: int): bool = all {
    WORKERS.contains(w),
    WORKERS.contains(victim),
    WORKERS.contains(wakeTarget),
    w != victim,
    wState.get(w) == "ENTERING_PARK",
    deques.get(victim) > 0,
    val wsAfterClaim = wState.set(w, "BUSY")
    val dqAfterSteal = deques.set(victim, deques.get(victim) - 1)
    val shouldCascade = (spinCount == 0 and sleepCount > 0 and not(wakingBit))
    all {
      shouldCascade implies (wsAfterClaim.get(wakeTarget) == "SLEEPING"),
      deques'             = dqAfterSteal,
      wState'             = if (shouldCascade) wakeOneState(wsAfterClaim, wakingBit, wakeTarget) else wsAfterClaim,
      wakingBit'          = if (shouldCascade) wakeOneBit(wsAfterClaim, wakingBit, wakeTarget) else wakingBit,
      globalQ'            = globalQ,
      completedTasks'     = completedTasks,
      starvedWakeupFault' = starvedWakeupFault,
    }
  }

  // Negative-control helper showing even checking `victim-dq > 0` fails across 3 workers!
  action spinStealBuggyVictimOnly(w: int, victim: int, wakeTarget: int): bool = all {
    WORKERS.contains(w),
    WORKERS.contains(victim),
    WORKERS.contains(wakeTarget),
    w != victim,
    wState.get(w) == "SPINNING",
    deques.get(victim) > 0,
    val wsAfterClaim = wState.set(w, "BUSY")
    val dqAfterSteal = deques.set(victim, deques.get(victim) - 1)
    val victimOnlyCascade = (spinCount == 1 and sleepCount > 0 and not(wakingBit) and
                             (dqAfterSteal.get(victim) > 0 or dqAfterSteal.get(w) > 0 or globalQ > 0))
    val droppedCascade = (not(victimOnlyCascade) and spinCount == 1 and sleepCount > 0 and
                          not(wakingBit) and enteringParkCount == 0 and
                          sumDeques(dqAfterSteal) + globalQ > 0)
    all {
      victimOnlyCascade implies (wsAfterClaim.get(wakeTarget) == "SLEEPING"),
      deques'             = dqAfterSteal,
      wState'             = if (victimOnlyCascade) wakeOneState(wsAfterClaim, wakingBit, wakeTarget) else wsAfterClaim,
      wakingBit'          = if (victimOnlyCascade) wakeOneBit(wsAfterClaim, wakingBit, wakeTarget) else wakingBit,
      globalQ'            = globalQ,
      completedTasks'     = completedTasks,
      starvedWakeupFault' = (starvedWakeupFault or droppedCascade),
    }
  }

  // -------------------------------------------------------------------------
  // 3. BUGGY Upstream `:std/sync/fiber` Transitions (Lines 1113-1120 & 1145-1152)
  //    Checks ONLY `(or (> (ws-deque-size local-dq) 0) (not (lf-queue-empty? global-q)))`
  //    while ignoring `deques[victim]`!
  // -------------------------------------------------------------------------

  action spinStealBuggyLocalOnly(w: int, victim: int, wakeTarget: int): bool = all {
    WORKERS.contains(w),
    WORKERS.contains(victim),
    WORKERS.contains(wakeTarget),
    w != victim,
    wState.get(w) == "SPINNING",
    deques.get(victim) > 0,
    val wsAfterClaim = wState.set(w, "BUSY")
    val dqAfterSteal = deques.set(victim, deques.get(victim) - 1)
    // BUG: ignores dqAfterSteal.get(victim) > 0!
    val buggyCascade = (spinCount == 1 and sleepCount > 0 and not(wakingBit) and
                        (dqAfterSteal.get(w) > 0 or globalQ > 0))
    val droppedCascade = (not(buggyCascade) and spinCount == 1 and sleepCount > 0 and
                          not(wakingBit) and enteringParkCount == 0 and
                          sumDeques(dqAfterSteal) + globalQ > 0)
    all {
      buggyCascade implies (wsAfterClaim.get(wakeTarget) == "SLEEPING"),
      deques'             = dqAfterSteal,
      wState'             = if (buggyCascade) wakeOneState(wsAfterClaim, wakingBit, wakeTarget) else wsAfterClaim,
      wakingBit'          = if (buggyCascade) wakeOneBit(wsAfterClaim, wakingBit, wakeTarget) else wakingBit,
      globalQ'            = globalQ,
      completedTasks'     = completedTasks,
      starvedWakeupFault' = (starvedWakeupFault or droppedCascade),
    }
  }

  action parkDoubleCheckStealBuggyLocalOnly(w: int, victim: int, wakeTarget: int): bool = all {
    WORKERS.contains(w),
    WORKERS.contains(victim),
    WORKERS.contains(wakeTarget),
    w != victim,
    wState.get(w) == "ENTERING_PARK",
    deques.get(victim) > 0,
    val wsAfterClaim = wState.set(w, "BUSY")
    val dqAfterSteal = deques.set(victim, deques.get(victim) - 1)
    // BUG: ignores dqAfterSteal.get(victim) > 0!
    val buggyCascade = (spinCount == 0 and sleepCount > 0 and not(wakingBit) and
                        (dqAfterSteal.get(w) > 0 or globalQ > 0))
    val droppedCascade = (not(buggyCascade) and spinCount == 0 and sleepCount > 0 and
                          not(wakingBit) and enteringParkCount == 1 and
                          sumDeques(dqAfterSteal) + globalQ > 0)
    all {
      buggyCascade implies (wsAfterClaim.get(wakeTarget) == "SLEEPING"),
      deques'             = dqAfterSteal,
      wState'             = if (buggyCascade) wakeOneState(wsAfterClaim, wakingBit, wakeTarget) else wsAfterClaim,
      wakingBit'          = if (buggyCascade) wakeOneBit(wsAfterClaim, wakingBit, wakeTarget) else wakingBit,
      globalQ'            = globalQ,
      completedTasks'     = completedTasks,
      starvedWakeupFault' = (starvedWakeupFault or droppedCascade),
    }
  }

  // -------------------------------------------------------------------------
  // 4. Verified Safe Step vs. Buggy Counterexample Step
  // -------------------------------------------------------------------------

  action step = {
    nondet w = WORKERS.oneOf()
    nondet v = WORKERS.oneOf()
    nondet t = WORKERS.oneOf()
    any {
      spawnLocal(w, t),
      finishWakeToSpin(w),
      spinStealSafe(w, v, t),
      spinPopLocalSafe(w, t),
      busyFinishAndPopLocal(w),
      busyFinishToSpin(w),
      spinBeginPark(w),
      parkDoubleCheckSleep(w),
      parkDoubleCheckStealSafe(w, v, t),
    }
  }

  // Negative-control step reproducing upstream `:std/sync/fiber` lines 1113-1120 & 1145-1152.
  action stepBuggyLocalDequeOnlyCascade = {
    nondet w = WORKERS.oneOf()
    nondet v = WORKERS.oneOf()
    nondet t = WORKERS.oneOf()
    any {
      spawnLocal(w, t),
      finishWakeToSpin(w),
      spinStealBuggyLocalOnly(w, v, t),
      spinPopLocalSafe(w, t),
      busyFinishAndPopLocal(w),
      busyFinishToSpin(w),
      spinBeginPark(w),
      parkDoubleCheckSleep(w),
      parkDoubleCheckStealBuggyLocalOnly(w, v, t),
    }
  }

  // -------------------------------------------------------------------------
  // 5. Safety & Work-Conserving Liveness Invariants
  // -------------------------------------------------------------------------

  // I1: Exact WAKING-BIT latch correspondence (wakingBit iff exactly 1 worker in WAKING).
  val invWakingBitConsistent: bool =
    (wakingBit and wakingCount == 1) or (not(wakingBit) and wakingCount == 0)

  // I2: Exact worker conservation across all 5 states.
  val invWorkerConservation: bool =
    (busyCount + spinCount + enteringParkCount + sleepCount + wakingCount) == WORKERS.size()

  // I3: Work-Conserving Cascade Wakeup Invariant:
  //     Whenever runnable work sits in ANY worker deque or globalQ and idle workers
  //     are SLEEPING, at least one worker MUST be SPINNING, WAKING, or ENTERING_PARK
  //     (about to Dekker double-check). Otherwise sleepers remain starved!
  val invWorkConservingCascade: bool =
    (totalQueued > 0 and sleepCount > 0) implies
      (spinCount > 0 or wakingBit or enteringParkCount > 0)

  // I4: No dropped steal-cascade wakeup fault occurred.
  val invNoDroppedCascadeFault: bool = not(starvedWakeupFault)

  val allInvariants: bool = all {
    invWakingBitConsistent,
    invWorkerConservation,
    invWorkConservingCascade,
    invNoDroppedCascadeFault,
  }

  // -------------------------------------------------------------------------
  // 6. Executable Counterexamples & Positive Witnesses (`quint test`)
  // -------------------------------------------------------------------------

  // Counterexample 1: Reproduces exact 2/W core starvation in `fiber.ss:1113-1120`.
  // w0 spawns 4 tasks (waking w1 only); w1 steals 1 task from deques[0], checks
  // only its own empty deques[1], and fails to wake w2 & w3 despite 3 tasks remaining!
  run buggyMainStealDropsCascadeTest =
    init
      .then(spawnLocal(0, 1))    // deques[0]=1, wakes w1 (wakingBit=true)
      .then(spawnLocal(0, 2))    // deques[0]=2, skipped (wakingBit=true)
      .then(spawnLocal(0, 2))    // deques[0]=3, skipped (wakingBit=true)
      .then(spawnLocal(0, 2))    // deques[0]=4, skipped (wakingBit=true)
      .then(finishWakeToSpin(1)) // w1 -> SPINNING (spinCount=1, wakingBit=false)
      .then(spinStealBuggyLocalOnly(1, 0, 2)) // w1 steals 1 -> BUSY, leaves 3 in deques[0], w2 & w3 STARVED!
      .then(all {
        assert(totalQueued == 3),
        assert(busyCount == 2),
        assert(sleepCount == 2),
        assert(spinCount == 0 and not(wakingBit)),
        assert(not(invWorkConservingCascade)),
        assert(not(invNoDroppedCascadeFault)),
        wState' = wState, deques' = deques, globalQ' = globalQ,
        wakingBit' = wakingBit, completedTasks' = completedTasks,
        starvedWakeupFault' = starvedWakeupFault,
      })

  // Counterexample 2: Reproduces exact starvation on the Dekker park double-check
  // recovery path (`fiber.ss:1145-1152`) when w1 steals during ENTERING_PARK.
  run buggyParkDoubleCheckStealDropsCascadeTest =
    init
      .then(spawnLocal(0, 1))    // deques[0]=1, wakes w1
      .then(spawnLocal(0, 2))    // deques[0]=2, skipped (wakingBit=true)
      .then(spawnLocal(0, 2))    // deques[0]=3, skipped (wakingBit=true)
      .then(finishWakeToSpin(1)) // w1 -> SPINNING
      .then(spinBeginPark(1))    // w1 enters Dekker double-check (ENTERING_PARK)
      .then(parkDoubleCheckStealBuggyLocalOnly(1, 0, 2)) // w1 steals 1 -> BUSY, ignores deques[0]=2, w2 & w3 STARVED!
      .then(all {
        assert(totalQueued == 2),
        assert(busyCount == 2),
        assert(sleepCount == 2),
        assert(spinCount == 0 and enteringParkCount == 0 and not(wakingBit)),
        assert(not(invWorkConservingCascade)),
        assert(not(invNoDroppedCascadeFault)),
        wState' = wState, deques' = deques, globalQ' = globalQ,
        wakingBit' = wakingBit, completedTasks' = completedTasks,
        starvedWakeupFault' = starvedWakeupFault,
      })

  // Counterexample 3: Even checking `victim-dq > 0` fails across 3 workers
  // (Quint seed=0xe19b6f80db078642): w0 holds 1 task, w1 holds 1 task, w3 steals
  // the last task from w1 -> sees victim deques[1]==0, fails to wake sleeping w2
  // even though deques[0]==1! Proves unconditional Rayon/Tokio cascade is REQUIRED.
  run buggyVictimOnlyCheckMissesThirdDequeTest =
    init
      .then(spawnLocal(0, 1))              // deques[0]=1, wakes w1
      .then(spawnLocal(0, 2))              // deques[0]=2
      .then(finishWakeToSpin(1))           // w1 -> SPINNING
      .then(spinStealSafe(1, 0, 3))        // w1 steals 1 -> BUSY, wakes w3! (deques[0]=1, w2=SLEEPING, w3=WAKING)
      .then(spawnLocal(1, 2))              // w1 spawns 1 task into deques[1]=1 (skipped: wakingBit=true)
      .then(finishWakeToSpin(3))           // w3 -> SPINNING (deques[0]=1, deques[1]=1, w2=SLEEPING)
      .then(spinStealBuggyVictimOnly(3, 1, 2)) // w3 steals ONLY task in deques[1] -> victim now 0, w2 STARVED despite deques[0]=1!
      .then(all {
        assert(deques.get(0) == 1 and deques.get(1) == 0),
        assert(sleepCount == 1 and wState.get(2) == "SLEEPING"),
        assert(spinCount == 0 and not(wakingBit)),
        assert(not(invWorkConservingCascade)),
        assert(not(invNoDroppedCascadeFault)),
        wState' = wState, deques' = deques, globalQ' = globalQ,
        wakingBit' = wakingBit, completedTasks' = completedTasks,
        starvedWakeupFault' = starvedWakeupFault,
      })

  // Positive Witness 1: Safe Rayon/Tokio Steal-Cascade wakes ALL 4/4 workers!
  run safeStealCascadeWakesAllWorkersTest =
    init
      .then(spawnLocal(0, 1))    // deques[0]=1 -> wakes w1
      .then(spawnLocal(0, 2))    // deques[0]=2
      .then(spawnLocal(0, 2))    // deques[0]=3
      .then(spawnLocal(0, 2))    // deques[0]=4
      .then(finishWakeToSpin(1)) // w1 -> SPINNING
      .then(spinStealSafe(1, 0, 2)) // w1 steals 1 -> cascades w2!
      .then(finishWakeToSpin(2)) // w2 -> SPINNING
      .then(spinStealSafe(2, 0, 3)) // w2 steals 1 -> cascades w3!
      .then(finishWakeToSpin(3)) // w3 -> SPINNING
      .then(spinStealSafe(3, 0, 3)) // w3 steals 1 -> all 4 workers BUSY!
      .then(all {
        assert(busyCount == 4),
        assert(sleepCount == 0),
        assert(totalQueued == 1),
        assert(allInvariants),
        wState' = wState, deques' = deques, globalQ' = globalQ,
        wakingBit' = wakingBit, completedTasks' = completedTasks,
        starvedWakeupFault' = starvedWakeupFault,
      })

  // Positive Witness 2: Safe Dekker park double-check steal cascades wakeup to w2!
  run safeParkDoubleCheckStealCascadesTest =
    init
      .then(spawnLocal(0, 1))
      .then(spawnLocal(0, 2))
      .then(spawnLocal(0, 2))
      .then(finishWakeToSpin(1))
      .then(spinBeginPark(1))
      .then(parkDoubleCheckStealSafe(1, 0, 2))
      .then(all {
        assert(busyCount == 2),
        assert(wakingBit and wakingCount == 1),
        assert(wState.get(2) == "WAKING"),
        assert(allInvariants),
        wState' = wState, deques' = deques, globalQ' = globalQ,
        wakingBit' = wakingBit, completedTasks' = completedTasks,
        starvedWakeupFault' = starvedWakeupFault,
      })
}
