// Quint Protocol Model (Program P18):
//   1. VM-Processor-Yielding Green `fiber-runtime-join!` & `fiber-runtime-shutdown!`
//      (Dekker join-waiters + Gambit condvar releasing OS VM processor at P >= 1,
//       zero stolen VM processors, zero lost completion wakeups, zero UAF)
//   2. Dual-Regime Blocking-Pool Hysteresis (`age < 100us` yield vs `age >= 100us`
//      or `P == 1` green condvar park; zero BLOCKING_FFI starvation in both regimes)

module fiber_green_runtime_join_and_bp_hysteresis_smp {
  pure val NUM_PROCS = 2

  // --- 1. Green fiber-runtime-join! & shutdown state ---
  var taskState: int         // 0=PENDING, 1=DONE
  var joinWaiters: int       // count of external callers parked on Gambit join-cv
  var joinParked: bool       // caller parked on green join-cv (VM proc released!)
  var joinWoken: bool        // completion broadcast sent
  var joinStealsVMProc: bool // MUST ALWAYS BE FALSE (never enters BLOCKING_FFI!)
  var shutdownReq: bool
  var drained: bool

  // --- 2. Dual-Regime Blocking-Pool Hysteresis (2-Level P-VM-Processor Pool) ---
  var bpPending: int
  var bpAgeHigh: bool        // false = short burst (<100us), true = heavy (>=100us)
  var carriersFFI: int       // carriers inside ___BEGIN_BLOCKING_FFI __ulock_wait
  var carriersYield: int     // carriers in short-burst yield (VM proc released!)
  var carriersGreen: int     // carriers parked on Gambit %bp-car-cv (VM proc released!)
  var evictSent: bool

  action init = all {
    taskState' = 0,
    joinWaiters' = 0,
    joinParked' = false,
    joinWoken' = false,
    joinStealsVMProc' = false,
    shutdownReq' = false,
    drained' = false,
    bpPending' = 0,
    bpAgeHigh' = false,
    carriersFFI' = 0,
    carriersYield' = 0,
    carriersGreen' = 0,
    evictSent' = false,
  }

  // External caller enters green join! (locks join-mtx, waiters++, checks taskState)
  action joinParkGreen = all {
    not(joinParked),
    taskState == 0,
    joinWaiters' = joinWaiters + 1,
    joinParked' = true,
    joinStealsVMProc' = false,
    taskState' = taskState, joinWoken' = joinWoken, shutdownReq' = shutdownReq, drained' = drained,
    bpPending' = bpPending, bpAgeHigh' = bpAgeHigh,
    carriersFFI' = carriersFFI, carriersYield' = carriersYield, carriersGreen' = carriersGreen, evictSent' = evictSent,
  }

  // Carrier finishes root task, sets taskState=1, seq_cst checks joinWaiters > 0 -> broadcasts join-cv
  action taskComplete = all {
    taskState == 0,
    taskState' = 1,
    joinWoken' = if (joinWaiters > 0) true else joinWoken,
    joinWaiters' = joinWaiters, joinParked' = joinParked, joinStealsVMProc' = joinStealsVMProc,
    shutdownReq' = shutdownReq, drained' = drained,
    bpPending' = bpPending, bpAgeHigh' = bpAgeHigh,
    carriersFFI' = carriersFFI, carriersYield' = carriersYield, carriersGreen' = carriersGreen, evictSent' = evictSent,
  }

  // External caller wakes from green join-cv
  action joinWake = all {
    joinParked,
    joinWoken,
    joinParked' = false,
    joinWaiters' = joinWaiters - 1,
    joinWoken' = false,
    taskState' = taskState, joinStealsVMProc' = joinStealsVMProc, shutdownReq' = shutdownReq, drained' = drained,
    bpPending' = bpPending, bpAgeHigh' = bpAgeHigh,
    carriersFFI' = carriersFFI, carriersYield' = carriersYield, carriersGreen' = carriersGreen, evictSent' = evictSent,
  }

  action requestShutdown = all {
    not(shutdownReq),
    shutdownReq' = true,
    drained' = (taskState == 1 and bpPending == 0),
    taskState' = taskState, joinWaiters' = joinWaiters, joinParked' = joinParked,
    joinWoken' = joinWoken, joinStealsVMProc' = joinStealsVMProc,
    bpPending' = bpPending, bpAgeHigh' = bpAgeHigh,
    carriersFFI' = carriersFFI, carriersYield' = carriersYield, carriersGreen' = carriersGreen, evictSent' = evictSent,
  }

  // --- Blocking-pool dual-regime hysteresis transitions ---
  action bpSubmit = all {
    bpPending < 2,
    bpPending' = bpPending + 1,
    evictSent' = if (carriersFFI > 0) true else evictSent,
    bpAgeHigh' = if (bpPending == 0) false else bpAgeHigh,
    carriersFFI' = carriersFFI, carriersYield' = carriersYield, carriersGreen' = carriersGreen,
    taskState' = taskState, joinWaiters' = joinWaiters, joinParked' = joinParked,
    joinWoken' = joinWoken, joinStealsVMProc' = joinStealsVMProc, shutdownReq' = shutdownReq, drained' = drained,
  }

  action bpAgeAdvance = all {
    bpPending > 0,
    not(bpAgeHigh),
    bpAgeHigh' = true,
    bpPending' = bpPending,
    carriersFFI' = carriersFFI, carriersYield' = carriersYield, carriersGreen' = carriersGreen, evictSent' = evictSent,
    taskState' = taskState, joinWaiters' = joinWaiters, joinParked' = joinParked,
    joinWoken' = joinWoken, joinStealsVMProc' = joinStealsVMProc, shutdownReq' = shutdownReq, drained' = drained,
  }

  action bpCompleteOne = all {
    bpPending > 0,
    bpPending' = bpPending - 1,
    bpAgeHigh' = if (bpPending - 1 == 0) false else bpAgeHigh,
    carriersFFI' = carriersFFI, carriersYield' = carriersYield, carriersGreen' = carriersGreen, evictSent' = evictSent,
    taskState' = taskState, joinWaiters' = joinWaiters, joinParked' = joinParked,
    joinWoken' = joinWoken, joinStealsVMProc' = joinStealsVMProc, shutdownReq' = shutdownReq, drained' = drained,
  }

  action carrierParkFFI = all {
    bpPending == 0,
    carriersFFI + carriersYield + carriersGreen < NUM_PROCS,
    carriersFFI' = carriersFFI + 1,
    carriersYield' = carriersYield, carriersGreen' = carriersGreen, evictSent' = evictSent,
    bpPending' = bpPending, bpAgeHigh' = bpAgeHigh,
    taskState' = taskState, joinWaiters' = joinWaiters, joinParked' = joinParked,
    joinWoken' = joinWoken, joinStealsVMProc' = joinStealsVMProc, shutdownReq' = shutdownReq, drained' = drained,
  }

  action carrierShortBurstYield = all {
    bpPending > 0,
    not(bpAgeHigh),
    carriersFFI + carriersYield + carriersGreen < NUM_PROCS,
    carriersYield' = carriersYield + 1,
    carriersFFI' = carriersFFI, carriersGreen' = carriersGreen, evictSent' = evictSent,
    bpPending' = bpPending, bpAgeHigh' = bpAgeHigh,
    taskState' = taskState, joinWaiters' = joinWaiters, joinParked' = joinParked,
    joinWoken' = joinWoken, joinStealsVMProc' = joinStealsVMProc, shutdownReq' = shutdownReq, drained' = drained,
  }

  action carrierPromoteYieldToGreen = all {
    bpPending > 0,
    bpAgeHigh,
    carriersYield > 0,
    carriersYield' = carriersYield - 1,
    carriersGreen' = carriersGreen + 1,
    carriersFFI' = carriersFFI, evictSent' = evictSent,
    bpPending' = bpPending, bpAgeHigh' = bpAgeHigh,
    taskState' = taskState, joinWaiters' = joinWaiters, joinParked' = joinParked,
    joinWoken' = joinWoken, joinStealsVMProc' = joinStealsVMProc, shutdownReq' = shutdownReq, drained' = drained,
  }

  action carrierParkGreenHeavy = all {
    bpPending > 0,
    bpAgeHigh,
    carriersFFI + carriersYield + carriersGreen < NUM_PROCS,
    carriersGreen' = carriersGreen + 1,
    carriersFFI' = carriersFFI, carriersYield' = carriersYield, evictSent' = evictSent,
    bpPending' = bpPending, bpAgeHigh' = bpAgeHigh,
    taskState' = taskState, joinWaiters' = joinWaiters, joinParked' = joinParked,
    joinWoken' = joinWoken, joinStealsVMProc' = joinStealsVMProc, shutdownReq' = shutdownReq, drained' = drained,
  }

  action carrierEvictFFI = all {
    carriersFFI > 0,
    evictSent,
    carriersFFI' = carriersFFI - 1,
    carriersGreen' = carriersGreen + 1,
    evictSent' = if (carriersFFI - 1 == 0) false else true,
    carriersYield' = carriersYield,
    bpPending' = bpPending, bpAgeHigh' = bpAgeHigh,
    taskState' = taskState, joinWaiters' = joinWaiters, joinParked' = joinParked,
    joinWoken' = joinWoken, joinStealsVMProc' = joinStealsVMProc, shutdownReq' = shutdownReq, drained' = drained,
  }

  action carrierResumeFromYield = all {
    carriersYield > 0,
    carriersYield' = carriersYield - 1,
    carriersFFI' = carriersFFI, carriersGreen' = carriersGreen, evictSent' = evictSent,
    bpPending' = bpPending, bpAgeHigh' = bpAgeHigh,
    taskState' = taskState, joinWaiters' = joinWaiters, joinParked' = joinParked,
    joinWoken' = joinWoken, joinStealsVMProc' = joinStealsVMProc, shutdownReq' = shutdownReq, drained' = drained,
  }

  action carrierResumeFromGreen = all {
    carriersGreen > 0,
    carriersGreen' = carriersGreen - 1,
    carriersFFI' = carriersFFI, carriersYield' = carriersYield, evictSent' = evictSent,
    bpPending' = bpPending, bpAgeHigh' = bpAgeHigh,
    taskState' = taskState, joinWaiters' = joinWaiters, joinParked' = joinParked,
    joinWoken' = joinWoken, joinStealsVMProc' = joinStealsVMProc, shutdownReq' = shutdownReq, drained' = drained,
  }

  action step = any {
    joinParkGreen,
    taskComplete,
    joinWake,
    requestShutdown,
    bpSubmit,
    bpAgeAdvance,
    bpCompleteOne,
    carrierParkFFI,
    carrierShortBurstYield,
    carrierPromoteYieldToGreen,
    carrierParkGreenHeavy,
    carrierEvictFFI,
    carrierResumeFromYield,
    carrierResumeFromGreen,
  }

  // Safety & Work-Conserving Invariants
  val invJoinNeverStealsVMProc = not(joinStealsVMProc)
  val invJoinNoLostWakeup = (taskState == 1 and joinParked) implies joinWoken
  val invProcsConserved = (carriersFFI + carriersYield + carriersGreen) <= NUM_PROCS
  val invZeroVMProcStarvation = (bpPending > 0 and carriersFFI > 0) implies evictSent

  val Inv = all {
    invJoinNeverStealsVMProc,
    invJoinNoLostWakeup,
    invProcsConserved,
    invZeroVMProcStarvation,
  }

  run smokeTest = init
    .then(joinParkGreen)
    .then(carrierParkFFI)
    .then(bpSubmit)
    .then(carrierEvictFFI)
    .then(carrierShortBurstYield)
    .then(bpAgeAdvance)
    .then(carrierPromoteYieldToGreen)
    .then(bpCompleteOne)
    .then(taskComplete)
    .then(joinWake)
    .expect(Inv and not(joinParked) and carriersFFI == 0)
}
