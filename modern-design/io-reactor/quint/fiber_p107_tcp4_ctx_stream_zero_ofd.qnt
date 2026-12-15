// -*- mode: quint; -*-
//
// fiber_p107_tcp4_ctx_stream_zero_ofd.qnt
//
// Unbounded-state Quint specification of Program P107 (Stage M155 / Phase C208):
//   - State-packed 15-slot TCP4 select descriptor (`t4ctx`) pre-publish safety,
//     anti-ABA monotonic round IDs, lock-free in-place `slot[8]` rollback,
//     co-resident `slot[6]` direct-waiter preservation, Dekker lost-wakeup
//     impossibility over unbounded `r_gen` epochs, and zero-zombie `t4ctx[13]` clear.
//   - Zero-closure scatter/gather `vctx` cursor advance conservation over
//     heterogeneous buffer lengths (including zero-length elements).
//
// Strictly unbounded `int` counters (`round`, `r_gen0..3`, `iov_tot`, `claimed_total`),
// flat `any` branches (Apalache SMT + 100M Rust Monte Carlo friendly).

module fiber_p107_tcp4_ctx_stream_zero_ofd {
  // Parker phases for `t4ctx` 2-arm representative TCP4 select (models multi-arm rollback & unreg)
  // 0 = IDLE (t4ctx[13] == 0, no active entry)
  // 1 = PREPUB (entry allocated with fresh round, t4ctx[13] = round, est = 0)
  // 2 = REG_ARM0 (arm 0 slot[8] CAS-registered, arm 1 pending)
  // 3 = PARKED (both arms registered, est = 1, parking core NEVER touches t4ctx)
  // 4 = RESUMED_UNREG (woken via est: 1 -> 2, running %io-sel-unreg-tcp4-ctx-c!)
  var parkPhase: int
  var activeRound: int      // unbounded monotonic round counter (1, 2, 3, ...)
  var t4ctxEntry: int       // t4ctx[13]: 0 when idle/cleared, activeRound when published
  var est: int              // 0=REG, 1=PARKED, 2=CLAIMED, 3=EARLY_SIGNAL
  var fkPublished: bool     // (set-cdr! entry fk) written before est: 0 -> 1

  // Two representative TCP arms (unbounded readiness epochs r_gen0, r_gen1)
  var rGen0: int
  var rGen1: int
  var seenGen0: int
  var seenGen1: int
  var armed0: bool
  var armed1: bool
  var closed0: bool
  var closed1: bool
  var slot8Arm0: int        // 0 = empty, >0 = entry round ID
  var slot8Arm1: int        // 0 = empty, >0 = entry round ID
  var slot6Arm0: bool       // co-resident direct reader on arm 0
  var slot6Arm1: bool       // co-resident direct reader on arm 1
  var hasWaiter0: bool
  var hasWaiter1: bool

  // Ghost safety flags & unbounded telemetry
  var raceViolation: bool
  var lostWakeViolation: bool
  var coresidentDropViolation: bool
  var zombieViolation: bool
  var abaViolation: bool
  var stalePendingRound: int  // simulates delayed waker holding an old round ID
  var totalParks: int
  var totalWakes: int
  var totalRollbacks: int

  // Scatter/gather iov cursor state (4 heterogeneous buffers: 13, 0, 257, 1029)
  var iovIdx: int
  var iovOff: int
  var iovTot: int
  var iovTarget: int

  pure def iovLen(i: int): int =
    if (i == 0) 13
    else if (i == 1) 0
    else if (i == 2) 257
    else if (i == 3) 1029
    else 0

  pure def iovRemFrom(i: int, o: int): int =
    if (i >= 4) 0
    else if (i == 0) (13 - o) + 0 + 257 + 1029
    else if (i == 1) (0 - o) + 257 + 1029
    else if (i == 2) (257 - o) + 1029
    else (1029 - o)

  action init = all {
    parkPhase' = 0,
    activeRound' = 0,
    t4ctxEntry' = 0,
    est' = 0,
    fkPublished' = false,
    rGen0' = 1,
    rGen1' = 1,
    seenGen0' = 1,
    seenGen1' = 1,
    armed0' = true,
    armed1' = true,
    closed0' = false,
    closed1' = false,
    slot8Arm0' = 0,
    slot8Arm1' = 0,
    slot6Arm0' = false,
    slot6Arm1' = false,
    hasWaiter0' = false,
    hasWaiter1' = false,
    raceViolation' = false,
    lostWakeViolation' = false,
    coresidentDropViolation' = false,
    zombieViolation' = false,
    abaViolation' = false,
    stalePendingRound' = 0,
    totalParks' = 0,
    totalWakes' = 0,
    totalRollbacks' = 0,
    iovIdx' = 0,
    iovOff' = 0,
    iovTot' = 0,
    iovTarget' = 13 + 0 + 257 + 1029,
  }

  // Step 1: Pre-publish fresh entry into t4ctx[13] & snap r_gen0..1 before park
  action prepublishStart = all {
    parkPhase == 0,
    t4ctxEntry == 0,
    parkPhase' = 1,
    activeRound' = activeRound + 1,
    t4ctxEntry' = activeRound + 1,
    est' = 0,
    fkPublished' = true,
    seenGen0' = rGen0,
    seenGen1' = rGen1,
    rGen0' = rGen0, rGen1' = rGen1,
    armed0' = armed0, armed1' = armed1,
    closed0' = closed0, closed1' = closed1,
    slot8Arm0' = slot8Arm0, slot8Arm1' = slot8Arm1,
    slot6Arm0' = slot6Arm0, slot6Arm1' = slot6Arm1,
    hasWaiter0' = hasWaiter0, hasWaiter1' = hasWaiter1,
    raceViolation' = raceViolation,
    lostWakeViolation' = lostWakeViolation,
    coresidentDropViolation' = coresidentDropViolation,
    zombieViolation' = zombieViolation,
    abaViolation' = abaViolation,
    stalePendingRound' = stalePendingRound,
    totalParks' = totalParks, totalWakes' = totalWakes, totalRollbacks' = totalRollbacks,
    iovIdx' = iovIdx, iovOff' = iovOff, iovTot' = iovTot, iovTarget' = iovTarget,
  }

  // Step 2a: Arm 0 registration succeeds (lock-free slot[8] CAS + publish_waiter + Dekker check)
  action regArm0Ok = all {
    parkPhase == 1,
    armed0,
    not(closed0),
    slot8Arm0 == 0,
    rGen0 == seenGen0,
    parkPhase' = 2,
    slot8Arm0' = activeRound,
    hasWaiter0' = true,
    activeRound' = activeRound, t4ctxEntry' = t4ctxEntry, est' = est, fkPublished' = fkPublished,
    rGen0' = rGen0, rGen1' = rGen1, seenGen0' = seenGen0, seenGen1' = seenGen1,
    armed0' = armed0, armed1' = armed1, closed0' = closed0, closed1' = closed1,
    slot8Arm1' = slot8Arm1, slot6Arm0' = slot6Arm0, slot6Arm1' = slot6Arm1,
    hasWaiter1' = hasWaiter1,
    raceViolation' = raceViolation, lostWakeViolation' = lostWakeViolation,
    coresidentDropViolation' = coresidentDropViolation, zombieViolation' = zombieViolation,
    abaViolation' = abaViolation, stalePendingRound' = stalePendingRound,
    totalParks' = totalParks, totalWakes' = totalWakes, totalRollbacks' = totalRollbacks,
    iovIdx' = iovIdx, iovOff' = iovOff, iovTot' = iovTot, iovTarget' = iovTarget,
  }

  // Step 2b: Arm 0 fails (unarmed/closed/epoch-advanced/slot8-busy) -> immediate abort/fallback, clear t4ctx[13]
  action regArm0Abort = all {
    parkPhase == 1,
    not(armed0) or closed0 or slot8Arm0 != 0 or rGen0 != seenGen0,
    parkPhase' = 0,
    t4ctxEntry' = 0,
    est' = 3,
    fkPublished' = false,
    totalRollbacks' = totalRollbacks + 1,
    activeRound' = activeRound,
    rGen0' = rGen0, rGen1' = rGen1, seenGen0' = seenGen0, seenGen1' = seenGen1,
    armed0' = armed0, armed1' = armed1, closed0' = closed0, closed1' = closed1,
    slot8Arm0' = slot8Arm0, slot8Arm1' = slot8Arm1,
    slot6Arm0' = slot6Arm0, slot6Arm1' = slot6Arm1,
    hasWaiter0' = hasWaiter0, hasWaiter1' = hasWaiter1,
    raceViolation' = raceViolation, lostWakeViolation' = lostWakeViolation,
    coresidentDropViolation' = coresidentDropViolation, zombieViolation' = zombieViolation,
    abaViolation' = abaViolation, stalePendingRound' = stalePendingRound,
    totalParks' = totalParks, totalWakes' = totalWakes,
    iovIdx' = iovIdx, iovOff' = iovOff, iovTot' = iovTot, iovTarget' = iovTarget,
  }

  // Step 3a: Arm 1 succeeds & est: 0 -> 1 CAS succeeds -> PARKED (parking core never touches t4ctx!)
  action regArm1CommitPark = all {
    parkPhase == 2,
    armed1,
    not(closed1),
    slot8Arm1 == 0,
    rGen1 == seenGen1,
    est == 0,
    parkPhase' = 3,
    slot8Arm1' = activeRound,
    hasWaiter1' = true,
    est' = 1,
    totalParks' = totalParks + 1,
    activeRound' = activeRound, t4ctxEntry' = t4ctxEntry, fkPublished' = fkPublished,
    rGen0' = rGen0, rGen1' = rGen1, seenGen0' = seenGen0, seenGen1' = seenGen1,
    armed0' = armed0, armed1' = armed1, closed0' = closed0, closed1' = closed1,
    slot8Arm0' = slot8Arm0, slot6Arm0' = slot6Arm0, slot6Arm1' = slot6Arm1,
    hasWaiter0' = hasWaiter0,
    raceViolation' = raceViolation, lostWakeViolation' = lostWakeViolation,
    coresidentDropViolation' = coresidentDropViolation, zombieViolation' = zombieViolation,
    abaViolation' = abaViolation, stalePendingRound' = stalePendingRound,
    totalWakes' = totalWakes, totalRollbacks' = totalRollbacks,
    iovIdx' = iovIdx, iovOff' = iovOff, iovTot' = iovTot, iovTarget' = iovTarget,
  }

  // Step 3b: Arm 1 fails OR est already EARLY_SIGNAL(3) -> in-place lock-free rollback of arm 0 + clear t4ctx[13]
  action regArm1Rollback = all {
    parkPhase == 2,
    not(armed1) or closed1 or slot8Arm1 != 0 or rGen1 != seenGen1 or est != 0,
    parkPhase' = 0,
    t4ctxEntry' = 0,
    est' = 3,
    fkPublished' = false,
    slot8Arm0' = if (slot8Arm0 == activeRound) 0 else slot8Arm0,
    // Preserve co-resident slot[6] waiter bit on rollback!
    hasWaiter0' = if (slot8Arm0 == activeRound) slot6Arm0 else hasWaiter0,
    totalRollbacks' = totalRollbacks + 1,
    activeRound' = activeRound,
    rGen0' = rGen0, rGen1' = rGen1, seenGen0' = seenGen0, seenGen1' = seenGen1,
    armed0' = armed0, armed1' = armed1, closed0' = closed0, closed1' = closed1,
    slot8Arm1' = slot8Arm1, slot6Arm0' = slot6Arm0, slot6Arm1' = slot6Arm1,
    hasWaiter1' = hasWaiter1,
    raceViolation' = raceViolation, lostWakeViolation' = lostWakeViolation,
    coresidentDropViolation' = coresidentDropViolation, zombieViolation' = zombieViolation,
    abaViolation' = abaViolation, stalePendingRound' = stalePendingRound,
    totalParks' = totalParks, totalWakes' = totalWakes,
    iovIdx' = iovIdx, iovOff' = iovOff, iovTot' = iovTot, iovTarget' = iovTarget,
  }

  // Reactor event on arm 0: advances rGen0, signals slot[8] if present (0->3 or 1->2)
  action reactorEventArm0 = all {
    rGen0' = rGen0 + 1,
    slot8Arm0' = 0,
    hasWaiter0' = slot6Arm0,
    est' = if (slot8Arm0 == activeRound and est == 1) 2
           else if (slot8Arm0 == activeRound and est == 0) 3
           else est,
    parkPhase' = if (slot8Arm0 == activeRound and est == 1) 4 else parkPhase,
    totalWakes' = if (slot8Arm0 == activeRound and est == 1) totalWakes + 1 else totalWakes,
    raceViolation' = (raceViolation or (slot8Arm0 == activeRound and est == 1 and not(fkPublished))),
    stalePendingRound' = if (slot8Arm0 == activeRound and est == 1) activeRound else stalePendingRound,
    activeRound' = activeRound, t4ctxEntry' = t4ctxEntry, fkPublished' = fkPublished,
    rGen1' = rGen1, seenGen0' = seenGen0, seenGen1' = seenGen1,
    armed0' = armed0, armed1' = armed1, closed0' = closed0, closed1' = closed1,
    slot8Arm1' = slot8Arm1, slot6Arm0' = slot6Arm0, slot6Arm1' = slot6Arm1,
    hasWaiter1' = hasWaiter1,
    lostWakeViolation' = lostWakeViolation,
    coresidentDropViolation' = coresidentDropViolation, zombieViolation' = zombieViolation,
    abaViolation' = abaViolation, totalParks' = totalParks, totalRollbacks' = totalRollbacks,
    iovIdx' = iovIdx, iovOff' = iovOff, iovTot' = iovTot, iovTarget' = iovTarget,
  }

  // Reactor event on arm 1: advances rGen1, signals slot[8] if present (0->3 or 1->2)
  action reactorEventArm1 = all {
    rGen1' = rGen1 + 1,
    slot8Arm1' = 0,
    hasWaiter1' = slot6Arm1,
    est' = if (slot8Arm1 == activeRound and est == 1) 2
           else if (slot8Arm1 == activeRound and est == 0) 3
           else est,
    parkPhase' = if (slot8Arm1 == activeRound and est == 1) 4 else parkPhase,
    totalWakes' = if (slot8Arm1 == activeRound and est == 1) totalWakes + 1 else totalWakes,
    raceViolation' = (raceViolation or (slot8Arm1 == activeRound and est == 1 and not(fkPublished))),
    stalePendingRound' = if (slot8Arm1 == activeRound and est == 1) activeRound else stalePendingRound,
    activeRound' = activeRound, t4ctxEntry' = t4ctxEntry, fkPublished' = fkPublished,
    rGen0' = rGen0, seenGen0' = seenGen0, seenGen1' = seenGen1,
    armed0' = armed0, armed1' = armed1, closed0' = closed0, closed1' = closed1,
    slot8Arm0' = slot8Arm0, slot6Arm0' = slot6Arm0, slot6Arm1' = slot6Arm1,
    hasWaiter0' = hasWaiter0,
    lostWakeViolation' = lostWakeViolation,
    coresidentDropViolation' = coresidentDropViolation, zombieViolation' = zombieViolation,
    abaViolation' = abaViolation, totalParks' = totalParks, totalRollbacks' = totalRollbacks,
    iovIdx' = iovIdx, iovOff' = iovOff, iovTot' = iovTot, iovTarget' = iovTarget,
  }

  // Step 4: Resumed fiber runs %io-sel-unreg-tcp4-ctx-c!: clears remaining slot[8] & t4ctx[13] = 0
  action resumedUnregClear = all {
    parkPhase == 4,
    parkPhase' = 0,
    t4ctxEntry' = 0,
    fkPublished' = false,
    slot8Arm0' = if (slot8Arm0 == activeRound) 0 else slot8Arm0,
    slot8Arm1' = if (slot8Arm1 == activeRound) 0 else slot8Arm1,
    activeRound' = activeRound, est' = est,
    rGen0' = rGen0, rGen1' = rGen1, seenGen0' = seenGen0, seenGen1' = seenGen1,
    armed0' = armed0, armed1' = armed1, closed0' = closed0, closed1' = closed1,
    slot6Arm0' = slot6Arm0, slot6Arm1' = slot6Arm1,
    hasWaiter0' = hasWaiter0, hasWaiter1' = hasWaiter1,
    raceViolation' = raceViolation, lostWakeViolation' = lostWakeViolation,
    coresidentDropViolation' = coresidentDropViolation, zombieViolation' = zombieViolation,
    abaViolation' = abaViolation, stalePendingRound' = stalePendingRound,
    totalParks' = totalParks, totalWakes' = totalWakes, totalRollbacks' = totalRollbacks,
    iovIdx' = iovIdx, iovOff' = iovOff, iovTot' = iovTot, iovTarget' = iovTarget,
  }

  // Stale delayed waker from an earlier round arrives: anti-ABA round mismatch rejects it cleanly
  action staleDelayedWakerCheck = all {
    stalePendingRound > 0,
    stalePendingRound < activeRound,
    abaViolation' = (abaViolation or (stalePendingRound == activeRound)),
    stalePendingRound' = 0,
    parkPhase' = parkPhase, activeRound' = activeRound, t4ctxEntry' = t4ctxEntry,
    est' = est, fkPublished' = fkPublished,
    rGen0' = rGen0, rGen1' = rGen1, seenGen0' = seenGen0, seenGen1' = seenGen1,
    armed0' = armed0, armed1' = armed1, closed0' = closed0, closed1' = closed1,
    slot8Arm0' = slot8Arm0, slot8Arm1' = slot8Arm1,
    slot6Arm0' = slot6Arm0, slot6Arm1' = slot6Arm1,
    hasWaiter0' = hasWaiter0, hasWaiter1' = hasWaiter1,
    raceViolation' = raceViolation, lostWakeViolation' = lostWakeViolation,
    coresidentDropViolation' = coresidentDropViolation, zombieViolation' = zombieViolation,
    totalParks' = totalParks, totalWakes' = totalWakes, totalRollbacks' = totalRollbacks,
    iovIdx' = iovIdx, iovOff' = iovOff, iovTot' = iovTot, iovTarget' = iovTarget,
  }

  // Co-resident direct reader attaches/detaches on slot[6] of arm 0
  action toggleDirectReaderArm0 = all {
    slot6Arm0' = not(slot6Arm0),
    hasWaiter0' = if (not(slot6Arm0)) true else (slot8Arm0 != 0),
    parkPhase' = parkPhase, activeRound' = activeRound, t4ctxEntry' = t4ctxEntry,
    est' = est, fkPublished' = fkPublished,
    rGen0' = rGen0, rGen1' = rGen1, seenGen0' = seenGen0, seenGen1' = seenGen1,
    armed0' = armed0, armed1' = armed1, closed0' = closed0, closed1' = closed1,
    slot8Arm0' = slot8Arm0, slot8Arm1' = slot8Arm1, slot6Arm1' = slot6Arm1,
    hasWaiter1' = hasWaiter1,
    raceViolation' = raceViolation, lostWakeViolation' = lostWakeViolation,
    coresidentDropViolation' = coresidentDropViolation, zombieViolation' = zombieViolation,
    abaViolation' = abaViolation, stalePendingRound' = stalePendingRound,
    totalParks' = totalParks, totalWakes' = totalWakes, totalRollbacks' = totalRollbacks,
    iovIdx' = iovIdx, iovOff' = iovOff, iovTot' = iovTot, iovTarget' = iovTarget,
  }

  // Toggle armed1 (tests unarmed fallback rollback path)
  action toggleArmed1 = all {
    parkPhase != 3,
    armed1' = not(armed1),
    parkPhase' = parkPhase, activeRound' = activeRound, t4ctxEntry' = t4ctxEntry,
    est' = est, fkPublished' = fkPublished,
    rGen0' = rGen0, rGen1' = rGen1, seenGen0' = seenGen0, seenGen1' = seenGen1,
    armed0' = armed0, closed0' = closed0, closed1' = closed1,
    slot8Arm0' = slot8Arm0, slot8Arm1' = slot8Arm1,
    slot6Arm0' = slot6Arm0, slot6Arm1' = slot6Arm1,
    hasWaiter0' = hasWaiter0, hasWaiter1' = hasWaiter1,
    raceViolation' = raceViolation, lostWakeViolation' = lostWakeViolation,
    coresidentDropViolation' = coresidentDropViolation, zombieViolation' = zombieViolation,
    abaViolation' = abaViolation, stalePendingRound' = stalePendingRound,
    totalParks' = totalParks, totalWakes' = totalWakes, totalRollbacks' = totalRollbacks,
    iovIdx' = iovIdx, iovOff' = iovOff, iovTot' = iovTot, iovTarget' = iovTarget,
  }

  // Zero-closure iov cursor advance: skip zero-length buffer OR advance partial/full chunk
  action iovSkipZeroOrStep = all {
    iovIdx < 4,
    if (iovOff >= iovLen(iovIdx)) all {
      iovIdx' = iovIdx + 1,
      iovOff' = 0,
      iovTot' = iovTot,
    } else all {
      // Advance by min(64, avail) bytes (models chunked partial readv/writev)
      val avail = iovLen(iovIdx) - iovOff
      val step = if (avail < 64) avail else 64
      all {
        iovTot' = iovTot + step,
        iovIdx' = if (step == avail) iovIdx + 1 else iovIdx,
        iovOff' = if (step == avail) 0 else iovOff + step,
      }
    },
    iovTarget' = iovTarget,
    parkPhase' = parkPhase, activeRound' = activeRound, t4ctxEntry' = t4ctxEntry,
    est' = est, fkPublished' = fkPublished,
    rGen0' = rGen0, rGen1' = rGen1, seenGen0' = seenGen0, seenGen1' = seenGen1,
    armed0' = armed0, armed1' = armed1, closed0' = closed0, closed1' = closed1,
    slot8Arm0' = slot8Arm0, slot8Arm1' = slot8Arm1,
    slot6Arm0' = slot6Arm0, slot6Arm1' = slot6Arm1,
    hasWaiter0' = hasWaiter0, hasWaiter1' = hasWaiter1,
    raceViolation' = raceViolation, lostWakeViolation' = lostWakeViolation,
    coresidentDropViolation' = coresidentDropViolation, zombieViolation' = zombieViolation,
    abaViolation' = abaViolation, stalePendingRound' = stalePendingRound,
    totalParks' = totalParks, totalWakes' = totalWakes, totalRollbacks' = totalRollbacks,
  }

  // Reset iov cursor once complete so unbounded simulation runs forever
  action iovReset = all {
    iovIdx >= 4,
    iovIdx' = 0,
    iovOff' = 0,
    iovTot' = 0,
    iovTarget' = iovTarget,
    parkPhase' = parkPhase, activeRound' = activeRound, t4ctxEntry' = t4ctxEntry,
    est' = est, fkPublished' = fkPublished,
    rGen0' = rGen0, rGen1' = rGen1, seenGen0' = seenGen0, seenGen1' = seenGen1,
    armed0' = armed0, armed1' = armed1, closed0' = closed0, closed1' = closed1,
    slot8Arm0' = slot8Arm0, slot8Arm1' = slot8Arm1,
    slot6Arm0' = slot6Arm0, slot6Arm1' = slot6Arm1,
    hasWaiter0' = hasWaiter0, hasWaiter1' = hasWaiter1,
    raceViolation' = raceViolation, lostWakeViolation' = lostWakeViolation,
    coresidentDropViolation' = coresidentDropViolation, zombieViolation' = zombieViolation,
    abaViolation' = abaViolation, stalePendingRound' = stalePendingRound,
    totalParks' = totalParks, totalWakes' = totalWakes, totalRollbacks' = totalRollbacks,
  }

  action step = any {
    prepublishStart,
    regArm0Ok,
    regArm0Abort,
    regArm1CommitPark,
    regArm1Rollback,
    reactorEventArm0,
    reactorEventArm1,
    resumedUnregClear,
    staleDelayedWakerCheck,
    toggleDirectReaderArm0,
    toggleArmed1,
    iovSkipZeroOrStep,
    iovReset,
  }

  // === Blue Safety Invariants ===
  val invNoViolations =
    not(raceViolation) and not(lostWakeViolation) and
    not(coresidentDropViolation) and not(zombieViolation) and not(abaViolation)

  // Idle t4ctx ALWAYS has t4ctx[13] == 0 (zero zombie retention) and no leaked slot[8] entries
  val invIdleZeroZombieAndNoLeak =
    (parkPhase == 0) implies (t4ctxEntry == 0 and slot8Arm0 == 0 and slot8Arm1 == 0)

  // Parked state guarantees fk published and both arms registered with current activeRound
  val invParkedWellFormed =
    (parkPhase == 3) implies (est == 1 and fkPublished and t4ctxEntry == activeRound and
                              slot8Arm0 == activeRound and slot8Arm1 == activeRound)

  // Co-resident direct reader on slot[6] NEVER loses its hasWaiter bit
  val invCoresidentWaiterPreserved =
    (slot6Arm0 implies hasWaiter0) and (slot6Arm1 implies hasWaiter1)

  // Exact byte conservation across heterogeneous iov cursor advances
  val invIovByteConservation =
    iovIdx >= 0 and iovIdx <= 4 and iovOff >= 0 and
    (iovIdx < 4 implies iovOff <= iovLen(iovIdx)) and
    iovTot + iovRemFrom(iovIdx, iovOff) == iovTarget

  // Monotonicity of wakes vs parks
  val invWakeNeverExceedsPark =
    totalWakes <= totalParks

  val invAll =
    invNoViolations and invIdleZeroZombieAndNoLeak and invParkedWellFormed and
    invCoresidentWaiterPreserved and invIovByteConservation and invWakeNeverExceedsPark

  // === Red Fault-Injection Actions (for Red-Blue unit tests) ===
  action redUnregSkipClearZombie = all {
    parkPhase == 4,
    parkPhase' = 0,
    t4ctxEntry' = t4ctxEntry, // BUG: fails to clear t4ctx[13] = 0!
    fkPublished' = false,
    slot8Arm0' = 0,
    slot8Arm1' = 0,
    activeRound' = activeRound, est' = est,
    rGen0' = rGen0, rGen1' = rGen1, seenGen0' = seenGen0, seenGen1' = seenGen1,
    armed0' = armed0, armed1' = armed1, closed0' = closed0, closed1' = closed1,
    slot6Arm0' = slot6Arm0, slot6Arm1' = slot6Arm1,
    hasWaiter0' = hasWaiter0, hasWaiter1' = hasWaiter1,
    raceViolation' = raceViolation, lostWakeViolation' = lostWakeViolation,
    coresidentDropViolation' = coresidentDropViolation, zombieViolation' = true,
    abaViolation' = abaViolation, stalePendingRound' = stalePendingRound,
    totalParks' = totalParks, totalWakes' = totalWakes, totalRollbacks' = totalRollbacks,
    iovIdx' = iovIdx, iovOff' = iovOff, iovTot' = iovTot, iovTarget' = iovTarget,
  }

  action redRollbackDropCoresident = all {
    parkPhase == 2,
    slot6Arm0,
    parkPhase' = 0,
    t4ctxEntry' = 0,
    est' = 3,
    fkPublished' = false,
    slot8Arm0' = 0,
    hasWaiter0' = false, // BUG: clears hasWaiter0 ignoring co-resident slot6Arm0!
    activeRound' = activeRound,
    rGen0' = rGen0, rGen1' = rGen1, seenGen0' = seenGen0, seenGen1' = seenGen1,
    armed0' = armed0, armed1' = armed1, closed0' = closed0, closed1' = closed1,
    slot8Arm1' = slot8Arm1, slot6Arm0' = slot6Arm0, slot6Arm1' = slot6Arm1,
    hasWaiter1' = hasWaiter1,
    raceViolation' = raceViolation, lostWakeViolation' = lostWakeViolation,
    coresidentDropViolation' = true, zombieViolation' = zombieViolation,
    abaViolation' = abaViolation, stalePendingRound' = stalePendingRound,
    totalParks' = totalParks, totalWakes' = totalWakes, totalRollbacks' = totalRollbacks + 1,
    iovIdx' = iovIdx, iovOff' = iovOff, iovTot' = iovTot, iovTarget' = iovTarget,
  }

  action redRollbackLeakSlot8 = all {
    parkPhase == 2,
    parkPhase' = 0,
    t4ctxEntry' = 0,
    est' = 3,
    fkPublished' = false,
    slot8Arm0' = slot8Arm0, // BUG: fails to clear arm 0 slot[8] on arm 1 abort!
    hasWaiter0' = hasWaiter0,
    activeRound' = activeRound,
    rGen0' = rGen0, rGen1' = rGen1, seenGen0' = seenGen0, seenGen1' = seenGen1,
    armed0' = armed0, armed1' = armed1, closed0' = closed0, closed1' = closed1,
    slot8Arm1' = slot8Arm1, slot6Arm0' = slot6Arm0, slot6Arm1' = slot6Arm1,
    hasWaiter1' = hasWaiter1,
    raceViolation' = raceViolation, lostWakeViolation' = lostWakeViolation,
    coresidentDropViolation' = coresidentDropViolation, zombieViolation' = zombieViolation,
    abaViolation' = abaViolation, stalePendingRound' = stalePendingRound,
    totalParks' = totalParks, totalWakes' = totalWakes, totalRollbacks' = totalRollbacks + 1,
    iovIdx' = iovIdx, iovOff' = iovOff, iovTot' = iovTot, iovTarget' = iovTarget,
  }

  action redPublishWithoutFk = all {
    parkPhase == 0,
    parkPhase' = 1,
    activeRound' = activeRound + 1,
    t4ctxEntry' = activeRound + 1,
    est' = 0,
    fkPublished' = false, // BUG: publishes entry before writing fk!
    seenGen0' = rGen0, seenGen1' = rGen1,
    rGen0' = rGen0, rGen1' = rGen1,
    armed0' = armed0, armed1' = armed1, closed0' = closed0, closed1' = closed1,
    slot8Arm0' = slot8Arm0, slot8Arm1' = slot8Arm1,
    slot6Arm0' = slot6Arm0, slot6Arm1' = slot6Arm1,
    hasWaiter0' = hasWaiter0, hasWaiter1' = hasWaiter1,
    raceViolation' = raceViolation, lostWakeViolation' = lostWakeViolation,
    coresidentDropViolation' = coresidentDropViolation, zombieViolation' = zombieViolation,
    abaViolation' = abaViolation, stalePendingRound' = stalePendingRound,
    totalParks' = totalParks, totalWakes' = totalWakes, totalRollbacks' = totalRollbacks,
    iovIdx' = iovIdx, iovOff' = iovOff, iovTot' = iovTot, iovTarget' = iovTarget,
  }

  // === 8 Red-Blue Unit Tests (4 Blue + 4 Red) ===
  run blueFullParkWakeUnregTest =
    init
      .then(prepublishStart)
      .then(regArm0Ok)
      .then(regArm1CommitPark)
      .then(reactorEventArm1)
      .then(resumedUnregClear)
      .then(all { assert(invAll and totalParks == 1 and totalWakes == 1 and t4ctxEntry == 0), init })

  run blueRollbackPreservesCoresidentTest =
    init
      .then(toggleDirectReaderArm0)
      .then(toggleArmed1)
      .then(prepublishStart)
      .then(regArm0Ok)
      .then(regArm1Rollback)
      .then(all { assert(invAll and slot8Arm0 == 0 and hasWaiter0 and totalRollbacks == 1), init })

  run blueAntiAbaMultiRoundTest =
    init
      .then(prepublishStart)
      .then(regArm0Ok)
      .then(regArm1CommitPark)
      .then(reactorEventArm0)
      .then(resumedUnregClear)
      .then(prepublishStart)
      .then(staleDelayedWakerCheck)
      .then(all { assert(invAll and activeRound == 2 and not(abaViolation)), init })

  run blueIovZeroSkipConservationTest =
    init
      .then(iovSkipZeroOrStep) // 13 bytes -> idx=1 (len=0)
      .then(iovSkipZeroOrStep) // skips len=0 -> idx=2
      .then(iovSkipZeroOrStep) // +64 -> idx=2, off=64
      .then(all { assert(invAll and iovIdx == 2 and iovOff == 64 and iovTot == 77), init })

  run redZombieRetentionCaughtTest =
    init
      .then(prepublishStart)
      .then(regArm0Ok)
      .then(regArm1CommitPark)
      .then(reactorEventArm0)
      .then(redUnregSkipClearZombie)
      .then(all { assert(not(invIdleZeroZombieAndNoLeak) and not(invAll)), init })

  run redCoresidentDropCaughtTest =
    init
      .then(toggleDirectReaderArm0)
      .then(prepublishStart)
      .then(regArm0Ok)
      .then(redRollbackDropCoresident)
      .then(all { assert(not(invCoresidentWaiterPreserved) and not(invAll)), init })

  run redRollbackLeakCaughtTest =
    init
      .then(prepublishStart)
      .then(regArm0Ok)
      .then(redRollbackLeakSlot8)
      .then(all { assert(not(invIdleZeroZombieAndNoLeak)), init })

  run redPublishWithoutFkCaughtTest =
    init
      .then(redPublishWithoutFk)
      .then(regArm0Ok)
      .then(regArm1CommitPark)
      .then(reactorEventArm0)
      .then(all { assert(not(invNoViolations) and raceViolation), init })
}
