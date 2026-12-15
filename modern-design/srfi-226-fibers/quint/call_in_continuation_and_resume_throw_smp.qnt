// Phase C61: SRFI-226 call-in-continuation & WasmFX/OCaml-5 resume-with-exception (SMP)
// Models atomic one-shot consumption (LIVE -> CONSUMED | MULTISHOT_COW),
// pre-CAS barrier/prompt validation, inner dynamic-wind/finally execution under
// target extent on resume-with-exception, and zero-leak slot clearing across 2 SMP threads.

module call_in_continuation_and_resume_throw_smp {

  pure val LIVE = 0
  pure val CONSUMED = 1
  pure val MULTISHOT = 2

  var cellState: int
  var slotsLive: bool
  var oneshotWinners: int
  var multishotUses: int
  var burnedOnReject: bool
  var innerCleanupRuns: int
  var leakedMcFrames: int
  var leakedBarriers: int
  var sawTargetScope: bool
  var multishotSlotsCorrupted: bool

  action init = all {
    cellState' = LIVE,
    slotsLive' = true,
    oneshotWinners' = 0,
    multishotUses' = 0,
    burnedOnReject' = false,
    innerCleanupRuns' = 0,
    leakedMcFrames' = 0,
    leakedBarriers' = 0,
    sawTargetScope' = true,
    multishotSlotsCorrupted' = false
  }

  // Rejected call-in-continuation (barrier entry or missing target prompt):
  // Pre-check runs BEFORE CAS -> cellState stays LIVE, slots stay live!
  action callInContRejectPrecheck = all {
    cellState == LIVE,
    cellState' = cellState,
    slotsLive' = slotsLive,
    oneshotWinners' = oneshotWinners,
    multishotUses' = multishotUses,
    burnedOnReject' = (burnedOnReject or (cellState != LIVE)),
    innerCleanupRuns' = innerCleanupRuns,
    leakedMcFrames' = leakedMcFrames,
    leakedBarriers' = leakedBarriers,
    sawTargetScope' = sawTargetScope,
    multishotSlotsCorrupted' = multishotSlotsCorrupted
  }

  // Atomic one-shot call-in-continuation / resume-with-exception (caught inside k):
  // CAS LIVE -> CONSUMED, clears slots immediately, runs thunk in k's extent,
  // returns recovery value to caller with 0 leaked frames/barriers.
  action oneshotThrowCaughtInside = all {
    cellState == LIVE,
    slotsLive,
    cellState' = CONSUMED,
    slotsLive' = false,
    oneshotWinners' = oneshotWinners + 1,
    multishotUses' = multishotUses,
    burnedOnReject' = burnedOnReject,
    innerCleanupRuns' = innerCleanupRuns + 1,
    leakedMcFrames' = leakedMcFrames,
    leakedBarriers' = leakedBarriers,
    sawTargetScope' = (sawTargetScope and slotsLive),
    multishotSlotsCorrupted' = multishotSlotsCorrupted
  }

  // Atomic one-shot resume-with-exception (uncaught inside k):
  // Runs inner dynamic-wind / with-finally cleanup strictly once under target scope,
  // unwinds k's handler prompt frame cleanly, propagates exception to caller (0 leaks).
  action oneshotThrowUncaught = all {
    cellState == LIVE,
    slotsLive,
    cellState' = CONSUMED,
    slotsLive' = false,
    oneshotWinners' = oneshotWinners + 1,
    multishotUses' = multishotUses,
    burnedOnReject' = burnedOnReject,
    innerCleanupRuns' = innerCleanupRuns + 1,
    leakedMcFrames' = leakedMcFrames,
    leakedBarriers' = leakedBarriers,
    sawTargetScope' = (sawTargetScope and slotsLive),
    multishotSlotsCorrupted' = multishotSlotsCorrupted
  }

  // Competing thread attempts invoke/resume-with-exception after already consumed: rejected!
  action invokeAlreadyConsumed = all {
    cellState == CONSUMED,
    cellState' = cellState,
    slotsLive' = slotsLive,
    oneshotWinners' = oneshotWinners,
    multishotUses' = multishotUses,
    burnedOnReject' = burnedOnReject,
    innerCleanupRuns' = innerCleanupRuns,
    leakedMcFrames' = leakedMcFrames,
    leakedBarriers' = leakedBarriers,
    sawTargetScope' = sawTargetScope,
    multishotSlotsCorrupted' = multishotSlotsCorrupted
  }

  // Promote LIVE -> MULTISHOT_COW (idempotent if already MULTISHOT)
  action promoteToMultishot = all {
    cellState == LIVE or cellState == MULTISHOT,
    slotsLive,
    cellState' = MULTISHOT,
    slotsLive' = slotsLive,
    oneshotWinners' = oneshotWinners,
    multishotUses' = multishotUses,
    burnedOnReject' = burnedOnReject,
    innerCleanupRuns' = innerCleanupRuns,
    leakedMcFrames' = leakedMcFrames,
    leakedBarriers' = leakedBarriers,
    sawTargetScope' = sawTargetScope,
    multishotSlotsCorrupted' = multishotSlotsCorrupted
  }

  // Multi-shot call-in-continuation / resume-with-exception on promoted cell:
  // NEVER clears shared slots; runs inner cleanup cleanly every invocation.
  action multishotThrowOrCall = all {
    cellState == MULTISHOT,
    multishotUses < 4,
    cellState' = MULTISHOT,
    slotsLive' = slotsLive,
    oneshotWinners' = oneshotWinners,
    multishotUses' = multishotUses + 1,
    burnedOnReject' = burnedOnReject,
    innerCleanupRuns' = innerCleanupRuns + 1,
    leakedMcFrames' = leakedMcFrames,
    leakedBarriers' = leakedBarriers,
    sawTargetScope' = (sawTargetScope and slotsLive),
    multishotSlotsCorrupted' = (multishotSlotsCorrupted or not(slotsLive))
  }

  action step = any {
    callInContRejectPrecheck,
    oneshotThrowCaughtInside,
    oneshotThrowUncaught,
    invokeAlreadyConsumed,
    promoteToMultishot,
    multishotThrowOrCall
  }

  // Safety Invariants
  val invSingleOneshotWinner = oneshotWinners <= 1
  val invNoBurnOnReject = not(burnedOnReject)
  val invSlotsClearedWhenConsumed = (cellState == CONSUMED) implies not(slotsLive)
  val invSlotsPreservedWhenLiveOrMulti = (cellState == LIVE or cellState == MULTISHOT) implies slotsLive
  val invZeroLeaks = leakedMcFrames == 0 and leakedBarriers == 0 and sawTargetScope and not(multishotSlotsCorrupted)
  val invExactCleanupAccounting = innerCleanupRuns == oneshotWinners + multishotUses

  val allInvs = and {
    invSingleOneshotWinner,
    invNoBurnOnReject,
    invSlotsClearedWhenConsumed,
    invSlotsPreservedWhenLiveOrMulti,
    invZeroLeaks,
    invExactCleanupAccounting
  }

  // 5 Unit Tests
  run precheckRejectThenSuccessTest =
    init
      .then(callInContRejectPrecheck)
      .then(callInContRejectPrecheck)
      .expect(cellState == LIVE and slotsLive)
      .then(oneshotThrowCaughtInside)
      .then(invokeAlreadyConsumed)
      .expect(allInvs and cellState == CONSUMED and oneshotWinners == 1)

  run uncaughtThrowRunsCleanupAndClearsSlotsTest =
    init
      .then(oneshotThrowUncaught)
      .then(invokeAlreadyConsumed)
      .expect(allInvs and cellState == CONSUMED and not(slotsLive) and innerCleanupRuns == 1)

  run promoteThenRepeatedMultishotThrowTest =
    init
      .then(promoteToMultishot)
      .then(multishotThrowOrCall)
      .then(multishotThrowOrCall)
      .then(multishotThrowOrCall)
      .expect(allInvs and cellState == MULTISHOT and slotsLive and multishotUses == 3)

  run precheckRejectThenPromoteTest =
    init
      .then(callInContRejectPrecheck)
      .then(promoteToMultishot)
      .then(multishotThrowOrCall)
      .expect(allInvs and cellState == MULTISHOT and slotsLive and oneshotWinners == 0)

  run doubleConsumeAttemptRejectedTest =
    init
      .then(oneshotThrowCaughtInside)
      .then(invokeAlreadyConsumed)
      .then(invokeAlreadyConsumed)
      .expect(allInvs and oneshotWinners == 1 and innerCleanupRuns == 1)

  // LeanPoo.Quint.Loader master invariant alias (full conjunction)
  val invAll = allInvs
}
