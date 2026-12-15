// Stage M47 (Phase C100): Deterministic Biased Select (`fiber-select` `(biased:)`),
// Structured Timeout Combinators (`fiber-join-all-timeout` / `fiber-race-timeout`),
// and Batched Worker Pool Submission (`fiber-pool-submit-batch!`) SMP Model.

module fiber_biased_select_timeout_combinators_and_pool_batch_smp {

  // =========================================================================
  // 1. Deterministic Biased Select (3 arms: 0, 1, 2)
  // =========================================================================
  var arm0Ready: bool
  var arm1Ready: bool
  var arm2Ready: bool
  var lastBiasedWinner: int   // -1=NONE, 0, 1, 2
  var biasedPriorityOk: bool

  // =========================================================================
  // 2. Structured Timeout Combinators (N = 3 branches)
  // =========================================================================
  pure val N_BRANCHES = 3
  // join-all-timeout:
  var jaRem: int
  var jaOutcome: str          // "PENDING" | "OK" | "ERR" | "TIMEOUT"
  var jaHasErr: bool
  var jaDeliveries: int
  // race-timeout (hedged):
  var rcAlive: int
  var rcErrors: int
  var rcOutcome: str          // "PENDING" | "OK" | "ERR" | "TIMEOUT"
  var rcDeliveries: int

  // =========================================================================
  // 3. Batched Worker Pool Admission vs Close Drain
  // =========================================================================
  var poolClosed: bool
  var poolQchClosed: bool
  var poolPending: int
  var poolBatchInFlight: bool
  var poolEnqueuedJobs: int
  var poolPostCloseSendViolation: bool

  action init = all {
    arm0Ready' = false,
    arm1Ready' = false,
    arm2Ready' = false,
    lastBiasedWinner' = -1,
    biasedPriorityOk' = true,

    jaRem' = N_BRANCHES,
    jaOutcome' = "PENDING",
    jaHasErr' = false,
    jaDeliveries' = 0,

    rcAlive' = N_BRANCHES,
    rcErrors' = 0,
    rcOutcome' = "PENDING",
    rcDeliveries' = 0,

    poolClosed' = false,
    poolQchClosed' = false,
    poolPending' = 0,
    poolBatchInFlight' = false,
    poolEnqueuedJobs' = 0,
    poolPostCloseSendViolation' = false,
  }

  // --- Biased Select actions ---
  action setArmReady(idx: int): bool = all {
    idx >= 0 and idx <= 2,
    arm0Ready' = if (idx == 0) true else arm0Ready,
    arm1Ready' = if (idx == 1) true else arm1Ready,
    arm2Ready' = if (idx == 2) true else arm2Ready,
    lastBiasedWinner' = lastBiasedWinner,
    biasedPriorityOk' = biasedPriorityOk,
    jaRem' = jaRem, jaOutcome' = jaOutcome, jaHasErr' = jaHasErr, jaDeliveries' = jaDeliveries,
    rcAlive' = rcAlive, rcErrors' = rcErrors, rcOutcome' = rcOutcome, rcDeliveries' = rcDeliveries,
    poolClosed' = poolClosed, poolQchClosed' = poolQchClosed, poolPending' = poolPending,
    poolBatchInFlight' = poolBatchInFlight, poolEnqueuedJobs' = poolEnqueuedJobs,
    poolPostCloseSendViolation' = poolPostCloseSendViolation,
  }

  action pollBiased = all {
    arm0Ready or arm1Ready or arm2Ready,
    val winner = if (arm0Ready) 0 else if (arm1Ready) 1 else 2
    val ok = (winner == 0 and arm0Ready)
             or (winner == 1 and not(arm0Ready) and arm1Ready)
             or (winner == 2 and not(arm0Ready) and not(arm1Ready) and arm2Ready)
    all {
      arm0Ready' = if (winner == 0) false else arm0Ready,
      arm1Ready' = if (winner == 1) false else arm1Ready,
      arm2Ready' = if (winner == 2) false else arm2Ready,
      lastBiasedWinner' = winner,
      biasedPriorityOk' = (biasedPriorityOk and ok),
      jaRem' = jaRem, jaOutcome' = jaOutcome, jaHasErr' = jaHasErr, jaDeliveries' = jaDeliveries,
      rcAlive' = rcAlive, rcErrors' = rcErrors, rcOutcome' = rcOutcome, rcDeliveries' = rcDeliveries,
      poolClosed' = poolClosed, poolQchClosed' = poolQchClosed, poolPending' = poolPending,
      poolBatchInFlight' = poolBatchInFlight, poolEnqueuedJobs' = poolEnqueuedJobs,
      poolPostCloseSendViolation' = poolPostCloseSendViolation,
    }
  }

  // --- Join-All-Timeout actions ---
  action jaBranchOk = all {
    jaRem > 0,
    val nextRem = jaRem - 1
    val canDeliver = (nextRem == 0 and jaOutcome == "PENDING")
    all {
      jaRem' = nextRem,
      jaOutcome' = if (canDeliver) "OK" else jaOutcome,
      jaDeliveries' = if (canDeliver) jaDeliveries + 1 else jaDeliveries,
      jaHasErr' = jaHasErr,
      arm0Ready' = arm0Ready, arm1Ready' = arm1Ready, arm2Ready' = arm2Ready,
      lastBiasedWinner' = lastBiasedWinner, biasedPriorityOk' = biasedPriorityOk,
      rcAlive' = rcAlive, rcErrors' = rcErrors, rcOutcome' = rcOutcome, rcDeliveries' = rcDeliveries,
      poolClosed' = poolClosed, poolQchClosed' = poolQchClosed, poolPending' = poolPending,
      poolBatchInFlight' = poolBatchInFlight, poolEnqueuedJobs' = poolEnqueuedJobs,
      poolPostCloseSendViolation' = poolPostCloseSendViolation,
    }
  }

  action jaBranchErr = all {
    jaRem > 0,
    val canDeliver = (jaOutcome == "PENDING")
    all {
      jaRem' = jaRem - 1,
      jaHasErr' = true,
      jaOutcome' = if (canDeliver) "ERR" else jaOutcome,
      jaDeliveries' = if (canDeliver) jaDeliveries + 1 else jaDeliveries,
      arm0Ready' = arm0Ready, arm1Ready' = arm1Ready, arm2Ready' = arm2Ready,
      lastBiasedWinner' = lastBiasedWinner, biasedPriorityOk' = biasedPriorityOk,
      rcAlive' = rcAlive, rcErrors' = rcErrors, rcOutcome' = rcOutcome, rcDeliveries' = rcDeliveries,
      poolClosed' = poolClosed, poolQchClosed' = poolQchClosed, poolPending' = poolPending,
      poolBatchInFlight' = poolBatchInFlight, poolEnqueuedJobs' = poolEnqueuedJobs,
      poolPostCloseSendViolation' = poolPostCloseSendViolation,
    }
  }

  action jaTimeout = all {
    jaOutcome == "PENDING",
    jaOutcome' = "TIMEOUT",
    jaRem' = jaRem, jaHasErr' = jaHasErr, jaDeliveries' = jaDeliveries,
    arm0Ready' = arm0Ready, arm1Ready' = arm1Ready, arm2Ready' = arm2Ready,
    lastBiasedWinner' = lastBiasedWinner, biasedPriorityOk' = biasedPriorityOk,
    rcAlive' = rcAlive, rcErrors' = rcErrors, rcOutcome' = rcOutcome, rcDeliveries' = rcDeliveries,
    poolClosed' = poolClosed, poolQchClosed' = poolQchClosed, poolPending' = poolPending,
    poolBatchInFlight' = poolBatchInFlight, poolEnqueuedJobs' = poolEnqueuedJobs,
    poolPostCloseSendViolation' = poolPostCloseSendViolation,
  }

  // --- Race-Timeout (hedged) actions ---
  action rcBranchOk = all {
    rcAlive > 0,
    val canDeliver = (rcOutcome == "PENDING")
    all {
      rcAlive' = rcAlive - 1,
      rcErrors' = rcErrors,
      rcOutcome' = if (canDeliver) "OK" else rcOutcome,
      rcDeliveries' = if (canDeliver) rcDeliveries + 1 else rcDeliveries,
      arm0Ready' = arm0Ready, arm1Ready' = arm1Ready, arm2Ready' = arm2Ready,
      lastBiasedWinner' = lastBiasedWinner, biasedPriorityOk' = biasedPriorityOk,
      jaRem' = jaRem, jaOutcome' = jaOutcome, jaHasErr' = jaHasErr, jaDeliveries' = jaDeliveries,
      poolClosed' = poolClosed, poolQchClosed' = poolQchClosed, poolPending' = poolPending,
      poolBatchInFlight' = poolBatchInFlight, poolEnqueuedJobs' = poolEnqueuedJobs,
      poolPostCloseSendViolation' = poolPostCloseSendViolation,
    }
  }

  action rcBranchErr = all {
    rcAlive > 0,
    val nextErrors = rcErrors + 1
    val allFailed = (nextErrors == N_BRANCHES)
    val canDeliver = (allFailed and rcOutcome == "PENDING")
    all {
      rcAlive' = rcAlive - 1,
      rcErrors' = nextErrors,
      rcOutcome' = if (canDeliver) "ERR" else rcOutcome,
      rcDeliveries' = if (canDeliver) rcDeliveries + 1 else rcDeliveries,
      arm0Ready' = arm0Ready, arm1Ready' = arm1Ready, arm2Ready' = arm2Ready,
      lastBiasedWinner' = lastBiasedWinner, biasedPriorityOk' = biasedPriorityOk,
      jaRem' = jaRem, jaOutcome' = jaOutcome, jaHasErr' = jaHasErr, jaDeliveries' = jaDeliveries,
      poolClosed' = poolClosed, poolQchClosed' = poolQchClosed, poolPending' = poolPending,
      poolBatchInFlight' = poolBatchInFlight, poolEnqueuedJobs' = poolEnqueuedJobs,
      poolPostCloseSendViolation' = poolPostCloseSendViolation,
    }
  }

  action rcTimeout = all {
    rcOutcome == "PENDING",
    rcOutcome' = "TIMEOUT",
    rcAlive' = rcAlive, rcErrors' = rcErrors, rcDeliveries' = rcDeliveries,
    arm0Ready' = arm0Ready, arm1Ready' = arm1Ready, arm2Ready' = arm2Ready,
    lastBiasedWinner' = lastBiasedWinner, biasedPriorityOk' = biasedPriorityOk,
    jaRem' = jaRem, jaOutcome' = jaOutcome, jaHasErr' = jaHasErr, jaDeliveries' = jaDeliveries,
    poolClosed' = poolClosed, poolQchClosed' = poolQchClosed, poolPending' = poolPending,
    poolBatchInFlight' = poolBatchInFlight, poolEnqueuedJobs' = poolEnqueuedJobs,
    poolPostCloseSendViolation' = poolPostCloseSendViolation,
  }

  // --- Pool Batch Admission vs Close actions ---
  action poolBatchAdmit = all {
    not(poolClosed),
    not(poolBatchInFlight),
    poolBatchInFlight' = true,
    poolPending' = poolPending + 1,
    poolClosed' = poolClosed,
    poolQchClosed' = poolQchClosed,
    poolEnqueuedJobs' = poolEnqueuedJobs,
    poolPostCloseSendViolation' = poolPostCloseSendViolation,
    arm0Ready' = arm0Ready, arm1Ready' = arm1Ready, arm2Ready' = arm2Ready,
    lastBiasedWinner' = lastBiasedWinner, biasedPriorityOk' = biasedPriorityOk,
    jaRem' = jaRem, jaOutcome' = jaOutcome, jaHasErr' = jaHasErr, jaDeliveries' = jaDeliveries,
    rcAlive' = rcAlive, rcErrors' = rcErrors, rcOutcome' = rcOutcome, rcDeliveries' = rcDeliveries,
  }

  action poolBatchSendAndRelease(k: int): bool = all {
    poolBatchInFlight,
    k >= 1,
    poolBatchInFlight' = false,
    poolPending' = poolPending - 1,
    poolEnqueuedJobs' = poolEnqueuedJobs + k,
    poolPostCloseSendViolation' = (poolPostCloseSendViolation or poolQchClosed),
    poolClosed' = poolClosed,
    poolQchClosed' = poolQchClosed,
    arm0Ready' = arm0Ready, arm1Ready' = arm1Ready, arm2Ready' = arm2Ready,
    lastBiasedWinner' = lastBiasedWinner, biasedPriorityOk' = biasedPriorityOk,
    jaRem' = jaRem, jaOutcome' = jaOutcome, jaHasErr' = jaHasErr, jaDeliveries' = jaDeliveries,
    rcAlive' = rcAlive, rcErrors' = rcErrors, rcOutcome' = rcOutcome, rcDeliveries' = rcDeliveries,
  }

  action poolCloseBegin = all {
    not(poolClosed),
    poolClosed' = true,
    poolQchClosed' = poolQchClosed,
    poolPending' = poolPending,
    poolBatchInFlight' = poolBatchInFlight,
    poolEnqueuedJobs' = poolEnqueuedJobs,
    poolPostCloseSendViolation' = poolPostCloseSendViolation,
    arm0Ready' = arm0Ready, arm1Ready' = arm1Ready, arm2Ready' = arm2Ready,
    lastBiasedWinner' = lastBiasedWinner, biasedPriorityOk' = biasedPriorityOk,
    jaRem' = jaRem, jaOutcome' = jaOutcome, jaHasErr' = jaHasErr, jaDeliveries' = jaDeliveries,
    rcAlive' = rcAlive, rcErrors' = rcErrors, rcOutcome' = rcOutcome, rcDeliveries' = rcDeliveries,
  }

  action poolCloseFinishQch = all {
    poolClosed,
    not(poolQchClosed),
    poolPending == 0,
    poolQchClosed' = true,
    poolClosed' = poolClosed,
    poolPending' = poolPending,
    poolBatchInFlight' = poolBatchInFlight,
    poolEnqueuedJobs' = poolEnqueuedJobs,
    poolPostCloseSendViolation' = poolPostCloseSendViolation,
    arm0Ready' = arm0Ready, arm1Ready' = arm1Ready, arm2Ready' = arm2Ready,
    lastBiasedWinner' = lastBiasedWinner, biasedPriorityOk' = biasedPriorityOk,
    jaRem' = jaRem, jaOutcome' = jaOutcome, jaHasErr' = jaHasErr, jaDeliveries' = jaDeliveries,
    rcAlive' = rcAlive, rcErrors' = rcErrors, rcOutcome' = rcOutcome, rcDeliveries' = rcDeliveries,
  }

  action step = any {
    setArmReady(0),
    setArmReady(1),
    setArmReady(2),
    pollBiased,
    jaBranchOk,
    jaBranchErr,
    jaTimeout,
    rcBranchOk,
    rcBranchErr,
    rcTimeout,
    poolBatchAdmit,
    poolBatchSendAndRelease(4),
    poolCloseBegin,
    poolCloseFinishQch,
  }

  // =========================================================================
  // Global Invariants
  // =========================================================================
  val biasedSelectInv = biasedPriorityOk

  val combinatorsInv = and {
    jaDeliveries <= 1,
    (jaOutcome == "OK") implies (jaRem == 0 and not(jaHasErr)),
    (jaOutcome == "ERR") implies jaHasErr,
    rcDeliveries <= 1,
    (rcOutcome == "ERR") implies (rcErrors == N_BRANCHES),
    rcErrors <= N_BRANCHES,
  }

  val poolBatchInv = and {
    not(poolPostCloseSendViolation),
    poolPending >= 0,
    poolQchClosed implies (poolClosed and poolPending == 0 and not(poolBatchInFlight)),
  }

  val allInv = and { biasedSelectInv, combinatorsInv, poolBatchInv }

  // =========================================================================
  // 6 Deterministic Scenario Tests
  // =========================================================================
  run biasedPriorityStrictOrderTest =
    init.then(setArmReady(2)).then(setArmReady(1)).then(setArmReady(0))
      .then(pollBiased).then(all {
        assert(lastBiasedWinner == 0),
        pollBiased,
      }).then(all {
        assert(lastBiasedWinner == 1),
        pollBiased,
      }).then(all {
        assert(lastBiasedWinner == 2),
        assert(allInv),
        init,
      })

  run joinAllTimeoutAllOkTest =
    init.then(jaBranchOk).then(jaBranchOk).then(jaBranchOk).then(all {
      assert(jaOutcome == "OK"),
      assert(jaDeliveries == 1),
      assert(allInv),
      init,
    })

  run joinAllTimeoutFastFailTest =
    init.then(jaBranchOk).then(jaBranchErr).then(all {
      assert(jaOutcome == "ERR"),
      assert(jaDeliveries == 1),
      assert(allInv),
      init,
    })

  run raceTimeoutHedgedSurvivesErrorsTest =
    init.then(rcBranchErr).then(rcBranchErr).then(all {
      assert(rcOutcome == "PENDING"),
      rcBranchOk,
    }).then(all {
      assert(rcOutcome == "OK"),
      assert(rcDeliveries == 1),
      assert(allInv),
      init,
    })

  run raceTimeoutAllFailTest =
    init.then(rcBranchErr).then(rcBranchErr).then(rcBranchErr).then(all {
      assert(rcOutcome == "ERR"),
      assert(rcDeliveries == 1),
      assert(allInv),
      init,
    })

  run poolBatchAdmitDrainsBeforeCloseTest =
    init.then(poolBatchAdmit).then(poolCloseBegin)
      .then(poolBatchSendAndRelease(4)).then(poolCloseFinishQch).then(all {
      assert(poolQchClosed),
      assert(poolEnqueuedJobs == 4),
      assert(allInv),
      init,
    })
}
