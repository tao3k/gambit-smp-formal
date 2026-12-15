// -*- mode: quint; -*-
// Protocol: Future Single-Execution Re-Entry Guard & Non-Local-Escape Isolation
// (`parallel/future.scm`) & Work-Stealing Pool seq_cst Dekker Wakeup Protocol
// (`parallel/pool.scm`, `parallel/atomics.scm`, `parallel/deque.scm`).

module future_barrier_escape_isolation_and_pool_dekker {

  // --- Future Isolation State ---
  var futureState: str          // "pending" | "running" | "suspended" | "ok" | "err_exc" | "err_aborted"
  var inFutureBody: bool
  var doneBox: bool
  var thunkCompletions: int
  var reentryBlocked: bool

  // --- Pool seq_cst Dekker Park/Wake State ---
  var dequeWork: int            // 0 or 1
  var sleepers: int             // 0 or 1
  var prodPhase: int            // 0=idle, 1=pushed_work, 2=checked_sleepers
  var workerPhase: int          // 0=idle, 1=inc_sleepers, 2=checked_work, 3=parked, 4=woken
  var signalPending: bool

  action init = all {
    futureState' = "pending",
    inFutureBody' = false,
    doneBox' = false,
    thunkCompletions' = 0,
    reentryBlocked' = false,
    dequeWork' = 0,
    sleepers' = 0,
    prodPhase' = 0,
    workerPhase' = 0,
    signalPending' = false,
  }

  // Claim future CAS(pending -> running) and enter dynamic-wind
  action claimAndEnterFuture = all {
    futureState == "pending",
    not(inFutureBody),
    not(doneBox),
    futureState' = "running",
    inFutureBody' = true,
    doneBox' = doneBox,
    thunkCompletions' = thunkCompletions,
    reentryBlocked' = reentryBlocked,
    dequeWork' = dequeWork,
    sleepers' = sleepers,
    prodPhase' = prodPhase,
    workerPhase' = workerPhase,
    signalPending' = signalPending,
  }

  // Outer suspending perform marks %tc-rewind-escape = 'suspending:
  // dynamic-wind after-thunk does NOT prematurely abort future!
  action outerEffectSuspend = all {
    inFutureBody,
    futureState == "running",
    not(doneBox),
    futureState' = "suspended",
    inFutureBody' = false,
    doneBox' = doneBox,
    thunkCompletions' = thunkCompletions,
    reentryBlocked' = reentryBlocked,
    dequeWork' = dequeWork,
    sleepers' = sleepers,
    prodPhase' = prodPhase,
    workerPhase' = workerPhase,
    signalPending' = signalPending,
  }

  // Single-shot resume of suspended future: before-thunk sees doneBox == false -> allowed!
  action outerEffectResumeOnce = all {
    not(inFutureBody),
    futureState == "suspended",
    not(doneBox),
    futureState' = "running",
    inFutureBody' = true,
    doneBox' = doneBox,
    thunkCompletions' = thunkCompletions,
    reentryBlocked' = reentryBlocked,
    dequeWork' = dequeWork,
    sleepers' = sleepers,
    prodPhase' = prodPhase,
    workerPhase' = workerPhase,
    signalPending' = signalPending,
  }

  // Normal completion inside future body
  action normalFinishFuture = all {
    inFutureBody,
    futureState == "running",
    not(doneBox),
    doneBox' = true,
    futureState' = "ok",
    inFutureBody' = false,
    thunkCompletions' = thunkCompletions + 1,
    reentryBlocked' = reentryBlocked,
    dequeWork' = dequeWork,
    sleepers' = sleepers,
    prodPhase' = prodPhase,
    workerPhase' = workerPhase,
    signalPending' = signalPending,
  }

  // Raw call/cc, call/1cc, or abort-current-continuation escapes out of future body:
  // %tc-rewind-escape != 'suspending -> dynamic-wind after-thunk marks future err_aborted (never wedged!).
  action nonLocalEscapeFuture = all {
    inFutureBody,
    futureState == "running",
    not(doneBox),
    doneBox' = true,
    futureState' = "err_aborted",
    inFutureBody' = false,
    thunkCompletions' = thunkCompletions,
    reentryBlocked' = reentryBlocked,
    dequeWork' = dequeWork,
    sleepers' = sleepers,
    prodPhase' = prodPhase,
    workerPhase' = workerPhase,
    signalPending' = signalPending,
  }

  // Attempted second replay via raw call/cc, composable continuation, or resume-multishot:
  // dynamic-wind before-thunk sees doneBox == true and raises immediately (strict single execution!).
  action attemptReentryAfterDone = all {
    not(inFutureBody),
    doneBox,
    reentryBlocked' = true,
    futureState' = futureState,
    inFutureBody' = false,
    doneBox' = doneBox,
    thunkCompletions' = thunkCompletions,
    dequeWork' = dequeWork,
    sleepers' = sleepers,
    prodPhase' = prodPhase,
    workerPhase' = workerPhase,
    signalPending' = signalPending,
  }

  // --- Pool Dekker Steps ---
  action poolProdPushWork = all {
    prodPhase == 0,
    dequeWork' = 1,
    prodPhase' = 1,
    sleepers' = sleepers,
    workerPhase' = workerPhase,
    signalPending' = signalPending,
    futureState' = futureState,
    inFutureBody' = inFutureBody,
    doneBox' = doneBox,
    thunkCompletions' = thunkCompletions,
    reentryBlocked' = reentryBlocked,
  }

  action poolProdCheckSleepers = all {
    prodPhase == 1,
    prodPhase' = 2,
    signalPending' = if (sleepers > 0) true else signalPending,
    workerPhase' = if (sleepers > 0 and workerPhase == 3) 4 else workerPhase,
    dequeWork' = dequeWork,
    sleepers' = sleepers,
    futureState' = futureState,
    inFutureBody' = inFutureBody,
    doneBox' = doneBox,
    thunkCompletions' = thunkCompletions,
    reentryBlocked' = reentryBlocked,
  }

  action poolWorkerPublishSleeper = all {
    workerPhase == 0,
    sleepers' = 1,
    workerPhase' = 1,
    dequeWork' = dequeWork,
    prodPhase' = prodPhase,
    signalPending' = signalPending,
    futureState' = futureState,
    inFutureBody' = inFutureBody,
    doneBox' = doneBox,
    thunkCompletions' = thunkCompletions,
    reentryBlocked' = reentryBlocked,
  }

  action poolWorkerCheckAndPark = all {
    workerPhase == 1,
    workerPhase' = if (dequeWork > 0 or signalPending) 4 else 3,
    sleepers' = if (dequeWork > 0 or signalPending) 0 else sleepers,
    dequeWork' = dequeWork,
    prodPhase' = prodPhase,
    signalPending' = signalPending,
    futureState' = futureState,
    inFutureBody' = inFutureBody,
    doneBox' = doneBox,
    thunkCompletions' = thunkCompletions,
    reentryBlocked' = reentryBlocked,
  }

  action step = any {
    claimAndEnterFuture,
    outerEffectSuspend,
    outerEffectResumeOnce,
    normalFinishFuture,
    nonLocalEscapeFuture,
    attemptReentryAfterDone,
    poolProdPushWork,
    poolProdCheckSleepers,
    poolWorkerPublishSleeper,
    poolWorkerCheckAndPark,
  }

  // --- Safety Invariants ---
  val invFutureSingleCompletion =
    thunkCompletions <= 1

  val invFutureNeverWedgedOnEscape =
    (not(doneBox)) or (futureState == "ok" or futureState == "err_exc" or futureState == "err_aborted")

  val invFutureNotRunningOutsideBody =
    inFutureBody or (futureState != "running")

  val invPoolNoLostWakeup =
    not(prodPhase == 2 and workerPhase == 3 and dequeWork > 0)

  val allInvs =
    invFutureSingleCompletion and
    invFutureNeverWedgedOnEscape and
    invFutureNotRunningOutsideBody and
    invPoolNoLostWakeup

  // --- 5 Unit Tests ---
  run futureOuterSuspendAndSingleResumeTest =
    init
      .then(claimAndEnterFuture)
      .then(outerEffectSuspend)
      .expect(futureState == "suspended" and not(doneBox))
      .then(outerEffectResumeOnce)
      .then(normalFinishFuture)
      .expect(futureState == "ok" and doneBox and thunkCompletions == 1)

  run futureMultishotSecondReplayBlockedTest =
    init
      .then(claimAndEnterFuture)
      .then(outerEffectSuspend)
      .then(outerEffectResumeOnce)
      .then(normalFinishFuture)
      .then(attemptReentryAfterDone)
      .expect(reentryBlocked and thunkCompletions == 1 and futureState == "ok")

  run futureRawCallccEscapeMarksAbortedReadyTest =
    init
      .then(claimAndEnterFuture)
      .then(nonLocalEscapeFuture)
      .expect(futureState == "err_aborted" and doneBox and not(inFutureBody))

  run futureRawCallccReentryAfterAbortBlockedTest =
    init
      .then(claimAndEnterFuture)
      .then(nonLocalEscapeFuture)
      .then(attemptReentryAfterDone)
      .expect(reentryBlocked and thunkCompletions == 0 and futureState == "err_aborted")

  run poolDekkerSeqCstNoLostWakeupTest =
    init
      .then(poolWorkerPublishSleeper)
      .then(poolProdPushWork)
      .then(poolProdCheckSleepers)
      .then(poolWorkerCheckAndPark)
      .expect(workerPhase == 4 and invPoolNoLostWakeup)

  val inv = allInvs

  // LeanPoo.Quint.Loader master invariant alias (full conjunction)
  val invAll = allInvs
}
