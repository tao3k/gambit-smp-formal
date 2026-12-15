// Phase C58: Transactional Exception Unwinding (`%mc-unwind-and-raise!`,
// `%mc-unwind-dw-to!`, `%mc-make-cleanup-eh`) across Prompts, Marks,
// Tail Handlers, Tail Capabilities, `with-finally`, and `dynamic-wind`.
//
// Proves:
// 1. When an escaping exception handler (e.g., `with-exception-catcher` or a
//    chained `%mc-make-cleanup-eh` wrapper) is reached from deeper `dynamic-wind`
//    frames (`cur_lvl > boundary_lvl`), inner `dynamic-wind` after-thunks run
//    FIRST while enclosing prompts, marks, tail handlers, and tail capabilities
//    remain 100% live (`P3`, `P3b`, `P3e`, `P3f`, `P3g`).
// 2. Outer `with-finally` / `with-nursery` unwind hooks execute strictly AFTER
//    inner `dynamic-wind` after-thunks (exact LIFO cleanup order, `P3c`).
// 3. An inner `dynamic-wind` after-thunk aborting to its enclosing prompt
//    (`abort-current-continuation pt`) succeeds cleanly and cancels outer raise.
// 4. Continuable `with-exception-handler` (`eh_escaping == false`) never triggers
//    premature `dynamic-wind` unwinding and restores all scopes on return.

module transactional_exc_unwind_lifo_smp {
  // Phase enum:
  // 0 = IDLE
  // 1 = RAISING_IN_DW (entered trampoline / cleanup-eh)
  // 2 = UNWINDING_INNER_DW (executing inner after-thunks with scope live)
  // 3 = COMMITTING_SCOPE (popping prompt/tail/cap + running unwind-hooks)
  // 4 = CAUGHT_OUTER (arrived at outer catcher)
  // 5 = RECOVERED_ABORT (inner dw after-thunk aborted to enclosing prompt)
  // 6 = CONTINUABLE_RETURNED (non-escaping handler returned normally)

  var phase: int
  var eh_escaping: bool
  var cur_lvl: int
  var prompt_lvl: int
  var prompt_live: bool
  var marks_live: bool
  var tail_live: bool
  var cap_live: bool
  var dw_after_ran: bool
  var dw_after_saw_live: bool
  var finally_ran: int
  var lifo_ok: bool

  action init = all {
    phase' = 0,
    eh_escaping' = true,
    cur_lvl' = 0,
    prompt_lvl' = 0,
    prompt_live' = false,
    marks_live' = false,
    tail_live' = false,
    cap_live' = false,
    dw_after_ran' = false,
    dw_after_saw_live' = true,
    finally_ran' = 0,
    lifo_ok' = true,
  }

  action startRaise(cLvl: int, pLvl: int, escaping: bool): bool = all {
    phase == 0,
    pLvl >= 0,
    cLvl >= pLvl,
    cLvl <= 3,
    phase' = 1,
    eh_escaping' = escaping,
    cur_lvl' = cLvl,
    prompt_lvl' = pLvl,
    prompt_live' = true,
    marks_live' = true,
    tail_live' = true,
    cap_live' = true,
    dw_after_ran' = false,
    dw_after_saw_live' = true,
    finally_ran' = 0,
    lifo_ok' = true,
  }

  // Escaping EH + inner dynamic-wind frames: defer scope pop, unwind inner dw first!
  action beginTransactionalDwUnwind = all {
    phase == 1,
    eh_escaping,
    cur_lvl > prompt_lvl,
    phase' = 2,
    eh_escaping' = eh_escaping,
    cur_lvl' = cur_lvl,
    prompt_lvl' = prompt_lvl,
    prompt_live' = prompt_live,
    marks_live' = marks_live,
    tail_live' = tail_live,
    cap_live' = cap_live,
    dw_after_ran' = dw_after_ran,
    dw_after_saw_live' = dw_after_saw_live,
    finally_ran' = finally_ran,
    lifo_ok' = lifo_ok,
  }

  // Escaping EH + NO inner dynamic-wind frames: jump straight to commit!
  action skipDwUnwindToCommit = all {
    phase == 1,
    eh_escaping,
    cur_lvl == prompt_lvl,
    phase' = 3,
    eh_escaping' = eh_escaping,
    cur_lvl' = cur_lvl,
    prompt_lvl' = prompt_lvl,
    prompt_live' = prompt_live,
    marks_live' = marks_live,
    tail_live' = tail_live,
    cap_live' = cap_live,
    dw_after_ran' = dw_after_ran,
    dw_after_saw_live' = dw_after_saw_live,
    finally_ran' = finally_ran,
    lifo_ok' = lifo_ok,
  }

  // Continuable (non-escaping) EH returns normally: 0 dw after-thunks run, scopes restored!
  action continuableReturn = all {
    phase == 1,
    not(eh_escaping),
    phase' = 6,
    eh_escaping' = eh_escaping,
    cur_lvl' = cur_lvl,
    prompt_lvl' = prompt_lvl,
    prompt_live' = true,
    marks_live' = true,
    tail_live' = true,
    cap_live' = true,
    dw_after_ran' = false,
    dw_after_saw_live' = true,
    finally_ran' = 0,
    lifo_ok' = true,
  }

  // Execute one inner dynamic-wind after-thunk while prompt/marks/tail/cap are ALL live
  action stepInnerDwAfterOk = all {
    phase == 2,
    cur_lvl > prompt_lvl,
    val nextLvl = cur_lvl - 1
    val sawLive = prompt_live and marks_live and tail_live and cap_live
    all {
      cur_lvl' = nextLvl,
      phase' = if (nextLvl > prompt_lvl) 2 else 3,
      dw_after_ran' = true,
      dw_after_saw_live' = (dw_after_saw_live and sawLive),
      // Strict LIFO: outer with-finally must NOT have run yet!
      lifo_ok' = (lifo_ok and finally_ran == 0),
      eh_escaping' = eh_escaping,
      prompt_lvl' = prompt_lvl,
      prompt_live' = prompt_live,
      marks_live' = marks_live,
      tail_live' = tail_live,
      cap_live' = cap_live,
      finally_ran' = finally_ran,
    }
  }

  // Inner dynamic-wind after-thunk aborts cleanly to its still-live enclosing prompt!
  action stepInnerDwAfterAbortToPrompt = all {
    phase == 2,
    cur_lvl > prompt_lvl,
    prompt_live,
    phase' = 5,
    dw_after_ran' = true,
    dw_after_saw_live' = (dw_after_saw_live and prompt_live and marks_live and tail_live and cap_live),
    lifo_ok' = (lifo_ok and finally_ran == 0),
    // Abort pops prompt & runs with-finally strictly once, preserving outer tail/cap
    prompt_live' = false,
    marks_live' = false,
    finally_ran' = finally_ran + 1,
    cur_lvl' = prompt_lvl,
    eh_escaping' = eh_escaping,
    prompt_lvl' = prompt_lvl,
    tail_live' = tail_live,
    cap_live' = cap_live,
  }

  // Landing at boundary: commit scope pops, run outer with-finally, deliver to catcher!
  action commitAndDeliverToCatcher = all {
    phase == 3,
    phase' = 4,
    prompt_live' = false,
    marks_live' = false,
    tail_live' = false,
    cap_live' = false,
    finally_ran' = finally_ran + 1,
    eh_escaping' = eh_escaping,
    cur_lvl' = cur_lvl,
    prompt_lvl' = prompt_lvl,
    dw_after_ran' = dw_after_ran,
    dw_after_saw_live' = dw_after_saw_live,
    lifo_ok' = lifo_ok,
  }

  action resetIdle = all {
    phase == 4 or phase == 5 or phase == 6,
    init,
  }

  action step = any {
    nondet c = oneOf(Set(0, 1, 2, 3))
    nondet p = oneOf(Set(0, 1, 2, 3))
    nondet esc = oneOf(Set(false, true))
    startRaise(c, p, esc),
    beginTransactionalDwUnwind,
    skipDwUnwindToCommit,
    continuableReturn,
    stepInnerDwAfterOk,
    stepInnerDwAfterAbortToPrompt,
    commitAndDeliverToCatcher,
    resetIdle,
  }

  val invDwAfterSeesLiveScope = dw_after_saw_live
  val invStrictLifoOrder = lifo_ok
  val invFinallyAtMostOnce = finally_ran <= 1
  val invCleanCatcherState = (phase == 4) implies (not(prompt_live) and not(marks_live) and not(tail_live) and not(cap_live) and finally_ran == 1)
  val invContinuableNoUnwind = (phase == 6) implies (not(dw_after_ran) and prompt_live and tail_live and cap_live and finally_ran == 0)

  val allInvs = and(
    invDwAfterSeesLiveScope,
    invStrictLifoOrder,
    invFinallyAtMostOnce,
    invCleanCatcherState,
    invContinuableNoUnwind
  )

  run p3PromptDwAfterSeesLiveScopeTest = {
    init
      .then(startRaise(1, 0, true))
      .then(beginTransactionalDwUnwind)
      .then(stepInnerDwAfterOk)
      .then(commitAndDeliverToCatcher)
      .expect(allInvs and phase == 4 and dw_after_ran and dw_after_saw_live and lifo_ok)
  }

  run p3bDwAfterAbortsToEnclosingPromptTest = {
    init
      .then(startRaise(1, 0, true))
      .then(beginTransactionalDwUnwind)
      .then(stepInnerDwAfterAbortToPrompt)
      .expect(allInvs and phase == 5 and not(prompt_live) and finally_ran == 1)
  }

  run p3cDeepInnerDwStrictLifoTest = {
    init
      .then(startRaise(3, 1, true))
      .then(beginTransactionalDwUnwind)
      .then(stepInnerDwAfterOk)
      .then(stepInnerDwAfterOk)
      .then(commitAndDeliverToCatcher)
      .expect(allInvs and phase == 4 and lifo_ok and finally_ran == 1)
  }

  run continuableHandlerNoDwUnwindTest = {
    init
      .then(startRaise(2, 0, false))
      .then(continuableReturn)
      .expect(allInvs and phase == 6 and not(dw_after_ran) and prompt_live and tail_live)
  }

  run zeroDwFastCommitTest = {
    init
      .then(startRaise(1, 1, true))
      .then(skipDwUnwindToCommit)
      .then(commitAndDeliverToCatcher)
      .expect(allInvs and phase == 4 and not(dw_after_ran) and finally_ran == 1)
  }

  // LeanPoo.Quint.Loader master invariant alias (full conjunction)
  val invAll = allInvs
}
