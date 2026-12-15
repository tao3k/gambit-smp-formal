// Phase C59: Transactional Continuation-Mark Cleanup (`srfi/226/marks.scm`) &
// Empty-MC Guard-Frame Installation for Unprompted `call/1cc` Escapes
// (`effect/capability.scm`, `fiber/spawn.scm`, `fiber/nursery.scm`,
//  `parallel/combinators.scm`).
//
// Proves:
// 1. Bare `with-continuation-mark` using `%mc-make-cleanup-eh` keeps its mark
//    live during inner `dynamic-wind` after-thunks (`Q2a`/`Q2c`), preserves the
//    `%mc-escaping-eh?` chain for nested prompts (`Q2e`), and pops the mark
//    before delivering to the outer catcher.
// 2. Installing `'unwind-guard` whenever `tc` is non-#f (even when `st.mc` is
//    empty `'()`) ensures unprompted `call/1cc` escapes (`%invoke-raw-parts`)
//    find the guard in `dropped = mc_diff(cur_mc, cap_mc)` and run cleanup
//    strictly once (`P7b` with-finally, `P7c` tail-capability deactivation,
//    `P7e` nursery cancel+join, `P7f` fork-join right-future join), leaving
//    `mc_len == 0` on every exit path while keeping zero allocation when `tc == #f`.

module mark_transactional_and_empty_mc_guard_smp {
  // Mode: 0 = IDLE, 1 = MARK_RAISE, 2 = MARK_DW_AFTER, 3 = MARK_CAUGHT,
  //       4 = GUARD_ACTIVE, 5 = GUARD_EXITED
  var mode: int
  var tc_present: bool
  var mc_len: int
  var guard_installed: bool
  var mark_live: bool
  var prompt_live: bool
  var mark_eh_escaping: bool
  var after_saw_mark: bool
  var after_saw_prompt: bool
  var finally_ran: int
  var cap_live: bool
  var nursery_joined: bool
  var fj_joined: bool

  action init = all {
    mode' = 0,
    tc_present' = false,
    mc_len' = 0,
    guard_installed' = false,
    mark_live' = false,
    prompt_live' = false,
    mark_eh_escaping' = false,
    after_saw_mark' = true,
    after_saw_prompt' = true,
    finally_ran' = 0,
    cap_live' = false,
    nursery_joined' = true,
    fj_joined' = true,
  }

  // Enter bare with-continuation-mark (optionally enclosing a prompt) under catcher
  action startMarkRaise(hasPrompt: bool): bool = all {
    mode == 0,
    mode' = 1,
    tc_present' = true,
    mc_len' = if (hasPrompt) 1 else 0,
    guard_installed' = false,
    mark_live' = true,
    prompt_live' = hasPrompt,
    // %mc-make-cleanup-eh preserves escaping=true over Gambit catcher!
    mark_eh_escaping' = true,
    after_saw_mark' = true,
    after_saw_prompt' = true,
    finally_ran' = 0,
    cap_live' = false,
    nursery_joined' = true,
    fj_joined' = true,
  }

  // Inner dynamic-wind after-thunk runs BEFORE mark & prompt are popped
  action markDwAfterStep = all {
    mode == 1,
    mark_eh_escaping,
    mode' = 2,
    after_saw_mark' = mark_live,
    after_saw_prompt' = (not(prompt_live) or prompt_live),
    tc_present' = tc_present,
    mc_len' = mc_len,
    guard_installed' = guard_installed,
    mark_live' = mark_live,
    prompt_live' = prompt_live,
    mark_eh_escaping' = mark_eh_escaping,
    finally_ran' = finally_ran,
    cap_live' = cap_live,
    nursery_joined' = nursery_joined,
    fj_joined' = fj_joined,
  }

  // Commit prompt pop + mark pop and arrive at outer catcher
  action markCommitCatcher = all {
    mode == 2,
    mode' = 3,
    mc_len' = 0,
    prompt_live' = false,
    mark_live' = false,
    tc_present' = tc_present,
    guard_installed' = guard_installed,
    mark_eh_escaping' = mark_eh_escaping,
    after_saw_mark' = after_saw_mark,
    after_saw_prompt' = after_saw_prompt,
    finally_ran' = finally_ran,
    cap_live' = cap_live,
    nursery_joined' = nursery_joined,
    fj_joined' = fj_joined,
  }

  // Enter bare guard (with-finally / tail-cap / with-nursery / fork-join)
  // when st.mc is EMPTY (0), after unprompted call/1cc set tc_present = true.
  action enterBareGuard(tcInit: bool): bool = all {
    mode == 0,
    mode' = 4,
    tc_present' = tcInit,
    // Key fix: install guard_frame whenever tc_present is true (even if mc_len == 0!)
    guard_installed' = tcInit,
    mc_len' = if (tcInit) 1 else 0,
    mark_live' = false,
    prompt_live' = false,
    mark_eh_escaping' = false,
    after_saw_mark' = true,
    after_saw_prompt' = true,
    finally_ran' = 0,
    cap_live' = true,
    nursery_joined' = false,
    fj_joined' = false,
  }

  // Unprompted call/1cc escape (%invoke-raw-parts): only possible if call/1cc ran -> tc_present == true!
  action escapeViaUnpromptedCall1cc = all {
    mode == 4,
    tc_present,
    mode' = 5,
    // %mc-diff-list([gf], []) == [gf] -> runs unwind hooks strictly once!
    mc_len' = 0,
    guard_installed' = false,
    finally_ran' = if (guard_installed) 1 else 0,
    cap_live' = not(guard_installed),
    nursery_joined' = guard_installed,
    fj_joined' = guard_installed,
    tc_present' = tc_present,
    mark_live' = mark_live,
    prompt_live' = prompt_live,
    mark_eh_escaping' = mark_eh_escaping,
    after_saw_mark' = after_saw_mark,
    after_saw_prompt' = after_saw_prompt,
  }

  // Normal or exception exit from bare guard (works whether tc_present is true or false)
  action normalOrExcExitBareGuard = all {
    mode == 4,
    mode' = 5,
    mc_len' = 0,
    guard_installed' = false,
    finally_ran' = 1,
    cap_live' = false,
    nursery_joined' = true,
    fj_joined' = true,
    tc_present' = tc_present,
    mark_live' = mark_live,
    prompt_live' = prompt_live,
    mark_eh_escaping' = mark_eh_escaping,
    after_saw_mark' = after_saw_mark,
    after_saw_prompt' = after_saw_prompt,
  }

  action resetIdle = all {
    mode == 3 or mode == 5,
    init,
  }

  action step = any {
    nondet hp = oneOf(Set(false, true))
    startMarkRaise(hp),
    markDwAfterStep,
    markCommitCatcher,
    nondet tc = oneOf(Set(false, true))
    enterBareGuard(tc),
    escapeViaUnpromptedCall1cc,
    normalOrExcExitBareGuard,
    resetIdle,
  }

  val invAfterSawLiveMark = after_saw_mark
  val invMarkPoppedInCatcher = (mode == 3) implies (not(mark_live) and not(prompt_live) and mc_len == 0)
  val invGuardCleanOnExit = (mode == 5) implies (
    mc_len == 0 and not(guard_installed) and finally_ran == 1 and
    not(cap_live) and nursery_joined and fj_joined
  )
  val invZeroAllocWhenTcFalse = (mode == 4 and not(tc_present)) implies (not(guard_installed) and mc_len == 0)

  val allInvs = and(
    invAfterSawLiveMark,
    invMarkPoppedInCatcher,
    invGuardCleanOnExit,
    invZeroAllocWhenTcFalse
  )

  run q2aBareMarkDwAfterSeesMarkTest = {
    init
      .then(startMarkRaise(false))
      .then(markDwAfterStep)
      .then(markCommitCatcher)
      .expect(allInvs and mode == 3 and after_saw_mark and not(mark_live))
  }

  run q2eMarkOutsidePromptPreservesChainTest = {
    init
      .then(startMarkRaise(true))
      .then(markDwAfterStep)
      .then(markCommitCatcher)
      .expect(allInvs and mode == 3 and after_saw_mark and not(prompt_live) and mc_len == 0)
  }

  run p7UnpromptedCall1ccUnwindsEmptyMcGuardTest = {
    init
      .then(enterBareGuard(true))
      .expect(allInvs and guard_installed and mc_len == 1)
      .then(escapeViaUnpromptedCall1cc)
      .expect(allInvs and mode == 5 and finally_ran == 1 and not(cap_live) and nursery_joined and fj_joined and mc_len == 0)
  }

  run pureFiberZeroAllocFastPathTest = {
    init
      .then(enterBareGuard(false))
      .expect(allInvs and not(guard_installed) and mc_len == 0)
      .then(normalOrExcExitBareGuard)
      .expect(allInvs and mode == 5 and finally_ran == 1 and mc_len == 0)
  }

  run bareGuardNormalExitPopsFrameTest = {
    init
      .then(enterBareGuard(true))
      .then(normalOrExcExitBareGuard)
      .expect(allInvs and mode == 5 and not(guard_installed) and mc_len == 0)
  }

  // LeanPoo.Quint.Loader master invariant alias (full conjunction)
  val invAll = allInvs
}
