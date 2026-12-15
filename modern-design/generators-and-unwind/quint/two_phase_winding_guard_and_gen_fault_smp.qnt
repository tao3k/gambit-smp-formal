// Phase C57: Two-Phase Split Winding Guard (`%mc-graft-with-winding-guard!`)
// & Fault-Safe Generator State Machine (`srfi/226/unwind.scm`, `srfi/226/cont.scm`,
// `effect/resume.scm`, `effect/generator.scm`).
//
// Proves:
// 1. Phase 1 (caller after-thunks cur_dw -> lca) executes BEFORE `gframe` is
//    pushed onto `st.mc`, so bare caller after-thunk exceptions leak 0 frames
//    even when target `sub_dw` has pending before-thunks (`G4`/`G5`).
// 2. Phase 1 protects generator resumptions with a suspending-aware abort guard
//    so any non-suspending caller after-thunk exception/escape transitions `gen`
//    cleanly to DONE (0 permanent RUNNING wedges, `G1c`/`G3`) while preserving
//    suspending outer effects during caller after-thunks.
// 3. Boundary (at `lca`) installs `gframe` (carrying `(or eh-scope 'replay)` and
//    optional `unwind-hook`) iff `sub_lvl > lca_lvl` (target has >= 1 before-thunk).
// 4. Phase 2 (target before-thunks lca -> sub_dw) always has `gframe` on `st.mc`
//    regardless of whether caller had a bare dynamic-wind (`G1a`/`G1d`), routing
//    every target before-thunk exception strictly to RESUMER_CATCHER (never
//    CALLER1_TIMETRAVEL) and transitioning `gen` cleanly to DONE with 0 leaked frames.

module two_phase_winding_guard_and_gen_fault_smp {
  // Phase enum:
  // 0 = IDLE, 1 = PHASE1_UNWIND_CALLER, 2 = PHASE2_WIND_TARGET,
  // 3 = LANDED, 4 = ABORTED_CALLER, 5 = ABORTED_TARGET
  // Generator state enum:
  // 0 = SUSPENDED, 1 = RUNNING, 2 = DONE
  // Routing enum:
  // 0 = NONE, 1 = RESUMER_CATCHER, 2 = CALLER1_TIMETRAVEL

  var phase: int
  var cur_lvl: int
  var lca_lvl: int
  var sub_lvl: int
  var caller_bare_eh: bool
  var is_generator: bool
  var gen_state: int
  var gframe_on_mc: bool
  var mc_leaked: int
  var routed_to: int
  var suspending: bool

  action init = all {
    phase' = 0,
    cur_lvl' = 0,
    lca_lvl' = 0,
    sub_lvl' = 0,
    caller_bare_eh' = false,
    is_generator' = false,
    gen_state' = 0,
    gframe_on_mc' = false,
    mc_leaked' = 0,
    routed_to' = 0,
    suspending' = false,
  }

  action startWinding(cLvl: int, lLvl: int, sLvl: int, bareEh: bool, isGen: bool): bool = all {
    phase == 0,
    lLvl >= 0,
    cLvl >= lLvl,
    sLvl >= lLvl,
    cLvl <= 3,
    sLvl <= 3,
    phase' = if (cLvl > lLvl) 1 else (if (sLvl > lLvl) 2 else 3),
    cur_lvl' = cLvl,
    lca_lvl' = lLvl,
    sub_lvl' = sLvl,
    caller_bare_eh' = bareEh,
    is_generator' = isGen,
    gen_state' = if (isGen) 1 else 0,
    // gframe is ONLY pushed when entering Phase 2 (cLvl == lLvl and sLvl > lLvl)
    gframe_on_mc' = (cLvl == lLvl and sLvl > lLvl),
    mc_leaked' = 0,
    routed_to' = 0,
    suspending' = false,
  }

  // Phase 1: one caller after-thunk completes normally
  action phase1StepOk = all {
    phase == 1,
    not(suspending),
    cur_lvl > lca_lvl,
    val nextCur = cur_lvl - 1
    all {
      cur_lvl' = nextCur,
      // Reaching lca transitions to Phase 2 (pushing gframe iff sub_lvl > lca_lvl) or LANDED
      phase' = if (nextCur > lca_lvl) 1 else (if (sub_lvl > lca_lvl) 2 else 3),
      gframe_on_mc' = (nextCur == lca_lvl and sub_lvl > lca_lvl),
      lca_lvl' = lca_lvl,
      sub_lvl' = sub_lvl,
      caller_bare_eh' = caller_bare_eh,
      is_generator' = is_generator,
      gen_state' = gen_state,
      mc_leaked' = mc_leaked,
      routed_to' = routed_to,
      suspending' = false,
    }
  }

  // Phase 1: caller after-thunk performs an outer suspending effect
  action phase1SuspendStart = all {
    phase == 1,
    not(suspending),
    suspending' = true,
    // Suspending check suppresses on-caller-abort -> gen stays RUNNING
    gen_state' = gen_state,
    phase' = phase,
    cur_lvl' = cur_lvl,
    lca_lvl' = lca_lvl,
    sub_lvl' = sub_lvl,
    caller_bare_eh' = caller_bare_eh,
    is_generator' = is_generator,
    gframe_on_mc' = gframe_on_mc,
    mc_leaked' = mc_leaked,
    routed_to' = routed_to,
  }

  // Phase 1: outer suspending effect resumes back into caller after-thunk
  action phase1SuspendResume = all {
    phase == 1,
    suspending,
    suspending' = false,
    phase' = phase,
    cur_lvl' = cur_lvl,
    lca_lvl' = lca_lvl,
    sub_lvl' = sub_lvl,
    caller_bare_eh' = caller_bare_eh,
    is_generator' = is_generator,
    gen_state' = gen_state,
    gframe_on_mc' = gframe_on_mc,
    mc_leaked' = mc_leaked,
    routed_to' = routed_to,
  }

  // Phase 1: caller after-thunk raises (under either bare catcher or trampoline)
  action phase1CallerAfterRaise = all {
    phase == 1,
    not(suspending),
    phase' = 4,
    routed_to' = 1, // caught by caller's active exception handler
    // Because gframe_on_mc == false in Phase 1, bare catcher leaks 0 frames!
    mc_leaked' = if (gframe_on_mc and caller_bare_eh) 1 else 0,
    gframe_on_mc' = false,
    // Phase 1 on-caller-abort transitions generator cleanly to DONE (2)
    gen_state' = if (is_generator) 2 else gen_state,
    cur_lvl' = cur_lvl,
    lca_lvl' = lca_lvl,
    sub_lvl' = sub_lvl,
    caller_bare_eh' = caller_bare_eh,
    is_generator' = is_generator,
    suspending' = false,
  }

  // Phase 2: one target before-thunk completes normally
  action phase2StepOk = all {
    phase == 2,
    cur_lvl < sub_lvl,
    val nextCur = cur_lvl + 1
    all {
      cur_lvl' = nextCur,
      phase' = if (nextCur < sub_lvl) 2 else 3,
      // Landing pops gframe cleanly
      gframe_on_mc' = (nextCur < sub_lvl),
      lca_lvl' = lca_lvl,
      sub_lvl' = sub_lvl,
      caller_bare_eh' = caller_bare_eh,
      is_generator' = is_generator,
      gen_state' = gen_state,
      mc_leaked' = mc_leaked,
      routed_to' = routed_to,
      suspending' = false,
    }
  }

  // Phase 2: target before-thunk raises -> gframe on st.mc routes to RESUMER_CATCHER
  // and unwind-hook transitions generator cleanly to DONE with 0 leaked frames.
  action phase2TargetBeforeRaise = all {
    phase == 2,
    phase' = 5,
    routed_to' = if (gframe_on_mc) 1 else 2,
    gframe_on_mc' = false,
    mc_leaked' = 0,
    gen_state' = if (is_generator and gframe_on_mc) 2 else gen_state,
    cur_lvl' = cur_lvl,
    lca_lvl' = lca_lvl,
    sub_lvl' = sub_lvl,
    caller_bare_eh' = caller_bare_eh,
    is_generator' = is_generator,
    suspending' = false,
  }

  action resetIdle = all {
    phase == 3 or phase == 4 or phase == 5,
    init,
  }

  action step = any {
    nondet c = oneOf(Set(0, 1, 2, 3))
    nondet l = oneOf(Set(0, 1, 2, 3))
    nondet s = oneOf(Set(0, 1, 2, 3))
    nondet b = oneOf(Set(false, true))
    nondet g = oneOf(Set(false, true))
    startWinding(c, l, s, b, g),
    phase1StepOk,
    phase1SuspendStart,
    phase1SuspendResume,
    phase1CallerAfterRaise,
    phase2StepOk,
    phase2TargetBeforeRaise,
    resetIdle,
  }

  val invNoGframeDuringPhase1 = (phase == 1) implies not(gframe_on_mc)
  val invGframeDuringPhase2 = (phase == 2) implies gframe_on_mc
  val invZeroLeakTerminal = (phase == 3 or phase == 4 or phase == 5) implies (not(gframe_on_mc) and mc_leaked == 0)
  val invNoTimeTravel = routed_to != 2
  val invNoGenWedgeOnAbort = ((phase == 4 or phase == 5) and is_generator) implies (gen_state == 2)
  val invSuspendPreservesGen = (suspending and is_generator) implies (gen_state == 1)

  val allInvs = and(
    invNoGframeDuringPhase1,
    invGframeDuringPhase2,
    invZeroLeakTerminal,
    invNoTimeTravel,
    invNoGenWedgeOnAbort,
    invSuspendPreservesGen
  )

  run g1aTargetBeforeRaiseFromBareDwTest = {
    init
      .then(startWinding(1, 0, 1, true, true))
      .then(phase1StepOk)
      .then(phase2TargetBeforeRaise)
      .expect(allInvs and routed_to == 1 and gen_state == 2 and mc_leaked == 0)
  }

  run g1cCallerAfterRaiseBareGenTest = {
    init
      .then(startWinding(1, 0, 0, true, true))
      .then(phase1CallerAfterRaise)
      .expect(allInvs and routed_to == 1 and gen_state == 2 and mc_leaked == 0)
  }

  run g4TwoSidedBareCallerAfterZeroLeakTest = {
    init
      .then(startWinding(1, 0, 1, true, false))
      .then(phase1CallerAfterRaise)
      .expect(allInvs and mc_leaked == 0 and not(gframe_on_mc))
  }

  run suspendingEffectDuringCallerAfterTest = {
    init
      .then(startWinding(1, 0, 1, true, true))
      .then(phase1SuspendStart)
      .expect(allInvs and gen_state == 1)
      .then(phase1SuspendResume)
      .then(phase1StepOk)
      .then(phase2StepOk)
      .expect(allInvs and phase == 3 and gen_state == 1 and not(gframe_on_mc))
  }

  run deepSiblingNormalLandingTest = {
    init
      .then(startWinding(2, 0, 2, true, true))
      .then(phase1StepOk)
      .then(phase1StepOk)
      .expect(allInvs and phase == 2 and gframe_on_mc)
      .then(phase2StepOk)
      .then(phase2StepOk)
      .expect(allInvs and phase == 3 and not(gframe_on_mc) and mc_leaked == 0)
  }

  // LeanPoo.Quint.Loader master invariant alias (full conjunction)
  val invAll = allInvs
}
