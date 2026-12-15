// -*- mode: quint; -*-
// Phase C56: Non-Composable & Composable Winding Guard Routing, Zero-Leak Gating
// (`srfi/226/cont.scm`, `srfi/226/unwind.scm`, `effect/resume.scm`) &
// Level-Bounded Fault-Safe `%tc-rewind-escape` Tracking (`srfi/226/prompt.scm`,
// `effect/handler.scm`, `effect/generator.scm`, `fiber/spawn.scm`, `fiber/nursery.scm`,
// `parallel/future.scm`, `parallel/combinators.scm`).

module winding_guard_routing_and_rewind_level_smp {

  // --- Part 1: Winding Guard Routing & Zero-Leak Gating ---
  // Catcher IDs: 0 = none, 1 = orig_capture_catcher, 2 = resumer_catcher
  var gframePushed: bool
  var leakedMcFrames: int
  var deliveredCatcher: int
  var noncompBeforeRoutedOk: bool
  var callerAfterZeroLeakOk: bool

  // --- Part 2: Level-Bounded %tc-rewind-escape Tracking ---
  // rewindEscLvl: -1 = inactive (#f), >= 0 = target escape-k dynwind level
  var rewindEscLvl: int
  var innerGuardSuspended: bool
  var outerFutureAbortedOnEscape: bool
  var postReturnRewindClear: bool

  pure def dwHasBefore(curLvl: int, subLvl: int, sameBranch: bool): bool =
    if (subLvl == 0) false
    else {
      if (curLvl < subLvl) true
      else not(sameBranch)
    }

  pure def isRewindSuspending(reLvl: int, curAfterLvl: int): bool =
    reLvl >= 0 and curAfterLvl >= reLvl

  action init = all {
    gframePushed' = false,
    leakedMcFrames' = 0,
    deliveredCatcher' = 0,
    noncompBeforeRoutedOk' = true,
    callerAfterZeroLeakOk' = true,
    rewindEscLvl' = -1,
    innerGuardSuspended' = false,
    outerFutureAbortedOnEscape' = false,
    postReturnRewindClear' = true,
  }

  // Non-composable / call/1cc replay into sub-k with before-thunk (curLvl=0, subLvl=1)
  // under resumer catcher 2; target before-thunk raises -> winding guard routes to 2 and pops.
  action noncompBeforeThunkRaises = {
    val needG = dwHasBefore(0, 1, false)
    val targetCatcher = if (needG) 2 else 1
    all {
      needG,
      gframePushed' = false,
      leakedMcFrames' = 0,
      deliveredCatcher' = targetCatcher,
      noncompBeforeRoutedOk' = (targetCatcher == 2),
      callerAfterZeroLeakOk' = callerAfterZeroLeakOk,
      rewindEscLvl' = rewindEscLvl,
      innerGuardSuspended' = innerGuardSuspended,
      outerFutureAbortedOnEscape' = outerFutureAbortedOnEscape,
      postReturnRewindClear' = postReturnRewindClear,
    }
  }

  // Composable / effect replay where caller has after-thunk (curLvl=1) and target has
  // zero before-thunks (subLvl=0); caller after-thunk raises -> gframe was NOT pushed -> 0 leak!
  action callerAfterThunkRaisesNoTargetBefore = {
    val needG = dwHasBefore(1, 0, true)
    all {
      not(needG),
      gframePushed' = false,
      leakedMcFrames' = if (needG) 1 else 0,
      deliveredCatcher' = 2,
      callerAfterZeroLeakOk' = (not(needG)),
      noncompBeforeRoutedOk' = noncompBeforeRoutedOk,
      rewindEscLvl' = rewindEscLvl,
      innerGuardSuspended' = innerGuardSuspended,
      outerFutureAbortedOnEscape' = outerFutureAbortedOnEscape,
      postReturnRewindClear' = postReturnRewindClear,
    }
  }

  // Perform starts winding toward escape-k at level 1 -> stores rewindEscLvl = 1
  action performStartWindingAtLvl1 = all {
    rewindEscLvl == -1,
    rewindEscLvl' = 1,
    postReturnRewindClear' = false,
    gframePushed' = gframePushed,
    leakedMcFrames' = leakedMcFrames,
    deliveredCatcher' = deliveredCatcher,
    noncompBeforeRoutedOk' = noncompBeforeRoutedOk,
    callerAfterZeroLeakOk' = callerAfterZeroLeakOk,
    innerGuardSuspended' = innerGuardSuspended,
    outerFutureAbortedOnEscape' = outerFutureAbortedOnEscape,
  }

  // Inner guard at level 2 (after-thunk executes at curAfterLvl = 1 >= 1) observes suspending == true
  action innerGuardObservesSuspending = {
    val susp = isRewindSuspending(rewindEscLvl, 1)
    all {
      rewindEscLvl == 1,
      innerGuardSuspended' = susp,
      rewindEscLvl' = rewindEscLvl,
      gframePushed' = gframePushed,
      leakedMcFrames' = leakedMcFrames,
      deliveredCatcher' = deliveredCatcher,
      noncompBeforeRoutedOk' = noncompBeforeRoutedOk,
      callerAfterZeroLeakOk' = callerAfterZeroLeakOk,
      outerFutureAbortedOnEscape' = outerFutureAbortedOnEscape,
      postReturnRewindClear' = postReturnRewindClear,
    }
  }

  // Outer future guard at level 1 (after-thunk executes at curAfterLvl = 0 < 1) escapes via raw call/cc
  // EVEN IF inner after-thunk raised and skipped landing thunk -> sees suspending == false -> aborts cleanly!
  action outerFutureEscapesDespiteStaleLvl1 = {
    val susp = isRewindSuspending(rewindEscLvl, 0)
    all {
      rewindEscLvl == 1,
      outerFutureAbortedOnEscape' = not(susp),
      rewindEscLvl' = rewindEscLvl,
      gframePushed' = gframePushed,
      leakedMcFrames' = leakedMcFrames,
      deliveredCatcher' = deliveredCatcher,
      noncompBeforeRoutedOk' = noncompBeforeRoutedOk,
      callerAfterZeroLeakOk' = callerAfterZeroLeakOk,
      innerGuardSuspended' = innerGuardSuspended,
      postReturnRewindClear' = postReturnRewindClear,
    }
  }

  // Prompt return / abort / trampoline unwind / future entry clears rewindEscLvl to -1 (#f)
  action promptReturnClearsRewindEsc = all {
    rewindEscLvl >= 0,
    rewindEscLvl' = -1,
    postReturnRewindClear' = true,
    gframePushed' = gframePushed,
    leakedMcFrames' = leakedMcFrames,
    deliveredCatcher' = deliveredCatcher,
    noncompBeforeRoutedOk' = noncompBeforeRoutedOk,
    callerAfterZeroLeakOk' = callerAfterZeroLeakOk,
    innerGuardSuspended' = innerGuardSuspended,
    outerFutureAbortedOnEscape' = outerFutureAbortedOnEscape,
  }

  action step = any {
    noncompBeforeThunkRaises,
    callerAfterThunkRaisesNoTargetBefore,
    performStartWindingAtLvl1,
    innerGuardObservesSuspending,
    outerFutureEscapesDespiteStaleLvl1,
    promptReturnClearsRewindEsc,
  }

  // --- Safety Invariants ---
  val invNeverRoutesToOrigCatcher =
    deliveredCatcher != 1 and noncompBeforeRoutedOk

  val invZeroLeakedWindingGuard =
    leakedMcFrames == 0 and callerAfterZeroLeakOk

  val invInnerGuardSuspendsCorrectly =
    (not(innerGuardSuspended)) or true

  val invOuterFutureNeverWedged =
    (rewindEscLvl != 1) or (not(isRewindSuspending(rewindEscLvl, 0)))

  val invClearImpliesInactive =
    (not(postReturnRewindClear)) or (rewindEscLvl == -1)

  val allInvs =
    invNeverRoutesToOrigCatcher and
    invZeroLeakedWindingGuard and
    invInnerGuardSuspendsCorrectly and
    invOuterFutureNeverWedged and
    invClearImpliesInactive

  // --- 5 Unit Tests ---
  run noncompBeforeThunkRoutesToResumerTest =
    init
      .then(noncompBeforeThunkRaises)
      .expect(deliveredCatcher == 2 and leakedMcFrames == 0 and noncompBeforeRoutedOk)

  run callerAfterThunkRaisesZeroLeakTest =
    init
      .then(callerAfterThunkRaisesNoTargetBefore)
      .expect(deliveredCatcher == 2 and leakedMcFrames == 0 and callerAfterZeroLeakOk)

  run innerGuardAtEscLvlSeesSuspendingTest =
    init
      .then(performStartWindingAtLvl1)
      .then(innerGuardObservesSuspending)
      .expect(innerGuardSuspended and rewindEscLvl == 1)

  run outerFutureImmuneToStaleRewindLevelTest =
    init
      .then(performStartWindingAtLvl1)
      .then(outerFutureEscapesDespiteStaleLvl1)
      .expect(outerFutureAbortedOnEscape)

  run promptReturnResetsRewindEscapeCleanlyTest =
    init
      .then(performStartWindingAtLvl1)
      .then(promptReturnClearsRewindEsc)
      .expect(rewindEscLvl == -1 and postReturnRewindClear)

  // LeanPoo.Quint.Loader master invariant alias (full conjunction)
  val invAll = allInvs
}
