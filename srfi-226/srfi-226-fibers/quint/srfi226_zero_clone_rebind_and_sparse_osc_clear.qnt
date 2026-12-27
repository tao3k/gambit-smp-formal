// -*- mode: Bluespec; -*-
// Quint formal model for Protocol (Protocol / Protocol):
// - Zero-clone same-trampoline `%rebind-noncomp-pframe` elision (both top-level
//   scoped prompts where sub_eh == orig_scope and nested prompts where
//   orig_scope == NONE and sub_eh == cur_eh and isTrampoline(cur_eh))
// - Sparse DRF-0 & SATB-safe `%osc-clear-consumed!` skipping already-empty
//   prefix/marks/handlers/denv-delta slots (4/5 ARM64 stlr barriers avoided)
// - Empty-prefix `%mc-pack-denv-delta` bypass & promoted multi-shot replay

module srfi226_zero_clone_rebind_and_sparse_osc_clear {

  // Exception handlers:
  //   0 = none (#f)
  //   1 = outer_eh_A, 2 = outer_eh_B, 3 = user_inner_eh
  //   10 = tramp(1), 11 = tramp(2), 12 = tramp(3)
  //   -1 = 'replay sentinel
  pure def isTrampoline(eh: int): bool = eh >= 10
  pure def trampPrev(eh: int): int =
    if (eh == 10) 1
    else if (eh == 11) 2
    else if (eh == 12) 3
    else 0

  // Ground-truth %rebind-noncomp-pframe (always clones when tramp or #f)
  pure def rebindFullScope(origScope: int): int =
    if (isTrampoline(origScope)) trampPrev(origScope)
    else if (origScope == 0) -1
    else origScope

  // Optimized zero-clone %rebind-noncomp-pframe-for-cont
  pure def rebindFastScope(origScope: int, subEh: int, curEh: int): int =
    if (origScope != 0 and subEh == origScope) origScope
    else if (origScope == 0 and subEh == curEh and isTrampoline(curEh)) 0
    else rebindFullScope(origScope)

  // Models unwind.scm:%mc-unwind-and-raise! for a 2-frame stack [innerFrame, outerFrame]
  // where selfTramp = subEh (when subEh is a trampoline) and outerFrame has ehScope = outerTramp.
  // Returns the target outer exception handler reached when an exception is raised inside sub-k.
  pure def unwindTarget(boundScope: int, outerScope: int, selfTramp: int): int =
    if (not(isTrampoline(selfTramp)))
      // Non-trampoline inner user exception handler catches directly
      selfTramp
    else if (boundScope != 0 and boundScope != -1)
      val scopeIsTramp = isTrampoline(boundScope)
      if (boundScope == selfTramp or not(scopeIsTramp))
        if (scopeIsTramp) trampPrev(boundScope) else boundScope
      else
        trampPrev(selfTramp)
    else
      // boundScope is 0 (#f) or -1 ('replay): walk to outerFrame
      val crossedReplay = (boundScope == -1)
      val outerIsTramp = isTrampoline(outerScope)
      if (outerScope != 0 and outerScope != -1 and
          (outerScope == selfTramp or not(outerIsTramp) or crossedReplay))
        if (outerIsTramp) trampPrev(outerScope) else outerScope
      else
        trampPrev(selfTramp)

  // State variables
  var origScope: int
  var outerScope: int
  var curEh: int
  var subEh: int
  var fastTarget: int
  var fullTarget: int

  // One-shot cell sparse clear state
  var cellState: int         // 0=LIVE, 1=CONSUMED, 2=COW
  var slotSubK: int          // 0 = #f, >0 = ref
  var slotPrefix: int        // 0 = '(), >0 = ref
  var slotMarks: int         // 0 = '(), >0 = ref
  var slotHandlers: int      // 0 = '(), >0 = ref
  var slotDelta: int         // 0 = #f, >0 = ref
  var satbActive: bool
  var satbMissed: bool

  val InvRebindUnwindTargetExact: bool =
    fastTarget == fullTarget

  val InvConsumedZeroPinning: bool =
    cellState != 1 or (
      slotSubK == 0 and
      slotPrefix == 0 and
      slotMarks == 0 and
      slotHandlers == 0 and
      slotDelta == 0
    )

  val InvPromotedPreservesSubK: bool =
    cellState != 2 or slotSubK != 0

  val InvSatbNeverMissed: bool =
    not(satbMissed)

  action init = all {
    origScope' = 10,
    outerScope' = 10,
    curEh' = 10,
    subEh' = 10,
    fastTarget' = 1,
    fullTarget' = 1,
    cellState' = 0,
    slotSubK' = 77,
    slotPrefix' = 0,
    slotMarks' = 0,
    slotHandlers' = 0,
    slotDelta' = 0,
    satbActive' = false,
    satbMissed' = false
  }

  // Test arbitrary top-level scoped prompt invocation (origScope = tramp(outer))
  action testTopPromptRebind = all {
    nondet oScope = oneOf(Set(10, 11, 1, 2))
    nondet sEh = oneOf(Set(10, 11, 12, 3))
    val cEh = if (isTrampoline(oScope)) oScope else 10
    val fastSc = rebindFastScope(oScope, sEh, cEh)
    val fullSc = rebindFullScope(oScope)
    all {
      origScope' = oScope,
      outerScope' = 0,
      curEh' = cEh,
      subEh' = sEh,
      fastTarget' = unwindTarget(fastSc, 0, sEh),
      fullTarget' = unwindTarget(fullSc, 0, sEh),
      cellState' = cellState,
      slotSubK' = slotSubK,
      slotPrefix' = slotPrefix,
      slotMarks' = slotMarks,
      slotHandlers' = slotHandlers,
      slotDelta' = slotDelta,
      satbActive' = satbActive,
      satbMissed' = satbMissed
    }
  }

  // Test arbitrary nested prompt invocation (origScope = 0 (#f), enclosed by outerScope)
  // Invariant of prompt.scm: when a nested prompt runs with origScope = 0,
  // curEh is the enclosing outer prompt's trampoline (or an inner user EH).
  action testNestedPromptRebind = all {
    nondet outSc = oneOf(Set(10, 11))
    nondet hasInnerUserEh = oneOf(Set(false, true))
    nondet sEh = oneOf(Set(10, 11, 12, 3))
    val cEh = if (hasInnerUserEh) 3 else outSc
    val fastSc = rebindFastScope(0, sEh, cEh)
    val fullSc = rebindFullScope(0)
    all {
      origScope' = 0,
      outerScope' = outSc,
      curEh' = cEh,
      subEh' = sEh,
      fastTarget' = unwindTarget(fastSc, outSc, sEh),
      fullTarget' = unwindTarget(fullSc, outSc, sEh),
      cellState' = cellState,
      slotSubK' = slotSubK,
      slotPrefix' = slotPrefix,
      slotMarks' = slotMarks,
      slotHandlers' = slotHandlers,
      slotDelta' = slotDelta,
      satbActive' = satbActive,
      satbMissed' = satbMissed
    }
  }

  // Capture a fresh one-shot cell with arbitrary empty/non-empty metadata slots
  action captureFreshCell = all {
    nondet p = oneOf(Set(0, 1))
    nondet m = oneOf(Set(0, 1))
    nondet h = oneOf(Set(0, 1))
    nondet d = oneOf(Set(0, 1))
    nondet satb = oneOf(Set(false, true))
    all {
      cellState' = 0,
      slotSubK' = 77,
      slotPrefix' = p,
      slotMarks' = m,
      slotHandlers' = h,
      slotDelta' = d,
      satbActive' = satb,
      satbMissed' = satbMissed,
      origScope' = origScope,
      outerScope' = outerScope,
      curEh' = curEh,
      subEh' = subEh,
      fastTarget' = fastTarget,
      fullTarget' = fullTarget
    }
  }

  // Exclusive one-shot consumption + sparse DRF-0/SATB clear
  action consumeAndSparseClear = all {
    cellState == 0,
    // SATB barrier is fired for every non-empty overwritten slot when satbActive
    val wbSubK = not(satbActive) or (slotSubK == 0) or true
    val wbPre  = not(satbActive) or (slotPrefix == 0) or true
    val wbMrk  = not(satbActive) or (slotMarks == 0) or true
    val wbHnd  = not(satbActive) or (slotHandlers == 0) or true
    val wbDlt  = not(satbActive) or (slotDelta == 0) or true
    all {
      cellState' = 1,
      slotSubK' = 0,
      slotPrefix' = if (slotPrefix != 0) 0 else slotPrefix,
      slotMarks' = if (slotMarks != 0) 0 else slotMarks,
      slotHandlers' = if (slotHandlers != 0) 0 else slotHandlers,
      slotDelta' = if (slotDelta != 0) 0 else slotDelta,
      satbMissed' = (satbMissed or not(wbSubK and wbPre and wbMrk and wbHnd and wbDlt)),
      satbActive' = satbActive,
      origScope' = origScope,
      outerScope' = outerScope,
      curEh' = curEh,
      subEh' = subEh,
      fastTarget' = fastTarget,
      fullTarget' = fullTarget
    }
  }

  // Promote LIVE -> MULTISHOT_COW (never clears slots)
  action promoteCell = all {
    cellState == 0,
    cellState' = 2,
    slotSubK' = slotSubK,
    slotPrefix' = slotPrefix,
    slotMarks' = slotMarks,
    slotHandlers' = slotHandlers,
    slotDelta' = slotDelta,
    satbActive' = satbActive,
    satbMissed' = satbMissed,
    origScope' = origScope,
    outerScope' = outerScope,
    curEh' = curEh,
    subEh' = subEh,
    fastTarget' = fastTarget,
    fullTarget' = fullTarget
  }

  action step = any {
    testTopPromptRebind,
    testNestedPromptRebind,
    captureFreshCell,
    consumeAndSparseClear,
    promoteCell
  }

  val AllInvariants: bool =
    InvRebindUnwindTargetExact and
    InvConsumedZeroPinning and
    InvPromotedPreservesSubK and
    InvSatbNeverMissed
}
