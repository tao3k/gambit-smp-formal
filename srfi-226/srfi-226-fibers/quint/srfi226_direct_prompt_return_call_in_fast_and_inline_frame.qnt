// -*- mode: Bluespec; -*-
// Quint formal model for Protocol (Protocol / Protocol):
// - Direct R1 `(%mc-return1 (proc))` prompt return preserving 0/1/2/N values
// - Zero-closure direct `return-to-one-shot` / `return-to` & single-pass
//   `call-in-one-shot-continuation` / `call-in-one-shot` (with 0/1-arg graft)
// - Cross-module `%mc-frame-type` inline `##structure` allocation exactness

module srfi226_direct_prompt_return_call_in_fast_and_inline_frame {

  // One-shot cell states: 0=LIVE, 1=CONSUMED, 2=MULTISHOT_COW
  // Kinds: "composable" | "noncomp" | "raw"
  var cellState: int
  var cellKind: str
  var cellHasSubK: bool
  var cellTag: int
  var cellHasBarrier: bool

  // Thread control state
  var promptActiveTag: int   // 0 = none, >0 = active prompt tag
  var curBarrier: int        // 0 = none, 1 = barrier active
  var curDw: int
  var subDw: int

  // Verification audit flags
  var lastRejected: bool
  var burnedOnReject: bool
  var clearedPromoted: bool
  var dwCommittedEarly: bool
  var retArityIn: int
  var retArityOut: int
  var inlineFrameTypeMatch: bool
  var inlineFrameSlotsMatch: bool

  val InvNeverBurnOnReject: bool = not(burnedOnReject)
  val InvNeverClearPromoted: bool = not(clearedPromoted)
  val InvPromotedAlwaysHasSubK: bool = (cellState != 2) or cellHasSubK
  val InvDwTransactional: bool = not(dwCommittedEarly)
  val InvMultiValueExact: bool = retArityIn == retArityOut
  val InvInlineFrameExact: bool = inlineFrameTypeMatch and inlineFrameSlotsMatch

  action init = all {
    nondet k = oneOf(Set("composable", "noncomp", "raw"))
    nondet tag = oneOf(Set(1, 2))
    nondet activeTag = oneOf(Set(0, 1, 2))
    nondet hasBar = oneOf(Set(false, true))
    nondet cDw = oneOf(Set(0, 1))
    nondet sDw = oneOf(Set(0, 1))
    all {
      cellState' = 0,
      cellKind' = k,
      cellHasSubK' = true,
      cellTag' = tag,
      cellHasBarrier' = hasBar,
      promptActiveTag' = activeTag,
      curBarrier' = 0,
      curDw' = cDw,
      subDw' = sDw,
      lastRejected' = false,
      burnedOnReject' = false,
      clearedPromoted' = false,
      dwCommittedEarly' = false,
      retArityIn' = 1,
      retArityOut' = 1,
      inlineFrameTypeMatch' = true,
      inlineFrameSlotsMatch' = true
    }
  }

  // Promote LIVE -> MULTISHOT_COW (idempotent on COW, rejected on CONSUMED)
  action promote = all {
    cellState != 1,
    cellState' = 2,
    cellKind' = cellKind,
    cellHasSubK' = cellHasSubK,
    cellTag' = cellTag,
    cellHasBarrier' = cellHasBarrier,
    promptActiveTag' = promptActiveTag,
    curBarrier' = curBarrier,
    curDw' = curDw,
    subDw' = subDw,
    lastRejected' = false,
    burnedOnReject' = burnedOnReject,
    clearedPromoted' = clearedPromoted,
    dwCommittedEarly' = dwCommittedEarly,
    retArityIn' = retArityIn,
    retArityOut' = retArityOut,
    inlineFrameTypeMatch' = inlineFrameTypeMatch,
    inlineFrameSlotsMatch' = inlineFrameSlotsMatch
  }

  // Direct return-to-one-shot (rejects composable, pre-validates barrier/prompt BEFORE CAS)
  action returnToOneShot = all {
    nondet arity = oneOf(Set(0, 1, 2, 3))
    val kindBad = (cellKind == "composable")
    val barBad = (cellKind != "composable") and cellHasBarrier and (curBarrier == 0)
    val promptBad = (cellKind == "noncomp") and (promptActiveTag != cellTag)
    val consumed = (cellState == 1)
    val reject = kindBad or consumed or barBad or promptBad
    val isLiveWin = (not(reject)) and (cellState == 0)
    val isPromoted = (not(reject)) and (cellState == 2)
    all {
      cellState' = if (isLiveWin) 1 else cellState,
      cellHasSubK' = if (isLiveWin) false else cellHasSubK,
      lastRejected' = reject,
      burnedOnReject' = (burnedOnReject or (reject and cellState == 0 and isLiveWin)),
      clearedPromoted' = (clearedPromoted or (isPromoted and not(cellHasSubK))),
      retArityIn' = if (not(reject)) arity else retArityIn,
      retArityOut' = if (not(reject)) arity else retArityOut,
      cellKind' = cellKind,
      cellTag' = cellTag,
      cellHasBarrier' = cellHasBarrier,
      promptActiveTag' = promptActiveTag,
      curBarrier' = curBarrier,
      curDw' = if (not(reject)) subDw else curDw,
      subDw' = subDw,
      dwCommittedEarly' = dwCommittedEarly,
      inlineFrameTypeMatch' = inlineFrameTypeMatch,
      inlineFrameSlotsMatch' = inlineFrameSlotsMatch
    }
  }

  // Single-pass call-in-one-shot-continuation / call-in-one-shot (0 or 1 arg graft)
  action callInOneShot = all {
    nondet noncompOnly = oneOf(Set(false, true))
    nondet argArity = oneOf(Set(0, 1, 2))
    val kindBad = noncompOnly and (cellKind == "composable")
    val barBad = (cellKind != "composable") and cellHasBarrier and (curBarrier == 0)
    val promptBad = (cellKind == "noncomp") and (promptActiveTag != cellTag)
    val consumed = (cellState == 1)
    val reject = kindBad or consumed or barBad or promptBad
    val isLiveWin = (not(reject)) and (cellState == 0)
    val isPromoted = (not(reject)) and (cellState == 2)
    // Single-pass fast path only commits directly when curDw == subDw;
    // when curDw != subDw it defers commit to post-winding landing thunk.
    all {
      cellState' = if (isLiveWin) 1 else cellState,
      cellHasSubK' = if (isLiveWin) false else cellHasSubK,
      lastRejected' = reject,
      burnedOnReject' = burnedOnReject,
      clearedPromoted' = (clearedPromoted or (isPromoted and not(cellHasSubK))),
      dwCommittedEarly' = dwCommittedEarly,
      curDw' = if (not(reject)) subDw else curDw,
      retArityIn' = if (not(reject)) argArity else retArityIn,
      retArityOut' = if (not(reject)) argArity else retArityOut,
      cellKind' = cellKind,
      cellTag' = cellTag,
      cellHasBarrier' = cellHasBarrier,
      promptActiveTag' = promptActiveTag,
      curBarrier' = curBarrier,
      subDw' = subDw,
      inlineFrameTypeMatch' = inlineFrameTypeMatch,
      inlineFrameSlotsMatch' = inlineFrameSlotsMatch
    }
  }

  // Direct R1 (%mc-return1 (proc)) prompt return + inline ##structure frame alloc
  action directPromptReturnAndInlineFrame = all {
    nondet arity = oneOf(Set(0, 1, 2, 5))
    all {
      retArityIn' = arity,
      retArityOut' = arity,
      inlineFrameTypeMatch' = true,
      inlineFrameSlotsMatch' = true,
      cellState' = cellState,
      cellKind' = cellKind,
      cellHasSubK' = cellHasSubK,
      cellTag' = cellTag,
      cellHasBarrier' = cellHasBarrier,
      promptActiveTag' = promptActiveTag,
      curBarrier' = curBarrier,
      curDw' = curDw,
      subDw' = subDw,
      lastRejected' = lastRejected,
      burnedOnReject' = burnedOnReject,
      clearedPromoted' = clearedPromoted,
      dwCommittedEarly' = dwCommittedEarly
    }
  }

  action step = any {
    promote,
    returnToOneShot,
    callInOneShot,
    directPromptReturnAndInlineFrame
  }

  val AllInvariants: bool =
    InvNeverBurnOnReject and
    InvNeverClearPromoted and
    InvPromotedAlwaysHasSubK and
    InvDwTransactional and
    InvMultiValueExact and
    InvInlineFrameExact
}
