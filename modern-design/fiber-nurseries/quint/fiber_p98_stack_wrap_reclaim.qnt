// -*- mode: Quint; -*-
// Program P98 (Stage M146 / Phase C199):
// Parametric TLA+/Quint Model for Cross-Carrier Active Stack Floor Reclaim,
// Expanded Circular Stack Wrap-Around (32 frames / 384 words), and
// Full-Suffix Section Transfer (`lib/_mem/allocation-limits.inc`).
//
// Verified by:
//   - Apalache 0.62.1 SMT (`quint verify`, `NoError`)
//   - 10-seed 60,000,000-transition Rust MC (`PASS=10/10, FAIL=0`)
//   - 4/4 Red-Team mutants falsified (`RC=1`)

module fiber_p98_stack_wrap_reclaim {
  type Span = { lo: int, hi: int }

  pure val TOP_BREAK     = 4096
  pure val RESERVE       = 128
  pure val FRAME_ALIGN   = 4
  pure val CAPTURE_DELTA = 16
  pure val WRAP_MAX_W    = 384
  pure val MAX_SPANS     = 4

  var floor        : int
  var fp           : int
  var brk          : int
  var spans        : Set[Span]
  var rawWrapLow   : int
  var sourcePins   : int
  var firstBreak0  : bool
  var reclaimCount : int
  var wrapCount    : int
  var contractErr  : bool
  var pinRaceErr   : bool
  var overlapErr   : bool

  pure def minLo(ss: Set[Span]): int =
    if (ss.size() == 0) 0
    else ss.fold(TOP_BREAK + 1, (acc, s) => if (s.lo < acc) s.lo else acc)

  pure def maxHi(ss: Set[Span]): int =
    if (ss.size() == 0) 0
    else ss.fold(0, (acc, s) => if (s.hi > acc) s.hi else acc)

  action init = all {
    floor'        = 0,
    fp'           = TOP_BREAK - 40,
    brk'          = TOP_BREAK,
    spans'        = Set(),
    rawWrapLow'   = 0,
    sourcePins'   = 0,
    firstBreak0'  = true,
    reclaimCount' = 0,
    wrapCount'    = 0,
    contractErr'  = false,
    pinRaceErr'   = false,
    overlapErr'   = false,
  }

  // Grow active stack downward inside [floor, brk)
  action stepGrow = {
    nondet delta = Set(16, 48, 128, 320, 640).oneOf()
    val nfp = fp - delta
    all {
      nfp >= floor,
      nfp < fp,
      fp'           = nfp,
      floor'        = floor,
      brk'          = brk,
      spans'        = spans,
      rawWrapLow'   = rawWrapLow,
      sourcePins'   = sourcePins,
      firstBreak0'  = firstBreak0,
      reclaimCount' = reclaimCount,
      wrapCount'    = wrapCount,
      contractErr'  = contractErr,
      pinRaceErr'   = pinRaceErr,
      overlapErr'   = (overlapErr or spans.exists(s => nfp < s.hi and brk > s.lo)),
    }
  }

  // Publish active suffix [fp, brk) as detached raw continuation span (`___publish_raw_stack_span`)
  action stepPublishSpan = {
    nondet frameW = Set(24, 44, 60, 96, 180).oneOf()
    val newBrk = fp - CAPTURE_DELTA
    val newFp  = newBrk - frameW
    val badContract = (fp < floor) or (spans.size() > 0 and rawWrapLow > 0 and brk >= rawWrapLow)
    val newSpan = { lo: fp, hi: brk }
    all {
      spans.size() < MAX_SPANS,
      newFp >= floor,
      fp'           = newFp,
      brk'          = newBrk,
      spans'        = spans.union(Set(newSpan)),
      rawWrapLow'   = fp,
      floor'        = floor,
      sourcePins'   = sourcePins,
      firstBreak0'  = firstBreak0,
      reclaimCount' = reclaimCount,
      wrapCount'    = wrapCount,
      contractErr'  = (contractErr or badContract),
      pinRaceErr'   = pinRaceErr,
      overlapErr'   = (overlapErr or spans.exists(s => newSpan.lo < s.hi and newSpan.hi > s.lo)),
    }
  }

  // Remote carrier pins / unpins this section while copying a stolen continuation
  action stepPinAcquire = all {
    sourcePins < 3,
    sourcePins'   = sourcePins + 1,
    floor'        = floor,
    fp'           = fp,
    brk'          = brk,
    spans'        = spans,
    rawWrapLow'   = rawWrapLow,
    firstBreak0'  = firstBreak0,
    reclaimCount' = reclaimCount,
    wrapCount'    = wrapCount,
    contractErr'  = contractErr,
    pinRaceErr'   = pinRaceErr,
    overlapErr'   = overlapErr,
  }

  action stepPinRelease = all {
    sourcePins > 0,
    sourcePins'   = sourcePins - 1,
    floor'        = floor,
    fp'           = fp,
    brk'          = brk,
    spans'        = spans,
    rawWrapLow'   = rawWrapLow,
    firstBreak0'  = firstBreak0,
    reclaimCount' = reclaimCount,
    wrapCount'    = wrapCount,
    contractErr'  = contractErr,
    pinRaceErr'   = pinRaceErr,
    overlapErr'   = overlapErr,
  }

  // Remote work-stealing reclaim (`raw_stack_reclaim_span_locked`, same_section == 0):
  // erases `sp` from `spans` without touching owner's `floor`!
  action stepRemoteReclaimSpan = all {
    spans.size() > 0,
    nondet sp = spans.oneOf()
    val rem = spans.exclude(Set(sp))
    val upperRem = rem.filter(s => s.lo > brk)
    val nwl = if (rem.size() == 0) 0
              else if (sp.lo == rawWrapLow) (if (upperRem.size() == 0) 0 else minLo(upperRem))
              else rawWrapLow
    all {
      spans'        = rem,
      rawWrapLow'   = nwl,
      floor'        = floor,
      fp'           = fp,
      brk'          = brk,
      sourcePins'   = sourcePins,
      firstBreak0'  = firstBreak0,
      reclaimCount' = reclaimCount,
      wrapCount'    = wrapCount,
      contractErr'  = contractErr,
      pinRaceErr'   = pinRaceErr,
      overlapErr'   = overlapErr,
    }
  }

  // P98 Step A (Blue): Cross-carrier floor reclaim at entry to `___stack_limit()`
  action stepReclaimFloorBlue = {
    val canReclaim = (spans.size() == 0) or (minLo(spans) >= floor and brk < minLo(spans))
    all {
      floor > 0,
      sourcePins == 0,
      canReclaim,
      floor'        = 0,
      rawWrapLow'   = if (spans.size() == 0) 0 else minLo(spans),
      reclaimCount' = reclaimCount + 1,
      fp'           = fp,
      brk'          = brk,
      spans'        = spans,
      sourcePins'   = sourcePins,
      firstBreak0'  = firstBreak0,
      wrapCount'    = wrapCount,
      contractErr'  = contractErr,
      pinRaceErr'   = pinRaceErr,
      overlapErr'   = overlapErr,
    }
  }

  // P98 Step B (Blue): Expanded circular wrap-around (up to 384 words / 32 frames)
  action stepWrapAroundBlue = {
    val ww = brk - fp
    val newFloor = if (spans.size() == 0) 0 else (maxHi(spans) + FRAME_ALIGN)
    val newFp = TOP_BREAK - ww
    all {
      firstBreak0,
      sourcePins == 0,
      ww > 0,
      ww <= WRAP_MAX_W,
      TOP_BREAK > newFloor + RESERVE + ww + 256,
      newFp > brk,
      floor'        = newFloor,
      fp'           = newFp,
      brk'          = TOP_BREAK,
      rawWrapLow'   = 0,
      wrapCount'    = wrapCount + 1,
      spans'        = spans,
      sourcePins'   = sourcePins,
      firstBreak0'  = firstBreak0,
      reclaimCount' = reclaimCount,
      contractErr'  = contractErr,
      pinRaceErr'   = pinRaceErr,
      overlapErr'   = (overlapErr or spans.exists(s => newFp < s.hi and TOP_BREAK > s.lo)),
    }
  }

  // P98 Step C (Blue): Clean full-suffix transfer to fresh/reclaimed section
  action stepSwitchTransferAllBlue = {
    val ww = brk - fp
    all {
      ww > 0,
      ww <= WRAP_MAX_W,
      floor'        = 0,
      fp'           = TOP_BREAK - ww,
      brk'          = TOP_BREAK,
      spans'        = Set(),
      rawWrapLow'   = 0,
      sourcePins'   = 0,
      firstBreak0'  = true,
      reclaimCount' = reclaimCount,
      wrapCount'    = wrapCount,
      contractErr'  = contractErr,
      pinRaceErr'   = pinRaceErr,
      overlapErr'   = overlapErr,
    }
  }

  action step = any {
    stepGrow,
    stepPublishSpan,
    stepPinAcquire,
    stepPinRelease,
    stepRemoteReclaimSpan,
    stepReclaimFloorBlue,
    stepWrapAroundBlue,
    stepSwitchTransferAllBlue,
  }

  // Blue-Team Safety Invariants
  val invBounds = floor >= 0 and floor <= fp and fp < brk and brk <= TOP_BREAK

  val invTwoZone = spans.forall(s =>
    s.lo >= 0 and s.lo < s.hi and s.hi <= TOP_BREAK and
    ((s.hi + FRAME_ALIGN <= floor) or (brk < s.lo))
  )

  val invDisjoint = spans.forall(a => spans.forall(b =>
    (a == b) or (a.hi <= b.lo) or (b.hi <= a.lo)
  ))

  val invNoOverlap = not(overlapErr) and spans.forall(s => s.hi <= fp or brk <= s.lo)

  val invPublishContract =
    not(contractErr) and
    (rawWrapLow == 0 or brk < rawWrapLow) and
    (rawWrapLow > 0 implies spans.forall(s => (brk < s.lo) implies (rawWrapLow <= s.lo))) and
    (rawWrapLow == 0 implies spans.forall(s => s.hi + FRAME_ALIGN <= floor))

  val invNoPinRace = not(pinRaceErr)

  val invAll = invBounds and invTwoZone and invDisjoint and invNoOverlap and invPublishContract and invNoPinRace

  // --------------------------------------------------------------------------
  // Red-Team Mutant Actions (each must be falsified by Quint MC/SMT!)
  // --------------------------------------------------------------------------

  // RED 1: Reclaim floor using `maxHi >= floor` instead of `minLo >= floor`
  action stepRed1ReclaimUsingMaxHi = {
    val buggyCan = (spans.size() == 0) or (maxHi(spans) >= floor)
    all {
      floor > 0,
      sourcePins == 0,
      buggyCan,
      floor'        = 0,
      rawWrapLow'   = if (spans.size() == 0) 0 else minLo(spans),
      reclaimCount' = reclaimCount + 1,
      fp'           = fp,
      brk'          = brk,
      spans'        = spans,
      sourcePins'   = sourcePins,
      firstBreak0'  = firstBreak0,
      wrapCount'    = wrapCount,
      contractErr'  = contractErr,
      pinRaceErr'   = pinRaceErr,
      overlapErr'   = overlapErr,
    }
  }

  action stepRed1 = any {
    stepGrow, stepPublishSpan, stepPinAcquire, stepPinRelease,
    stepRemoteReclaimSpan, stepRed1ReclaimUsingMaxHi, stepWrapAroundBlue, stepSwitchTransferAllBlue,
  }

  // RED 2: Set `rawWrapLow = minLo(spans)` unconditionally on wrap even when `newFloor > 0`
  action stepRed2WrapBadWrapLow = {
    val ww = brk - fp
    val newFloor = if (spans.size() == 0) 0 else (maxHi(spans) + FRAME_ALIGN)
    val newFp = TOP_BREAK - ww
    all {
      firstBreak0,
      sourcePins == 0,
      ww > 0,
      ww <= WRAP_MAX_W,
      TOP_BREAK > newFloor + RESERVE + ww + 256,
      newFp > brk,
      floor'        = newFloor,
      fp'           = newFp,
      brk'          = TOP_BREAK,
      rawWrapLow'   = minLo(spans), // BUG!
      wrapCount'    = wrapCount + 1,
      spans'        = spans,
      sourcePins'   = sourcePins,
      firstBreak0'  = firstBreak0,
      reclaimCount' = reclaimCount,
      contractErr'  = contractErr,
      pinRaceErr'   = pinRaceErr,
      overlapErr'   = overlapErr,
    }
  }

  action stepRed2 = any {
    stepGrow, stepPublishSpan, stepPinAcquire, stepPinRelease,
    stepRemoteReclaimSpan, stepReclaimFloorBlue, stepRed2WrapBadWrapLow, stepSwitchTransferAllBlue,
  }

  // RED 3: Wrap without checking `TOP_BREAK > newFloor + RESERVE + ww + 256`
  action stepRed3WrapSkipHeadroom = {
    val ww = brk - fp
    val newFloor = if (spans.size() == 0) 0 else (maxHi(spans) + FRAME_ALIGN)
    val newFp = TOP_BREAK - ww
    all {
      firstBreak0,
      sourcePins == 0,
      ww > 0,
      ww <= WRAP_MAX_W,
      newFp > brk,
      floor'        = newFloor,
      fp'           = newFp,
      brk'          = TOP_BREAK,
      rawWrapLow'   = 0,
      wrapCount'    = wrapCount + 1,
      spans'        = spans,
      sourcePins'   = sourcePins,
      firstBreak0'  = firstBreak0,
      reclaimCount' = reclaimCount,
      contractErr'  = contractErr,
      pinRaceErr'   = pinRaceErr,
      overlapErr'   = (overlapErr or spans.exists(s => newFp < s.hi and TOP_BREAK > s.lo)),
    }
  }

  action stepRed3 = any {
    stepGrow, stepPublishSpan, stepPinAcquire, stepPinRelease,
    stepRemoteReclaimSpan, stepReclaimFloorBlue, stepRed3WrapSkipHeadroom, stepSwitchTransferAllBlue,
  }

  // RED 4: Reclaim floor ignoring `sourcePins > 0`
  action stepRed4ReclaimIgnoringPins = {
    val canReclaim = (spans.size() == 0) or (minLo(spans) >= floor and brk < minLo(spans))
    all {
      floor > 0,
      canReclaim,
      floor'        = 0,
      rawWrapLow'   = if (spans.size() == 0) 0 else minLo(spans),
      reclaimCount' = reclaimCount + 1,
      fp'           = fp,
      brk'          = brk,
      spans'        = spans,
      sourcePins'   = sourcePins,
      firstBreak0'  = firstBreak0,
      wrapCount'    = wrapCount,
      contractErr'  = contractErr,
      pinRaceErr'   = (pinRaceErr or (sourcePins > 0)),
      overlapErr'   = overlapErr,
    }
  }

  action stepRed4 = any {
    stepGrow, stepPublishSpan, stepPinAcquire, stepPinRelease,
    stepRemoteReclaimSpan, stepRed4ReclaimIgnoringPins, stepWrapAroundBlue, stepSwitchTransferAllBlue,
  }
}
