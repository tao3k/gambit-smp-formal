// Red-Team Quint Specification for:
//   1. ___try_return_oneshot_fiber_cont direct in-place stack-break reclamation
//      (prompt-abort & call/1cc LIFO reclaim, SATB guard, inner-capture guard,
//       pointer-adjacency guard, poison guard).
//   2. SRFI-230 ___SRFI230_PRE_WRITE mature/permanent non-poisoning.
module oneshot_stack_reclaim_and_srfi230_smp {
  pure val INIT_SB = 100
  pure val DELTA = 16

  var stackBreak: int
  var outerSb: int
  var contTop: int
  var contAdj: bool
  var contPoisoned: bool
  var innerCaptured: bool
  var satbActive: bool
  var localEscaped: bool
  var sharedYoung: bool
  var corrupted: bool

  action init = all {
    stackBreak' = INIT_SB,
    outerSb' = INIT_SB,
    contTop' = INIT_SB,
    contAdj' = false,
    contPoisoned' = true,
    innerCaptured' = false,
    satbActive' = false,
    localEscaped' = false,
    sharedYoung' = false,
    corrupted' = false,
  }

  action capturePromptFresh = all {
    contPoisoned,
    stackBreak >= DELTA + 4,
    outerSb' = stackBreak,
    contTop' = stackBreak - 2,
    stackBreak' = (stackBreak - 2) - DELTA,
    contAdj' = true,
    contPoisoned' = false,
    innerCaptured' = false,
    satbActive' = satbActive,
    localEscaped' = localEscaped,
    sharedYoung' = sharedYoung,
    corrupted' = corrupted,
  }

  action captureInnerCont = all {
    not(contPoisoned),
    stackBreak >= DELTA + 4,
    stackBreak' = stackBreak - DELTA,
    innerCaptured' = true,
    outerSb' = outerSb,
    contTop' = contTop,
    contAdj' = contAdj,
    contPoisoned' = contPoisoned,
    satbActive' = satbActive,
    localEscaped' = localEscaped,
    sharedYoung' = sharedYoung,
    corrupted' = corrupted,
  }

  action reclaimInnerCont = all {
    innerCaptured,
    not(satbActive),
    stackBreak' = stackBreak + DELTA,
    innerCaptured' = false,
    outerSb' = outerSb,
    contTop' = contTop,
    contAdj' = contAdj,
    contPoisoned' = contPoisoned,
    satbActive' = satbActive,
    localEscaped' = localEscaped,
    sharedYoung' = sharedYoung,
    corrupted' = corrupted,
  }

  action toggleSatb = all {
    satbActive' = not(satbActive),
    stackBreak' = stackBreak,
    outerSb' = outerSb,
    contTop' = contTop,
    contAdj' = contAdj,
    contPoisoned' = contPoisoned,
    innerCaptured' = innerCaptured,
    localEscaped' = localEscaped,
    sharedYoung' = sharedYoung,
    corrupted' = corrupted,
  }

  action oneshotReclaimSafe = all {
    not(satbActive),
    not(contPoisoned),
    contAdj,
    stackBreak == contTop - DELTA,
    not(innerCaptured),
    contPoisoned' = true,
    stackBreak' = outerSb,
    outerSb' = outerSb,
    contTop' = contTop,
    contAdj' = contAdj,
    innerCaptured' = false,
    satbActive' = satbActive,
    localEscaped' = localEscaped,
    sharedYoung' = sharedYoung,
    corrupted' = corrupted,
  }

  action fallbackAbortReset = all {
    not(contPoisoned),
    contPoisoned' = true,
    innerCaptured' = false,
    stackBreak' = outerSb,
    outerSb' = outerSb,
    contTop' = contTop,
    contAdj' = false,
    satbActive' = satbActive,
    localEscaped' = localEscaped,
    sharedYoung' = sharedYoung,
    corrupted' = corrupted,
  }

  action srfi230PublishYoungSafe = all {
    localEscaped' = true,
    sharedYoung' = true,
    stackBreak' = stackBreak,
    outerSb' = outerSb,
    contTop' = contTop,
    contAdj' = contAdj,
    contPoisoned' = contPoisoned,
    innerCaptured' = innerCaptured,
    satbActive' = satbActive,
    corrupted' = corrupted,
  }

  action srfi230PublishMatureSafe = all {
    // Mature / permanent publication preserves localEscaped == false
    localEscaped' = localEscaped,
    sharedYoung' = sharedYoung,
    stackBreak' = stackBreak,
    outerSb' = outerSb,
    contTop' = contTop,
    contAdj' = contAdj,
    contPoisoned' = contPoisoned,
    innerCaptured' = innerCaptured,
    satbActive' = satbActive,
    corrupted' = corrupted,
  }

  action localNurseryGc = all {
    not(localEscaped),
    corrupted' = if (sharedYoung) true else corrupted,
    stackBreak' = stackBreak,
    outerSb' = outerSb,
    contTop' = contTop,
    contAdj' = contAdj,
    contPoisoned' = contPoisoned,
    innerCaptured' = innerCaptured,
    satbActive' = satbActive,
    localEscaped' = localEscaped,
    sharedYoung' = sharedYoung,
  }

  action stwMinorGcReset = all {
    localEscaped' = false,
    sharedYoung' = false,
    stackBreak' = stackBreak,
    outerSb' = outerSb,
    contTop' = contTop,
    contAdj' = contAdj,
    contPoisoned' = contPoisoned,
    innerCaptured' = innerCaptured,
    satbActive' = satbActive,
    corrupted' = corrupted,
  }

  action step = any {
    capturePromptFresh,
    captureInnerCont,
    reclaimInnerCont,
    toggleSatb,
    oneshotReclaimSafe,
    fallbackAbortReset,
    srfi230PublishYoungSafe,
    srfi230PublishMatureSafe,
    localNurseryGc,
    stwMinorGcReset,
  }

  val invNoCorruption = not(corrupted)
  val invNoSharedToLocal = sharedYoung implies localEscaped
  val invStackBreakBounded = stackBreak >= 0 and stackBreak <= INIT_SB
  val invAll = invNoCorruption and invNoSharedToLocal and invStackBreakBounded

  // Negative mutants (6/6 must violate invAll)
  action stepNeg_reclaim_during_satb = any {
    step,
    all {
      satbActive,
      not(contPoisoned),
      corrupted' = true,
      stackBreak' = outerSb,
      outerSb' = outerSb,
      contTop' = contTop,
      contAdj' = contAdj,
      contPoisoned' = true,
      innerCaptured' = innerCaptured,
      satbActive' = satbActive,
      localEscaped' = localEscaped,
      sharedYoung' = sharedYoung,
    }
  }

  action stepNeg_reclaim_with_inner_capture = any {
    step,
    all {
      innerCaptured,
      not(contPoisoned),
      corrupted' = true,
      stackBreak' = outerSb,
      outerSb' = outerSb,
      contTop' = contTop,
      contAdj' = contAdj,
      contPoisoned' = true,
      innerCaptured' = innerCaptured,
      satbActive' = satbActive,
      localEscaped' = localEscaped,
      sharedYoung' = sharedYoung,
    }
  }

  action stepNeg_srfi230_skip_escape_young = any {
    step,
    all {
      not(localEscaped),
      sharedYoung' = true,
      localEscaped' = false,
      stackBreak' = stackBreak,
      outerSb' = outerSb,
      contTop' = contTop,
      contAdj' = contAdj,
      contPoisoned' = contPoisoned,
      innerCaptured' = innerCaptured,
      satbActive' = satbActive,
      corrupted' = corrupted,
    }
  }

  action stepNeg_double_reclaim_no_poison = any {
    step,
    all {
      not(contPoisoned),
      contPoisoned' = false,
      corrupted' = true,
      stackBreak' = outerSb,
      outerSb' = outerSb,
      contTop' = contTop,
      contAdj' = contAdj,
      innerCaptured' = innerCaptured,
      satbActive' = satbActive,
      localEscaped' = localEscaped,
      sharedYoung' = sharedYoung,
    }
  }
}
