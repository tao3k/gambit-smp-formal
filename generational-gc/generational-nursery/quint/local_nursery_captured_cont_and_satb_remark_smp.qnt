// -*- mode: quint -*-
// Adversarial Quint Model for:
//   1. Per-Core Zero-STW Local Nursery Half-Flip Captured Continuation Stack-Chain
//      Forwarding (lib/_mem/local-nursery.inc.c): stack-resident and young-heap
//      ___sCONTINUATION objects holding raw-stack ___FIXNUMP(c_frame) chains off
//      the active stack_break, transitive nested coroutines, and saw_special PLAB gate.
//   2. Concurrent SATB Remark Step 3b Promoted Continuation Frame Marking
//      (lib/_mem/concurrent-satb-remark.inc.c & lib/_mem/major-immix-remark.inc.c):
//      pre-snapshot mature ___sCONTINUATION deferred during Concurrent Mark
//      (major_saw_stack_cont_ = 1) whose frame is promoted to ___MEM_ALLOCATED(cf)
//      by an intervening Minor GC before STW Remark.

module local_nursery_captured_cont_and_satb_remark_smp {
  // 0 = oldHalf (recycled on flip), 1 = newHalf (surviving)
  var activeRefHalf: int
  var stackContLive: bool
  var stackContRawRefHalf: int
  var nestedContRawRefHalf: int
  var youngHeapContLive: bool
  var youngHeapContRawRefHalf: int
  var sawSpecial: bool
  var plabPromoted: bool
  var localFlipDone: bool
  var satbActive: bool
  var capturedMatureShaded: bool

  // Concurrent SATB Remark 3b across Minor GC promotion
  // matureContFrameKind: 0 = END_OF_CONT, 1 = rawStack (FIXNUM), 2 = heapFrame (MEM_ALLOCATED)
  var concMarkSawStackCont: bool
  var matureContFrameKind: int
  var satbFrameMarked: bool
  var satbRemarkDone: bool

  // Safety bug latches
  var danglingCapturedRefBug: bool
  var plabStackEscapeBug: bool
  var satbDroppedPromotedFrameBug: bool
  var steps: int

  action init = all {
    activeRefHalf'               = 0,
    stackContLive'               = false,
    stackContRawRefHalf'         = 0,
    nestedContRawRefHalf'        = 0,
    youngHeapContLive'           = false,
    youngHeapContRawRefHalf'     = 0,
    sawSpecial'                  = false,
    plabPromoted'                = false,
    localFlipDone'               = false,
    satbActive'                  = true,
    capturedMatureShaded'        = false,
    concMarkSawStackCont'        = false,
    matureContFrameKind'         = 1,
    satbFrameMarked'             = false,
    satbRemarkDone'              = false,
    danglingCapturedRefBug'      = false,
    plabStackEscapeBug'          = false,
    satbDroppedPromotedFrameBug' = false,
    steps'                       = 0,
  }

  // Capture a stack-resident ___sCONTINUATION holding a raw-stack frame chain
  // (plus a transitively nested coroutine frame) off the active stack_break.
  action captureStackCont = all {
    steps < 10,
    not(localFlipDone),
    not(plabPromoted),
    not(stackContLive),
    stackContLive'               = true,
    stackContRawRefHalf'         = 0,
    nestedContRawRefHalf'        = 0,
    activeRefHalf'               = activeRefHalf,
    youngHeapContLive'           = youngHeapContLive,
    youngHeapContRawRefHalf'     = youngHeapContRawRefHalf,
    sawSpecial'                  = sawSpecial,
    plabPromoted'                = plabPromoted,
    localFlipDone'               = localFlipDone,
    satbActive'                  = satbActive,
    capturedMatureShaded'        = capturedMatureShaded,
    concMarkSawStackCont'        = concMarkSawStackCont,
    matureContFrameKind'         = matureContFrameKind,
    satbFrameMarked'             = satbFrameMarked,
    satbRemarkDone'              = satbRemarkDone,
    danglingCapturedRefBug'      = danglingCapturedRefBug,
    plabStackEscapeBug'          = plabStackEscapeBug,
    satbDroppedPromotedFrameBug' = satbDroppedPromotedFrameBug,
    steps'                       = steps + 1,
  }

  // Capture a young-heap ___sCONTINUATION holding a raw-stack frame pointer.
  action captureYoungHeapCont = all {
    steps < 10,
    not(localFlipDone),
    not(plabPromoted),
    not(youngHeapContLive),
    youngHeapContLive'           = true,
    youngHeapContRawRefHalf'     = 0,
    activeRefHalf'               = activeRefHalf,
    stackContLive'               = stackContLive,
    stackContRawRefHalf'         = stackContRawRefHalf,
    nestedContRawRefHalf'        = nestedContRawRefHalf,
    sawSpecial'                  = sawSpecial,
    plabPromoted'                = plabPromoted,
    localFlipDone'               = localFlipDone,
    satbActive'                  = satbActive,
    capturedMatureShaded'        = capturedMatureShaded,
    concMarkSawStackCont'        = concMarkSawStackCont,
    matureContFrameKind'         = matureContFrameKind,
    satbFrameMarked'             = satbFrameMarked,
    satbRemarkDone'              = satbRemarkDone,
    danglingCapturedRefBug'      = danglingCapturedRefBug,
    plabStackEscapeBug'          = plabStackEscapeBug,
    satbDroppedPromotedFrameBug' = satbDroppedPromotedFrameBug,
    steps'                       = steps + 1,
  }

  // SAFE local nursery half-flip: Cheney drain <-> local_nursery_scan_captured_stack_chain
  // fixpoint forwards all active, stack-cont, nested-cont, and young-heap-cont raw frames,
  // shades mature edges under SATB, and sets sawSpecial when any continuation is live.
  action safeLocalFlip = all {
    steps < 10,
    not(localFlipDone),
    val nextStackRaw = if (stackContLive) 1 else stackContRawRefHalf
    val nextNestedRaw = if (stackContLive) 1 else nestedContRawRefHalf
    val nextYoungRaw = if (youngHeapContLive) 1 else youngHeapContRawRefHalf
    val nextSawSpecial = sawSpecial or stackContLive or youngHeapContLive
    val nextShaded = capturedMatureShaded or (satbActive and stackContLive)
    all {
      activeRefHalf'               = 1,
      stackContRawRefHalf'         = nextStackRaw,
      nestedContRawRefHalf'        = nextNestedRaw,
      youngHeapContRawRefHalf'     = nextYoungRaw,
      sawSpecial'                  = nextSawSpecial,
      capturedMatureShaded'        = nextShaded,
      localFlipDone'               = true,
      stackContLive'               = stackContLive,
      youngHeapContLive'           = youngHeapContLive,
      plabPromoted'                = plabPromoted,
      satbActive'                  = satbActive,
      concMarkSawStackCont'        = concMarkSawStackCont,
      matureContFrameKind'         = matureContFrameKind,
      satbFrameMarked'             = satbFrameMarked,
      satbRemarkDone'              = satbRemarkDone,
      danglingCapturedRefBug'      = (danglingCapturedRefBug or
        (stackContLive and (nextStackRaw == 0 or nextNestedRaw == 0)) or
        (youngHeapContLive and nextYoungRaw == 0)),
      plabStackEscapeBug'          = plabStackEscapeBug,
      satbDroppedPromotedFrameBug' = satbDroppedPromotedFrameBug,
      steps'                       = steps + 1,
    }
  }

  // SAFE PLAB promotion: strictly gated on not(sawSpecial).
  action safePlabPromote = all {
    steps < 10,
    localFlipDone,
    not(plabPromoted),
    not(sawSpecial),
    plabPromoted'                = true,
    plabStackEscapeBug'          = (plabStackEscapeBug or stackContLive or youngHeapContLive),
    activeRefHalf'               = activeRefHalf,
    stackContLive'               = stackContLive,
    stackContRawRefHalf'         = stackContRawRefHalf,
    nestedContRawRefHalf'        = nestedContRawRefHalf,
    youngHeapContLive'           = youngHeapContLive,
    youngHeapContRawRefHalf'     = youngHeapContRawRefHalf,
    sawSpecial'                  = sawSpecial,
    localFlipDone'               = localFlipDone,
    satbActive'                  = satbActive,
    capturedMatureShaded'        = capturedMatureShaded,
    concMarkSawStackCont'        = concMarkSawStackCont,
    matureContFrameKind'         = matureContFrameKind,
    satbFrameMarked'             = satbFrameMarked,
    satbRemarkDone'              = satbRemarkDone,
    danglingCapturedRefBug'      = danglingCapturedRefBug,
    satbDroppedPromotedFrameBug' = satbDroppedPromotedFrameBug,
    steps'                       = steps + 1,
  }

  // Concurrent SATB mark sees pre-snapshot mature ___sCONTINUATION with raw-stack cf
  // and defers it via major_saw_stack_cont_ = 1.
  action concMarkDeferCont = all {
    steps < 10,
    not(satbRemarkDone),
    not(concMarkSawStackCont),
    matureContFrameKind == 1,
    concMarkSawStackCont'        = true,
    activeRefHalf'               = activeRefHalf,
    stackContLive'               = stackContLive,
    stackContRawRefHalf'         = stackContRawRefHalf,
    nestedContRawRefHalf'        = nestedContRawRefHalf,
    youngHeapContLive'           = youngHeapContLive,
    youngHeapContRawRefHalf'     = youngHeapContRawRefHalf,
    sawSpecial'                  = sawSpecial,
    plabPromoted'                = plabPromoted,
    localFlipDone'               = localFlipDone,
    satbActive'                  = satbActive,
    capturedMatureShaded'        = capturedMatureShaded,
    matureContFrameKind'         = matureContFrameKind,
    satbFrameMarked'             = satbFrameMarked,
    satbRemarkDone'              = satbRemarkDone,
    danglingCapturedRefBug'      = danglingCapturedRefBug,
    plabStackEscapeBug'          = plabStackEscapeBug,
    satbDroppedPromotedFrameBug' = satbDroppedPromotedFrameBug,
    steps'                       = steps + 1,
  }

  // Intervening Minor GC promotes mature ___sCONTINUATION's raw stack chain into heap ___sFRAME.
  action minorGcPromoteCont = all {
    steps < 10,
    not(satbRemarkDone),
    concMarkSawStackCont,
    matureContFrameKind == 1,
    matureContFrameKind'         = 2,
    activeRefHalf'               = activeRefHalf,
    stackContLive'               = stackContLive,
    stackContRawRefHalf'         = stackContRawRefHalf,
    nestedContRawRefHalf'        = nestedContRawRefHalf,
    youngHeapContLive'           = youngHeapContLive,
    youngHeapContRawRefHalf'     = youngHeapContRawRefHalf,
    sawSpecial'                  = sawSpecial,
    plabPromoted'                = plabPromoted,
    localFlipDone'               = localFlipDone,
    satbActive'                  = satbActive,
    capturedMatureShaded'        = capturedMatureShaded,
    concMarkSawStackCont'        = concMarkSawStackCont,
    satbFrameMarked'             = satbFrameMarked,
    satbRemarkDone'              = satbRemarkDone,
    danglingCapturedRefBug'      = danglingCapturedRefBug,
    plabStackEscapeBug'          = plabStackEscapeBug,
    satbDroppedPromotedFrameBug' = satbDroppedPromotedFrameBug,
    steps'                       = steps + 1,
  }

  // SAFE STW Remark step 3b: marks BOTH ___MEM_ALLOCATED(cf) (kind==2) and ___FIXNUMP(cf) (kind==1).
  action safeSatbRemark3b = all {
    steps < 10,
    not(satbRemarkDone),
    concMarkSawStackCont,
    val marked = satbFrameMarked or (matureContFrameKind == 1) or (matureContFrameKind == 2)
    all {
      satbFrameMarked'             = marked,
      satbRemarkDone'              = true,
      satbDroppedPromotedFrameBug' = (satbDroppedPromotedFrameBug or ((matureContFrameKind != 0) and not(marked))),
      activeRefHalf'               = activeRefHalf,
      stackContLive'               = stackContLive,
      stackContRawRefHalf'         = stackContRawRefHalf,
      nestedContRawRefHalf'        = nestedContRawRefHalf,
      youngHeapContLive'           = youngHeapContLive,
      youngHeapContRawRefHalf'     = youngHeapContRawRefHalf,
      sawSpecial'                  = sawSpecial,
      plabPromoted'                = plabPromoted,
      localFlipDone'               = localFlipDone,
      satbActive'                  = satbActive,
      capturedMatureShaded'        = capturedMatureShaded,
      concMarkSawStackCont'        = concMarkSawStackCont,
      matureContFrameKind'         = matureContFrameKind,
      danglingCapturedRefBug'      = danglingCapturedRefBug,
      plabStackEscapeBug'          = plabStackEscapeBug,
      steps'                       = steps + 1,
    }
  }

  action stepSafe = any {
    captureStackCont,
    captureYoungHeapCont,
    safeLocalFlip,
    safePlabPromote,
    concMarkDeferCont,
    minorGcPromoteCont,
    safeSatbRemark3b,
  }

  // === ADVERSARIAL MUTANTS (each MUST be refuted by Quint) ===

  // Mutant 1: local_nursery_copy_slot skips raw-stack ___FIXNUMP(c_frame) on stack-resident cont.
  action mutSkipStackContRawFrame = all {
    steps < 10,
    not(localFlipDone),
    stackContLive,
    activeRefHalf'               = 1,
    localFlipDone'               = true,
    danglingCapturedRefBug'      = true,
    stackContLive'               = stackContLive,
    stackContRawRefHalf'         = stackContRawRefHalf,
    nestedContRawRefHalf'        = nestedContRawRefHalf,
    youngHeapContLive'           = youngHeapContLive,
    youngHeapContRawRefHalf'     = youngHeapContRawRefHalf,
    sawSpecial'                  = true,
    plabPromoted'                = plabPromoted,
    satbActive'                  = satbActive,
    capturedMatureShaded'        = capturedMatureShaded,
    concMarkSawStackCont'        = concMarkSawStackCont,
    matureContFrameKind'         = matureContFrameKind,
    satbFrameMarked'             = satbFrameMarked,
    satbRemarkDone'              = satbRemarkDone,
    plabStackEscapeBug'          = plabStackEscapeBug,
    satbDroppedPromotedFrameBug' = satbDroppedPromotedFrameBug,
    steps'                       = steps + 1,
  }

  // Mutant 2: local_nursery_cheney_drain case ___sCONTINUATION skips raw-stack cf.
  action mutSkipYoungContRawFrame = all {
    steps < 10,
    not(localFlipDone),
    youngHeapContLive,
    activeRefHalf'               = 1,
    localFlipDone'               = true,
    danglingCapturedRefBug'      = true,
    stackContLive'               = stackContLive,
    stackContRawRefHalf'         = stackContRawRefHalf,
    nestedContRawRefHalf'        = nestedContRawRefHalf,
    youngHeapContLive'           = youngHeapContLive,
    youngHeapContRawRefHalf'     = youngHeapContRawRefHalf,
    sawSpecial'                  = true,
    plabPromoted'                = plabPromoted,
    satbActive'                  = satbActive,
    capturedMatureShaded'        = capturedMatureShaded,
    concMarkSawStackCont'        = concMarkSawStackCont,
    matureContFrameKind'         = matureContFrameKind,
    satbFrameMarked'             = satbFrameMarked,
    satbRemarkDone'              = satbRemarkDone,
    plabStackEscapeBug'          = plabStackEscapeBug,
    satbDroppedPromotedFrameBug' = satbDroppedPromotedFrameBug,
    steps'                       = steps + 1,
  }

  // Mutant 3: Single-pass drain without Cheney <-> captured-stack fixpoint drops nested coroutine frame.
  action mutSkipNestedCheneyFixpoint = all {
    steps < 10,
    not(localFlipDone),
    stackContLive,
    activeRefHalf'               = 1,
    stackContRawRefHalf'         = 1,
    nestedContRawRefHalf'        = 0,
    localFlipDone'               = true,
    danglingCapturedRefBug'      = true,
    stackContLive'               = stackContLive,
    youngHeapContLive'           = youngHeapContLive,
    youngHeapContRawRefHalf'     = youngHeapContRawRefHalf,
    sawSpecial'                  = true,
    plabPromoted'                = plabPromoted,
    satbActive'                  = satbActive,
    capturedMatureShaded'        = true,
    concMarkSawStackCont'        = concMarkSawStackCont,
    matureContFrameKind'         = matureContFrameKind,
    satbFrameMarked'             = satbFrameMarked,
    satbRemarkDone'              = satbRemarkDone,
    plabStackEscapeBug'          = plabStackEscapeBug,
    satbDroppedPromotedFrameBug' = satbDroppedPromotedFrameBug,
    steps'                       = steps + 1,
  }

  // Mutant 4: Encountering a stack-resident ___sCONTINUATION fails to set sawSpecial -> PLAB escape!
  action mutAllowPlabWithStackCont = all {
    steps < 10,
    not(localFlipDone),
    stackContLive,
    activeRefHalf'               = 1,
    stackContRawRefHalf'         = 1,
    nestedContRawRefHalf'        = 1,
    localFlipDone'               = true,
    sawSpecial'                  = false,
    plabPromoted'                = true,
    plabStackEscapeBug'          = true,
    stackContLive'               = stackContLive,
    youngHeapContLive'           = youngHeapContLive,
    youngHeapContRawRefHalf'     = youngHeapContRawRefHalf,
    satbActive'                  = satbActive,
    capturedMatureShaded'        = true,
    concMarkSawStackCont'        = concMarkSawStackCont,
    matureContFrameKind'         = matureContFrameKind,
    satbFrameMarked'             = satbFrameMarked,
    satbRemarkDone'              = satbRemarkDone,
    danglingCapturedRefBug'      = danglingCapturedRefBug,
    satbDroppedPromotedFrameBug' = satbDroppedPromotedFrameBug,
    steps'                       = steps + 1,
  }

  // Mutant 5: STW Remark step 3b only checks FIXNUMP(cf), dropping Minor-GC-promoted heapFrame!
  action mutSatbRemarkDropPromotedContFrame = all {
    steps < 10,
    not(satbRemarkDone),
    concMarkSawStackCont,
    matureContFrameKind == 2,
    satbFrameMarked'             = false,
    satbRemarkDone'              = true,
    satbDroppedPromotedFrameBug' = true,
    activeRefHalf'               = activeRefHalf,
    stackContLive'               = stackContLive,
    stackContRawRefHalf'         = stackContRawRefHalf,
    nestedContRawRefHalf'        = nestedContRawRefHalf,
    youngHeapContLive'           = youngHeapContLive,
    youngHeapContRawRefHalf'     = youngHeapContRawRefHalf,
    sawSpecial'                  = sawSpecial,
    plabPromoted'                = plabPromoted,
    localFlipDone'               = localFlipDone,
    satbActive'                  = satbActive,
    capturedMatureShaded'        = capturedMatureShaded,
    concMarkSawStackCont'        = concMarkSawStackCont,
    matureContFrameKind'         = matureContFrameKind,
    danglingCapturedRefBug'      = danglingCapturedRefBug,
    plabStackEscapeBug'          = plabStackEscapeBug,
    steps'                       = steps + 1,
  }

  action stepMutSkipStackContRawFrame       = any { stepSafe, mutSkipStackContRawFrame }
  action stepMutSkipYoungContRawFrame       = any { stepSafe, mutSkipYoungContRawFrame }
  action stepMutSkipNestedCheneyFixpoint    = any { stepSafe, mutSkipNestedCheneyFixpoint }
  action stepMutAllowPlabWithStackCont      = any { stepSafe, mutAllowPlabWithStackCont }
  action stepMutSatbRemarkDropPromotedFrame = any { stepSafe, mutSatbRemarkDropPromotedContFrame }

  val invNoDanglingCapturedRef: bool =
    not(danglingCapturedRefBug) and
    (not(localFlipDone) or (
      activeRefHalf == 1 and
      (not(stackContLive) or (stackContRawRefHalf == 1 and nestedContRawRefHalf == 1)) and
      (not(youngHeapContLive) or youngHeapContRawRefHalf == 1)))

  val invNoPlabStackEscape: bool =
    not(plabStackEscapeBug) and
    (not(plabPromoted) or (not(stackContLive) and not(youngHeapContLive)))

  val invSatbRemarkPromotedComplete: bool =
    not(satbDroppedPromotedFrameBug) and
    (not(satbRemarkDone) or matureContFrameKind == 0 or satbFrameMarked)

  val invAll: bool = all {
    invNoDanglingCapturedRef,
    invNoPlabStackEscape,
    invSatbRemarkPromotedComplete,
  }

  run testSafeCapturedContFlipAndRemark =
    init
      .then(captureStackCont)
      .then(captureYoungHeapCont)
      .then(safeLocalFlip)
      .then(concMarkDeferCont)
      .then(minorGcPromoteCont)
      .then(safeSatbRemark3b)
      .expect(invAll)
}
