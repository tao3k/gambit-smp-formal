// Quint Protocol Specification:
//   Lock-Free ABA-Free Segmented Mark-Buffer Pool, Parallel IM_SYNC2 Refcnt Still
//   Seeding, Watermark-Driven Lazy Card Reset, Safe-by-Default Bounds Elision,
//   Strict Bare-Metal Reentrant Mode, Direct-IPC Struct Seqlock, and ARM64 Acquire/Release.

module gc_lockfree_mark_seg_lazy_cards_and_bounds {
  var markActive: bool
  var segQueued: int
  var quiescence: int
  var headTag: int
  var prevHeadTag: int
  var refcntStillPending: int
  var cardDirty: bool
  var cardCleanFlag: bool
  var enclaveActive: bool
  var staticScratchBufs: int
  var boundsOobUnchecked: bool
  var bcastWriteSeq: int
  var bcastCursorPos: int
  var bcastDelivered: int
  var bcastMissed: int
  var arm64ReorderBug: bool
  var fault: int  // 0 = hardened safe, 1..8 = negative mutants

  action init = all {
    markActive' = false,
    segQueued' = 0,
    quiescence' = 0,
    headTag' = 1,
    prevHeadTag' = 0,
    refcntStillPending' = 0,
    cardDirty' = false,
    cardCleanFlag' = true,
    enclaveActive' = false,
    staticScratchBufs' = 0,
    boundsOobUnchecked' = false,
    bcastWriteSeq' = 0,
    bcastCursorPos' = 0,
    bcastDelivered' = 0,
    bcastMissed' = 0,
    arm64ReorderBug' = false,
    fault' = 0,
  }

  action startMajorMarkWithImSync2 = all {
    not(markActive),
    markActive' = true,
    segQueued' = segQueued + 1,
    quiescence' = quiescence + 1,
    headTag' = headTag + 1,
    prevHeadTag' = headTag,
    refcntStillPending' = 0, // parallel IM_SYNC2 seeds all refcnt > 0 stills
    cardDirty' = cardDirty,
    cardCleanFlag' = cardCleanFlag,
    enclaveActive' = enclaveActive,
    staticScratchBufs' = staticScratchBufs,
    boundsOobUnchecked' = boundsOobUnchecked,
    bcastWriteSeq' = bcastWriteSeq,
    bcastCursorPos' = bcastCursorPos,
    bcastDelivered' = bcastDelivered,
    bcastMissed' = bcastMissed,
    arm64ReorderBug' = arm64ReorderBug,
    fault' = fault,
  }

  action lockfreeSegPush = all {
    markActive,
    segQueued < 16,
    markActive' = markActive,
    segQueued' = segQueued + 1,
    quiescence' = quiescence + 1,
    headTag' = headTag + 1,
    prevHeadTag' = headTag,
    refcntStillPending' = refcntStillPending,
    cardDirty' = cardDirty,
    cardCleanFlag' = cardCleanFlag,
    enclaveActive' = enclaveActive,
    staticScratchBufs' = staticScratchBufs,
    boundsOobUnchecked' = boundsOobUnchecked,
    bcastWriteSeq' = bcastWriteSeq,
    bcastCursorPos' = bcastCursorPos,
    bcastDelivered' = bcastDelivered,
    bcastMissed' = bcastMissed,
    arm64ReorderBug' = arm64ReorderBug,
    fault' = fault,
  }

  action lockfreeSegPopAndFinish = all {
    markActive,
    segQueued > 0,
    quiescence >= segQueued,
    markActive' = markActive,
    segQueued' = segQueued - 1,
    quiescence' = quiescence - 1,
    headTag' = headTag + 1,
    prevHeadTag' = headTag,
    refcntStillPending' = refcntStillPending,
    cardDirty' = cardDirty,
    cardCleanFlag' = cardCleanFlag,
    enclaveActive' = enclaveActive,
    staticScratchBufs' = staticScratchBufs,
    boundsOobUnchecked' = boundsOobUnchecked,
    bcastWriteSeq' = bcastWriteSeq,
    bcastCursorPos' = bcastCursorPos,
    bcastDelivered' = bcastDelivered,
    bcastMissed' = bcastMissed,
    arm64ReorderBug' = arm64ReorderBug,
    fault' = fault,
  }

  action finishMajorMark = all {
    markActive,
    segQueued == 0,
    quiescence == 0,
    refcntStillPending == 0,
    markActive' = false,
    segQueued' = 0,
    quiescence' = 0,
    headTag' = headTag,
    prevHeadTag' = prevHeadTag,
    refcntStillPending' = 0,
    cardDirty' = cardDirty,
    cardCleanFlag' = cardCleanFlag,
    enclaveActive' = enclaveActive,
    staticScratchBufs' = staticScratchBufs,
    boundsOobUnchecked' = boundsOobUnchecked,
    bcastWriteSeq' = bcastWriteSeq,
    bcastCursorPos' = bcastCursorPos,
    bcastDelivered' = bcastDelivered,
    bcastMissed' = bcastMissed,
    arm64ReorderBug' = arm64ReorderBug,
    fault' = fault,
  }

  action writeBarrierDirtyCard = all {
    markActive' = markActive,
    segQueued' = segQueued,
    quiescence' = quiescence,
    headTag' = headTag,
    prevHeadTag' = prevHeadTag,
    refcntStillPending' = refcntStillPending,
    cardDirty' = true,
    cardCleanFlag' = false,
    enclaveActive' = enclaveActive,
    staticScratchBufs' = staticScratchBufs,
    boundsOobUnchecked' = boundsOobUnchecked,
    bcastWriteSeq' = bcastWriteSeq,
    bcastCursorPos' = bcastCursorPos,
    bcastDelivered' = bcastDelivered,
    bcastMissed' = bcastMissed,
    arm64ReorderBug' = arm64ReorderBug,
    fault' = fault,
  }

  action lazyCardReset = all {
    not(cardCleanFlag),
    markActive' = markActive,
    segQueued' = segQueued,
    quiescence' = quiescence,
    headTag' = headTag,
    prevHeadTag' = prevHeadTag,
    refcntStillPending' = refcntStillPending,
    cardDirty' = false,
    cardCleanFlag' = true,
    enclaveActive' = enclaveActive,
    staticScratchBufs' = staticScratchBufs,
    boundsOobUnchecked' = boundsOobUnchecked,
    bcastWriteSeq' = bcastWriteSeq,
    bcastCursorPos' = bcastCursorPos,
    bcastDelivered' = bcastDelivered,
    bcastMissed' = bcastMissed,
    arm64ReorderBug' = arm64ReorderBug,
    fault' = fault,
  }

  action enterBareReentrantEnclave = all {
    not(enclaveActive),
    markActive' = markActive,
    segQueued' = segQueued,
    quiescence' = quiescence,
    headTag' = headTag,
    prevHeadTag' = prevHeadTag,
    refcntStillPending' = refcntStillPending,
    cardDirty' = cardDirty,
    cardCleanFlag' = cardCleanFlag,
    enclaveActive' = true,
    staticScratchBufs' = 0,
    boundsOobUnchecked' = false,
    bcastWriteSeq' = bcastWriteSeq,
    bcastCursorPos' = bcastCursorPos,
    bcastDelivered' = bcastDelivered,
    bcastMissed' = bcastMissed,
    arm64ReorderBug' = arm64ReorderBug,
    fault' = fault,
  }

  action exitBareReentrantEnclave = all {
    enclaveActive,
    markActive' = markActive,
    segQueued' = segQueued,
    quiescence' = quiescence,
    headTag' = headTag,
    prevHeadTag' = prevHeadTag,
    refcntStillPending' = refcntStillPending,
    cardDirty' = cardDirty,
    cardCleanFlag' = cardCleanFlag,
    enclaveActive' = false,
    staticScratchBufs' = 0,
    boundsOobUnchecked' = false,
    bcastWriteSeq' = bcastWriteSeq,
    bcastCursorPos' = bcastCursorPos,
    bcastDelivered' = bcastDelivered,
    bcastMissed' = bcastMissed,
    arm64ReorderBug' = arm64ReorderBug,
    fault' = fault,
  }

  action structBcastPublish = all {
    bcastWriteSeq < 100,
    markActive' = markActive,
    segQueued' = segQueued,
    quiescence' = quiescence,
    headTag' = headTag,
    prevHeadTag' = prevHeadTag,
    refcntStillPending' = refcntStillPending,
    cardDirty' = cardDirty,
    cardCleanFlag' = cardCleanFlag,
    enclaveActive' = enclaveActive,
    staticScratchBufs' = staticScratchBufs,
    boundsOobUnchecked' = boundsOobUnchecked,
    bcastWriteSeq' = bcastWriteSeq + 1,
    bcastCursorPos' = bcastCursorPos,
    bcastDelivered' = bcastDelivered,
    bcastMissed' = bcastMissed,
    arm64ReorderBug' = arm64ReorderBug,
    fault' = fault,
  }

  action structBcastReadDelivered = all {
    bcastCursorPos < bcastWriteSeq,
    markActive' = markActive,
    segQueued' = segQueued,
    quiescence' = quiescence,
    headTag' = headTag,
    prevHeadTag' = prevHeadTag,
    refcntStillPending' = refcntStillPending,
    cardDirty' = cardDirty,
    cardCleanFlag' = cardCleanFlag,
    enclaveActive' = enclaveActive,
    staticScratchBufs' = staticScratchBufs,
    boundsOobUnchecked' = boundsOobUnchecked,
    bcastWriteSeq' = bcastWriteSeq,
    bcastCursorPos' = bcastCursorPos + 1,
    bcastDelivered' = bcastDelivered + 1,
    bcastMissed' = bcastMissed,
    arm64ReorderBug' = arm64ReorderBug,
    fault' = fault,
  }

  action structBcastReadMissed = all {
    bcastCursorPos < bcastWriteSeq,
    markActive' = markActive,
    segQueued' = segQueued,
    quiescence' = quiescence,
    headTag' = headTag,
    prevHeadTag' = prevHeadTag,
    refcntStillPending' = refcntStillPending,
    cardDirty' = cardDirty,
    cardCleanFlag' = cardCleanFlag,
    enclaveActive' = enclaveActive,
    staticScratchBufs' = staticScratchBufs,
    boundsOobUnchecked' = boundsOobUnchecked,
    bcastWriteSeq' = bcastWriteSeq,
    bcastCursorPos' = bcastCursorPos + 1,
    bcastDelivered' = bcastDelivered,
    bcastMissed' = bcastMissed + 1,
    arm64ReorderBug' = arm64ReorderBug,
    fault' = fault,
  }

  action step = any {
    startMajorMarkWithImSync2,
    lockfreeSegPush,
    lockfreeSegPopAndFinish,
    finishMajorMark,
    writeBarrierDirtyCard,
    lazyCardReset,
    enterBareReentrantEnclave,
    exitBareReentrantEnclave,
    structBcastPublish,
    structBcastReadDelivered,
    structBcastReadMissed,
  }

  // Adversarial negative mutant transitions (used by aggressive Quint refutation goals)
  action mutSegPushPublishBeforeQuiescence = all {
    markActive,
    markActive' = markActive,
    segQueued' = segQueued + 1,
    quiescence' = quiescence,
    headTag' = headTag + 1,
    prevHeadTag' = headTag,
    refcntStillPending' = refcntStillPending,
    cardDirty' = cardDirty,
    cardCleanFlag' = cardCleanFlag,
    enclaveActive' = enclaveActive,
    staticScratchBufs' = staticScratchBufs,
    boundsOobUnchecked' = boundsOobUnchecked,
    bcastWriteSeq' = bcastWriteSeq,
    bcastCursorPos' = bcastCursorPos,
    bcastDelivered' = bcastDelivered,
    bcastMissed' = bcastMissed,
    arm64ReorderBug' = arm64ReorderBug,
    fault' = 1,
  }

  action mutArm64RelaxedMarkPop = all {
    markActive,
    markActive' = markActive,
    segQueued' = segQueued,
    quiescence' = quiescence,
    headTag' = headTag,
    prevHeadTag' = prevHeadTag,
    refcntStillPending' = refcntStillPending,
    cardDirty' = cardDirty,
    cardCleanFlag' = cardCleanFlag,
    enclaveActive' = enclaveActive,
    staticScratchBufs' = staticScratchBufs,
    boundsOobUnchecked' = boundsOobUnchecked,
    bcastWriteSeq' = bcastWriteSeq,
    bcastCursorPos' = bcastCursorPos,
    bcastDelivered' = bcastDelivered,
    bcastMissed' = bcastMissed,
    arm64ReorderBug' = true,
    fault' = 8,
  }

  action stepMutSegQuiescence = any { step, mutSegPushPublishBeforeQuiescence }
  action stepMutArm64Pop = any { step, mutArm64RelaxedMarkPop }

  val invQuiescenceDominates = quiescence >= segQueued
  val invAbaTagStrict = headTag > prevHeadTag
  val invCardCleanSound = cardCleanFlag implies not(cardDirty)
  val invReentrantNoStatic = enclaveActive implies (staticScratchBufs == 0 and not(boundsOobUnchecked))
  val invBcastAccounting = bcastDelivered + bcastMissed == bcastCursorPos and bcastCursorPos <= bcastWriteSeq
  val invArm64AcquireSound = not(arm64ReorderBug)

  val invSafe = and {
    fault == 0,
    invQuiescenceDominates,
    invAbaTagStrict,
    invCardCleanSound,
    invReentrantNoStatic,
    invBcastAccounting,
    invArm64AcquireSound,
  }
}
