// -*- mode: quint -*-
// Multi-actor SMP specification for seqlock-guarded lock-free symbol/keyword
// table lookup, resize publication, and DRF-0 `___SYMBOLINTERNEDP` /
// `___KEYWORDINTERNEDP` reads (`lib/_mem/symbols-and-keywords.inc.c`,
// `include/_gambit/memory_state.h.in`, `include/_gambit/gvm_operations_objects.h.in`).

module symkey_lockfree_seqlock_smp {

  val READER_IDLE   = 0
  val READER_SEQ    = 1
  val READER_WALK   = 2

  var resizeSeq         : int
  var tableGen          : int
  var resizing          : bool
  var relinked          : bool
  var nodeInit          : bool
  var nodePublished     : bool

  var readerPhase       : int
  var readerSeq1        : int
  var readerTableGen    : int

  var uninitObserved    : bool
  var cycleLivelock     : bool
  var falseMiss         : bool
  var internedPredRace  : bool

  action init = all {
    resizeSeq'        = 0,
    tableGen'         = 0,
    resizing'         = false,
    relinked'         = false,
    nodeInit'         = false,
    nodePublished'    = false,
    readerPhase'      = READER_IDLE,
    readerSeq1'       = 0,
    readerTableGen'   = 0,
    uninitObserved'   = false,
    cycleLivelock'    = false,
    falseMiss'        = false,
    internedPredRace' = false,
  }

  // Writer initializes permanent NAME/HASH then publishes node with RELEASE.
  action writerInternNode = all {
    not(resizing),
    not(nodePublished),
    resizeSeq'        = resizeSeq,
    tableGen'         = tableGen,
    resizing'         = resizing,
    relinked'         = relinked,
    nodeInit'         = true,
    nodePublished'    = true,
    readerPhase'      = readerPhase,
    readerSeq1'       = readerSeq1,
    readerTableGen'   = readerTableGen,
    uninitObserved'   = uninitObserved,
    cycleLivelock'    = cycleLivelock,
    falseMiss'        = falseMiss,
    internedPredRace' = internedPredRace,
  }

  // Writer begins resize: increments seq even -> odd with RELEASE + full barrier
  // strictly before mutating any existing ___SYMKEY_NEXT_FIELD link.
  action writerBeginResize = all {
    not(resizing),
    nodePublished,
    resizeSeq % 2 == 0,
    resizeSeq'        = resizeSeq + 1,
    tableGen'         = tableGen,
    resizing'         = true,
    relinked'         = false,
    nodeInit'         = nodeInit,
    nodePublished'    = nodePublished,
    readerPhase'      = readerPhase,
    readerSeq1'       = readerSeq1,
    readerTableGen'   = readerTableGen,
    uninitObserved'   = uninitObserved,
    cycleLivelock'    = cycleLivelock,
    falseMiss'        = falseMiss,
    internedPredRace' = internedPredRace,
  }

  // Writer relinks ___SYMKEY_NEXT_FIELD with RELEASE while seq is odd.
  action writerRelinkNext = all {
    resizing,
    resizeSeq % 2 == 1,
    not(relinked),
    resizeSeq'        = resizeSeq,
    tableGen'         = tableGen,
    resizing'         = resizing,
    relinked'         = true,
    nodeInit'         = nodeInit,
    nodePublished'    = nodePublished,
    readerPhase'      = readerPhase,
    readerSeq1'       = readerSeq1,
    readerTableGen'   = readerTableGen,
    uninitObserved'   = uninitObserved,
    cycleLivelock'    = cycleLivelock,
    falseMiss'        = falseMiss,
    internedPredRace' = internedPredRace,
  }

  // Writer publishes newtbl with RELEASE and bumps seq odd -> even with RELEASE.
  action writerPublishAndEndResize = all {
    resizing,
    relinked,
    resizeSeq % 2 == 1,
    resizeSeq'        = resizeSeq + 1,
    tableGen'         = tableGen + 1,
    resizing'         = false,
    relinked'         = false,
    nodeInit'         = nodeInit,
    nodePublished'    = nodePublished,
    readerPhase'      = readerPhase,
    readerSeq1'       = readerSeq1,
    readerTableGen'   = readerTableGen,
    uninitObserved'   = uninitObserved,
    cycleLivelock'    = cycleLivelock,
    falseMiss'        = falseMiss,
    internedPredRace' = internedPredRace,
  }

  // Lock-free reader loads seq1 via ACQUIRE; bails immediately if odd.
  action readerLoadSeq = all {
    readerPhase == READER_IDLE,
    if (resizeSeq % 2 == 1) all {
      resizeSeq'        = resizeSeq,
      tableGen'         = tableGen,
      resizing'         = resizing,
      relinked'         = relinked,
      nodeInit'         = nodeInit,
      nodePublished'    = nodePublished,
      readerPhase'      = READER_IDLE,
      readerSeq1'       = 0,
      readerTableGen'   = 0,
      uninitObserved'   = uninitObserved,
      cycleLivelock'    = cycleLivelock,
      falseMiss'        = falseMiss,
      internedPredRace' = internedPredRace,
    } else all {
      resizeSeq'        = resizeSeq,
      tableGen'         = tableGen,
      resizing'         = resizing,
      relinked'         = relinked,
      nodeInit'         = nodeInit,
      nodePublished'    = nodePublished,
      readerPhase'      = READER_SEQ,
      readerSeq1'       = resizeSeq,
      readerTableGen'   = tableGen,
      uninitObserved'   = uninitObserved,
      cycleLivelock'    = cycleLivelock,
      falseMiss'        = falseMiss,
      internedPredRace' = internedPredRace,
    }
  }

  // Lock-free reader loads bucket head via ACQUIRE and inspects immutable NAME.
  action readerLoadHead = all {
    readerPhase == READER_SEQ,
    resizeSeq'        = resizeSeq,
    tableGen'         = tableGen,
    resizing'         = resizing,
    relinked'         = relinked,
    nodeInit'         = nodeInit,
    nodePublished'    = nodePublished,
    readerPhase'      = READER_WALK,
    readerSeq1'       = readerSeq1,
    readerTableGen'   = readerTableGen,
    uninitObserved'   = if (nodePublished and not(nodeInit)) true else uninitObserved,
    cycleLivelock'    = cycleLivelock,
    falseMiss'        = falseMiss,
    internedPredRace' = internedPredRace,
  }

  // Lock-free reader advances NEXT and re-checks seq == readerSeq1 on every step.
  action readerWalkOrFinishSafe = all {
    readerPhase == READER_WALK,
    if (resizeSeq != readerSeq1) all {
      // Observed concurrent resize -> immediate bailout to GLOBAL_MEM_LOCK() slow path.
      resizeSeq'        = resizeSeq,
      tableGen'         = tableGen,
      resizing'         = resizing,
      relinked'         = relinked,
      nodeInit'         = nodeInit,
      nodePublished'    = nodePublished,
      readerPhase'      = READER_IDLE,
      readerSeq1'       = 0,
      readerTableGen'   = 0,
      uninitObserved'   = uninitObserved,
      cycleLivelock'    = cycleLivelock,
      falseMiss'        = falseMiss,
      internedPredRace' = internedPredRace,
    } else all {
      // Stable even seq from start through walk -> linearizable hit or confirmed miss.
      resizeSeq'        = resizeSeq,
      tableGen'         = tableGen,
      resizing'         = resizing,
      relinked'         = relinked,
      nodeInit'         = nodeInit,
      nodePublished'    = nodePublished,
      readerPhase'      = READER_IDLE,
      readerSeq1'       = 0,
      readerTableGen'   = 0,
      uninitObserved'   = uninitObserved,
      cycleLivelock'    = cycleLivelock,
      falseMiss'        = if (readerTableGen != tableGen) true else falseMiss,
      internedPredRace' = internedPredRace,
    }
  }

  // Atomic ACQUIRE predicate read (___SYMBOLINTERNEDP / ___KEYWORDINTERNEDP).
  action readerCheckInternedPredSafe = all {
    nodePublished,
    resizeSeq'        = resizeSeq,
    tableGen'         = tableGen,
    resizing'         = resizing,
    relinked'         = relinked,
    nodeInit'         = nodeInit,
    nodePublished'    = nodePublished,
    readerPhase'      = readerPhase,
    readerSeq1'       = readerSeq1,
    readerTableGen'   = readerTableGen,
    uninitObserved'   = uninitObserved,
    cycleLivelock'    = cycleLivelock,
    falseMiss'        = falseMiss,
    internedPredRace' = internedPredRace,
  }

  // --- Adversarial negative mutant actions (must violate invAll) ---

  action buggyDropNodePublishRelease = all {
    not(nodeInit),
    resizeSeq'        = resizeSeq,
    tableGen'         = tableGen,
    resizing'         = resizing,
    relinked'         = relinked,
    nodeInit'         = false,
    nodePublished'    = true,
    readerPhase'      = readerPhase,
    readerSeq1'       = readerSeq1,
    readerTableGen'   = readerTableGen,
    uninitObserved'   = true,
    cycleLivelock'    = cycleLivelock,
    falseMiss'        = falseMiss,
    internedPredRace' = internedPredRace,
  }

  action buggyRelinkBeforeOddSeq = all {
    readerPhase == READER_WALK,
    resizeSeq == readerSeq1,
    resizeSeq % 2 == 0,
    resizeSeq'        = resizeSeq,
    tableGen'         = tableGen,
    resizing'         = true,
    relinked'         = true,
    nodeInit'         = nodeInit,
    nodePublished'    = nodePublished,
    readerPhase'      = readerPhase,
    readerSeq1'       = readerSeq1,
    readerTableGen'   = readerTableGen,
    uninitObserved'   = uninitObserved,
    cycleLivelock'    = true,
    falseMiss'        = falseMiss,
    internedPredRace' = internedPredRace,
  }

  action buggySkipMidWalkSeqCheck = all {
    readerPhase == READER_WALK,
    relinked,
    resizeSeq'        = resizeSeq,
    tableGen'         = tableGen,
    resizing'         = resizing,
    relinked'         = relinked,
    nodeInit'         = nodeInit,
    nodePublished'    = nodePublished,
    readerPhase'      = READER_WALK,
    readerSeq1'       = readerSeq1,
    readerTableGen'   = readerTableGen,
    uninitObserved'   = uninitObserved,
    cycleLivelock'    = true,
    falseMiss'        = falseMiss,
    internedPredRace' = internedPredRace,
  }

  action buggySkipFinalSeqCheck = all {
    readerPhase == READER_WALK,
    readerTableGen != tableGen,
    resizeSeq'        = resizeSeq,
    tableGen'         = tableGen,
    resizing'         = resizing,
    relinked'         = relinked,
    nodeInit'         = nodeInit,
    nodePublished'    = nodePublished,
    readerPhase'      = READER_IDLE,
    readerSeq1'       = 0,
    readerTableGen'   = 0,
    uninitObserved'   = uninitObserved,
    cycleLivelock'    = cycleLivelock,
    falseMiss'        = true,
    internedPredRace' = internedPredRace,
  }

  action buggyPlainInternedPredRead = all {
    relinked,
    resizeSeq'        = resizeSeq,
    tableGen'         = tableGen,
    resizing'         = resizing,
    relinked'         = relinked,
    nodeInit'         = nodeInit,
    nodePublished'    = nodePublished,
    readerPhase'      = readerPhase,
    readerSeq1'       = readerSeq1,
    readerTableGen'   = readerTableGen,
    uninitObserved'   = uninitObserved,
    cycleLivelock'    = cycleLivelock,
    falseMiss'        = falseMiss,
    internedPredRace' = true,
  }

  action step = any {
    writerInternNode,
    writerBeginResize,
    writerRelinkNext,
    writerPublishAndEndResize,
    readerLoadSeq,
    readerLoadHead,
    readerWalkOrFinishSafe,
    readerCheckInternedPredSafe,
  }

  action stepMutantDropRelease = any { step, buggyDropNodePublishRelease }
  action stepMutantRelinkBeforeOdd = any { step, buggyRelinkBeforeOddSeq }
  action stepMutantSkipMidWalk = any { step, buggySkipMidWalkSeqCheck }
  action stepMutantSkipFinalCheck = any { step, buggySkipFinalSeqCheck }
  action stepMutantPlainPredRead = any { step, buggyPlainInternedPredRead }

  val invNoUninitRead = not(uninitObserved)
  val invNoResizeCycle = not(cycleLivelock)
  val invNoFalseMiss = not(falseMiss)
  val invNoInternedPredRace = not(internedPredRace)
  val invAll = and(
    invNoUninitRead,
    invNoResizeCycle,
    invNoFalseMiss,
    invNoInternedPredRace
  )
}
