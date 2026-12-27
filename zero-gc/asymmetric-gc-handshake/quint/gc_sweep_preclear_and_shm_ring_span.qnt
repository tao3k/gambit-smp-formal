// Quint adversarial model for Concurrent Sweep Mark-Bit Pre-Clear, Single-Pass
// Sweep Finalize, Safe ZGC_RESTRICT Alias Discipline, and Zero-Copy SHM SPSC
// Ring Span Reserve/Commit/Peek/Release Custody.
module gc_sweep_preclear_and_shm_ring_span {
  // Core GC sweep pre-clear + single-pass finalize state
  var gcPhase: int            // 0=IDLE, 1=MARK, 2=SWEEP
  var markBitsDirty: bool     // true if any bit in section bitmap is non-zero
  var markBitsCleanFlag: bool // mirrors sec->major_mark_bits_clean
  var sweepDeadSecs: int      // atomic major_sweep_dead_secs_
  var secIsDeadRole4: bool    // sec->gc_role == 4
  var staleBitObserved: bool
  var deadSecFinalizedWrong: bool

  // SHM SPSC Ring zero-copy span state
  var ringTail: int
  var ringHead: int
  var ringCap: int
  var activePins: int
  var detached: bool
  var unmapped: bool
  var prodSpanActive: bool
  var consSpanActive: bool
  var pinLeakFault: bool
  var uafFault: bool

  action init = all {
    gcPhase' = 0,
    markBitsDirty' = false,
    markBitsCleanFlag' = true,
    sweepDeadSecs' = 0,
    secIsDeadRole4' = false,
    staleBitObserved' = false,
    deadSecFinalizedWrong' = false,
    ringTail' = 0,
    ringHead' = 0,
    ringCap' = 4,
    activePins' = 0,
    detached' = false,
    unmapped' = false,
    prodSpanActive' = false,
    consSpanActive' = false,
    pinLeakFault' = false,
    uafFault' = false,
  }

  // Start Major IM: clear mark bits iff markBitsCleanFlag == false, then reset clean flag
  action startMajorIm = {
    val clearedDirty = if (markBitsCleanFlag) markBitsDirty else false
    all {
      gcPhase == 0,
      staleBitObserved' = (staleBitObserved or clearedDirty),
      markBitsDirty' = clearedDirty,
      markBitsCleanFlag' = false,
      sweepDeadSecs' = 0,
      secIsDeadRole4' = false,
      gcPhase' = 1,
      deadSecFinalizedWrong' = deadSecFinalizedWrong,
      ringTail' = ringTail, ringHead' = ringHead, ringCap' = ringCap,
      activePins' = activePins, detached' = detached, unmapped' = unmapped,
      prodSpanActive' = prodSpanActive, consSpanActive' = consSpanActive,
      pinLeakFault' = pinLeakFault, uafFault' = uafFault,
    }
  }

  // Concurrent marker sets a mark bit during MARK
  action markSetBit = all {
    gcPhase == 1,
    markBitsDirty' = true,
    gcPhase' = gcPhase, markBitsCleanFlag' = markBitsCleanFlag,
    sweepDeadSecs' = sweepDeadSecs, secIsDeadRole4' = secIsDeadRole4,
    staleBitObserved' = staleBitObserved, deadSecFinalizedWrong' = deadSecFinalizedWrong,
    ringTail' = ringTail, ringHead' = ringHead, ringCap' = ringCap,
    activePins' = activePins, detached' = detached, unmapped' = unmapped,
    prodSpanActive' = prodSpanActive, consSpanActive' = consSpanActive,
    pinLeakFault' = pinLeakFault, uafFault' = uafFault,
  }

  // Mid-mark FULL GC abort: returns to IDLE while markBitsCleanFlag stays false!
  action abortOnFullGc = all {
    gcPhase == 1,
    gcPhase' = 0,
    markBitsDirty' = markBitsDirty,
    markBitsCleanFlag' = markBitsCleanFlag,
    sweepDeadSecs' = 0,
    secIsDeadRole4' = false,
    staleBitObserved' = staleBitObserved, deadSecFinalizedWrong' = deadSecFinalizedWrong,
    ringTail' = ringTail, ringHead' = ringHead, ringCap' = ringCap,
    activePins' = activePins, detached' = detached, unmapped' = unmapped,
    prodSpanActive' = prodSpanActive, consSpanActive' = consSpanActive,
    pinLeakFault' = pinLeakFault, uafFault' = uafFault,
  }

  // Transition MARK -> SWEEP
  action enterSweep = all {
    gcPhase == 1,
    gcPhase' = 2,
    markBitsDirty' = markBitsDirty, markBitsCleanFlag' = markBitsCleanFlag,
    sweepDeadSecs' = 0, secIsDeadRole4' = false,
    staleBitObserved' = staleBitObserved, deadSecFinalizedWrong' = deadSecFinalizedWrong,
    ringTail' = ringTail, ringHead' = ringHead, ringCap' = ringCap,
    activePins' = activePins, detached' = detached, unmapped' = unmapped,
    prodSpanActive' = prodSpanActive, consSpanActive' = consSpanActive,
    pinLeakFault' = pinLeakFault, uafFault' = uafFault,
  }

  // Sweep section with live objects: pre-clear mark bits in parallel and set clean flag
  action sweepLiveSection = all {
    gcPhase == 2,
    markBitsDirty,
    markBitsDirty' = false,
    markBitsCleanFlag' = true,
    secIsDeadRole4' = false,
    sweepDeadSecs' = sweepDeadSecs,
    gcPhase' = 2,
    staleBitObserved' = staleBitObserved, deadSecFinalizedWrong' = deadSecFinalizedWrong,
    ringTail' = ringTail, ringHead' = ringHead, ringCap' = ringCap,
    activePins' = activePins, detached' = detached, unmapped' = unmapped,
    prodSpanActive' = prodSpanActive, consSpanActive' = consSpanActive,
    pinLeakFault' = pinLeakFault, uafFault' = uafFault,
  }

  // Sweep 100%-dead section: bitmap already all-zero -> mark clean, role=4, deadSecs++
  action sweepDeadSection = all {
    gcPhase == 2,
    not(markBitsDirty),
    not(secIsDeadRole4),
    markBitsDirty' = false,
    markBitsCleanFlag' = true,
    secIsDeadRole4' = true,
    sweepDeadSecs' = sweepDeadSecs + 1,
    gcPhase' = 2,
    staleBitObserved' = staleBitObserved, deadSecFinalizedWrong' = deadSecFinalizedWrong,
    ringTail' = ringTail, ringHead' = ringHead, ringCap' = ringCap,
    activePins' = activePins, detached' = detached, unmapped' = unmapped,
    prodSpanActive' = prodSpanActive, consSpanActive' = consSpanActive,
    pinLeakFault' = pinLeakFault, uafFault' = uafFault,
  }

  // Zero-STW single-pass finalize: allowed strictly when sweepDeadSecs == 0 and markBitsCleanFlag
  action zeroStwFinalizeSweep = all {
    gcPhase == 2,
    markBitsCleanFlag,
    sweepDeadSecs == 0,
    deadSecFinalizedWrong' = (deadSecFinalizedWrong or secIsDeadRole4),
    gcPhase' = 0,
    markBitsDirty' = markBitsDirty, markBitsCleanFlag' = markBitsCleanFlag,
    sweepDeadSecs' = 0, secIsDeadRole4' = secIsDeadRole4,
    staleBitObserved' = staleBitObserved,
    ringTail' = ringTail, ringHead' = ringHead, ringCap' = ringCap,
    activePins' = activePins, detached' = detached, unmapped' = unmapped,
    prodSpanActive' = prodSpanActive, consSpanActive' = consSpanActive,
    pinLeakFault' = pinLeakFault, uafFault' = uafFault,
  }

  // STW Phase D finalize unlinks dead role-4 sections
  action stwPhaseDFinalize = all {
    gcPhase == 2,
    markBitsCleanFlag,
    sweepDeadSecs > 0,
    gcPhase' = 0,
    secIsDeadRole4' = false,
    sweepDeadSecs' = 0,
    markBitsDirty' = markBitsDirty, markBitsCleanFlag' = markBitsCleanFlag,
    staleBitObserved' = staleBitObserved, deadSecFinalizedWrong' = deadSecFinalizedWrong,
    ringTail' = ringTail, ringHead' = ringHead, ringCap' = ringCap,
    activePins' = activePins, detached' = detached, unmapped' = unmapped,
    prodSpanActive' = prodSpanActive, consSpanActive' = consSpanActive,
    pinLeakFault' = pinLeakFault, uafFault' = uafFault,
  }

  // SHM Ring Producer Reserve Span (rejects if detached, full, or already reserved)
  action ringReserveSpan = all {
    not(detached),
    not(prodSpanActive),
    ringTail - ringHead < ringCap,
    prodSpanActive' = true,
    activePins' = activePins + 1,
    gcPhase' = gcPhase, markBitsDirty' = markBitsDirty, markBitsCleanFlag' = markBitsCleanFlag,
    sweepDeadSecs' = sweepDeadSecs, secIsDeadRole4' = secIsDeadRole4,
    staleBitObserved' = staleBitObserved, deadSecFinalizedWrong' = deadSecFinalizedWrong,
    ringTail' = ringTail, ringHead' = ringHead, ringCap' = ringCap,
    detached' = detached, unmapped' = unmapped, consSpanActive' = consSpanActive,
    pinLeakFault' = pinLeakFault, uafFault' = uafFault,
  }

  // SHM Ring Producer Commit Span (advances tail + releases pin)
  action ringCommitSpan = all {
    prodSpanActive,
    prodSpanActive' = false,
    ringTail' = ringTail + 1,
    activePins' = activePins - 1,
    uafFault' = (uafFault or unmapped),
    gcPhase' = gcPhase, markBitsDirty' = markBitsDirty, markBitsCleanFlag' = markBitsCleanFlag,
    sweepDeadSecs' = sweepDeadSecs, secIsDeadRole4' = secIsDeadRole4,
    staleBitObserved' = staleBitObserved, deadSecFinalizedWrong' = deadSecFinalizedWrong,
    ringHead' = ringHead, ringCap' = ringCap,
    detached' = detached, unmapped' = unmapped, consSpanActive' = consSpanActive,
    pinLeakFault' = pinLeakFault,
  }

  // SHM Ring Producer Abort Span (releases pin without advancing tail)
  action ringAbortSpan = all {
    prodSpanActive,
    prodSpanActive' = false,
    activePins' = activePins - 1,
    gcPhase' = gcPhase, markBitsDirty' = markBitsDirty, markBitsCleanFlag' = markBitsCleanFlag,
    sweepDeadSecs' = sweepDeadSecs, secIsDeadRole4' = secIsDeadRole4,
    staleBitObserved' = staleBitObserved, deadSecFinalizedWrong' = deadSecFinalizedWrong,
    ringTail' = ringTail, ringHead' = ringHead, ringCap' = ringCap,
    detached' = detached, unmapped' = unmapped, consSpanActive' = consSpanActive,
    pinLeakFault' = pinLeakFault, uafFault' = uafFault,
  }

  // SHM Ring Consumer Peek Span
  action ringPeekSpan = all {
    not(detached),
    not(consSpanActive),
    ringHead < ringTail,
    consSpanActive' = true,
    activePins' = activePins + 1,
    gcPhase' = gcPhase, markBitsDirty' = markBitsDirty, markBitsCleanFlag' = markBitsCleanFlag,
    sweepDeadSecs' = sweepDeadSecs, secIsDeadRole4' = secIsDeadRole4,
    staleBitObserved' = staleBitObserved, deadSecFinalizedWrong' = deadSecFinalizedWrong,
    ringTail' = ringTail, ringHead' = ringHead, ringCap' = ringCap,
    detached' = detached, unmapped' = unmapped, prodSpanActive' = prodSpanActive,
    pinLeakFault' = pinLeakFault, uafFault' = uafFault,
  }

  // SHM Ring Consumer Release Span
  action ringReleaseSpan = all {
    consSpanActive,
    consSpanActive' = false,
    ringHead' = ringHead + 1,
    activePins' = activePins - 1,
    uafFault' = (uafFault or unmapped),
    gcPhase' = gcPhase, markBitsDirty' = markBitsDirty, markBitsCleanFlag' = markBitsCleanFlag,
    sweepDeadSecs' = sweepDeadSecs, secIsDeadRole4' = secIsDeadRole4,
    staleBitObserved' = staleBitObserved, deadSecFinalizedWrong' = deadSecFinalizedWrong,
    ringTail' = ringTail, ringCap' = ringCap,
    detached' = detached, unmapped' = unmapped, prodSpanActive' = prodSpanActive,
    pinLeakFault' = pinLeakFault,
  }

  action ringDetach = all {
    not(detached),
    detached' = true,
    gcPhase' = gcPhase, markBitsDirty' = markBitsDirty, markBitsCleanFlag' = markBitsCleanFlag,
    sweepDeadSecs' = sweepDeadSecs, secIsDeadRole4' = secIsDeadRole4,
    staleBitObserved' = staleBitObserved, deadSecFinalizedWrong' = deadSecFinalizedWrong,
    ringTail' = ringTail, ringHead' = ringHead, ringCap' = ringCap,
    activePins' = activePins, unmapped' = unmapped,
    prodSpanActive' = prodSpanActive, consSpanActive' = consSpanActive,
    pinLeakFault' = pinLeakFault, uafFault' = uafFault,
  }

  action ringUnmap = all {
    detached,
    activePins == 0,
    not(unmapped),
    unmapped' = true,
    gcPhase' = gcPhase, markBitsDirty' = markBitsDirty, markBitsCleanFlag' = markBitsCleanFlag,
    sweepDeadSecs' = sweepDeadSecs, secIsDeadRole4' = secIsDeadRole4,
    staleBitObserved' = staleBitObserved, deadSecFinalizedWrong' = deadSecFinalizedWrong,
    ringTail' = ringTail, ringHead' = ringHead, ringCap' = ringCap,
    activePins' = activePins, detached' = detached,
    prodSpanActive' = prodSpanActive, consSpanActive' = consSpanActive,
    pinLeakFault' = pinLeakFault, uafFault' = uafFault,
  }

  action step = any {
    startMajorIm, markSetBit, abortOnFullGc, enterSweep,
    sweepLiveSection, sweepDeadSection, zeroStwFinalizeSweep, stwPhaseDFinalize,
    ringReserveSpan, ringCommitSpan, ringAbortSpan,
    ringPeekSpan, ringReleaseSpan, ringDetach, ringUnmap,
  }

  // --- 6 Adversarial Mutant Actions ---
  action mut_skip_clean_reset = all {
    gcPhase == 0,
    staleBitObserved' = true,
    gcPhase' = 1, markBitsDirty' = markBitsDirty, markBitsCleanFlag' = true,
    sweepDeadSecs' = 0, secIsDeadRole4' = false, deadSecFinalizedWrong' = deadSecFinalizedWrong,
    ringTail' = ringTail, ringHead' = ringHead, ringCap' = ringCap,
    activePins' = activePins, detached' = detached, unmapped' = unmapped,
    prodSpanActive' = prodSpanActive, consSpanActive' = consSpanActive,
    pinLeakFault' = pinLeakFault, uafFault' = uafFault,
  }

  action mut_finalize_ignore_dead_secs = all {
    gcPhase == 2,
    secIsDeadRole4,
    deadSecFinalizedWrong' = true,
    gcPhase' = 0, markBitsDirty' = markBitsDirty, markBitsCleanFlag' = markBitsCleanFlag,
    sweepDeadSecs' = sweepDeadSecs, secIsDeadRole4' = secIsDeadRole4,
    staleBitObserved' = staleBitObserved,
    ringTail' = ringTail, ringHead' = ringHead, ringCap' = ringCap,
    activePins' = activePins, detached' = detached, unmapped' = unmapped,
    prodSpanActive' = prodSpanActive, consSpanActive' = consSpanActive,
    pinLeakFault' = pinLeakFault, uafFault' = uafFault,
  }

  action mut_ring_double_reserve_leak = all {
    prodSpanActive,
    pinLeakFault' = true,
    activePins' = activePins + 1,
    gcPhase' = gcPhase, markBitsDirty' = markBitsDirty, markBitsCleanFlag' = markBitsCleanFlag,
    sweepDeadSecs' = sweepDeadSecs, secIsDeadRole4' = secIsDeadRole4,
    staleBitObserved' = staleBitObserved, deadSecFinalizedWrong' = deadSecFinalizedWrong,
    ringTail' = ringTail, ringHead' = ringHead, ringCap' = ringCap,
    detached' = detached, unmapped' = unmapped,
    prodSpanActive' = prodSpanActive, consSpanActive' = consSpanActive, uafFault' = uafFault,
  }

  action mut_ring_commit_skip_unpin = all {
    prodSpanActive,
    prodSpanActive' = false,
    ringTail' = ringTail + 1,
    pinLeakFault' = true,
    activePins' = activePins,
    gcPhase' = gcPhase, markBitsDirty' = markBitsDirty, markBitsCleanFlag' = markBitsCleanFlag,
    sweepDeadSecs' = sweepDeadSecs, secIsDeadRole4' = secIsDeadRole4,
    staleBitObserved' = staleBitObserved, deadSecFinalizedWrong' = deadSecFinalizedWrong,
    ringHead' = ringHead, ringCap' = ringCap,
    detached' = detached, unmapped' = unmapped, consSpanActive' = consSpanActive, uafFault' = uafFault,
  }

  action mut_ring_unmap_while_reserved = all {
    activePins > 0,
    unmapped' = true,
    uafFault' = true,
    gcPhase' = gcPhase, markBitsDirty' = markBitsDirty, markBitsCleanFlag' = markBitsCleanFlag,
    sweepDeadSecs' = sweepDeadSecs, secIsDeadRole4' = secIsDeadRole4,
    staleBitObserved' = staleBitObserved, deadSecFinalizedWrong' = deadSecFinalizedWrong,
    ringTail' = ringTail, ringHead' = ringHead, ringCap' = ringCap,
    activePins' = activePins, detached' = detached,
    prodSpanActive' = prodSpanActive, consSpanActive' = consSpanActive, pinLeakFault' = pinLeakFault,
  }

  action mut_ring_peek_skip_empty = all {
    not(detached),
    not(consSpanActive),
    ringHead == ringTail,
    consSpanActive' = true,
    activePins' = activePins + 1,
    ringHead' = ringHead + 1,
    gcPhase' = gcPhase, markBitsDirty' = markBitsDirty, markBitsCleanFlag' = markBitsCleanFlag,
    sweepDeadSecs' = sweepDeadSecs, secIsDeadRole4' = secIsDeadRole4,
    staleBitObserved' = staleBitObserved, deadSecFinalizedWrong' = deadSecFinalizedWrong,
    ringTail' = ringTail, ringCap' = ringCap,
    detached' = detached, unmapped' = unmapped, prodSpanActive' = prodSpanActive,
    pinLeakFault' = pinLeakFault, uafFault' = uafFault,
  }

  action step_mut1 = any { step, mut_skip_clean_reset }
  action step_mut2 = any { step, mut_finalize_ignore_dead_secs }
  action step_mut3 = any { step, mut_ring_double_reserve_leak }
  action step_mut4 = any { step, mut_ring_commit_skip_unpin }
  action step_mut5 = any { step, mut_ring_unmap_while_reserved }
  action step_mut6 = any { step, mut_ring_peek_skip_empty }

  val safety_inv = and {
    not(staleBitObserved),
    not(deadSecFinalizedWrong),
    not(pinLeakFault),
    not(uafFault),
    markBitsCleanFlag implies not(markBitsDirty),
    ringHead <= ringTail,
    ringTail - ringHead <= ringCap,
    activePins == (if (prodSpanActive) 1 else 0) + (if (consSpanActive) 1 else 0),
    unmapped implies activePins == 0,
  }
}
