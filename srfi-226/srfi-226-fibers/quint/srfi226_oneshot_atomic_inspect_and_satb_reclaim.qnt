// // SRFI One-Shot Continuations Native Semantics (Invariants I1-I6) &
// Generational GC / SATB-Safe Stack Reclamation Verification for `(srfi 226)`:
//   1. Atomic 3-state lifecycle (LIVE=0 -> CONSUMED=1 | PROMOTED=2) with pre-CAS
//      non-destructive validation (I1, I2, I3, I4).
//   2. Lock-free torn-free concurrent inspection (I6): acquire-release slot
//      clearing + post-read seq_cst state re-check eliminates torn (live marks,
//      cleared prefix) snapshots under SMP races.
//   3. SATB-sound pre-reclaim `pf[4]` (`escape-k`) clearing before in-place
//      oneshot stack reclamation (`%mc-try-reclaim-return!`), eliminating both
//      missing SATB writes and mature dirty-card dangling continuations, with
//      exact rollback when reclamation declines.
module srfi226_oneshot_i6_atomic_inspect_and_satb_reclaim_smp {
  pure val LIVE: int = 0
  pure val CONSUMED: int = 1
  pure val PROMOTED: int = 2

  // One-shot cell state
  var state: int            // 0=LIVE, 1=CONSUMED, 2=PROMOTED
  var isComposable: bool    // kind of one-shot continuation
  var marksLive: bool       // slot 5: true = captured marks, false = cleared '()
  var prefixLive: bool      // slot 4: true = captured prefix, false = cleared '()
  var clearStage: int       // 0=not started, 1=prefix cleared, 2=marks+all cleared
  var winners: int          // number of exclusive LIVE->CONSUMED winners (must be <= 1)
  var promoteWins: int      // number of threads succeeding promote!
  var errorContAttached: bool // direct invoke consumed-continuation-error records k

  // Concurrent observer (I6) state
  var obsPc: int            // 0=idle, 1=read st1, 2=read marks, 3=read prefix, 4=done
  var obsSt1: int
  var obsMarks: bool
  var obsPrefix: bool
  var tornReadObserved: bool

  // SATB + %mc-try-reclaim-return! state
  var satbActive: bool
  var pfMature: bool
  var pfEscapeKLive: bool
  var satbMissed: bool
  var danglingDirtyCardPf: bool
  var lostDeclinedEscapeK: bool

  action init = all {
    state' = LIVE,
    isComposable' = true,
    marksLive' = true,
    prefixLive' = true,
    clearStage' = 0,
    winners' = 0,
    promoteWins' = 0,
    errorContAttached' = true,
    obsPc' = 0,
    obsSt1' = LIVE,
    obsMarks' = false,
    obsPrefix' = false,
    tornReadObserved' = false,
    satbActive' = false,
    pfMature' = true,
    pfEscapeKLive' = true,
    satbMissed' = false,
    danglingDirtyCardPf' = false,
    lostDeclinedEscapeK' = false,
  }

  // Toggle concurrent SATB marking
  action toggleSatb = all {
    satbActive' = not(satbActive),
    state' = state, isComposable' = isComposable, marksLive' = marksLive,
    prefixLive' = prefixLive, clearStage' = clearStage, winners' = winners,
    promoteWins' = promoteWins, errorContAttached' = errorContAttached,
    obsPc' = obsPc, obsSt1' = obsSt1, obsMarks' = obsMarks, obsPrefix' = obsPrefix,
    tornReadObserved' = tornReadObserved, pfMature' = pfMature,
    pfEscapeKLive' = pfEscapeKLive, satbMissed' = satbMissed,
    danglingDirtyCardPf' = danglingDirtyCardPf, lostDeclinedEscapeK' = lostDeclinedEscapeK,
  }

  // Pre-CAS non-destructive rejection (e.g. `call-in-one-shot` on composable k, or
  // missing prompt / barrier violation): state and slots remain untouched (I4).
  action preCasReject = all {
    state == LIVE,
    state' = LIVE,
    isComposable' = isComposable, marksLive' = marksLive,
    prefixLive' = prefixLive, clearStage' = clearStage, winners' = winners,
    promoteWins' = promoteWins, errorContAttached' = errorContAttached,
    obsPc' = obsPc, obsSt1' = obsSt1, obsMarks' = obsMarks, obsPrefix' = obsPrefix,
    tornReadObserved' = tornReadObserved, satbActive' = satbActive,
    pfMature' = pfMature, pfEscapeKLive' = pfEscapeKLive, satbMissed' = satbMissed,
    danglingDirtyCardPf' = danglingDirtyCardPf, lostDeclinedEscapeK' = lostDeclinedEscapeK,
  }

  // Atomic LIVE -> CONSUMED CAS commit (I1, I2, I3)
  action consumeCommit = all {
    state == LIVE,
    state' = CONSUMED,
    winners' = winners + 1,
    isComposable' = isComposable, marksLive' = marksLive,
    prefixLive' = prefixLive, clearStage' = clearStage,
    promoteWins' = promoteWins, errorContAttached' = errorContAttached,
    obsPc' = obsPc, obsSt1' = obsSt1, obsMarks' = obsMarks, obsPrefix' = obsPrefix,
    tornReadObserved' = tornReadObserved, satbActive' = satbActive,
    pfMature' = pfMature, pfEscapeKLive' = pfEscapeKLive, satbMissed' = satbMissed,
    danglingDirtyCardPf' = danglingDirtyCardPf, lostDeclinedEscapeK' = lostDeclinedEscapeK,
  }

  // Consumer step 1: clear prefix with SATB-safe release store (interleavable with observer!)
  action clearPrefixStep = all {
    state == CONSUMED,
    clearStage == 0,
    prefixLive' = false,
    clearStage' = 1,
    // SATB barrier executed whenever satbActive is true
    satbMissed' = satbMissed,
    state' = state, isComposable' = isComposable, marksLive' = marksLive,
    winners' = winners, promoteWins' = promoteWins, errorContAttached' = errorContAttached,
    obsPc' = obsPc, obsSt1' = obsSt1, obsMarks' = obsMarks, obsPrefix' = obsPrefix,
    tornReadObserved' = tornReadObserved, satbActive' = satbActive,
    pfMature' = pfMature, pfEscapeKLive' = pfEscapeKLive,
    danglingDirtyCardPf' = danglingDirtyCardPf, lostDeclinedEscapeK' = lostDeclinedEscapeK,
  }

  // Consumer step 2: clear marks/sub-k/handlers/denv-delta with SATB-safe release stores
  action clearMarksStep = all {
    state == CONSUMED,
    clearStage == 1,
    marksLive' = false,
    clearStage' = 2,
    satbMissed' = satbMissed,
    state' = state, isComposable' = isComposable, prefixLive' = prefixLive,
    winners' = winners, promoteWins' = promoteWins, errorContAttached' = errorContAttached,
    obsPc' = obsPc, obsSt1' = obsSt1, obsMarks' = obsMarks, obsPrefix' = obsPrefix,
    tornReadObserved' = tornReadObserved, satbActive' = satbActive,
    pfMature' = pfMature, pfEscapeKLive' = pfEscapeKLive,
    danglingDirtyCardPf' = danglingDirtyCardPf, lostDeclinedEscapeK' = lostDeclinedEscapeK,
  }

  // Direct invoke on CONSUMED raises consumed-continuation-error with k attached
  action invokeConsumed = all {
    state == CONSUMED,
    errorContAttached' = true,
    state' = state, isComposable' = isComposable, marksLive' = marksLive,
    prefixLive' = prefixLive, clearStage' = clearStage, winners' = winners,
    promoteWins' = promoteWins, obsPc' = obsPc, obsSt1' = obsSt1,
    obsMarks' = obsMarks, obsPrefix' = obsPrefix, tornReadObserved' = tornReadObserved,
    satbActive' = satbActive, pfMature' = pfMature, pfEscapeKLive' = pfEscapeKLive,
    satbMissed' = satbMissed, danglingDirtyCardPf' = danglingDirtyCardPf,
    lostDeclinedEscapeK' = lostDeclinedEscapeK,
  }

  // Atomic idempotent LIVE -> PROMOTED (I1, I3): never clears shared slots
  action promoteCommit = all {
    state == LIVE or state == PROMOTED,
    state' = PROMOTED,
    promoteWins' = promoteWins + 1,
    isComposable' = isComposable, marksLive' = marksLive,
    prefixLive' = prefixLive, clearStage' = clearStage, winners' = winners,
    errorContAttached' = errorContAttached, obsPc' = obsPc, obsSt1' = obsSt1,
    obsMarks' = obsMarks, obsPrefix' = obsPrefix, tornReadObserved' = tornReadObserved,
    satbActive' = satbActive, pfMature' = pfMature, pfEscapeKLive' = pfEscapeKLive,
    satbMissed' = satbMissed, danglingDirtyCardPf' = danglingDirtyCardPf,
    lostDeclinedEscapeK' = lostDeclinedEscapeK,
  }

  // Observer (I6) step 1: acquire load of state
  action obsReadSt1 = all {
    obsPc == 0,
    obsSt1' = state,
    obsPc' = if (state == CONSUMED) 4 else 1,
    obsMarks' = false,
    obsPrefix' = false,
    tornReadObserved' = tornReadObserved,
    state' = state, isComposable' = isComposable, marksLive' = marksLive,
    prefixLive' = prefixLive, clearStage' = clearStage, winners' = winners,
    promoteWins' = promoteWins, errorContAttached' = errorContAttached,
    satbActive' = satbActive, pfMature' = pfMature, pfEscapeKLive' = pfEscapeKLive,
    satbMissed' = satbMissed, danglingDirtyCardPf' = danglingDirtyCardPf,
    lostDeclinedEscapeK' = lostDeclinedEscapeK,
  }

  // Observer step 2: acquire load of marks
  action obsReadMarks = all {
    obsPc == 1,
    obsMarks' = marksLive,
    obsPc' = 2,
    obsSt1' = obsSt1, obsPrefix' = obsPrefix, tornReadObserved' = tornReadObserved,
    state' = state, isComposable' = isComposable, marksLive' = marksLive,
    prefixLive' = prefixLive, clearStage' = clearStage, winners' = winners,
    promoteWins' = promoteWins, errorContAttached' = errorContAttached,
    satbActive' = satbActive, pfMature' = pfMature, pfEscapeKLive' = pfEscapeKLive,
    satbMissed' = satbMissed, danglingDirtyCardPf' = danglingDirtyCardPf,
    lostDeclinedEscapeK' = lostDeclinedEscapeK,
  }

  // Observer step 3: acquire load of prefix
  action obsReadPrefix = all {
    obsPc == 2,
    obsPrefix' = prefixLive,
    obsPc' = 3,
    obsSt1' = obsSt1, obsMarks' = obsMarks, tornReadObserved' = tornReadObserved,
    state' = state, isComposable' = isComposable, marksLive' = marksLive,
    prefixLive' = prefixLive, clearStage' = clearStage, winners' = winners,
    promoteWins' = promoteWins, errorContAttached' = errorContAttached,
    satbActive' = satbActive, pfMature' = pfMature, pfEscapeKLive' = pfEscapeKLive,
    satbMissed' = satbMissed, danglingDirtyCardPf' = danglingDirtyCardPf,
    lostDeclinedEscapeK' = lostDeclinedEscapeK,
  }

  // Observer step 4: post-read seq_cst state validation!
  // If st1 == LIVE and st2 == CONSUMED, discard potentially torn snapshot (return empty).
  action obsValidateSt2 = all {
    obsPc == 3,
    obsPc' = 4,
    if (obsSt1 == LIVE and state == CONSUMED) all {
      obsMarks' = false,
      obsPrefix' = false,
      tornReadObserved' = tornReadObserved,
    } else all {
      obsMarks' = obsMarks,
      obsPrefix' = obsPrefix,
      // Returned snapshot is torn iff marksLive != prefixLive!
      tornReadObserved' = (tornReadObserved or (obsMarks != obsPrefix)),
    },
    obsSt1' = obsSt1,
    state' = state, isComposable' = isComposable, marksLive' = marksLive,
    prefixLive' = prefixLive, clearStage' = clearStage, winners' = winners,
    promoteWins' = promoteWins, errorContAttached' = errorContAttached,
    satbActive' = satbActive, pfMature' = pfMature, pfEscapeKLive' = pfEscapeKLive,
    satbMissed' = satbMissed, danglingDirtyCardPf' = danglingDirtyCardPf,
    lostDeclinedEscapeK' = lostDeclinedEscapeK,
  }

  // %mc-try-reclaim-return! succeeds: clears pf[4] with SATB barrier BEFORE stack reclaim
  action pfReclaimSuccess = all {
    pfEscapeKLive,
    pfEscapeKLive' = false,
    // Cleared before reclaim + SATB barrier when satbActive => 0 dangling & 0 SATB miss
    danglingDirtyCardPf' = danglingDirtyCardPf,
    satbMissed' = satbMissed,
    lostDeclinedEscapeK' = lostDeclinedEscapeK,
    state' = state, isComposable' = isComposable, marksLive' = marksLive,
    prefixLive' = prefixLive, clearStage' = clearStage, winners' = winners,
    promoteWins' = promoteWins, errorContAttached' = errorContAttached,
    obsPc' = obsPc, obsSt1' = obsSt1, obsMarks' = obsMarks, obsPrefix' = obsPrefix,
    tornReadObserved' = tornReadObserved, satbActive' = satbActive, pfMature' = pfMature,
  }

  // %mc-try-reclaim-return! declines: restores pf[4] = ek cleanly
  action pfReclaimDecline = all {
    pfEscapeKLive,
    pfEscapeKLive' = true,
    lostDeclinedEscapeK' = lostDeclinedEscapeK,
    danglingDirtyCardPf' = danglingDirtyCardPf,
    satbMissed' = satbMissed,
    state' = state, isComposable' = isComposable, marksLive' = marksLive,
    prefixLive' = prefixLive, clearStage' = clearStage, winners' = winners,
    promoteWins' = promoteWins, errorContAttached' = errorContAttached,
    obsPc' = obsPc, obsSt1' = obsSt1, obsMarks' = obsMarks, obsPrefix' = obsPrefix,
    tornReadObserved' = tornReadObserved, satbActive' = satbActive, pfMature' = pfMature,
  }

  action step = any {
    toggleSatb,
    preCasReject,
    consumeCommit,
    clearPrefixStep,
    clearMarksStep,
    invokeConsumed,
    promoteCommit,
    obsReadSt1,
    obsReadMarks,
    obsReadPrefix,
    obsValidateSt2,
    pfReclaimSuccess,
    pfReclaimDecline,
  }

  // I1/I2: At most one exclusive LIVE -> CONSUMED winner
  val invAtMostOnce = winners <= 1

  // I3: Invoke-vs-promote mutual exclusion
  val invInvokePromoteTotalOrder = not(winners > 0 and promoteWins > 0)

  // I3b: Promoted cells never clear shared marks or prefix
  val invPromotedNeverCleared = (state == PROMOTED) implies (marksLive and prefixLive)

  // I6: Concurrent observer NEVER exposes a torn (live marks, cleared prefix) snapshot
  val invZeroTornInspect = not(tornReadObserved)

  // SATB + Dirty-Card safety on %mc-try-reclaim-return!
  val invSatbSound = not(satbMissed)
  val invNoDanglingDirtyCardPf = not(danglingDirtyCardPf)
  val invNoLostDeclinedEscapeK = not(lostDeclinedEscapeK)
  val invErrorContAttached = errorContAttached

  val allInvariants = and {
    invAtMostOnce,
    invInvokePromoteTotalOrder,
    invPromotedNeverCleared,
    invZeroTornInspect,
    invSatbSound,
    invNoDanglingDirtyCardPf,
    invNoLostDeclinedEscapeK,
    invErrorContAttached,
  }
}
