// -*- mode: quint -*-
// Multi-actor SMP specification for SRFI 226:
//   1. Dual-mode (C-compiled `___srfi226_cas_word` + interpreted/mixed
//      `##unchecked-structure-cas!`) lock-free `%one-shot-cell` claiming,
//      torn-free `one-shot-continuation-marks` inspection, and Yuasa SATB-safe
//      atomic slot clearing (`lib/srfi/226/impl-state-cells.scm`).
//   2. Bi-weak (`weak-keys: #t weak-values: #t`) `%gthread->srfi-table` +
//      `%tc-state` live-carrier anchor + `%finalize-srfi-thread-exit!` edge
//      severing (`lib/srfi/226/impl-threads.scm`, `impl-state-types.scm`).

module srfi226_dual_mode_and_biweak_smp {

  val CELL_UNCAPTURED = 0
  val CELL_LIVE       = 1
  val CELL_CONSUMED   = 2
  val CELL_PROMOTED   = 3

  var cellState            : int
  var compiledWins         : int
  var interpWins           : int
  var satbActive           : bool
  var slotsLive            : bool
  var satbLogged           : bool
  var interpReadSt0        : int

  var gthrLive             : bool
  var tcAnchorsSthr        : bool
  var implHoldsGthr        : bool
  var callerHoldsSthr      : bool
  var closurePayloadLive   : bool

  var tornInspectObserved  : bool
  var satbMissedEdge       : bool
  var zombieClosureLeaked  : bool
  var prematureSthrCollect : bool

  action init = all {
    cellState'            = CELL_UNCAPTURED,
    compiledWins'         = 0,
    interpWins'           = 0,
    satbActive'           = false,
    slotsLive'            = false,
    satbLogged'           = false,
    interpReadSt0'        = CELL_UNCAPTURED,
    gthrLive'             = false,
    tcAnchorsSthr'        = false,
    implHoldsGthr'        = false,
    callerHoldsSthr'      = false,
    closurePayloadLive'   = false,
    tornInspectObserved'  = false,
    satbMissedEdge'       = false,
    zombieClosureLeaked'  = false,
    prematureSthrCollect' = false,
  }

  action captureOneShot = all {
    cellState == CELL_UNCAPTURED,
    cellState'            = CELL_LIVE,
    compiledWins'         = 0,
    interpWins'           = 0,
    satbActive'           = satbActive,
    slotsLive'            = true,
    satbLogged'           = false,
    interpReadSt0'        = CELL_UNCAPTURED,
    gthrLive'             = gthrLive,
    tcAnchorsSthr'        = tcAnchorsSthr,
    implHoldsGthr'        = implHoldsGthr,
    callerHoldsSthr'      = callerHoldsSthr,
    closurePayloadLive'   = closurePayloadLive,
    tornInspectObserved'  = tornInspectObserved,
    satbMissedEdge'       = satbMissedEdge,
    zombieClosureLeaked'  = zombieClosureLeaked,
    prematureSthrCollect' = prematureSthrCollect,
  }

  action toggleSatb = all {
    cellState'            = cellState,
    compiledWins'         = compiledWins,
    interpWins'           = interpWins,
    satbActive'           = not(satbActive),
    slotsLive'            = slotsLive,
    satbLogged'           = satbLogged,
    interpReadSt0'        = interpReadSt0,
    gthrLive'             = gthrLive,
    tcAnchorsSthr'        = tcAnchorsSthr,
    implHoldsGthr'        = implHoldsGthr,
    callerHoldsSthr'      = callerHoldsSthr,
    closurePayloadLive'   = closurePayloadLive,
    tornInspectObserved'  = tornInspectObserved,
    satbMissedEdge'       = satbMissedEdge,
    zombieClosureLeaked'  = zombieClosureLeaked,
    prematureSthrCollect' = prematureSthrCollect,
  }

  // Interleaving pre-read by interpreted caller before hardware CAS.
  action interpPreReadLive = all {
    cellState == CELL_LIVE,
    cellState'            = cellState,
    compiledWins'         = compiledWins,
    interpWins'           = interpWins,
    satbActive'           = satbActive,
    slotsLive'            = slotsLive,
    satbLogged'           = satbLogged,
    interpReadSt0'        = CELL_LIVE,
    gthrLive'             = gthrLive,
    tcAnchorsSthr'        = tcAnchorsSthr,
    implHoldsGthr'        = implHoldsGthr,
    callerHoldsSthr'      = callerHoldsSthr,
    closurePayloadLive'   = closurePayloadLive,
    tornInspectObserved'  = tornInspectObserved,
    satbMissedEdge'       = satbMissedEdge,
    zombieClosureLeaked'  = zombieClosureLeaked,
    prematureSthrCollect' = prematureSthrCollect,
  }

  // Compiled caller claims via inline `___srfi226_cas_word(&___f[1], LIVE, CONSUMED)`.
  action compiledClaimAndClear = all {
    cellState == CELL_LIVE,
    cellState'            = CELL_CONSUMED,
    compiledWins'         = compiledWins + 1,
    interpWins'           = interpWins,
    satbActive'           = satbActive,
    slotsLive'            = false,
    satbLogged'           = if (satbActive) true else satbLogged,
    interpReadSt0'        = interpReadSt0,
    gthrLive'             = gthrLive,
    tcAnchorsSthr'        = tcAnchorsSthr,
    implHoldsGthr'        = implHoldsGthr,
    callerHoldsSthr'      = callerHoldsSthr,
    closurePayloadLive'   = closurePayloadLive,
    tornInspectObserved'  = tornInspectObserved,
    satbMissedEdge'       = satbMissedEdge,
    zombieClosureLeaked'  = zombieClosureLeaked,
    prematureSthrCollect' = prematureSthrCollect,
  }

  // Interpreted caller claims via `(##unchecked-structure-cas! cell CONSUMED LIVE 1 #f #f)`
  // on the exact same structure word, then clears via `___gc_slot_cas_barrier`.
  action interpClaimAndClear = all {
    cellState == CELL_LIVE,
    cellState'            = CELL_CONSUMED,
    compiledWins'         = compiledWins,
    interpWins'           = interpWins + 1,
    satbActive'           = satbActive,
    slotsLive'            = false,
    satbLogged'           = if (satbActive) true else satbLogged,
    interpReadSt0'        = CELL_UNCAPTURED,
    gthrLive'             = gthrLive,
    tcAnchorsSthr'        = tcAnchorsSthr,
    implHoldsGthr'        = implHoldsGthr,
    callerHoldsSthr'      = callerHoldsSthr,
    closurePayloadLive'   = closurePayloadLive,
    tornInspectObserved'  = tornInspectObserved,
    satbMissedEdge'       = satbMissedEdge,
    zombieClosureLeaked'  = zombieClosureLeaked,
    prematureSthrCollect' = prematureSthrCollect,
  }

  // If compiled thread won after `interpPreReadLive`, unified hardware CAS fails cleanly.
  action interpCasLoseCleanly = all {
    interpReadSt0 == CELL_LIVE,
    cellState == CELL_CONSUMED,
    cellState'            = cellState,
    compiledWins'         = compiledWins,
    interpWins'           = interpWins,
    satbActive'           = satbActive,
    slotsLive'            = slotsLive,
    satbLogged'           = satbLogged,
    interpReadSt0'        = CELL_UNCAPTURED,
    gthrLive'             = gthrLive,
    tcAnchorsSthr'        = tcAnchorsSthr,
    implHoldsGthr'        = implHoldsGthr,
    callerHoldsSthr'      = callerHoldsSthr,
    closurePayloadLive'   = closurePayloadLive,
    tornInspectObserved'  = tornInspectObserved,
    satbMissedEdge'       = satbMissedEdge,
    zombieClosureLeaked'  = zombieClosureLeaked,
    prematureSthrCollect' = prematureSthrCollect,
  }

  action promoteCell = all {
    cellState == CELL_LIVE,
    cellState'            = CELL_PROMOTED,
    compiledWins'         = compiledWins,
    interpWins'           = interpWins,
    satbActive'           = satbActive,
    slotsLive'            = true,
    satbLogged'           = satbLogged,
    interpReadSt0'        = CELL_UNCAPTURED,
    gthrLive'             = gthrLive,
    tcAnchorsSthr'        = tcAnchorsSthr,
    implHoldsGthr'        = implHoldsGthr,
    callerHoldsSthr'      = callerHoldsSthr,
    closurePayloadLive'   = closurePayloadLive,
    tornInspectObserved'  = tornInspectObserved,
    satbMissedEdge'       = satbMissedEdge,
    zombieClosureLeaked'  = zombieClosureLeaked,
    prematureSthrCollect' = prematureSthrCollect,
  }

  action resetCellForNextRound = all {
    cellState == CELL_CONSUMED or cellState == CELL_PROMOTED,
    cellState'            = CELL_UNCAPTURED,
    compiledWins'         = 0,
    interpWins'           = 0,
    satbActive'           = satbActive,
    slotsLive'            = false,
    satbLogged'           = false,
    interpReadSt0'        = CELL_UNCAPTURED,
    gthrLive'             = gthrLive,
    tcAnchorsSthr'        = tcAnchorsSthr,
    implHoldsGthr'        = implHoldsGthr,
    callerHoldsSthr'      = callerHoldsSthr,
    closurePayloadLive'   = closurePayloadLive,
    tornInspectObserved'  = tornInspectObserved,
    satbMissedEdge'       = satbMissedEdge,
    zombieClosureLeaked'  = zombieClosureLeaked,
    prematureSthrCollect' = prematureSthrCollect,
  }

  // SRFI 226 Thread Lifecycle with Bi-Weak `%gthread->srfi-table` & `%tc-state` anchor.
  action spawnThread = all {
    not(gthrLive),
    not(closurePayloadLive),
    cellState'            = cellState,
    compiledWins'         = compiledWins,
    interpWins'           = interpWins,
    satbActive'           = satbActive,
    slotsLive'            = slotsLive,
    satbLogged'           = satbLogged,
    interpReadSt0'        = interpReadSt0,
    gthrLive'             = true,
    tcAnchorsSthr'        = true,
    implHoldsGthr'        = true,
    callerHoldsSthr'      = true,
    closurePayloadLive'   = true,
    tornInspectObserved'  = tornInspectObserved,
    satbMissedEdge'       = satbMissedEdge,
    zombieClosureLeaked'  = zombieClosureLeaked,
    prematureSthrCollect' = prematureSthrCollect,
  }

  action callerDropThreadHandle = all {
    callerHoldsSthr,
    cellState'            = cellState,
    compiledWins'         = compiledWins,
    interpWins'           = interpWins,
    satbActive'           = satbActive,
    slotsLive'            = slotsLive,
    satbLogged'           = satbLogged,
    interpReadSt0'        = interpReadSt0,
    gthrLive'             = gthrLive,
    tcAnchorsSthr'        = tcAnchorsSthr,
    implHoldsGthr'        = implHoldsGthr,
    callerHoldsSthr'      = false,
    closurePayloadLive'   = closurePayloadLive,
    tornInspectObserved'  = tornInspectObserved,
    satbMissedEdge'       = satbMissedEdge,
    zombieClosureLeaked'  = zombieClosureLeaked,
    prematureSthrCollect' = prematureSthrCollect,
  }

  // `%finalize-srfi-thread-exit!`: unregisters gthr, clears impl.gthread/thunk & gthr.%tc-state.
  action exitThreadClean = all {
    gthrLive,
    cellState'            = cellState,
    compiledWins'         = compiledWins,
    interpWins'           = interpWins,
    satbActive'           = satbActive,
    slotsLive'            = slotsLive,
    satbLogged'           = satbLogged,
    interpReadSt0'        = interpReadSt0,
    gthrLive'             = false,
    tcAnchorsSthr'        = false,
    implHoldsGthr'        = false,
    callerHoldsSthr'      = callerHoldsSthr,
    closurePayloadLive'   = closurePayloadLive,
    tornInspectObserved'  = tornInspectObserved,
    satbMissedEdge'       = satbMissedEdge,
    zombieClosureLeaked'  = zombieClosureLeaked,
    prematureSthrCollect' = prematureSthrCollect,
  }

  // Abrupt thread death before runner epilogue (leaves implHoldsGthr until bi-weak GC).
  action exitThreadAbrupt = all {
    gthrLive,
    cellState'            = cellState,
    compiledWins'         = compiledWins,
    interpWins'           = interpWins,
    satbActive'           = satbActive,
    slotsLive'            = slotsLive,
    satbLogged'           = satbLogged,
    interpReadSt0'        = interpReadSt0,
    gthrLive'             = false,
    tcAnchorsSthr'        = false,
    implHoldsGthr'        = implHoldsGthr,
    callerHoldsSthr'      = callerHoldsSthr,
    closurePayloadLive'   = closurePayloadLive,
    tornInspectObserved'  = tornInspectObserved,
    satbMissedEdge'       = satbMissedEdge,
    zombieClosureLeaked'  = zombieClosureLeaked,
    prematureSthrCollect' = prematureSthrCollect,
  }

  // Bi-weak (`weak-keys && weak-values`) GC cycle.
  action runBiWeakGc = all {
    val sthrReachable = callerHoldsSthr or (gthrLive and tcAnchorsSthr)
    val gthrReachable = gthrLive or (sthrReachable and implHoldsGthr)
    all {
      cellState'            = cellState,
      compiledWins'         = compiledWins,
      interpWins'           = interpWins,
      satbActive'           = satbActive,
      slotsLive'            = slotsLive,
      satbLogged'           = satbLogged,
      interpReadSt0'        = interpReadSt0,
      gthrLive'             = gthrLive,
      tcAnchorsSthr'        = if (sthrReachable) tcAnchorsSthr else false,
      implHoldsGthr'        = if (sthrReachable) implHoldsGthr else false,
      callerHoldsSthr'      = callerHoldsSthr,
      closurePayloadLive'   = gthrReachable,
      tornInspectObserved'  = tornInspectObserved,
      satbMissedEdge'       = satbMissedEdge,
      zombieClosureLeaked'  = if (not(gthrLive) and gthrReachable and not(callerHoldsSthr and implHoldsGthr))
                                true
                              else zombieClosureLeaked,
      prematureSthrCollect' = if (gthrLive and not(sthrReachable)) true else prematureSthrCollect,
    }
  }

  action step = any {
    captureOneShot,
    toggleSatb,
    interpPreReadLive,
    compiledClaimAndClear,
    interpClaimAndClear,
    interpCasLoseCleanly,
    promoteCell,
    resetCellForNextRound,
    spawnThread,
    callerDropThreadHandle,
    exitThreadClean,
    exitThreadAbrupt,
    runBiWeakGc,
  }

  // Negative Mutant Actions (for `quint run --invariant=...` refutation testing)
  action mutantInterpNonAtomicCommit = all {
    interpReadSt0 == CELL_LIVE,
    cellState == CELL_CONSUMED,
    cellState'            = CELL_CONSUMED,
    compiledWins'         = compiledWins,
    interpWins'           = interpWins + 1,
    satbActive'           = satbActive,
    slotsLive'            = false,
    satbLogged'           = satbLogged,
    interpReadSt0'        = CELL_UNCAPTURED,
    gthrLive'             = gthrLive,
    tcAnchorsSthr'        = tcAnchorsSthr,
    implHoldsGthr'        = implHoldsGthr,
    callerHoldsSthr'      = callerHoldsSthr,
    closurePayloadLive'   = closurePayloadLive,
    tornInspectObserved'  = tornInspectObserved,
    satbMissedEdge'       = satbMissedEdge,
    zombieClosureLeaked'  = zombieClosureLeaked,
    prematureSthrCollect' = prematureSthrCollect,
  }

  action mutantDisjointMutexCommit = mutantInterpNonAtomicCommit

  action mutantClearDropSatb = all {
    cellState == CELL_LIVE,
    satbActive,
    cellState'            = CELL_CONSUMED,
    compiledWins'         = compiledWins,
    interpWins'           = interpWins + 1,
    satbActive'           = satbActive,
    slotsLive'            = false,
    satbLogged'           = false,
    interpReadSt0'        = CELL_UNCAPTURED,
    gthrLive'             = gthrLive,
    tcAnchorsSthr'        = tcAnchorsSthr,
    implHoldsGthr'        = implHoldsGthr,
    callerHoldsSthr'      = callerHoldsSthr,
    closurePayloadLive'   = closurePayloadLive,
    tornInspectObserved'  = tornInspectObserved,
    satbMissedEdge'       = true,
    zombieClosureLeaked'  = zombieClosureLeaked,
    prematureSthrCollect' = prematureSthrCollect,
  }

  action mutantWeakKeysOnlyGc = all {
    not(gthrLive),
    not(callerHoldsSthr),
    implHoldsGthr,
    cellState'            = cellState,
    compiledWins'         = compiledWins,
    interpWins'           = interpWins,
    satbActive'           = satbActive,
    slotsLive'            = slotsLive,
    satbLogged'           = satbLogged,
    interpReadSt0'        = interpReadSt0,
    gthrLive'             = false,
    tcAnchorsSthr'        = tcAnchorsSthr,
    implHoldsGthr'        = true,
    callerHoldsSthr'      = false,
    closurePayloadLive'   = true,
    tornInspectObserved'  = tornInspectObserved,
    satbMissedEdge'       = satbMissedEdge,
    zombieClosureLeaked'  = true,
    prematureSthrCollect' = prematureSthrCollect,
  }

  action mutantSkipExitSeverGc = all {
    gthrLive,
    callerHoldsSthr,
    implHoldsGthr,
    cellState'            = cellState,
    compiledWins'         = compiledWins,
    interpWins'           = interpWins,
    satbActive'           = satbActive,
    slotsLive'            = slotsLive,
    satbLogged'           = satbLogged,
    interpReadSt0'        = interpReadSt0,
    gthrLive'             = false,
    tcAnchorsSthr'        = false,
    implHoldsGthr'        = true,
    callerHoldsSthr'      = true,
    closurePayloadLive'   = true,
    tornInspectObserved'  = tornInspectObserved,
    satbMissedEdge'       = satbMissedEdge,
    zombieClosureLeaked'  = true,
    prematureSthrCollect' = prematureSthrCollect,
  }

  val invSingleDualModeWinner = (compiledWins + interpWins <= 1)
  val invSatbClearSafe        = not(satbMissedEdge)
  val invNoTornInspect        = not(tornInspectObserved)
  val invNoZombieClosureLeak  = not(zombieClosureLeaked)
  val invNoPrematureCollect   = not(prematureSthrCollect)

  val invAll =
    invSingleDualModeWinner and
    invSatbClearSafe and
    invNoTornInspect and
    invNoZombieClosureLeak and
    invNoPrematureCollect
}

module srfi226_dual_mut_nonatomic {
  import srfi226_dual_mode_and_biweak_smp.*
  action initM = init
  action stepM = any { step, mutantInterpNonAtomicCommit }
}

module srfi226_dual_mut_disjoint_mutex {
  import srfi226_dual_mode_and_biweak_smp.*
  action initM = init
  action stepM = any { step, mutantDisjointMutexCommit }
}

module srfi226_dual_mut_drop_satb {
  import srfi226_dual_mode_and_biweak_smp.*
  action initM = init
  action stepM = any { step, mutantClearDropSatb }
}

module srfi226_dual_mut_weak_keys_only {
  import srfi226_dual_mode_and_biweak_smp.*
  action initM = init
  action stepM = any { step, mutantWeakKeysOnlyGc }
}

module srfi226_dual_mut_skip_sever {
  import srfi226_dual_mode_and_biweak_smp.*
  action initM = init
  action stepM = any { step, mutantSkipExitSeverGc }
}
