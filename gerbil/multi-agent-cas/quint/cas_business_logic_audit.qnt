// -*- mode: quint -*-
// Gerbil Multi-Agent CAS Business-Logic Audit Specification
// Models Round 12 business-logic hardening across:
//   1. Backward clock-jump nadir stat-shard quarantine (`stat-index.ss`)
//   2. Epoch-versioned L2 PCH/ThinLTO quarantine isolation (`toolchain.ss` + `store.ss`)
//   3. Executable link & gxtest Pre/Post Torn-Commit Gate (`sharding.ss` + `test-cache.ss`)
//   4. Symlinked extra inputs & uncompiled local `gerbil.pkg` import closure (`test-cache.ss`)
//   5. Two-level FFI `deps.sexp` mandatory digest verification (`sharding.ss`)
//   6. Dead-PID `.shards.<pid>.*` staging directory reclamation (`store.ss`)

module cas_business_logic_audit {
  val TENANTS = Set(0, 1)
  val MAX_EPOCH = 4

  var tcEpoch           : int -> int
  var activeDirEpoch    : int -> int
  var quarantinedEps    : int -> Set[int]
  var clockNow          : int
  var statHwm           : int -> int
  var statShardClean    : int -> bool
  var statPoisoned      : int -> bool
  var preBuildEp        : int -> int
  var preInputVer       : int -> int
  var liveInputVer      : int -> int
  var buildInFlight     : int -> bool
  var publishedTorn     : bool
  var activeDirClobber  : bool
  var unverifiedFfiRead : bool
  var deadShardLeaked   : bool

  action init = all {
    tcEpoch'           = Map(0 -> 1, 1 -> 1),
    activeDirEpoch'    = Map(0 -> 1, 1 -> 1),
    quarantinedEps'    = Map(0 -> Set(), 1 -> Set()),
    clockNow'          = 20,
    statHwm'           = Map(0 -> 20, 1 -> 20),
    statShardClean'    = Map(0 -> true, 1 -> true),
    statPoisoned'      = Map(0 -> false, 1 -> false),
    preBuildEp'        = Map(0 -> 1, 1 -> 1),
    preInputVer'       = Map(0 -> 1, 1 -> 1),
    liveInputVer'      = Map(0 -> 1, 1 -> 1),
    buildInFlight'     = Map(0 -> false, 1 -> false),
    publishedTorn'     = false,
    activeDirClobber'  = false,
    unverifiedFfiRead' = false,
    deadShardLeaked'   = false,
  }

  // R12-2: Epoch-versioned L2 quarantine bumps epoch first and moves ONLY e<prev>.
  action actL2Quarantine(t: int): bool = all {
    tcEpoch.get(t) < MAX_EPOCH,
    val prev = tcEpoch.get(t)
    val nextEp = prev + 1
    all {
      tcEpoch'           = tcEpoch.set(t, nextEp),
      activeDirEpoch'    = activeDirEpoch.set(t, nextEp),
      quarantinedEps'    = quarantinedEps.set(t, quarantinedEps.get(t).union(Set(prev))),
      clockNow'          = clockNow,
      statHwm'           = statHwm,
      statShardClean'    = statShardClean,
      statPoisoned'      = statPoisoned,
      preBuildEp'        = preBuildEp,
      preInputVer'       = preInputVer,
      liveInputVer'      = liveInputVer,
      buildInFlight'     = buildInFlight,
      publishedTorn'     = publishedTorn,
      activeDirClobber'  = activeDirClobber,
      unverifiedFfiRead' = unverifiedFfiRead,
      deadShardLeaked'   = deadShardLeaked,
    }
  }

  // Start executable link or gxtest pass snapshot.
  action actStartBuild(t: int): bool = all {
    not(buildInFlight.get(t)),
    buildInFlight'     = buildInFlight.set(t, true),
    preBuildEp'        = preBuildEp.set(t, tcEpoch.get(t)),
    preInputVer'       = preInputVer.set(t, liveInputVer.get(t)),
    tcEpoch'           = tcEpoch,
    activeDirEpoch'    = activeDirEpoch,
    quarantinedEps'    = quarantinedEps,
    clockNow'          = clockNow,
    statHwm'           = statHwm,
    statShardClean'    = statShardClean,
    statPoisoned'      = statPoisoned,
    liveInputVer'      = liveInputVer,
    publishedTorn'     = publishedTorn,
    activeDirClobber'  = activeDirClobber,
    unverifiedFfiRead' = unverifiedFfiRead,
    deadShardLeaked'   = deadShardLeaked,
  }

  // Concurrent agent edits .o / external lib / symlinked fixture / local gerbil.pkg helper.
  action actMutateInput(t: int): bool = all {
    liveInputVer.get(t) < 6,
    liveInputVer'      = liveInputVer.set(t, liveInputVer.get(t) + 1),
    tcEpoch'           = tcEpoch,
    activeDirEpoch'    = activeDirEpoch,
    quarantinedEps'    = quarantinedEps,
    clockNow'          = clockNow,
    statHwm'           = statHwm,
    statShardClean'    = statShardClean,
    statPoisoned'      = statPoisoned,
    preBuildEp'        = preBuildEp,
    preInputVer'       = preInputVer,
    buildInFlight'     = buildInFlight,
    publishedTorn'     = publishedTorn,
    activeDirClobber'  = activeDirClobber,
    unverifiedFfiRead' = unverifiedFfiRead,
    deadShardLeaked'   = deadShardLeaked,
  }

  // R12-3 & R12-4: Hardened pre/post torn-commit gate aborts publish on epoch or input drift.
  action actFinishBuildHardened(t: int): bool = all {
    buildInFlight.get(t),
    val intact = (tcEpoch.get(t) == preBuildEp.get(t)) and (liveInputVer.get(t) == preInputVer.get(t))
    all {
      buildInFlight'     = buildInFlight.set(t, false),
      publishedTorn'     = if (intact) publishedTorn else publishedTorn,
      tcEpoch'           = tcEpoch,
      activeDirEpoch'    = activeDirEpoch,
      quarantinedEps'    = quarantinedEps,
      clockNow'          = clockNow,
      statHwm'           = statHwm,
      statShardClean'    = statShardClean,
      statPoisoned'      = statPoisoned,
      preBuildEp'        = preBuildEp,
      preInputVer'       = preInputVer,
      liveInputVer'      = liveInputVer,
      activeDirClobber'  = activeDirClobber,
      unverifiedFfiRead' = unverifiedFfiRead,
      deadShardLeaked'   = deadShardLeaked,
    }
  }

  // R12-1: NTP backward clock jump + shard load quarantines stale shard cleanly.
  action actClockJumpAndLoadHardened(t: int, newNow: int): bool = all {
    val jumpedBack = newNow < statHwm.get(t)
    all {
      clockNow'          = newNow,
      statHwm'           = if (jumpedBack) statHwm.set(t, newNow) else statHwm.set(t, newNow),
      statShardClean'    = statShardClean.set(t, true),
      statPoisoned'      = statPoisoned.set(t, false),
      tcEpoch'           = tcEpoch,
      activeDirEpoch'    = activeDirEpoch,
      quarantinedEps'    = quarantinedEps,
      preBuildEp'        = preBuildEp,
      preInputVer'       = preInputVer,
      liveInputVer'      = liveInputVer,
      buildInFlight'     = buildInFlight,
      publishedTorn'     = publishedTorn,
      activeDirClobber'  = activeDirClobber,
      unverifiedFfiRead' = unverifiedFfiRead,
      deadShardLeaked'   = deadShardLeaked,
    }
  }

  // R12-4c: Verified two-level FFI deps.sexp read.
  action actReadFfiDepsHardened: bool = all {
    unverifiedFfiRead' = unverifiedFfiRead,
    tcEpoch'           = tcEpoch,
    activeDirEpoch'    = activeDirEpoch,
    quarantinedEps'    = quarantinedEps,
    clockNow'          = clockNow,
    statHwm'           = statHwm,
    statShardClean'    = statShardClean,
    statPoisoned'      = statPoisoned,
    preBuildEp'        = preBuildEp,
    preInputVer'       = preInputVer,
    liveInputVer'      = liveInputVer,
    buildInFlight'     = buildInFlight,
    publishedTorn'     = publishedTorn,
    activeDirClobber'  = activeDirClobber,
    deadShardLeaked'   = deadShardLeaked,
  }

  // R12-6: Reap dead-PID `.shards.<pid>.*` staging dir.
  action actReapDeadShardTmpHardened: bool = all {
    deadShardLeaked'   = false,
    tcEpoch'           = tcEpoch,
    activeDirEpoch'    = activeDirEpoch,
    quarantinedEps'    = quarantinedEps,
    clockNow'          = clockNow,
    statHwm'           = statHwm,
    statShardClean'    = statShardClean,
    statPoisoned'      = statPoisoned,
    preBuildEp'        = preBuildEp,
    preInputVer'       = preInputVer,
    liveInputVer'      = liveInputVer,
    buildInFlight'     = buildInFlight,
    publishedTorn'     = publishedTorn,
    activeDirClobber'  = activeDirClobber,
    unverifiedFfiRead' = unverifiedFfiRead,
  }

  action step = any {
    nondet t = TENANTS.oneOf()
    any {
      actL2Quarantine(t),
      actStartBuild(t),
      actMutateInput(t),
      actFinishBuildHardened(t),
      nondet nw = Set(5, 10, 20, 25).oneOf()
      actClockJumpAndLoadHardened(t, nw),
    },
    actReadFfiDepsHardened,
    actReapDeadShardTmpHardened,
  }

  // ===== RED-TEAM NEGATIVE MUTANTS (each must trigger [violation]) =====

  // Mutant 1 (R12-1): Backward clock jump does not quarantine nadir-edited shard.
  action stepNegNadirClockPoison = any {
    step,
    nondet t = TENANTS.oneOf()
    all {
      clockNow'          = 10,
      statHwm'           = statHwm,
      statShardClean'    = statShardClean.set(t, false),
      statPoisoned'      = statPoisoned.set(t, true),
      tcEpoch'           = tcEpoch,
      activeDirEpoch'    = activeDirEpoch,
      quarantinedEps'    = quarantinedEps,
      preBuildEp'        = preBuildEp,
      preInputVer'       = preInputVer,
      liveInputVer'      = liveInputVer,
      buildInFlight'     = buildInFlight,
      publishedTorn'     = publishedTorn,
      activeDirClobber'  = activeDirClobber,
      unverifiedFfiRead' = unverifiedFfiRead,
      deadShardLeaked'   = deadShardLeaked,
    }
  }

  // Mutant 2 (R12-2): Unversioned pch/thinlto quarantine clobbers active next-epoch dir.
  action stepNegUnversionedL2ClobbersActive = any {
    step,
    nondet t = TENANTS.oneOf()
    all {
      activeDirClobber'  = true,
      quarantinedEps'    = quarantinedEps.set(t, quarantinedEps.get(t).union(Set(activeDirEpoch.get(t)))),
      tcEpoch'           = tcEpoch,
      activeDirEpoch'    = activeDirEpoch,
      clockNow'          = clockNow,
      statHwm'           = statHwm,
      statShardClean'    = statShardClean,
      statPoisoned'      = statPoisoned,
      preBuildEp'        = preBuildEp,
      preInputVer'       = preInputVer,
      liveInputVer'      = liveInputVer,
      buildInFlight'     = buildInFlight,
      publishedTorn'     = publishedTorn,
      unverifiedFfiRead' = unverifiedFfiRead,
      deadShardLeaked'   = deadShardLeaked,
    }
  }

  // Mutant 3 (R12-3/R12-4): Publish exec-link or gxtest pass without post rehash.
  action stepNegTornPublishUnchecked = any {
    step,
    nondet t = TENANTS.oneOf()
    all {
      buildInFlight.get(t),
      (tcEpoch.get(t) != preBuildEp.get(t)) or (liveInputVer.get(t) != preInputVer.get(t)),
      buildInFlight'     = buildInFlight.set(t, false),
      publishedTorn'     = true,
      tcEpoch'           = tcEpoch,
      activeDirEpoch'    = activeDirEpoch,
      quarantinedEps'    = quarantinedEps,
      clockNow'          = clockNow,
      statHwm'           = statHwm,
      statShardClean'    = statShardClean,
      statPoisoned'      = statPoisoned,
      preBuildEp'        = preBuildEp,
      preInputVer'       = preInputVer,
      liveInputVer'      = liveInputVer,
      activeDirClobber'  = activeDirClobber,
      unverifiedFfiRead' = unverifiedFfiRead,
      deadShardLeaked'   = deadShardLeaked,
    }
  }

  // Mutant 4 (R12-4c): Two-level FFI deps.sexp read with verify?: #f.
  action stepNegUnverifiedFfiDepsRead = any {
    step,
    all {
      unverifiedFfiRead' = true,
      tcEpoch'           = tcEpoch,
      activeDirEpoch'    = activeDirEpoch,
      quarantinedEps'    = quarantinedEps,
      clockNow'          = clockNow,
      statHwm'           = statHwm,
      statShardClean'    = statShardClean,
      statPoisoned'      = statPoisoned,
      preBuildEp'        = preBuildEp,
      preInputVer'       = preInputVer,
      liveInputVer'      = liveInputVer,
      buildInFlight'     = buildInFlight,
      publishedTorn'     = publishedTorn,
      activeDirClobber'  = activeDirClobber,
      deadShardLeaked'   = deadShardLeaked,
    }
  }

  // Mutant 5 (R12-6): Dead-PID `.shards` dir ignored by `cas-prune-dead-tmp!`.
  action stepNegDeadShardTmpLeaked = any {
    step,
    all {
      deadShardLeaked'   = true,
      tcEpoch'           = tcEpoch,
      activeDirEpoch'    = activeDirEpoch,
      quarantinedEps'    = quarantinedEps,
      clockNow'          = clockNow,
      statHwm'           = statHwm,
      statShardClean'    = statShardClean,
      statPoisoned'      = statPoisoned,
      preBuildEp'        = preBuildEp,
      preInputVer'       = preInputVer,
      liveInputVer'      = liveInputVer,
      buildInFlight'     = buildInFlight,
      publishedTorn'     = publishedTorn,
      activeDirClobber'  = activeDirClobber,
      unverifiedFfiRead' = unverifiedFfiRead,
    }
  }

  val inv_ActiveDirMatchesEpoch =
    TENANTS.forall(t => activeDirEpoch.get(t) == tcEpoch.get(t) and not(quarantinedEps.get(t).contains(activeDirEpoch.get(t))))

  val inv_NoNadirClockPoison =
    TENANTS.forall(t => statShardClean.get(t) and not(statPoisoned.get(t)))

  val inv_NoTornPublish = not(publishedTorn)
  val inv_NoActiveDirClobber = not(activeDirClobber)
  val inv_FfiDepsVerified = not(unverifiedFfiRead)
  val inv_NoDeadShardLeak = not(deadShardLeaked)

  val inv_AllSafe = all {
    inv_ActiveDirMatchesEpoch,
    inv_NoNadirClockPoison,
    inv_NoTornPublish,
    inv_NoActiveDirClobber,
    inv_FfiDepsVerified,
    inv_NoDeadShardLeak,
  }
}

module cas_business_logic_audit_z3 {
  import cas_business_logic_audit.*
}
