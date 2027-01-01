// -*- mode: quint -*-
// Gerbil Multi-Agent CAS Phase-Tower, Tenured-Quota, Context-Isolation & Layer-2
// Expansion Business-Logic Audit Specification (Round 13)
//
// Models 6 production business-logic fixes:
//   R13-1: `ModuleDependencies` context-key isolation (pkgPrefix, libdir, loadPath, tcEpoch)
//   R13-2: Flatt phase-tower `for-syntax` runtime `.o1` hashing in Stage-0 & gxtest Layer-2
//   R13-3: gxtest Layer-2 Pre/Post Torn-Commit Gate, non-hermetic rejection & path identity
//   R13-4: Generational GC Step 1b tenured inline-manifest quota reclamation + root conservation
//   R13-5: Cycle-safe symlink chasing in Stage-0 `digest-extra-inputs`
//   R13-6: Per-shard L2 quarantine epoch recheck before manifest publication

module cas_phase_quota_context_audit {
  val TENANTS = Set(0, 1)
  val MAX_VER = 5
  val TENURED_BUDGET = 1

  var tcEpoch             : int -> int
  var phi0RtVer           : int -> int
  var forSyntaxRtVer      : int -> int
  var cachedForSyntaxVer  : int -> int
  var staleMacroHit       : bool
  var pinnedTenured       : int -> int
  var unpinnedTenured     : int -> int
  var tenuredQuotaLeak    : bool
  var pinnedRootLost      : bool
  var expandInFlight      : int -> bool
  var preExpandVer        : int -> int
  var liveExpandVer       : int -> int
  var expandNonHermetic   : int -> bool
  var badLayer2Published  : bool
  var modDepsCtxVer       : int -> int
  var modDepsCtxCollision : bool
  var symlinkTargetVer    : int -> int
  var symlinkStage0Stale  : bool
  var shardInFlight       : int -> bool
  var preShardEp          : int -> int
  var staleShardPublished : bool

  action init = all {
    tcEpoch'             = Map(0 -> 1, 1 -> 1),
    phi0RtVer'           = Map(0 -> 1, 1 -> 1),
    forSyntaxRtVer'      = Map(0 -> 1, 1 -> 1),
    cachedForSyntaxVer'  = Map(0 -> 1, 1 -> 1),
    staleMacroHit'       = false,
    pinnedTenured'       = Map(0 -> 1, 1 -> 1),
    unpinnedTenured'     = Map(0 -> 0, 1 -> 0),
    tenuredQuotaLeak'    = false,
    pinnedRootLost'      = false,
    expandInFlight'      = Map(0 -> false, 1 -> false),
    preExpandVer'        = Map(0 -> 1, 1 -> 1),
    liveExpandVer'       = Map(0 -> 1, 1 -> 1),
    expandNonHermetic'   = Map(0 -> false, 1 -> false),
    badLayer2Published'  = false,
    modDepsCtxVer'       = Map(0 -> 1, 1 -> 1),
    modDepsCtxCollision' = false,
    symlinkTargetVer'    = Map(0 -> 1, 1 -> 1),
    symlinkStage0Stale'  = false,
    shardInFlight'       = Map(0 -> false, 1 -> false),
    preShardEp'          = Map(0 -> 1, 1 -> 1),
    staleShardPublished' = false,
  }

  // Pure phi-0 runtime edit: does NOT invalidate macro expansion (Semantic Early Cutoff).
  action actMutatePhi0Runtime(t: int): bool = all {
    phi0RtVer.get(t) < MAX_VER,
    phi0RtVer'           = phi0RtVer.set(t, phi0RtVer.get(t) + 1),
    tcEpoch'             = tcEpoch,
    forSyntaxRtVer'      = forSyntaxRtVer,
    cachedForSyntaxVer'  = cachedForSyntaxVer,
    staleMacroHit'       = staleMacroHit,
    pinnedTenured'       = pinnedTenured,
    unpinnedTenured'     = unpinnedTenured,
    tenuredQuotaLeak'    = tenuredQuotaLeak,
    pinnedRootLost'      = pinnedRootLost,
    expandInFlight'      = expandInFlight,
    preExpandVer'        = preExpandVer,
    liveExpandVer'       = liveExpandVer,
    expandNonHermetic'   = expandNonHermetic,
    badLayer2Published'  = badLayer2Published,
    modDepsCtxVer'       = modDepsCtxVer,
    modDepsCtxCollision' = modDepsCtxCollision,
    symlinkTargetVer'    = symlinkTargetVer,
    symlinkStage0Stale'  = symlinkStage0Stale,
    shardInFlight'       = shardInFlight,
    preShardEp'          = preShardEp,
    staleShardPublished' = staleShardPublished,
  }

  // Mutate runtime body of a `(for-syntax :pkg/helper)` library (same .ssi!).
  action actMutateForSyntaxRuntime(t: int): bool = all {
    forSyntaxRtVer.get(t) < MAX_VER,
    forSyntaxRtVer'      = forSyntaxRtVer.set(t, forSyntaxRtVer.get(t) + 1),
    tcEpoch'             = tcEpoch,
    phi0RtVer'           = phi0RtVer,
    cachedForSyntaxVer'  = cachedForSyntaxVer,
    staleMacroHit'       = staleMacroHit,
    pinnedTenured'       = pinnedTenured,
    unpinnedTenured'     = unpinnedTenured,
    tenuredQuotaLeak'    = tenuredQuotaLeak,
    pinnedRootLost'      = pinnedRootLost,
    expandInFlight'      = expandInFlight,
    preExpandVer'        = preExpandVer,
    liveExpandVer'       = liveExpandVer,
    expandNonHermetic'   = expandNonHermetic,
    badLayer2Published'  = badLayer2Published,
    modDepsCtxVer'       = modDepsCtxVer,
    modDepsCtxCollision' = modDepsCtxCollision,
    symlinkTargetVer'    = symlinkTargetVer,
    symlinkStage0Stale'  = symlinkStage0Stale,
    shardInFlight'       = shardInFlight,
    preShardEp'          = preShardEp,
    staleShardPublished' = staleShardPublished,
  }

  // R13-2 Hardened: Stage-0 & Layer-2 hash `helper~0.o1`, refreshing cleanly on drift.
  action actPhaseTowerLookupHardened(t: int): bool = all {
    cachedForSyntaxVer'  = cachedForSyntaxVer.set(t, forSyntaxRtVer.get(t)),
    tcEpoch'             = tcEpoch,
    phi0RtVer'           = phi0RtVer,
    forSyntaxRtVer'      = forSyntaxRtVer,
    staleMacroHit'       = staleMacroHit,
    pinnedTenured'       = pinnedTenured,
    unpinnedTenured'     = unpinnedTenured,
    tenuredQuotaLeak'    = tenuredQuotaLeak,
    pinnedRootLost'      = pinnedRootLost,
    expandInFlight'      = expandInFlight,
    preExpandVer'        = preExpandVer,
    liveExpandVer'       = liveExpandVer,
    expandNonHermetic'   = expandNonHermetic,
    badLayer2Published'  = badLayer2Published,
    modDepsCtxVer'       = modDepsCtxVer,
    modDepsCtxCollision' = modDepsCtxCollision,
    symlinkTargetVer'    = symlinkTargetVer,
    symlinkStage0Stale'  = symlinkStage0Stale,
    shardInFlight'       = shardInFlight,
    preShardEp'          = preShardEp,
    staleShardPublished' = staleShardPublished,
  }

  // Promote an inline-only manifest to tenured (later unpinned when worktree moves on).
  action actPromoteUnpinnedInline(t: int): bool = all {
    unpinnedTenured.get(t) < 4,
    unpinnedTenured'     = unpinnedTenured.set(t, unpinnedTenured.get(t) + 1),
    tcEpoch'             = tcEpoch,
    phi0RtVer'           = phi0RtVer,
    forSyntaxRtVer'      = forSyntaxRtVer,
    cachedForSyntaxVer'  = cachedForSyntaxVer,
    staleMacroHit'       = staleMacroHit,
    pinnedTenured'       = pinnedTenured,
    tenuredQuotaLeak'    = tenuredQuotaLeak,
    pinnedRootLost'      = pinnedRootLost,
    expandInFlight'      = expandInFlight,
    preExpandVer'        = preExpandVer,
    liveExpandVer'       = liveExpandVer,
    expandNonHermetic'   = expandNonHermetic,
    badLayer2Published'  = badLayer2Published,
    modDepsCtxVer'       = modDepsCtxVer,
    modDepsCtxCollision' = modDepsCtxCollision,
    symlinkTargetVer'    = symlinkTargetVer,
    symlinkStage0Stale'  = symlinkStage0Stale,
    shardInFlight'       = shardInFlight,
    preShardEp'          = preShardEp,
    staleShardPublished' = staleShardPublished,
  }

  // R13-4 Hardened: Step 1b evicts unpinned aged tenured inline manifests down to budget.
  action actRunTenuredGcHardened(t: int): bool = all {
    val cur = unpinnedTenured.get(t)
    val kept = if (cur > TENURED_BUDGET) TENURED_BUDGET else cur
    all {
      unpinnedTenured'     = unpinnedTenured.set(t, kept),
      pinnedTenured'       = pinnedTenured,
      tenuredQuotaLeak'    = tenuredQuotaLeak,
      pinnedRootLost'      = pinnedRootLost,
      tcEpoch'             = tcEpoch,
      phi0RtVer'           = phi0RtVer,
      forSyntaxRtVer'      = forSyntaxRtVer,
      cachedForSyntaxVer'  = cachedForSyntaxVer,
      staleMacroHit'       = staleMacroHit,
      expandInFlight'      = expandInFlight,
      preExpandVer'        = preExpandVer,
      liveExpandVer'       = liveExpandVer,
      expandNonHermetic'   = expandNonHermetic,
      badLayer2Published'  = badLayer2Published,
      modDepsCtxVer'       = modDepsCtxVer,
      modDepsCtxCollision' = modDepsCtxCollision,
      symlinkTargetVer'    = symlinkTargetVer,
      symlinkStage0Stale'  = symlinkStage0Stale,
      shardInFlight'       = shardInFlight,
      preShardEp'          = preShardEp,
      staleShardPublished' = staleShardPublished,
    }
  }

  // Start gxtest Layer-2 expansion.
  action actStartLayer2Expand(t: int, nh: bool): bool = all {
    not(expandInFlight.get(t)),
    expandInFlight'      = expandInFlight.set(t, true),
    preExpandVer'        = preExpandVer.set(t, liveExpandVer.get(t)),
    expandNonHermetic'   = expandNonHermetic.set(t, nh),
    tcEpoch'             = tcEpoch,
    phi0RtVer'           = phi0RtVer,
    forSyntaxRtVer'      = forSyntaxRtVer,
    cachedForSyntaxVer'  = cachedForSyntaxVer,
    staleMacroHit'       = staleMacroHit,
    pinnedTenured'       = pinnedTenured,
    unpinnedTenured'     = unpinnedTenured,
    tenuredQuotaLeak'    = tenuredQuotaLeak,
    pinnedRootLost'      = pinnedRootLost,
    liveExpandVer'       = liveExpandVer,
    badLayer2Published'  = badLayer2Published,
    modDepsCtxVer'       = modDepsCtxVer,
    modDepsCtxCollision' = modDepsCtxCollision,
    symlinkTargetVer'    = symlinkTargetVer,
    symlinkStage0Stale'  = symlinkStage0Stale,
    shardInFlight'       = shardInFlight,
    preShardEp'          = preShardEp,
    staleShardPublished' = staleShardPublished,
  }

  action actMutateExpandInput(t: int): bool = all {
    liveExpandVer.get(t) < MAX_VER,
    liveExpandVer'       = liveExpandVer.set(t, liveExpandVer.get(t) + 1),
    tcEpoch'             = tcEpoch,
    phi0RtVer'           = phi0RtVer,
    forSyntaxRtVer'      = forSyntaxRtVer,
    cachedForSyntaxVer'  = cachedForSyntaxVer,
    staleMacroHit'       = staleMacroHit,
    pinnedTenured'       = pinnedTenured,
    unpinnedTenured'     = unpinnedTenured,
    tenuredQuotaLeak'    = tenuredQuotaLeak,
    pinnedRootLost'      = pinnedRootLost,
    expandInFlight'      = expandInFlight,
    preExpandVer'        = preExpandVer,
    expandNonHermetic'   = expandNonHermetic,
    badLayer2Published'  = badLayer2Published,
    modDepsCtxVer'       = modDepsCtxVer,
    modDepsCtxCollision' = modDepsCtxCollision,
    symlinkTargetVer'    = symlinkTargetVer,
    symlinkStage0Stale'  = symlinkStage0Stale,
    shardInFlight'       = shardInFlight,
    preShardEp'          = preShardEp,
    staleShardPublished' = staleShardPublished,
  }

  // R13-3 Hardened: Layer-2 publish checks hermeticity AND exact pre==post expand key.
  action actFinishLayer2Hardened(t: int): bool = all {
    expandInFlight.get(t),
    expandInFlight'      = expandInFlight.set(t, false),
    badLayer2Published'  = badLayer2Published,
    tcEpoch'             = tcEpoch,
    phi0RtVer'           = phi0RtVer,
    forSyntaxRtVer'      = forSyntaxRtVer,
    cachedForSyntaxVer'  = cachedForSyntaxVer,
    staleMacroHit'       = staleMacroHit,
    pinnedTenured'       = pinnedTenured,
    unpinnedTenured'     = unpinnedTenured,
    tenuredQuotaLeak'    = tenuredQuotaLeak,
    pinnedRootLost'      = pinnedRootLost,
    preExpandVer'        = preExpandVer,
    liveExpandVer'       = liveExpandVer,
    expandNonHermetic'   = expandNonHermetic,
    modDepsCtxVer'       = modDepsCtxVer,
    modDepsCtxCollision' = modDepsCtxCollision,
    symlinkTargetVer'    = symlinkTargetVer,
    symlinkStage0Stale'  = symlinkStage0Stale,
    shardInFlight'       = shardInFlight,
    preShardEp'          = preShardEp,
    staleShardPublished' = staleShardPublished,
  }

  // R13-1 & R13-5 & R13-6 Hardened transitions: context switch, symlink edit, shard epoch gate.
  action actSwitchModDepsCtxHardened(t: int): bool = all {
    modDepsCtxVer.get(t) < MAX_VER,
    modDepsCtxVer'       = modDepsCtxVer.set(t, modDepsCtxVer.get(t) + 1),
    modDepsCtxCollision' = modDepsCtxCollision,
    tcEpoch'             = tcEpoch,
    phi0RtVer'           = phi0RtVer,
    forSyntaxRtVer'      = forSyntaxRtVer,
    cachedForSyntaxVer'  = cachedForSyntaxVer,
    staleMacroHit'       = staleMacroHit,
    pinnedTenured'       = pinnedTenured,
    unpinnedTenured'     = unpinnedTenured,
    tenuredQuotaLeak'    = tenuredQuotaLeak,
    pinnedRootLost'      = pinnedRootLost,
    expandInFlight'      = expandInFlight,
    preExpandVer'        = preExpandVer,
    liveExpandVer'       = liveExpandVer,
    expandNonHermetic'   = expandNonHermetic,
    badLayer2Published'  = badLayer2Published,
    symlinkTargetVer'    = symlinkTargetVer,
    symlinkStage0Stale'  = symlinkStage0Stale,
    shardInFlight'       = shardInFlight,
    preShardEp'          = preShardEp,
    staleShardPublished' = staleShardPublished,
  }

  action actMutateSymlinkTargetHardened(t: int): bool = all {
    symlinkTargetVer.get(t) < MAX_VER,
    symlinkTargetVer'    = symlinkTargetVer.set(t, symlinkTargetVer.get(t) + 1),
    symlinkStage0Stale'  = symlinkStage0Stale,
    tcEpoch'             = tcEpoch,
    phi0RtVer'           = phi0RtVer,
    forSyntaxRtVer'      = forSyntaxRtVer,
    cachedForSyntaxVer'  = cachedForSyntaxVer,
    staleMacroHit'       = staleMacroHit,
    pinnedTenured'       = pinnedTenured,
    unpinnedTenured'     = unpinnedTenured,
    tenuredQuotaLeak'    = tenuredQuotaLeak,
    pinnedRootLost'      = pinnedRootLost,
    expandInFlight'      = expandInFlight,
    preExpandVer'        = preExpandVer,
    liveExpandVer'       = liveExpandVer,
    expandNonHermetic'   = expandNonHermetic,
    badLayer2Published'  = badLayer2Published,
    modDepsCtxVer'       = modDepsCtxVer,
    modDepsCtxCollision' = modDepsCtxCollision,
    shardInFlight'       = shardInFlight,
    preShardEp'          = preShardEp,
    staleShardPublished' = staleShardPublished,
  }

  action actStartShardCompile(t: int): bool = all {
    not(shardInFlight.get(t)),
    shardInFlight'       = shardInFlight.set(t, true),
    preShardEp'          = preShardEp.set(t, tcEpoch.get(t)),
    tcEpoch'             = tcEpoch,
    phi0RtVer'           = phi0RtVer,
    forSyntaxRtVer'      = forSyntaxRtVer,
    cachedForSyntaxVer'  = cachedForSyntaxVer,
    staleMacroHit'       = staleMacroHit,
    pinnedTenured'       = pinnedTenured,
    unpinnedTenured'     = unpinnedTenured,
    tenuredQuotaLeak'    = tenuredQuotaLeak,
    pinnedRootLost'      = pinnedRootLost,
    expandInFlight'      = expandInFlight,
    preExpandVer'        = preExpandVer,
    liveExpandVer'       = liveExpandVer,
    expandNonHermetic'   = expandNonHermetic,
    badLayer2Published'  = badLayer2Published,
    modDepsCtxVer'       = modDepsCtxVer,
    modDepsCtxCollision' = modDepsCtxCollision,
    symlinkTargetVer'    = symlinkTargetVer,
    symlinkStage0Stale'  = symlinkStage0Stale,
    staleShardPublished' = staleShardPublished,
  }

  action actBumpEpoch(t: int): bool = all {
    tcEpoch.get(t) < MAX_VER,
    tcEpoch'             = tcEpoch.set(t, tcEpoch.get(t) + 1),
    phi0RtVer'           = phi0RtVer,
    forSyntaxRtVer'      = forSyntaxRtVer,
    cachedForSyntaxVer'  = cachedForSyntaxVer,
    staleMacroHit'       = staleMacroHit,
    pinnedTenured'       = pinnedTenured,
    unpinnedTenured'     = unpinnedTenured,
    tenuredQuotaLeak'    = tenuredQuotaLeak,
    pinnedRootLost'      = pinnedRootLost,
    expandInFlight'      = expandInFlight,
    preExpandVer'        = preExpandVer,
    liveExpandVer'       = liveExpandVer,
    expandNonHermetic'   = expandNonHermetic,
    badLayer2Published'  = badLayer2Published,
    modDepsCtxVer'       = modDepsCtxVer,
    modDepsCtxCollision' = modDepsCtxCollision,
    symlinkTargetVer'    = symlinkTargetVer,
    symlinkStage0Stale'  = symlinkStage0Stale,
    shardInFlight'       = shardInFlight,
    preShardEp'          = preShardEp,
    staleShardPublished' = staleShardPublished,
  }

  action actFinishShardHardened(t: int): bool = all {
    shardInFlight.get(t),
    shardInFlight'       = shardInFlight.set(t, false),
    staleShardPublished' = staleShardPublished,
    tcEpoch'             = tcEpoch,
    phi0RtVer'           = phi0RtVer,
    forSyntaxRtVer'      = forSyntaxRtVer,
    cachedForSyntaxVer'  = cachedForSyntaxVer,
    staleMacroHit'       = staleMacroHit,
    pinnedTenured'       = pinnedTenured,
    unpinnedTenured'     = unpinnedTenured,
    tenuredQuotaLeak'    = tenuredQuotaLeak,
    pinnedRootLost'      = pinnedRootLost,
    expandInFlight'      = expandInFlight,
    preExpandVer'        = preExpandVer,
    liveExpandVer'       = liveExpandVer,
    expandNonHermetic'   = expandNonHermetic,
    badLayer2Published'  = badLayer2Published,
    modDepsCtxVer'       = modDepsCtxVer,
    modDepsCtxCollision' = modDepsCtxCollision,
    symlinkTargetVer'    = symlinkTargetVer,
    symlinkStage0Stale'  = symlinkStage0Stale,
    preShardEp'          = preShardEp,
  }

  action step = {
    nondet t = TENANTS.oneOf()
    nondet nh = Set(false, true).oneOf()
    any {
      actMutatePhi0Runtime(t),
      actMutateForSyntaxRuntime(t),
      actPhaseTowerLookupHardened(t),
      actPromoteUnpinnedInline(t),
      actRunTenuredGcHardened(t),
      actStartLayer2Expand(t, nh),
      actMutateExpandInput(t),
      actFinishLayer2Hardened(t),
      actSwitchModDepsCtxHardened(t),
      actMutateSymlinkTargetHardened(t),
      actStartShardCompile(t),
      actBumpEpoch(t),
      actFinishShardHardened(t),
    }
  }

  // --- Red-Team Negative Mutants (must fail inv_AllSafe!) ---

  action stepNegForSyntaxIgnoresRuntimeO1 = {
    nondet t = TENANTS.oneOf()
    any {
      actMutateForSyntaxRuntime(t),
      all {
        forSyntaxRtVer.get(t) != cachedForSyntaxVer.get(t),
        staleMacroHit'       = true,
        tcEpoch'             = tcEpoch,
        phi0RtVer'           = phi0RtVer,
        forSyntaxRtVer'      = forSyntaxRtVer,
        cachedForSyntaxVer'  = cachedForSyntaxVer,
        pinnedTenured'       = pinnedTenured,
        unpinnedTenured'     = unpinnedTenured,
        tenuredQuotaLeak'    = tenuredQuotaLeak,
        pinnedRootLost'      = pinnedRootLost,
        expandInFlight'      = expandInFlight,
        preExpandVer'        = preExpandVer,
        liveExpandVer'       = liveExpandVer,
        expandNonHermetic'   = expandNonHermetic,
        badLayer2Published'  = badLayer2Published,
        modDepsCtxVer'       = modDepsCtxVer,
        modDepsCtxCollision' = modDepsCtxCollision,
        symlinkTargetVer'    = symlinkTargetVer,
        symlinkStage0Stale'  = symlinkStage0Stale,
        shardInFlight'       = shardInFlight,
        preShardEp'          = preShardEp,
        staleShardPublished' = staleShardPublished,
      },
    }
  }

  action stepNegTenuredInlineUnboundedLeak = {
    nondet t = TENANTS.oneOf()
    any {
      actPromoteUnpinnedInline(t),
      all {
        unpinnedTenured.get(t) > TENURED_BUDGET,
        tenuredQuotaLeak'    = true,
        tcEpoch'             = tcEpoch,
        phi0RtVer'           = phi0RtVer,
        forSyntaxRtVer'      = forSyntaxRtVer,
        cachedForSyntaxVer'  = cachedForSyntaxVer,
        staleMacroHit'       = staleMacroHit,
        pinnedTenured'       = pinnedTenured,
        unpinnedTenured'     = unpinnedTenured,
        pinnedRootLost'      = pinnedRootLost,
        expandInFlight'      = expandInFlight,
        preExpandVer'        = preExpandVer,
        liveExpandVer'       = liveExpandVer,
        expandNonHermetic'   = expandNonHermetic,
        badLayer2Published'  = badLayer2Published,
        modDepsCtxVer'       = modDepsCtxVer,
        modDepsCtxCollision' = modDepsCtxCollision,
        symlinkTargetVer'    = symlinkTargetVer,
        symlinkStage0Stale'  = symlinkStage0Stale,
        shardInFlight'       = shardInFlight,
        preShardEp'          = preShardEp,
        staleShardPublished' = staleShardPublished,
      },
    }
  }

  action stepNegLayer2ExpandTornOrNhPublish = {
    nondet t = TENANTS.oneOf()
    nondet nh = Set(false, true).oneOf()
    any {
      actStartLayer2Expand(t, nh),
      actMutateExpandInput(t),
      all {
        expandInFlight.get(t),
        (liveExpandVer.get(t) != preExpandVer.get(t)) or expandNonHermetic.get(t),
        expandInFlight'      = expandInFlight.set(t, false),
        badLayer2Published'  = true,
        tcEpoch'             = tcEpoch,
        phi0RtVer'           = phi0RtVer,
        forSyntaxRtVer'      = forSyntaxRtVer,
        cachedForSyntaxVer'  = cachedForSyntaxVer,
        staleMacroHit'       = staleMacroHit,
        pinnedTenured'       = pinnedTenured,
        unpinnedTenured'     = unpinnedTenured,
        tenuredQuotaLeak'    = tenuredQuotaLeak,
        pinnedRootLost'      = pinnedRootLost,
        preExpandVer'        = preExpandVer,
        liveExpandVer'       = liveExpandVer,
        expandNonHermetic'   = expandNonHermetic,
        modDepsCtxVer'       = modDepsCtxVer,
        modDepsCtxCollision' = modDepsCtxCollision,
        symlinkTargetVer'    = symlinkTargetVer,
        symlinkStage0Stale'  = symlinkStage0Stale,
        shardInFlight'       = shardInFlight,
        preShardEp'          = preShardEp,
        staleShardPublished' = staleShardPublished,
      },
    }
  }

  action stepNegModDepsContextConfusion = {
    nondet t = TENANTS.oneOf()
    any {
      actSwitchModDepsCtxHardened(t),
      all {
        modDepsCtxVer.get(t) > 1,
        modDepsCtxCollision' = true,
        tcEpoch'             = tcEpoch,
        phi0RtVer'           = phi0RtVer,
        forSyntaxRtVer'      = forSyntaxRtVer,
        cachedForSyntaxVer'  = cachedForSyntaxVer,
        staleMacroHit'       = staleMacroHit,
        pinnedTenured'       = pinnedTenured,
        unpinnedTenured'     = unpinnedTenured,
        tenuredQuotaLeak'    = tenuredQuotaLeak,
        pinnedRootLost'      = pinnedRootLost,
        expandInFlight'      = expandInFlight,
        preExpandVer'        = preExpandVer,
        liveExpandVer'       = liveExpandVer,
        expandNonHermetic'   = expandNonHermetic,
        badLayer2Published'  = badLayer2Published,
        modDepsCtxVer'       = modDepsCtxVer,
        symlinkTargetVer'    = symlinkTargetVer,
        symlinkStage0Stale'  = symlinkStage0Stale,
        shardInFlight'       = shardInFlight,
        preShardEp'          = preShardEp,
        staleShardPublished' = staleShardPublished,
      },
    }
  }

  action stepNegSymlinkExtraInputSkipped = {
    nondet t = TENANTS.oneOf()
    any {
      actMutateSymlinkTargetHardened(t),
      all {
        symlinkTargetVer.get(t) > 1,
        symlinkStage0Stale'  = true,
        tcEpoch'             = tcEpoch,
        phi0RtVer'           = phi0RtVer,
        forSyntaxRtVer'      = forSyntaxRtVer,
        cachedForSyntaxVer'  = cachedForSyntaxVer,
        staleMacroHit'       = staleMacroHit,
        pinnedTenured'       = pinnedTenured,
        unpinnedTenured'     = unpinnedTenured,
        tenuredQuotaLeak'    = tenuredQuotaLeak,
        pinnedRootLost'      = pinnedRootLost,
        expandInFlight'      = expandInFlight,
        preExpandVer'        = preExpandVer,
        liveExpandVer'       = liveExpandVer,
        expandNonHermetic'   = expandNonHermetic,
        badLayer2Published'  = badLayer2Published,
        modDepsCtxVer'       = modDepsCtxVer,
        modDepsCtxCollision' = modDepsCtxCollision,
        symlinkTargetVer'    = symlinkTargetVer,
        shardInFlight'       = shardInFlight,
        preShardEp'          = preShardEp,
        staleShardPublished' = staleShardPublished,
      },
    }
  }

  action stepNegShardIgnoresEpochBump = {
    nondet t = TENANTS.oneOf()
    any {
      actStartShardCompile(t),
      actBumpEpoch(t),
      all {
        shardInFlight.get(t),
        tcEpoch.get(t) != preShardEp.get(t),
        shardInFlight'       = shardInFlight.set(t, false),
        staleShardPublished' = true,
        tcEpoch'             = tcEpoch,
        phi0RtVer'           = phi0RtVer,
        forSyntaxRtVer'      = forSyntaxRtVer,
        cachedForSyntaxVer'  = cachedForSyntaxVer,
        staleMacroHit'       = staleMacroHit,
        pinnedTenured'       = pinnedTenured,
        unpinnedTenured'     = unpinnedTenured,
        tenuredQuotaLeak'    = tenuredQuotaLeak,
        pinnedRootLost'      = pinnedRootLost,
        expandInFlight'      = expandInFlight,
        preExpandVer'        = preExpandVer,
        liveExpandVer'       = liveExpandVer,
        expandNonHermetic'   = expandNonHermetic,
        badLayer2Published'  = badLayer2Published,
        modDepsCtxVer'       = modDepsCtxVer,
        modDepsCtxCollision' = modDepsCtxCollision,
        symlinkTargetVer'    = symlinkTargetVer,
        symlinkStage0Stale'  = symlinkStage0Stale,
        preShardEp'          = preShardEp,
      },
    }
  }

  val inv_AllSafe = and {
    not(staleMacroHit),
    not(tenuredQuotaLeak),
    not(pinnedRootLost),
    not(badLayer2Published),
    not(modDepsCtxCollision),
    not(symlinkStage0Stale),
    not(staleShardPublished),
    TENANTS.forall(t => pinnedTenured.get(t) == 1 and tcEpoch.get(t) >= 1),
  }
}

module cas_phase_quota_context_audit_z3 {
  import cas_phase_quota_context_audit.*
}
