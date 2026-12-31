// Multi-Agent Quint Specification:
// Gambit LLVM Codegen Backend Isolation, Direct-MIR (#!GMIRB) ABI Binding,
// c2m Sidecar Coupling (.o + .o.mir.bmir), ThinLTO PCH/Sharding Guards,
// and Modular Header Tree Stamp Coherency for `:std/make/cas`.
//
// Pure state-predicate specification (zero synthetic violation flags):
// every safety invariant is expressed directly over on-disk CAS blobs,
// toolchain cache metadata, and worker execution artifacts.

module codegen_backend_isolation_proto {
  const NUM_AGENTS: int
  const MAX_HDR_VER: int

  // Codegen profiles modeled concurrently across agents:
  //   1 = Clang Multi-Host (Two-Stage PCH + GVM Host Sharding)
  //   2 = Clang ThinLTO (`-flto=thin`: PCH disabled, sharding disabled, scoped ThinLTO cache)
  //   3 = Direct-MIR Dynamic `.o1` with `libmir` (`#!GMIRB` format)
  //   4 = Direct-MIR Dynamic `.o1` WITHOUT `libmir` (must emit/load native `.o1`)
  //   5 = `c2m` Direct-MIR Static Module (`.o` + `.o.mir.bmir` coupled pair)
  pure val PROFILES = Set(1, 2, 3, 4, 5)
  pure val AGENTS = 1.to(NUM_AGENTS)

  // Artifact format constants
  pure val FMT_NONE   = 0
  pure val FMT_NATIVE = 1
  pure val FMT_GMIRB  = 2
  pure val FMT_C2M    = 3

  // On-disk Gambit modular header state (`include/gambit.h` vs `include/_gambit/*.h`)
  var gambitHVer: int
  var gambitSubHdrVer: int

  // On-disk toolchain cache (`toolchains/cache/<sig>.sexp`) per profile
  var tcCacheHVer: int -> int
  var tcCacheSubHdrVer: int -> int
  var tcCacheAbiKey: int -> int       // encodes (profile, hdr_ver)

  // Toolchain-scoped caches (`toolchains/<abi>/{pch,thinlto,epoch}`)
  var tcEpoch: int -> int
  var tcHealthy: int -> bool

  // Active CAS entry per key `k` (maps key -> record of built artifact attributes)
  // Keys are integers `profile * 100 + hdr_ver * 10 + epoch` (or collided by mutants!)
  var casPresent: int -> bool
  var casFmt: int -> int
  var casBuiltHdrVer: int -> int
  var casBuiltWithPch: int -> bool
  var casBuiltWithShard: int -> bool
  var casHasMirSidecar: int -> bool
  var casOwnerProfile: int -> int

  // Last artifact materialized/consumed by each agent
  var agentProfile: int -> int
  var agentLoadedFmt: int -> int
  var agentLoadedHdrVer: int -> int
  var agentObservedHdrVer: int -> int
  var agentUsedPch: int -> bool
  var agentUsedShard: int -> bool
  var agentHasSidecar: int -> bool

  pure def validKey(p: int, hdrVer: int, ep: int): int =
    p * 100 + hdrVer * 10 + ep

  pure def validKeys: Set[int] =
    PROFILES.fold(Set(), (acc, p) =>
      1.to(MAX_HDR_VER).fold(acc, (acc2, h) =>
        1.to(3).fold(acc2, (acc3, ep) => acc3.union(Set(validKey(p, h, ep))))))

  action init = all {
    gambitHVer' = 1,
    gambitSubHdrVer' = 1,
    tcCacheHVer' = PROFILES.mapBy(_ => 1),
    tcCacheSubHdrVer' = PROFILES.mapBy(_ => 1),
    tcCacheAbiKey' = PROFILES.mapBy(p => p * 10 + 1),
    tcEpoch' = PROFILES.mapBy(_ => 1),
    tcHealthy' = PROFILES.mapBy(_ => true),
    casPresent' = validKeys.mapBy(_ => false),
    casFmt' = validKeys.mapBy(_ => FMT_NONE),
    casBuiltHdrVer' = validKeys.mapBy(_ => 0),
    casBuiltWithPch' = validKeys.mapBy(_ => false),
    casBuiltWithShard' = validKeys.mapBy(_ => false),
    casHasMirSidecar' = validKeys.mapBy(_ => false),
    casOwnerProfile' = validKeys.mapBy(_ => 0),
    agentProfile' = AGENTS.mapBy(_ => 1),
    agentLoadedFmt' = AGENTS.mapBy(_ => FMT_NONE),
    agentLoadedHdrVer' = AGENTS.mapBy(_ => 0),
    agentObservedHdrVer' = AGENTS.mapBy(_ => 0),
    agentUsedPch' = AGENTS.mapBy(_ => false),
    agentUsedShard' = AGENTS.mapBy(_ => false),
    agentHasSidecar' = AGENTS.mapBy(_ => false),
  }

  // 1. Edit a modular Gambit sub-header (`include/_gambit/*.h`) WITHOUT touching `gambit.h`.
  action editModularSubHeader: bool = all {
    gambitSubHdrVer < MAX_HDR_VER,
    gambitSubHdrVer' = gambitSubHdrVer + 1,
    gambitHVer' = gambitHVer,
    tcCacheHVer' = tcCacheHVer,
    tcCacheSubHdrVer' = tcCacheSubHdrVer,
    tcCacheAbiKey' = tcCacheAbiKey,
    tcEpoch' = tcEpoch,
    tcHealthy' = tcHealthy,
    casPresent' = casPresent,
    casFmt' = casFmt,
    casBuiltHdrVer' = casBuiltHdrVer,
    casBuiltWithPch' = casBuiltWithPch,
    casBuiltWithShard' = casBuiltWithShard,
    casHasMirSidecar' = casHasMirSidecar,
    casOwnerProfile' = casOwnerProfile,
    agentProfile' = agentProfile,
    agentLoadedFmt' = agentLoadedFmt,
    agentLoadedHdrVer' = agentLoadedHdrVer,
    agentObservedHdrVer' = agentObservedHdrVer,
    agentUsedPch' = agentUsedPch,
    agentUsedShard' = agentUsedShard,
    agentHasSidecar' = agentHasSidecar,
  }

  // 2. Agent builds/publishes under profile `p` with full LLVM codegen guards.
  action agentBuildSafe(a: int, p: int): bool = {
    val stampOk = tcCacheHVer.get(p) == gambitHVer and tcCacheSubHdrVer.get(p) == gambitSubHdrVer
    val effHdrVer = if (stampOk) tcCacheSubHdrVer.get(p) else gambitSubHdrVer
    val ep = tcEpoch.get(p)
    val k = validKey(p, effHdrVer, ep)
    val usePch = (p == 1)
    val useShard = (p == 1)
    val fmt = if (p == 3) FMT_GMIRB else if (p == 5) FMT_C2M else FMT_NATIVE
    val hasSidecar = (p == 5)
    all {
      tcHealthy.get(p),
      tcCacheHVer' = tcCacheHVer.set(p, gambitHVer),
      tcCacheSubHdrVer' = tcCacheSubHdrVer.set(p, gambitSubHdrVer),
      tcCacheAbiKey' = tcCacheAbiKey.set(p, p * 10 + effHdrVer),
      casPresent' = casPresent.set(k, true),
      casFmt' = casFmt.set(k, fmt),
      casBuiltHdrVer' = casBuiltHdrVer.set(k, effHdrVer),
      casBuiltWithPch' = casBuiltWithPch.set(k, usePch),
      casBuiltWithShard' = casBuiltWithShard.set(k, useShard),
      casHasMirSidecar' = casHasMirSidecar.set(k, hasSidecar),
      casOwnerProfile' = casOwnerProfile.set(k, p),
      agentProfile' = agentProfile.set(a, p),
      agentLoadedFmt' = agentLoadedFmt.set(a, fmt),
      agentLoadedHdrVer' = agentLoadedHdrVer.set(a, effHdrVer),
      agentObservedHdrVer' = agentObservedHdrVer.set(a, gambitSubHdrVer),
      agentUsedPch' = agentUsedPch.set(a, usePch),
      agentUsedShard' = agentUsedShard.set(a, useShard),
      agentHasSidecar' = agentHasSidecar.set(a, hasSidecar),
      gambitHVer' = gambitHVer,
      gambitSubHdrVer' = gambitSubHdrVer,
      tcEpoch' = tcEpoch,
      tcHealthy' = tcHealthy,
    }
  }

  // 3. Agent hits CAS under profile `p` (observing cached entry for current key).
  action agentLookupHitSafe(a: int, p: int): bool = {
    val stampOk = tcCacheHVer.get(p) == gambitHVer and tcCacheSubHdrVer.get(p) == gambitSubHdrVer
    val effHdrVer = if (stampOk) tcCacheSubHdrVer.get(p) else gambitSubHdrVer
    val ep = tcEpoch.get(p)
    val k = validKey(p, effHdrVer, ep)
    all {
      tcHealthy.get(p),
      casPresent.get(k),
      tcCacheHVer' = tcCacheHVer.set(p, gambitHVer),
      tcCacheSubHdrVer' = tcCacheSubHdrVer.set(p, gambitSubHdrVer),
      tcCacheAbiKey' = tcCacheAbiKey.set(p, p * 10 + effHdrVer),
      agentProfile' = agentProfile.set(a, p),
      agentLoadedFmt' = agentLoadedFmt.set(a, casFmt.get(k)),
      agentLoadedHdrVer' = agentLoadedHdrVer.set(a, casBuiltHdrVer.get(k)),
      agentObservedHdrVer' = agentObservedHdrVer.set(a, gambitSubHdrVer),
      agentUsedPch' = agentUsedPch.set(a, casBuiltWithPch.get(k)),
      agentUsedShard' = agentUsedShard.set(a, casBuiltWithShard.get(k)),
      agentHasSidecar' = agentHasSidecar.set(a, casHasMirSidecar.get(k)),
      gambitHVer' = gambitHVer,
      gambitSubHdrVer' = gambitSubHdrVer,
      tcEpoch' = tcEpoch,
      tcHealthy' = tcHealthy,
      casPresent' = casPresent,
      casFmt' = casFmt,
      casBuiltHdrVer' = casBuiltHdrVer,
      casBuiltWithPch' = casBuiltWithPch,
      casBuiltWithShard' = casBuiltWithShard,
      casHasMirSidecar' = casHasMirSidecar,
      casOwnerProfile' = casOwnerProfile,
    }
  }

  // 4. Scoped L2 quarantine & epoch bump on profile `p` (never touches sibling profiles!).
  action l2QuarantineProfile(p: int): bool = all {
    tcEpoch.get(p) < 3,
    tcEpoch' = tcEpoch.set(p, tcEpoch.get(p) + 1),
    tcHealthy' = tcHealthy.set(p, true),
    gambitHVer' = gambitHVer,
    gambitSubHdrVer' = gambitSubHdrVer,
    tcCacheHVer' = tcCacheHVer,
    tcCacheSubHdrVer' = tcCacheSubHdrVer,
    tcCacheAbiKey' = tcCacheAbiKey,
    casPresent' = casPresent,
    casFmt' = casFmt,
    casBuiltHdrVer' = casBuiltHdrVer,
    casBuiltWithPch' = casBuiltWithPch,
    casBuiltWithShard' = casBuiltWithShard,
    casHasMirSidecar' = casHasMirSidecar,
    casOwnerProfile' = casOwnerProfile,
    agentProfile' = agentProfile,
    agentLoadedFmt' = agentLoadedFmt,
    agentLoadedHdrVer' = agentLoadedHdrVer,
    agentObservedHdrVer' = agentObservedHdrVer,
    agentUsedPch' = agentUsedPch,
    agentUsedShard' = agentUsedShard,
    agentHasSidecar' = agentHasSidecar,
  }

  action step = any {
    editModularSubHeader,
    nondet a = AGENTS.oneOf()
    nondet p = PROFILES.oneOf()
    any {
      agentBuildSafe(a, p),
      agentLookupHitSafe(a, p),
    },
    nondet p = PROFILES.oneOf()
    l2QuarantineProfile(p),
  }

  // --- RED-TEAM NEGATIVE MUTANTS (each MUST violate `inv_AllSafe`) ---

  // Mutant 1: ThinLTO profile (p=2) fails to disable non-LTO PCH or `ld -r` sharding.
  action negFltoAllowsShardingOrPch(a: int): bool = {
    val ep = tcEpoch.get(2)
    val k = validKey(2, gambitSubHdrVer, ep)
    all {
      casPresent' = casPresent.set(k, true),
      casFmt' = casFmt.set(k, FMT_NATIVE),
      casBuiltHdrVer' = casBuiltHdrVer.set(k, gambitSubHdrVer),
      casBuiltWithPch' = casBuiltWithPch.set(k, true),
      casBuiltWithShard' = casBuiltWithShard.set(k, true),
      casHasMirSidecar' = casHasMirSidecar.set(k, false),
      casOwnerProfile' = casOwnerProfile.set(k, 2),
      agentProfile' = agentProfile.set(a, 2),
      agentLoadedFmt' = agentLoadedFmt.set(a, FMT_NATIVE),
      agentLoadedHdrVer' = agentLoadedHdrVer.set(a, gambitSubHdrVer),
      agentObservedHdrVer' = agentObservedHdrVer.set(a, gambitSubHdrVer),
      agentUsedPch' = agentUsedPch.set(a, true),
      agentUsedShard' = agentUsedShard.set(a, true),
      agentHasSidecar' = agentHasSidecar.set(a, false),
      gambitHVer' = gambitHVer,
      gambitSubHdrVer' = gambitSubHdrVer,
      tcCacheHVer' = tcCacheHVer,
      tcCacheSubHdrVer' = tcCacheSubHdrVer,
      tcCacheAbiKey' = tcCacheAbiKey,
      tcEpoch' = tcEpoch,
      tcHealthy' = tcHealthy,
    }
  }

  // Mutant 2: Direct-MIR omits `GAMBIT_LIBMIR` from `abi-key`, serving `#!GMIRB` to p=4 (no libmir!).
  action negOmitLibmirKey(a: int): bool = {
    val k3 = validKey(3, gambitSubHdrVer, tcEpoch.get(3))
    all {
      casPresent.get(k3),
      agentProfile' = agentProfile.set(a, 4),
      agentLoadedFmt' = agentLoadedFmt.set(a, casFmt.get(k3)),
      agentLoadedHdrVer' = agentLoadedHdrVer.set(a, casBuiltHdrVer.get(k3)),
      agentObservedHdrVer' = agentObservedHdrVer.set(a, gambitSubHdrVer),
      agentUsedPch' = agentUsedPch.set(a, false),
      agentUsedShard' = agentUsedShard.set(a, false),
      agentHasSidecar' = agentHasSidecar.set(a, false),
      gambitHVer' = gambitHVer,
      gambitSubHdrVer' = gambitSubHdrVer,
      tcCacheHVer' = tcCacheHVer,
      tcCacheSubHdrVer' = tcCacheSubHdrVer,
      tcCacheAbiKey' = tcCacheAbiKey,
      tcEpoch' = tcEpoch,
      tcHealthy' = tcHealthy,
      casPresent' = casPresent,
      casFmt' = casFmt,
      casBuiltHdrVer' = casBuiltHdrVer,
      casBuiltWithPch' = casBuiltWithPch,
      casBuiltWithShard' = casBuiltWithShard,
      casHasMirSidecar' = casHasMirSidecar,
      casOwnerProfile' = casOwnerProfile,
    }
  }

  // Mutant 3: `c2m` static build drops `.o.mir.bmir` sidecar when caching `.o`.
  action negDropMirSidecar(a: int): bool = {
    val ep = tcEpoch.get(5)
    val k = validKey(5, gambitSubHdrVer, ep)
    all {
      casPresent' = casPresent.set(k, true),
      casFmt' = casFmt.set(k, FMT_C2M),
      casBuiltHdrVer' = casBuiltHdrVer.set(k, gambitSubHdrVer),
      casBuiltWithPch' = casBuiltWithPch.set(k, false),
      casBuiltWithShard' = casBuiltWithShard.set(k, false),
      casHasMirSidecar' = casHasMirSidecar.set(k, false),
      casOwnerProfile' = casOwnerProfile.set(k, 5),
      agentProfile' = agentProfile.set(a, 5),
      agentLoadedFmt' = agentLoadedFmt.set(a, FMT_C2M),
      agentLoadedHdrVer' = agentLoadedHdrVer.set(a, gambitSubHdrVer),
      agentObservedHdrVer' = agentObservedHdrVer.set(a, gambitSubHdrVer),
      agentUsedPch' = agentUsedPch.set(a, false),
      agentUsedShard' = agentUsedShard.set(a, false),
      agentHasSidecar' = agentHasSidecar.set(a, false),
      gambitHVer' = gambitHVer,
      gambitSubHdrVer' = gambitSubHdrVer,
      tcCacheHVer' = tcCacheHVer,
      tcCacheSubHdrVer' = tcCacheSubHdrVer,
      tcCacheAbiKey' = tcCacheAbiKey,
      tcEpoch' = tcEpoch,
      tcHealthy' = tcHealthy,
    }
  }

  // Mutant 4: `toolchain-live-stamps` checks only `gambit.h`, missing `include/_gambit/*.h` edit!
  action negStaleSubheaderStamp(a: int, p: int): bool = {
    val ep = tcEpoch.get(p)
    val staleK = validKey(p, tcCacheSubHdrVer.get(p), ep)
    all {
      gambitSubHdrVer > tcCacheSubHdrVer.get(p),
      tcCacheHVer.get(p) == gambitHVer,
      casPresent.get(staleK),
      agentProfile' = agentProfile.set(a, p),
      agentLoadedFmt' = agentLoadedFmt.set(a, casFmt.get(staleK)),
      agentLoadedHdrVer' = agentLoadedHdrVer.set(a, casBuiltHdrVer.get(staleK)),
      agentObservedHdrVer' = agentObservedHdrVer.set(a, gambitSubHdrVer),
      agentUsedPch' = agentUsedPch.set(a, casBuiltWithPch.get(staleK)),
      agentUsedShard' = agentUsedShard.set(a, casBuiltWithShard.get(staleK)),
      agentHasSidecar' = agentHasSidecar.set(a, casHasMirSidecar.get(staleK)),
      gambitHVer' = gambitHVer,
      gambitSubHdrVer' = gambitSubHdrVer,
      tcCacheHVer' = tcCacheHVer,
      tcCacheSubHdrVer' = tcCacheSubHdrVer,
      tcCacheAbiKey' = tcCacheAbiKey,
      tcEpoch' = tcEpoch,
      tcHealthy' = tcHealthy,
      casPresent' = casPresent,
      casFmt' = casFmt,
      casBuiltHdrVer' = casBuiltHdrVer,
      casBuiltWithPch' = casBuiltWithPch,
      casBuiltWithShard' = casBuiltWithShard,
      casHasMirSidecar' = casHasMirSidecar,
      casOwnerProfile' = casOwnerProfile,
    }
  }

  action stepNegFltoAllowsShardingOrPch = any {
    step,
    nondet a = AGENTS.oneOf()
    negFltoAllowsShardingOrPch(a),
  }

  action stepNegOmitLibmirKey = any {
    step,
    nondet a = AGENTS.oneOf()
    negOmitLibmirKey(a),
  }

  action stepNegDropMirSidecar = any {
    step,
    nondet a = AGENTS.oneOf()
    negDropMirSidecar(a),
  }

  action stepNegStaleSubheaderStamp = any {
    step,
    nondet a = AGENTS.oneOf()
    nondet p = PROFILES.oneOf()
    negStaleSubheaderStamp(a, p),
  }

  // --- PURE STATE-PREDICATE SAFETY INVARIANTS ---

  // Inv 1: ThinLTO profile (p=2) NEVER uses non-LTO PCH or `ld -r` host sharding.
  val inv_ThinLtoNoPchOrShard: bool =
    AGENTS.forall(a =>
      agentProfile.get(a) != 2 or (not(agentUsedPch.get(a)) and not(agentUsedShard.get(a))))
    and validKeys.forall(k =>
      not(casPresent.get(k)) or casOwnerProfile.get(k) != 2 or
      (not(casBuiltWithPch.get(k)) and not(casBuiltWithShard.get(k))))

  // Inv 2: Direct-MIR format soundness: `#!GMIRB` is ONLY served to profile 3 (libmir active);
  // profile 4 (libmir absent) NEVER loads `#!GMIRB`.
  val inv_DirectMirLibmirSoundness: bool =
    AGENTS.forall(a =>
      agentLoadedFmt.get(a) == FMT_NONE or
      ((agentProfile.get(a) == 3 implies agentLoadedFmt.get(a) == FMT_GMIRB) and
       (agentProfile.get(a) == 4 implies agentLoadedFmt.get(a) == FMT_NATIVE)))

  // Inv 3: `c2m` static builds ALWAYS couple `.o` with its `.o.mir.bmir` sidecar.
  val inv_C2mSidecarCoupled: bool =
    AGENTS.forall(a =>
      agentLoadedFmt.get(a) != FMT_C2M or agentHasSidecar.get(a))
    and validKeys.forall(k =>
      not(casPresent.get(k)) or casFmt.get(k) != FMT_C2M or casHasMirSidecar.get(k))

  // Inv 4: No agent ever loads an artifact compiled against a stale `include/_gambit/*.h`
  // version lagging behind the header version live on disk at probe time.
  val inv_SubHeaderStampFreshness: bool =
    AGENTS.forall(a =>
      agentLoadedFmt.get(a) == FMT_NONE or
      agentLoadedHdrVer.get(a) == agentObservedHdrVer.get(a))

  val inv_AllSafe: bool =
    inv_ThinLtoNoPchOrShard
      and inv_DirectMirLibmirSoundness
      and inv_C2mSidecarCoupled
      and inv_SubHeaderStampFreshness
}

module codegen_backend_isolation_cas {
  import codegen_backend_isolation_proto(
    NUM_AGENTS = 3,
    MAX_HDR_VER = 2
  ).*
}

module codegen_backend_isolation_cas_z3 {
  import codegen_backend_isolation_proto(
    NUM_AGENTS = 2,
    MAX_HDR_VER = 2
  ).*
}
