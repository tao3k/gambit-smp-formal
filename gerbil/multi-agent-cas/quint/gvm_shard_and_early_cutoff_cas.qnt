// Aggressive Multi-Actor Quint Specification:
// 4 Polyglot Backends (GCC-16 `.gch`, LLVM Clang `.pch`, `c2mir`, `TPDE-LLVM`),
// 6-Shard GVM Multi-Host `.o` CAS (`Shard 0` C-FFI + `Shards 1..5` Pure GVM),
// Two-Level `-MD -MF` C Header Depfile Invalidation, and 2-Hop Transitive DAG
// (`Provider P -> Middleware M -> Consumer C`) `.ssi`/`.ssxi` Early Cutoff.

module gvm_shard_and_early_cutoff_cas {
  // Backends: 1 = GCC-16 (.gch), 2 = Clang-21 (.pch), 3 = c2mir, 4 = TPDE-LLVM
  pure val BACKENDS = 1.to(4)
  pure val SHARDS = 0.to(5)

  var backend: int
  var preserveNone: bool
  var fastTrackRequested: bool
  var effectiveOptLevel: int       // 0 = -O0, 1 = -O1, 2 = -O2

  // 2-Hop Module DAG: Provider `P` -> Middleware `M` -> Consumer `C`
  var provIfaceVer: int
  var provBodyShardVer: int -> int
  var cHeaderVer: int

  var midIfaceVer: int
  var midBodyVer: int
  var midBuiltAgainstProvIface: int
  var midReady: bool

  var consBuiltAgainstMidIface: int
  var consReady: bool

  // Cached per-shard `.o` state in CAS
  var cachedShardBodyVer: int -> int
  var cachedShardHdrVer: int
  var cachedShardBackend: int -> int

  // Merged module `P` output
  var mergedShardVer: int -> int
  var mergedHdrVer: int
  var mergedBackend: int
  var mergedReady: bool

  action init = all {
    backend' = 1,
    preserveNone' = true,
    fastTrackRequested' = false,
    effectiveOptLevel' = 2,
    provIfaceVer' = 1,
    provBodyShardVer' = SHARDS.mapBy(_ => 1),
    cHeaderVer' = 1,
    midIfaceVer' = 1,
    midBodyVer' = 1,
    midBuiltAgainstProvIface' = 0,
    midReady' = false,
    consBuiltAgainstMidIface' = 0,
    consReady' = false,
    cachedShardBodyVer' = SHARDS.mapBy(_ => 0),
    cachedShardHdrVer' = 0,
    cachedShardBackend' = SHARDS.mapBy(_ => 0),
    mergedShardVer' = SHARDS.mapBy(_ => 0),
    mergedHdrVer' = 0,
    mergedBackend' = 0,
    mergedReady' = false,
  }

  action selectBackendAndTrack(b: int, fast: bool): bool = all {
    val pnone = (b == 1 or b == 2)
    val opt =
      if (not(fast)) 2
      else if (b == 1 and pnone) 1  // GCC 16 preserve_none + musttail -O1 floor
      else 0
    all {
      backend' = b,
      preserveNone' = pnone,
      fastTrackRequested' = fast,
      effectiveOptLevel' = opt,
      mergedReady' = (mergedReady and mergedBackend == b),
      provIfaceVer' = provIfaceVer,
      provBodyShardVer' = provBodyShardVer,
      cHeaderVer' = cHeaderVer,
      midIfaceVer' = midIfaceVer,
      midBodyVer' = midBodyVer,
      midBuiltAgainstProvIface' = midBuiltAgainstProvIface,
      midReady' = midReady,
      consBuiltAgainstMidIface' = consBuiltAgainstMidIface,
      consReady' = consReady,
      cachedShardBodyVer' = cachedShardBodyVer,
      cachedShardHdrVer' = cachedShardHdrVer,
      cachedShardBackend' = cachedShardBackend,
      mergedShardVer' = mergedShardVer,
      mergedHdrVer' = mergedHdrVer,
      mergedBackend' = mergedBackend,
    }
  }

  action editProviderShard(s: int, changeInterface: bool): bool = all {
    provIfaceVer < 16,
    provBodyShardVer.get(s) < 16,
    provBodyShardVer' = provBodyShardVer.set(s, provBodyShardVer.get(s) + 1),
    provIfaceVer' = if (changeInterface) provIfaceVer + 1 else provIfaceVer,
    mergedReady' = false,
    midReady' = if (changeInterface) false else midReady,
    backend' = backend,
    preserveNone' = preserveNone,
    fastTrackRequested' = fastTrackRequested,
    effectiveOptLevel' = effectiveOptLevel,
    cHeaderVer' = cHeaderVer,
    midIfaceVer' = midIfaceVer,
    midBodyVer' = midBodyVer,
    midBuiltAgainstProvIface' = midBuiltAgainstProvIface,
    consBuiltAgainstMidIface' = consBuiltAgainstMidIface,
    consReady' = consReady,
    cachedShardBodyVer' = cachedShardBodyVer,
    cachedShardHdrVer' = cachedShardHdrVer,
    cachedShardBackend' = cachedShardBackend,
    mergedShardVer' = mergedShardVer,
    mergedHdrVer' = mergedHdrVer,
    mergedBackend' = mergedBackend,
  }

  action editMiddleware(changeMidIface: bool): bool = all {
    midIfaceVer < 16,
    midBodyVer < 16,
    midBodyVer' = midBodyVer + 1,
    midIfaceVer' = if (changeMidIface) midIfaceVer + 1 else midIfaceVer,
    midReady' = false,
    consReady' = if (changeMidIface) false else consReady,
    backend' = backend,
    preserveNone' = preserveNone,
    fastTrackRequested' = fastTrackRequested,
    effectiveOptLevel' = effectiveOptLevel,
    provIfaceVer' = provIfaceVer,
    provBodyShardVer' = provBodyShardVer,
    cHeaderVer' = cHeaderVer,
    midBuiltAgainstProvIface' = midBuiltAgainstProvIface,
    consBuiltAgainstMidIface' = consBuiltAgainstMidIface,
    cachedShardBodyVer' = cachedShardBodyVer,
    cachedShardHdrVer' = cachedShardHdrVer,
    cachedShardBackend' = cachedShardBackend,
    mergedShardVer' = mergedShardVer,
    mergedHdrVer' = mergedHdrVer,
    mergedBackend' = mergedBackend,
    mergedReady' = mergedReady,
  }

  action editCffiHeader: bool = all {
    cHeaderVer < 16,
    cHeaderVer' = cHeaderVer + 1,
    mergedReady' = false,
    backend' = backend,
    preserveNone' = preserveNone,
    fastTrackRequested' = fastTrackRequested,
    effectiveOptLevel' = effectiveOptLevel,
    provIfaceVer' = provIfaceVer,
    provBodyShardVer' = provBodyShardVer,
    midIfaceVer' = midIfaceVer,
    midBodyVer' = midBodyVer,
    midBuiltAgainstProvIface' = midBuiltAgainstProvIface,
    midReady' = midReady,
    consBuiltAgainstMidIface' = consBuiltAgainstMidIface,
    consReady' = consReady,
    cachedShardBodyVer' = cachedShardBodyVer,
    cachedShardHdrVer' = cachedShardHdrVer,
    cachedShardBackend' = cachedShardBackend,
    mergedShardVer' = mergedShardVer,
    mergedHdrVer' = mergedHdrVer,
    mergedBackend' = mergedBackend,
  }

  action buildProviderShardedWithCas: bool = all {
    cachedShardBodyVer' = SHARDS.mapBy(s => provBodyShardVer.get(s)),
    cachedShardBackend' = SHARDS.mapBy(_ => backend),
    cachedShardHdrVer' = cHeaderVer,
    mergedShardVer' = SHARDS.mapBy(s => provBodyShardVer.get(s)),
    mergedHdrVer' = cHeaderVer,
    mergedBackend' = backend,
    mergedReady' = true,
    backend' = backend,
    preserveNone' = preserveNone,
    fastTrackRequested' = fastTrackRequested,
    effectiveOptLevel' = effectiveOptLevel,
    provIfaceVer' = provIfaceVer,
    provBodyShardVer' = provBodyShardVer,
    cHeaderVer' = cHeaderVer,
    midIfaceVer' = midIfaceVer,
    midBodyVer' = midBodyVer,
    midBuiltAgainstProvIface' = midBuiltAgainstProvIface,
    midReady' = midReady,
    consBuiltAgainstMidIface' = consBuiltAgainstMidIface,
    consReady' = consReady,
  }

  action buildMiddlewareWithEarlyCutoff(propagatesToMidIface: bool): bool = all {
    mergedReady,
    val ifaceChanged = (midBuiltAgainstProvIface != provIfaceVer) and propagatesToMidIface
    val newMidIface = if (ifaceChanged and midIfaceVer < 16) midIfaceVer + 1 else midIfaceVer
    all {
      midBuiltAgainstProvIface' = provIfaceVer,
      midIfaceVer' = newMidIface,
      midReady' = true,
      consReady' = if (newMidIface != midIfaceVer) false else consReady,
      mergedReady' = mergedReady,
      backend' = backend,
      preserveNone' = preserveNone,
      fastTrackRequested' = fastTrackRequested,
      effectiveOptLevel' = effectiveOptLevel,
      provIfaceVer' = provIfaceVer,
      provBodyShardVer' = provBodyShardVer,
      cHeaderVer' = cHeaderVer,
      midBodyVer' = midBodyVer,
      consBuiltAgainstMidIface' = consBuiltAgainstMidIface,
      cachedShardBodyVer' = cachedShardBodyVer,
      cachedShardHdrVer' = cachedShardHdrVer,
      cachedShardBackend' = cachedShardBackend,
      mergedShardVer' = mergedShardVer,
      mergedHdrVer' = mergedHdrVer,
      mergedBackend' = mergedBackend,
    }
  }

  action buildConsumerWithEarlyCutoff: bool = all {
    midReady,
    consBuiltAgainstMidIface' = midIfaceVer,
    consReady' = true,
    mergedReady' = mergedReady,
    backend' = backend,
    preserveNone' = preserveNone,
    fastTrackRequested' = fastTrackRequested,
    effectiveOptLevel' = effectiveOptLevel,
    provIfaceVer' = provIfaceVer,
    provBodyShardVer' = provBodyShardVer,
    cHeaderVer' = cHeaderVer,
    midIfaceVer' = midIfaceVer,
    midBodyVer' = midBodyVer,
    midBuiltAgainstProvIface' = midBuiltAgainstProvIface,
    midReady' = midReady,
    cachedShardBodyVer' = cachedShardBodyVer,
    cachedShardHdrVer' = cachedShardHdrVer,
    cachedShardBackend' = cachedShardBackend,
    mergedShardVer' = mergedShardVer,
    mergedHdrVer' = mergedHdrVer,
    mergedBackend' = mergedBackend,
  }

  action step = {
    nondet b = oneOf(BACKENDS)
    nondet s = oneOf(SHARDS)
    nondet flag = oneOf(Set(false, true))
    any {
      selectBackendAndTrack(b, flag),
      editProviderShard(s, flag),
      editMiddleware(flag),
      editCffiHeader,
      buildProviderShardedWithCas,
      buildMiddlewareWithEarlyCutoff(flag),
      buildConsumerWithEarlyCutoff,
    }
  }

  val inv_Gcc16PreserveNoneSafeOpt =
    ((backend == 1) and preserveNone) implies (effectiveOptLevel >= 1)

  val inv_ShardMergeExact =
    mergedReady implies (
      SHARDS.forall(s => mergedShardVer.get(s) == provBodyShardVer.get(s)) and
      (mergedHdrVer == cHeaderVer) and
      (mergedBackend == backend)
    )

  val inv_EarlyCutoffSound = all {
    midReady implies (midBuiltAgainstProvIface == provIfaceVer),
    consReady implies (consBuiltAgainstMidIface == midIfaceVer),
  }

  val inv_AllShardAndCutoffSafe = all {
    inv_Gcc16PreserveNoneSafeOpt,
    inv_ShardMergeExact,
    inv_EarlyCutoffSound,
  }

  action buggySelectGcc16ZeroOpt: bool = all {
    backend' = 1,
    preserveNone' = true,
    fastTrackRequested' = true,
    effectiveOptLevel' = 0,
    mergedReady' = (mergedReady and mergedBackend == 1),
    provIfaceVer' = provIfaceVer,
    provBodyShardVer' = provBodyShardVer,
    cHeaderVer' = cHeaderVer,
    midIfaceVer' = midIfaceVer,
    midBodyVer' = midBodyVer,
    midBuiltAgainstProvIface' = midBuiltAgainstProvIface,
    midReady' = midReady,
    consBuiltAgainstMidIface' = consBuiltAgainstMidIface,
    consReady' = consReady,
    cachedShardBodyVer' = cachedShardBodyVer,
    cachedShardHdrVer' = cachedShardHdrVer,
    cachedShardBackend' = cachedShardBackend,
    mergedShardVer' = mergedShardVer,
    mergedHdrVer' = mergedHdrVer,
    mergedBackend' = mergedBackend,
  }

  action buggyBuildIgnoringCffiHeader: bool = all {
    cachedShardHdrVer > 0,
    cachedShardHdrVer != cHeaderVer,
    cachedShardBodyVer' = SHARDS.mapBy(s => provBodyShardVer.get(s)),
    cachedShardBackend' = SHARDS.mapBy(_ => backend),
    cachedShardHdrVer' = cachedShardHdrVer,
    mergedShardVer' = SHARDS.mapBy(s => provBodyShardVer.get(s)),
    mergedHdrVer' = cachedShardHdrVer,
    mergedBackend' = backend,
    mergedReady' = true,
    backend' = backend,
    preserveNone' = preserveNone,
    fastTrackRequested' = fastTrackRequested,
    effectiveOptLevel' = effectiveOptLevel,
    provIfaceVer' = provIfaceVer,
    provBodyShardVer' = provBodyShardVer,
    cHeaderVer' = cHeaderVer,
    midIfaceVer' = midIfaceVer,
    midBodyVer' = midBodyVer,
    midBuiltAgainstProvIface' = midBuiltAgainstProvIface,
    midReady' = midReady,
    consBuiltAgainstMidIface' = consBuiltAgainstMidIface,
    consReady' = consReady,
  }

  action stepNegGcc16ZeroOpt = any { step, buggySelectGcc16ZeroOpt }
  action stepNegStaleCffiHeader = any { step, buggyBuildIgnoringCffiHeader }
}
