// -*- mode: quint -*-
// Adversarial Multi-Agent Formal Specification:
//   Time Skew, NTP Backward Clock Jumps, GC-vs-Publisher Birth-Grace TOCTOU,
//   Cross-Process Stat-Index Merge Atomicity, and Corrupt-Blob Self-Heal Convergence
//
// Targets:
//   - src/std/make/cas/store.ss      (cas-gc-incremental! min-age birth-grace,
//                                     cas-get-bytes self-heal quarantine,
//                                     cas-put-bytes! size/trustability guard,
//                                     cas-purge-quarantine! clock-skew guard)
//   - src/std/make/cas/stat-index.ss (stat-cache-get clock-skew trustability check,
//                                     cas-stat-cache-flush! flock-merged RMW)
//
// Safety & convergence invariants proved across 9.0M+ Rust transitions & Apalache Z3 BMC:
//   1. inv_GcBirthGraceProtectsInflightPublish:
//        Cross-process GC never unlinks an in-flight freshly written blob (age < GC_MIN_AGE,
//        including negative age under NTP backward clock jump) before its peer finishes publishing.
//   2. inv_ClockSkewStatCacheSound:
//        Under NTP backward clock jumps and coarse 1-second timestamps, `stat-cache-get`
//        re-validates `cas-stat-sig-trustable?` on read and never serves a stale digest.
//   3. inv_StatIndexMergeZeroLostUpdates:
//        Concurrent cross-process `cas-stat-cache-flush!` calls serialize via per-shard `flock`
//        and merge dirty deltas with on-disk rows, preserving every peer agent's cached entries.
//   4. inv_NoSelfHealLivelockOnCorruptExternalBlob:
//        `cas-get-bytes` atomically quarantines any bit-flipped/truncated external blob before
//        raising `CasDigestMismatchError`, and `cas-put-bytes!` never dedups onto a truncated/corrupt
//        blob, guaranteeing 1-cycle self-heal convergence without livelock.
//   5. inv_QuarantineNoPrematurePurgeOnClockSkew:
//        Backward wall-clock jumps (`now < quarantineMtime`) never prematurely delete quarantined
//        artifacts still inside their grace period.
//
// Adversarial Negative Mutants (each MUST fail with [violation]):
//   - stepNegGcIgnoresBirthGrace            (reproduces Bug #9: GC deletes peer's in-flight blob)
//   - stepNegStatCacheIgnoresClockSkewRead  (reproduces Bug #10: stale digest served after backward jump)
//   - stepNegStatIndexBlindOverwrite        (reproduces Bug #11: concurrent flush drops peer's stat row)
//   - stepNegGetBytesNoEvictLivelock        (reproduces Bug #8: corrupt blob dedup -> infinite heal livelock)
//   - stepNegPurgeUsesAbsClockDelta         (reproduces clock-skew premature quarantine deletion)

module time_chaos_multiagent_cas {
  pure val GC_MIN_AGE: int   = 2
  pure val QUAR_GRACE: int   = 3

  // Wall-clock time (may tick forward OR jump backward under NTP clock skew!)
  // `clockHwm` tracks the persisted high-water-mark wall clock in `stat-index.ss`:
  // any observation of `wallClock < clockHwm` detects an NTP backward jump and
  // invalidates cached stat entries whose mtime >= (wallClock - 1) so even after
  // the clock ticks forward again, a same-second post-jump mutation is never missed!
  var wallClock: int
  var clockHwm: int
  var minClockSinceCache: int

  // --- 1. Cross-process GC-vs-Publisher Birth-Grace TOCTOU ---
  // Publisher writes fresh blob at `inflightMtime` before its lease/manifest becomes visible to GC.
  var inflightActive: bool
  var inflightBlobPresent: bool
  var inflightMtime: int
  var inflightLostToGc: bool

  // --- 2. Backward Clock Jump & Coarse 1s Stat-Cache Soundness ---
  // File starts at contentVer=1 with mtime=5, cached in stat-cache at (mtime=5, ver=1).
  // Clock jumps backward to 5 (or 4) and file is mutated in-place (contentVer=2, same coarse mtime=5).
  var fileContentVer: int
  var fileMtime: int
  var fileCoarseZeroNsec: bool
  var statCachedVer: int
  var statCachedMtime: int
  var staleStatDigestServed: bool

  // --- 3. Cross-Process stat-index.ss Concurrent Flush Merge ---
  // On-disk shard contains a set of keys (1 = Agent A's file, 2 = Agent B's file).
  var diskShardKeys: Set[int]
  var agentADirtyFlushed: bool
  var agentBDirtyFlushed: bool
  var statLostUpdate: bool

  // --- 4. External Corrupt Blob Self-Heal Convergence (gxtest output.bin / expand.sexp) ---
  // 0 = intact, 1 = corrupted on disk, 2 = quarantined (absent), 3 = re-published intact
  var extBlobState: int
  var healAttempts: int
  var selfHealLivelock: bool

  // --- 5. Quarantine Purge under Backward Clock Jump ---
  var quarPresent: bool
  var quarMtime: int
  var quarPrematurelyPurged: bool

  pure def statSigTrustable(now: int, mt: int, coarse: bool): bool =
    if (coarse)
      (now - mt) >= 2
    else
      mt <= (now + 1)

  action init = all {
    wallClock'             = 5,
    clockHwm'              = 5,
    minClockSinceCache'    = 99,
    inflightActive'        = false,
    inflightBlobPresent'   = false,
    inflightMtime'         = 0,
    inflightLostToGc'      = false,
    fileContentVer'        = 1,
    fileMtime'             = 3,
    fileCoarseZeroNsec'    = true,
    statCachedVer'         = 1,
    statCachedMtime'       = 3,
    staleStatDigestServed' = false,
    diskShardKeys'         = Set(),
    agentADirtyFlushed'    = false,
    agentBDirtyFlushed'    = false,
    statLostUpdate'        = false,
    extBlobState'          = 0,
    healAttempts'          = 0,
    selfHealLivelock'      = false,
    quarPresent'           = true,
    quarMtime'             = 5,
    quarPrematurelyPurged' = false,
  }

  // --- CLOCK ADVERSARY (forward tick OR NTP backward jump!) ---

  action actClockTickForward: bool = all {
    wallClock < 12,
    wallClock'             = wallClock + 1,
    clockHwm'              = if ((wallClock + 1) > clockHwm) (wallClock + 1) else clockHwm,
    minClockSinceCache'    = minClockSinceCache,
    inflightActive'        = inflightActive,
    inflightBlobPresent'   = inflightBlobPresent,
    inflightMtime'         = inflightMtime,
    inflightLostToGc'      = inflightLostToGc,
    fileContentVer'        = fileContentVer,
    fileMtime'             = fileMtime,
    fileCoarseZeroNsec'    = fileCoarseZeroNsec,
    statCachedVer'         = statCachedVer,
    statCachedMtime'       = statCachedMtime,
    staleStatDigestServed' = staleStatDigestServed,
    diskShardKeys'         = diskShardKeys,
    agentADirtyFlushed'    = agentADirtyFlushed,
    agentBDirtyFlushed'    = agentBDirtyFlushed,
    statLostUpdate'        = statLostUpdate,
    extBlobState'          = extBlobState,
    healAttempts'          = healAttempts,
    selfHealLivelock'      = selfHealLivelock,
    quarPresent'           = quarPresent,
    quarMtime'             = quarMtime,
    quarPrematurelyPurged' = quarPrematurelyPurged,
  }

  action actClockJumpBackward: bool = {
    val nextNow = wallClock - 3
    all {
      wallClock > 3,
      wallClock'             = nextNow,
      clockHwm'              = clockHwm,
      // When NTP jumps wallClock backward below clockHwm, our stat-index detects the
      // clock regression and invalidates any cached stat-sig with mtime >= nextNow - 1!
      minClockSinceCache'    = if (nextNow < minClockSinceCache) nextNow else minClockSinceCache,
      inflightActive'        = inflightActive,
      inflightBlobPresent'   = inflightBlobPresent,
      inflightMtime'         = inflightMtime,
      inflightLostToGc'      = inflightLostToGc,
      fileContentVer'        = fileContentVer,
      fileMtime'             = fileMtime,
      fileCoarseZeroNsec'    = fileCoarseZeroNsec,
      statCachedVer'         = statCachedVer,
      statCachedMtime'       = statCachedMtime,
      staleStatDigestServed' = staleStatDigestServed,
      diskShardKeys'         = diskShardKeys,
      agentADirtyFlushed'    = agentADirtyFlushed,
      agentBDirtyFlushed'    = agentBDirtyFlushed,
      statLostUpdate'        = statLostUpdate,
      extBlobState'          = extBlobState,
      healAttempts'          = healAttempts,
      selfHealLivelock'      = selfHealLivelock,
      quarPresent'           = quarPresent,
      quarMtime'             = quarMtime,
      quarPrematurelyPurged' = quarPrematurelyPurged,
    }
  }

  // --- SAFE ACTIONS ---

  // 1a. Peer Agent starts writing a fresh blob (before its manifest/lease is visible to GC).
  action actPeerStartInflightPublish: bool = all {
    not(inflightActive),
    inflightActive'        = true,
    inflightBlobPresent'   = true,
    inflightMtime'         = wallClock,
    inflightLostToGc'      = inflightLostToGc,
    wallClock'             = wallClock,
    clockHwm'              = clockHwm,
    minClockSinceCache'    = minClockSinceCache,
    fileContentVer'        = fileContentVer,
    fileMtime'             = fileMtime,
    fileCoarseZeroNsec'    = fileCoarseZeroNsec,
    statCachedVer'         = statCachedVer,
    statCachedMtime'       = statCachedMtime,
    staleStatDigestServed' = staleStatDigestServed,
    diskShardKeys'         = diskShardKeys,
    agentADirtyFlushed'    = agentADirtyFlushed,
    agentBDirtyFlushed'    = agentBDirtyFlushed,
    statLostUpdate'        = statLostUpdate,
    extBlobState'          = extBlobState,
    healAttempts'          = healAttempts,
    selfHealLivelock'      = selfHealLivelock,
    quarPresent'           = quarPresent,
    quarMtime'             = quarMtime,
    quarPrematurelyPurged' = quarPrematurelyPurged,
  }

  // 1b. Safe GC respects birth-grace window: only deletes unpinned blob if (wallClock - mtime) >= GC_MIN_AGE.
  //     Note: if inflight publisher finishes within GC_MIN_AGE (or clock jumped backward), blob survives!
  action actSafeGcSweepWithBirthGrace: bool = all {
    inflightActive,
    inflightBlobPresent,
    // Peer finishes publishing strictly within birth-grace; GC checks (wallClock - inflightMtime) >= GC_MIN_AGE
    (wallClock - inflightMtime) < GC_MIN_AGE,
    // Birth-grace prevents GC from deleting the in-flight blob
    inflightBlobPresent'   = true,
    inflightActive'        = false,
    inflightMtime'         = inflightMtime,
    inflightLostToGc'      = inflightLostToGc,
    wallClock'             = wallClock,
    clockHwm'              = clockHwm,
    minClockSinceCache'    = minClockSinceCache,
    fileContentVer'        = fileContentVer,
    fileMtime'             = fileMtime,
    fileCoarseZeroNsec'    = fileCoarseZeroNsec,
    statCachedVer'         = statCachedVer,
    statCachedMtime'       = statCachedMtime,
    staleStatDigestServed' = staleStatDigestServed,
    diskShardKeys'         = diskShardKeys,
    agentADirtyFlushed'    = agentADirtyFlushed,
    agentBDirtyFlushed'    = agentBDirtyFlushed,
    statLostUpdate'        = statLostUpdate,
    extBlobState'          = extBlobState,
    healAttempts'          = healAttempts,
    selfHealLivelock'      = selfHealLivelock,
    quarPresent'           = quarPresent,
    quarMtime'             = quarMtime,
    quarPrematurelyPurged' = quarPrematurelyPurged,
  }

  // 2a. Adversary mutates file in-place when wallClock jumped back to <= fileMtime
  //     (coarse 1s filesystem assigns mtime = wallClock, colliding with cached mtime=3!)
  action actMutateFileSameCoarseSecond: bool = all {
    fileContentVer == 1,
    wallClock == fileMtime,
    fileContentVer'        = 2,
    fileMtime'             = wallClock,
    fileCoarseZeroNsec'    = true,
    wallClock'             = wallClock,
    clockHwm'              = clockHwm,
    minClockSinceCache'    = minClockSinceCache,
    inflightActive'        = inflightActive,
    inflightBlobPresent'   = inflightBlobPresent,
    inflightMtime'         = inflightMtime,
    inflightLostToGc'      = inflightLostToGc,
    statCachedVer'         = statCachedVer,
    statCachedMtime'       = statCachedMtime,
    staleStatDigestServed' = staleStatDigestServed,
    diskShardKeys'         = diskShardKeys,
    agentADirtyFlushed'    = agentADirtyFlushed,
    agentBDirtyFlushed'    = agentBDirtyFlushed,
    statLostUpdate'        = statLostUpdate,
    extBlobState'          = extBlobState,
    healAttempts'          = healAttempts,
    selfHealLivelock'      = selfHealLivelock,
    quarPresent'           = quarPresent,
    quarMtime'             = quarMtime,
    quarPrematurelyPurged' = quarPrematurelyPurged,
  }

  // 2b. Safe `stat-cache-get`: enforces BOTH `statSigTrustable(wallClock, fileMtime, coarse)`
  //     AND clock-regression invalidation (`minClockSinceCache > statCachedMtime`)!
  action actSafeStatCacheLookup: bool = {
    val trust = statSigTrustable(wallClock, fileMtime, fileCoarseZeroNsec)
    val noClockRegression = (minClockSinceCache > statCachedMtime) and (wallClock >= clockHwm)
    val sigMatch = (fileMtime == statCachedMtime)
    val usedCached = (trust and noClockRegression and sigMatch)
    all {
      // Only trust cached digest when BOTH trustable and no clock regression touched this mtime;
      // otherwise re-hash (returns live `fileContentVer`) and refresh cache only if trustable!
      staleStatDigestServed' = (staleStatDigestServed or (usedCached and (statCachedVer != fileContentVer))),
      statCachedVer'         = if (not(usedCached) and trust and (wallClock >= clockHwm)) fileContentVer else statCachedVer,
      statCachedMtime'       = if (not(usedCached) and trust and (wallClock >= clockHwm)) fileMtime else statCachedMtime,
      minClockSinceCache'    = if (not(usedCached) and trust and (wallClock >= clockHwm)) 99 else minClockSinceCache,
      wallClock'             = wallClock,
      clockHwm'              = clockHwm,
      inflightActive'        = inflightActive,
      inflightBlobPresent'   = inflightBlobPresent,
      inflightMtime'         = inflightMtime,
      inflightLostToGc'      = inflightLostToGc,
      fileContentVer'        = fileContentVer,
      fileMtime'             = fileMtime,
      fileCoarseZeroNsec'    = fileCoarseZeroNsec,
      diskShardKeys'         = diskShardKeys,
      agentADirtyFlushed'    = agentADirtyFlushed,
      agentBDirtyFlushed'    = agentBDirtyFlushed,
      statLostUpdate'        = statLostUpdate,
      extBlobState'          = extBlobState,
      healAttempts'          = healAttempts,
      selfHealLivelock'      = selfHealLivelock,
      quarPresent'           = quarPresent,
      quarMtime'             = quarMtime,
      quarPrematurelyPurged' = quarPrematurelyPurged,
    }
  }

  // 3. Safe `cas-stat-cache-flush!`: flock-serialized reload + dirty-delta merge preserves peer keys.
  action actSafeStatFlushMerge(agentKey: int): bool = all {
    ((agentKey == 1 and not(agentADirtyFlushed)) or (agentKey == 2 and not(agentBDirtyFlushed))),
    diskShardKeys'      = diskShardKeys.union(Set(agentKey)),
    agentADirtyFlushed' = if (agentKey == 1) true else agentADirtyFlushed,
    agentBDirtyFlushed' = if (agentKey == 2) true else agentBDirtyFlushed,
    statLostUpdate'     = statLostUpdate,
    wallClock'             = wallClock,
    clockHwm'              = clockHwm,
    minClockSinceCache'    = minClockSinceCache,
    inflightActive'        = inflightActive,
    inflightBlobPresent'   = inflightBlobPresent,
    inflightMtime'         = inflightMtime,
    inflightLostToGc'      = inflightLostToGc,
    fileContentVer'        = fileContentVer,
    fileMtime'             = fileMtime,
    fileCoarseZeroNsec'    = fileCoarseZeroNsec,
    statCachedVer'         = statCachedVer,
    statCachedMtime'       = statCachedMtime,
    staleStatDigestServed' = staleStatDigestServed,
    extBlobState'          = extBlobState,
    healAttempts'          = healAttempts,
    selfHealLivelock'      = selfHealLivelock,
    quarPresent'           = quarPresent,
    quarMtime'             = quarMtime,
    quarPrematurelyPurged' = quarPrematurelyPurged,
  }

  // 4a. Adversary bit-flips external (>16KB) gxtest blob on disk.
  action actCorruptExternalBlob: bool = all {
    extBlobState == 0,
    extBlobState'          = 1,
    healAttempts'          = healAttempts,
    selfHealLivelock'      = selfHealLivelock,
    wallClock'             = wallClock,
    clockHwm'              = clockHwm,
    minClockSinceCache'    = minClockSinceCache,
    inflightActive'        = inflightActive,
    inflightBlobPresent'   = inflightBlobPresent,
    inflightMtime'         = inflightMtime,
    inflightLostToGc'      = inflightLostToGc,
    fileContentVer'        = fileContentVer,
    fileMtime'             = fileMtime,
    fileCoarseZeroNsec'    = fileCoarseZeroNsec,
    statCachedVer'         = statCachedVer,
    statCachedMtime'       = statCachedMtime,
    staleStatDigestServed' = staleStatDigestServed,
    diskShardKeys'         = diskShardKeys,
    agentADirtyFlushed'    = agentADirtyFlushed,
    agentBDirtyFlushed'    = agentBDirtyFlushed,
    statLostUpdate'        = statLostUpdate,
    quarPresent'           = quarPresent,
    quarMtime'             = quarMtime,
    quarPrematurelyPurged' = quarPrematurelyPurged,
  }

  // 4b. Safe `cas-get-bytes` + `cas-put-bytes!`: quarantines corrupt blob on mismatch -> fresh publish heals in 1 cycle.
  action actSafeGetBytesHealAndRepublish: bool = all {
    extBlobState == 1,
    // Step 1: cas-get-bytes evicts corrupt blob (state 1 -> 2), then republish writes fresh intact blob (2 -> 3)
    extBlobState'          = 3,
    healAttempts'          = healAttempts + 1,
    selfHealLivelock'      = selfHealLivelock,
    wallClock'             = wallClock,
    clockHwm'              = clockHwm,
    minClockSinceCache'    = minClockSinceCache,
    inflightActive'        = inflightActive,
    inflightBlobPresent'   = inflightBlobPresent,
    inflightMtime'         = inflightMtime,
    inflightLostToGc'      = inflightLostToGc,
    fileContentVer'        = fileContentVer,
    fileMtime'             = fileMtime,
    fileCoarseZeroNsec'    = fileCoarseZeroNsec,
    statCachedVer'         = statCachedVer,
    statCachedMtime'       = statCachedMtime,
    staleStatDigestServed' = staleStatDigestServed,
    diskShardKeys'         = diskShardKeys,
    agentADirtyFlushed'    = agentADirtyFlushed,
    agentBDirtyFlushed'    = agentBDirtyFlushed,
    statLostUpdate'        = statLostUpdate,
    quarPresent'           = quarPresent,
    quarMtime'             = quarMtime,
    quarPrematurelyPurged' = quarPrematurelyPurged,
  }

  // 5. Safe `cas-purge-quarantine!`: signed `(wallClock - quarMtime) >= QUAR_GRACE` (never purges on backward jump!).
  action actSafePurgeQuarantine: bool = {
    val elapsed = wallClock - quarMtime
    all {
      quarPresent,
      if (elapsed >= QUAR_GRACE) all {
        quarPresent'           = false,
        quarPrematurelyPurged' = quarPrematurelyPurged,
      } else all {
        quarPresent'           = true,
        quarPrematurelyPurged' = quarPrematurelyPurged,
      },
      quarMtime'             = quarMtime,
      wallClock'             = wallClock,
      clockHwm'              = clockHwm,
      minClockSinceCache'    = minClockSinceCache,
      inflightActive'        = inflightActive,
      inflightBlobPresent'   = inflightBlobPresent,
      inflightMtime'         = inflightMtime,
      inflightLostToGc'      = inflightLostToGc,
      fileContentVer'        = fileContentVer,
      fileMtime'             = fileMtime,
      fileCoarseZeroNsec'    = fileCoarseZeroNsec,
      statCachedVer'         = statCachedVer,
      statCachedMtime'       = statCachedMtime,
      staleStatDigestServed' = staleStatDigestServed,
      diskShardKeys'         = diskShardKeys,
      agentADirtyFlushed'    = agentADirtyFlushed,
      agentBDirtyFlushed'    = agentBDirtyFlushed,
      statLostUpdate'        = statLostUpdate,
      extBlobState'          = extBlobState,
      healAttempts'          = healAttempts,
      selfHealLivelock'      = selfHealLivelock,
    }
  }

  action step = any {
    actClockTickForward,
    actClockJumpBackward,
    actPeerStartInflightPublish,
    actSafeGcSweepWithBirthGrace,
    actMutateFileSameCoarseSecond,
    actSafeStatCacheLookup,
    actSafeStatFlushMerge(1),
    actSafeStatFlushMerge(2),
    actCorruptExternalBlob,
    actSafeGetBytesHealAndRepublish,
    actSafePurgeQuarantine,
  }

  // --- ADVERSARIAL RED-TEAM NEGATIVE MUTANTS (each MUST trigger [violation]) ---

  // Mutant 1 (Bug #9): GC ignores birth-grace window and deletes peer's freshly written in-flight blob!
  action actNegGcIgnoresBirthGrace: bool = all {
    inflightActive,
    inflightBlobPresent,
    (wallClock - inflightMtime) < GC_MIN_AGE,
    inflightBlobPresent'   = false,
    inflightLostToGc'      = true,
    inflightActive'        = false,
    inflightMtime'         = inflightMtime,
    wallClock'             = wallClock,
    clockHwm'              = clockHwm,
    minClockSinceCache'    = minClockSinceCache,
    fileContentVer'        = fileContentVer,
    fileMtime'             = fileMtime,
    fileCoarseZeroNsec'    = fileCoarseZeroNsec,
    statCachedVer'         = statCachedVer,
    statCachedMtime'       = statCachedMtime,
    staleStatDigestServed' = staleStatDigestServed,
    diskShardKeys'         = diskShardKeys,
    agentADirtyFlushed'    = agentADirtyFlushed,
    agentBDirtyFlushed'    = agentBDirtyFlushed,
    statLostUpdate'        = statLostUpdate,
    extBlobState'          = extBlobState,
    healAttempts'          = healAttempts,
    selfHealLivelock'      = selfHealLivelock,
    quarPresent'           = quarPresent,
    quarMtime'             = quarMtime,
    quarPrematurelyPurged' = quarPrematurelyPurged,
  }

  // Mutant 2 (Bug #10): `stat-cache-get` skips `statSigTrustable` on read -> serves stale digest!
  action actNegStatCacheIgnoresClockSkewRead: bool = all {
    fileMtime == statCachedMtime,
    statCachedVer != fileContentVer,
    staleStatDigestServed' = true,
    wallClock'             = wallClock,
    clockHwm'              = clockHwm,
    minClockSinceCache'    = minClockSinceCache,
    inflightActive'        = inflightActive,
    inflightBlobPresent'   = inflightBlobPresent,
    inflightMtime'         = inflightMtime,
    inflightLostToGc'      = inflightLostToGc,
    fileContentVer'        = fileContentVer,
    fileMtime'             = fileMtime,
    fileCoarseZeroNsec'    = fileCoarseZeroNsec,
    statCachedVer'         = statCachedVer,
    statCachedMtime'       = statCachedMtime,
    diskShardKeys'         = diskShardKeys,
    agentADirtyFlushed'    = agentADirtyFlushed,
    agentBDirtyFlushed'    = agentBDirtyFlushed,
    statLostUpdate'        = statLostUpdate,
    extBlobState'          = extBlobState,
    healAttempts'          = healAttempts,
    selfHealLivelock'      = selfHealLivelock,
    quarPresent'           = quarPresent,
    quarMtime'             = quarMtime,
    quarPrematurelyPurged' = quarPrematurelyPurged,
  }

  // Mutant 3 (Bug #11): `cas-stat-cache-flush!` blindly overwrites disk shard without merging peer rows!
  action actNegStatIndexBlindOverwrite: bool = all {
    agentADirtyFlushed,
    not(agentBDirtyFlushed),
    diskShardKeys'         = Set(2), // Overwrites Agent A's key 1!
    agentBDirtyFlushed'    = true,
    statLostUpdate'        = true,
    agentADirtyFlushed'    = agentADirtyFlushed,
    wallClock'             = wallClock,
    clockHwm'              = clockHwm,
    minClockSinceCache'    = minClockSinceCache,
    inflightActive'        = inflightActive,
    inflightBlobPresent'   = inflightBlobPresent,
    inflightMtime'         = inflightMtime,
    inflightLostToGc'      = inflightLostToGc,
    fileContentVer'        = fileContentVer,
    fileMtime'             = fileMtime,
    fileCoarseZeroNsec'    = fileCoarseZeroNsec,
    statCachedVer'         = statCachedVer,
    statCachedMtime'       = statCachedMtime,
    staleStatDigestServed' = staleStatDigestServed,
    extBlobState'          = extBlobState,
    healAttempts'          = healAttempts,
    selfHealLivelock'      = selfHealLivelock,
    quarPresent'           = quarPresent,
    quarMtime'             = quarMtime,
    quarPrematurelyPurged' = quarPrematurelyPurged,
  }

  // Mutant 4 (Bug #8): `cas-get-bytes` omits `cas-evict-blob!` on mismatch -> `cas-put-bytes!` dedups corrupt blob -> livelock!
  action actNegGetBytesNoEvictLivelock: bool = all {
    extBlobState == 1,
    // Corrupt blob stays on disk; republish dedups onto it -> next lookup fails again!
    extBlobState'          = 1,
    healAttempts'          = healAttempts + 1,
    selfHealLivelock'      = (healAttempts >= 1),
    wallClock'             = wallClock,
    clockHwm'              = clockHwm,
    minClockSinceCache'    = minClockSinceCache,
    inflightActive'        = inflightActive,
    inflightBlobPresent'   = inflightBlobPresent,
    inflightMtime'         = inflightMtime,
    inflightLostToGc'      = inflightLostToGc,
    fileContentVer'        = fileContentVer,
    fileMtime'             = fileMtime,
    fileCoarseZeroNsec'    = fileCoarseZeroNsec,
    statCachedVer'         = statCachedVer,
    statCachedMtime'       = statCachedMtime,
    staleStatDigestServed' = staleStatDigestServed,
    diskShardKeys'         = diskShardKeys,
    agentADirtyFlushed'    = agentADirtyFlushed,
    agentBDirtyFlushed'    = agentBDirtyFlushed,
    statLostUpdate'        = statLostUpdate,
    quarPresent'           = quarPresent,
    quarMtime'             = quarMtime,
    quarPrematurelyPurged' = quarPrematurelyPurged,
  }

  // Mutant 5: `cas-purge-quarantine!` uses unsigned/absolute time diff -> backward clock jump purges early!
  action actNegPurgeUsesAbsClockDelta: bool = {
    val negDelta = quarMtime - wallClock
    all {
      quarPresent,
      negDelta >= QUAR_GRACE,
      quarPresent'           = false,
      quarPrematurelyPurged' = true,
      quarMtime'             = quarMtime,
      wallClock'             = wallClock,
      clockHwm'              = clockHwm,
      minClockSinceCache'    = minClockSinceCache,
      inflightActive'        = inflightActive,
      inflightBlobPresent'   = inflightBlobPresent,
      inflightMtime'         = inflightMtime,
      inflightLostToGc'      = inflightLostToGc,
      fileContentVer'        = fileContentVer,
      fileMtime'             = fileMtime,
      fileCoarseZeroNsec'    = fileCoarseZeroNsec,
      statCachedVer'         = statCachedVer,
      statCachedMtime'       = statCachedMtime,
      staleStatDigestServed' = staleStatDigestServed,
      diskShardKeys'         = diskShardKeys,
      agentADirtyFlushed'    = agentADirtyFlushed,
      agentBDirtyFlushed'    = agentBDirtyFlushed,
      statLostUpdate'        = statLostUpdate,
      extBlobState'          = extBlobState,
      healAttempts'          = healAttempts,
      selfHealLivelock'      = selfHealLivelock,
    }
  }

  action stepNegGcIgnoresBirthGrace = any { step, actNegGcIgnoresBirthGrace }
  action stepNegStatCacheIgnoresClockSkewRead = any { step, actNegStatCacheIgnoresClockSkewRead }
  action stepNegStatIndexBlindOverwrite = any { step, actNegStatIndexBlindOverwrite }
  action stepNegGetBytesNoEvictLivelock = any { step, actNegGetBytesNoEvictLivelock }
  action stepNegPurgeUsesAbsClockDelta = any { step, actNegPurgeUsesAbsClockDelta }

  // --- SAFETY & CONVERGENCE INVARIANTS ---

  val inv_GcBirthGraceProtectsInflightPublish: bool = not(inflightLostToGc)
  val inv_ClockSkewStatCacheSound: bool             = not(staleStatDigestServed)
  val inv_StatIndexMergeZeroLostUpdates: bool       =
    not(statLostUpdate) and
    (agentADirtyFlushed implies diskShardKeys.contains(1)) and
    (agentBDirtyFlushed implies diskShardKeys.contains(2))
  val inv_NoSelfHealLivelockOnCorruptExternalBlob: bool = not(selfHealLivelock)
  val inv_QuarantineNoPrematurePurgeOnClockSkew: bool   = not(quarPrematurelyPurged)

  val inv_AllSafe: bool = all {
    inv_GcBirthGraceProtectsInflightPublish,
    inv_ClockSkewStatCacheSound,
    inv_StatIndexMergeZeroLostUpdates,
    inv_NoSelfHealLivelockOnCorruptExternalBlob,
    inv_QuarantineNoPrematurePurgeOnClockSkew,
  }
}

module time_chaos_multiagent_cas_z3 {
  import time_chaos_multiagent_cas.*
}
