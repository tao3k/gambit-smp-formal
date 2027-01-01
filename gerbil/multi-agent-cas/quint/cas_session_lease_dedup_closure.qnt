// -*- mode: quint -*-
// Adversarial Multi-Agent Formal Specification:
//   ProjectionSession Delta-Merge Atomicity, GC Birth-Grace on Deduplicated Old Blobs,
//   Append-Only OS Lease Self-Heal & Crash Recovery, Two-Level FFI Depfile Torn-Edit Gate,
//   gxtest Transitive `(spec: ...)` Closure Soundness, and Worker-Pool Cancellation Leak-Freedom
//
// Targets:
//   - src/std/make/cas/projection.ss (ProjectionSession flock-merged delta flush & reconcile)
//   - src/std/make/cas/store.ss      (put-bytes-with-digest! dedup touch, cas-gc-incremental!
//                                     young-manifest transitive blob protection, append-os-lease-pins!
//                                     self-heal header rewrite & live-PID reap guard)
//   - src/std/make/cas/stat-index.ss (cas-parse-cc-depfile missing-header torn-edit abort)
//   - src/std/make/cas/test-cache.ss (collect-import-specs! `spec:` / `in:` transitive closure)
//   - src/std/make.ss                (checkout-gxc/gsc-worker! cancellation cleanup)
//
// Safety invariants:
//   1. inv_ProjectionSessionZeroLostUpdates
//   2. inv_YoungManifestDedupBlobSurvivesGc
//   3. inv_LiveOsLeaseNeverHeaderlessOrReaped
//   4. inv_FfiDepfileAndGxtestClosureSound
//   5. inv_CancelledWorkerZeroOrphanProcesses
//
// Adversarial Negative Mutants (each MUST fail with [violation]):
//   - stepNegProjectionSessionBlindOverwrite (reproduces Bug R11-2)
//   - stepNegGcDeletesDedupBlobOfYoungMan    (reproduces Bug R11-3)
//   - stepNegHeaderlessLeaseAppendReaped     (reproduces Bug R11-4)
//   - stepNegCancelledCheckoutLeaksChild     (reproduces Bug R11-5)
//   - stepNegGxtestIgnoresSpecImport         (reproduces Bug R11-6)
//   - stepNegDepfileDropsMissingHeader       (reproduces Bug R11-7)

module cas_session_lease_dedup_closure {
  pure val GC_MIN_AGE: int = 3

  // --- 1. ProjectionSession Multi-Agent Shared-libdir Delta-Merge ---
  // Keys: 1 = pkgA/m1 (Agent A), 2 = pkgB/m2 (Agent B)
  var diskProjectionKeys: Set[int]
  var sessASnap: Set[int]
  var sessBSnap: Set[int]
  var sessAFlushed: bool
  var sessBFlushed: bool
  var projLostUpdate: bool

  // --- 2. GC Birth-Grace on Deduplicated Old Blob Referenced by Young Manifest ---
  var wallClock: int
  var oldBlobPresent: bool
  var oldBlobMtime: int
  var youngManPresent: bool
  var youngManMtime: int
  var youngManDangling: bool

  // --- 3. Append-Only OS Lease Self-Heal & Live-PID Reap Guard ---
  // leaseFileState: 0 = missing, 1 = valid-header-only, 2 = valid-header+pins, 3 = headerless-corrupt
  var leaseAgentAlive: bool
  var leaseFileState: int
  var leaseFilePins: Set[int]
  var leaseMemPins: Set[int]
  var leaseCorruptOrDropped: bool

  // --- 4. Two-Level C-FFI Depfile Missing-Header Torn-Edit Gate ---
  // hdrVer: 0 = vanished mid-compile, 1 = v1, 2 = v2
  var hdrVer: int
  var ffiCachedPublished: bool
  var ffiCachedTrackedHdr: bool
  var ffiCachedForVer: int
  var staleFfiHit: bool

  // --- 5. gxtest Transitive `(spec: ...)` Closure Soundness ---
  var providerVer: int        // 1 -> 2
  var gxtestCachedForVer: int // 0 = empty, 1 = cached at v1
  var gxtestTrackedSpec: bool
  var staleGxtestHit: bool

  // --- 6. Worker-Pool Spawn vs Build Cancellation Leak-Freedom ---
  // 0 = idle, 1 = spawning-outside-lock, 2 = cancelled-cleaned, 3 = active
  var buildFailed: bool
  var workerSpawnState: int
  var orphanChildCount: int

  action init = all {
    diskProjectionKeys'    = Set(),
    sessASnap'             = Set(),
    sessBSnap'             = Set(),
    sessAFlushed'          = false,
    sessBFlushed'          = false,
    projLostUpdate'        = false,
    wallClock'             = 10,
    oldBlobPresent'        = true,
    oldBlobMtime'          = 1,
    youngManPresent'       = false,
    youngManMtime'         = 0,
    youngManDangling'      = false,
    leaseAgentAlive'       = true,
    leaseFileState'        = 1,
    leaseFilePins'         = Set(),
    leaseMemPins'          = Set(1),
    leaseCorruptOrDropped' = false,
    hdrVer'                = 1,
    ffiCachedPublished'    = false,
    ffiCachedTrackedHdr'   = false,
    ffiCachedForVer'       = 0,
    staleFfiHit'           = false,
    providerVer'           = 1,
    gxtestCachedForVer'    = 0,
    gxtestTrackedSpec'     = false,
    staleGxtestHit'        = false,
    buildFailed'           = false,
    workerSpawnState'      = 0,
    orphanChildCount'      = 0,
  }

  // --- SAFE ACTIONS ---

  // 1. Safe ProjectionSession flock-merged delta flush/reconcile (reloads on-disk table + merges dirty key)
  action actSafeProjectionFlush(agentKey: int): bool = all {
    ((agentKey == 1 and not(sessAFlushed)) or (agentKey == 2 and not(sessBFlushed))),
    diskProjectionKeys'    = diskProjectionKeys.union(Set(agentKey)),
    sessAFlushed'          = if (agentKey == 1) true else sessAFlushed,
    sessBFlushed'          = if (agentKey == 2) true else sessBFlushed,
    sessASnap'             = sessASnap,
    sessBSnap'             = sessBSnap,
    projLostUpdate'        = projLostUpdate,
    wallClock'             = wallClock,
    oldBlobPresent'        = oldBlobPresent,
    oldBlobMtime'          = oldBlobMtime,
    youngManPresent'       = youngManPresent,
    youngManMtime'         = youngManMtime,
    youngManDangling'      = youngManDangling,
    leaseAgentAlive'       = leaseAgentAlive,
    leaseFileState'        = leaseFileState,
    leaseFilePins'         = leaseFilePins,
    leaseMemPins'          = leaseMemPins,
    leaseCorruptOrDropped' = leaseCorruptOrDropped,
    hdrVer'                = hdrVer,
    ffiCachedPublished'    = ffiCachedPublished,
    ffiCachedTrackedHdr'   = ffiCachedTrackedHdr,
    ffiCachedForVer'       = ffiCachedForVer,
    staleFfiHit'           = staleFfiHit,
    providerVer'           = providerVer,
    gxtestCachedForVer'    = gxtestCachedForVer,
    gxtestTrackedSpec'     = gxtestTrackedSpec,
    staleGxtestHit'        = staleGxtestHit,
    buildFailed'           = buildFailed,
    workerSpawnState'      = workerSpawnState,
    orphanChildCount'      = orphanChildCount,
  }

  // 2a. Publish young manifest deduplicating onto existing old blob (refreshes old blob mtime too)
  action actPublishYoungManWithDedupBlob: bool = all {
    oldBlobPresent,
    not(youngManPresent),
    youngManPresent'       = true,
    youngManMtime'         = wallClock,
    oldBlobMtime'          = wallClock,
    oldBlobPresent'        = oldBlobPresent,
    youngManDangling'      = youngManDangling,
    wallClock'             = wallClock,
    diskProjectionKeys'    = diskProjectionKeys,
    sessASnap'             = sessASnap,
    sessBSnap'             = sessBSnap,
    sessAFlushed'          = sessAFlushed,
    sessBFlushed'          = sessBFlushed,
    projLostUpdate'        = projLostUpdate,
    leaseAgentAlive'       = leaseAgentAlive,
    leaseFileState'        = leaseFileState,
    leaseFilePins'         = leaseFilePins,
    leaseMemPins'          = leaseMemPins,
    leaseCorruptOrDropped' = leaseCorruptOrDropped,
    hdrVer'                = hdrVer,
    ffiCachedPublished'    = ffiCachedPublished,
    ffiCachedTrackedHdr'   = ffiCachedTrackedHdr,
    ffiCachedForVer'       = ffiCachedForVer,
    staleFfiHit'           = staleFfiHit,
    providerVer'           = providerVer,
    gxtestCachedForVer'    = gxtestCachedForVer,
    gxtestTrackedSpec'     = gxtestTrackedSpec,
    staleGxtestHit'        = staleGxtestHit,
    buildFailed'           = buildFailed,
    workerSpawnState'      = workerSpawnState,
    orphanChildCount'      = orphanChildCount,
  }

  // 2b. Safe GC sweep: transitively pins all blobs of young (birth-grace) manifests before Step 2
  action actSafeGcWithYoungManPin: bool = {
    val youngManProtected = youngManPresent and ((wallClock - youngManMtime) < GC_MIN_AGE)
    val blobAged = (wallClock - oldBlobMtime) >= GC_MIN_AGE
    val canDeleteBlob = oldBlobPresent and blobAged and not(youngManProtected)
    all {
      oldBlobPresent,
      oldBlobPresent'        = if (canDeleteBlob) false else oldBlobPresent,
      // Step 3 sweeps any aged manifest whose blob was deleted
      youngManPresent'       = if (canDeleteBlob) false else youngManPresent,
      youngManDangling'      = (youngManDangling or (youngManProtected and canDeleteBlob)),
      wallClock'             = wallClock,
      oldBlobMtime'          = oldBlobMtime,
      youngManMtime'         = youngManMtime,
      diskProjectionKeys'    = diskProjectionKeys,
      sessASnap'             = sessASnap,
      sessBSnap'             = sessBSnap,
      sessAFlushed'          = sessAFlushed,
      sessBFlushed'          = sessBFlushed,
      projLostUpdate'        = projLostUpdate,
      leaseAgentAlive'       = leaseAgentAlive,
      leaseFileState'        = leaseFileState,
      leaseFilePins'         = leaseFilePins,
      leaseMemPins'          = leaseMemPins,
      leaseCorruptOrDropped' = leaseCorruptOrDropped,
      hdrVer'                = hdrVer,
      ffiCachedPublished'    = ffiCachedPublished,
      ffiCachedTrackedHdr'   = ffiCachedTrackedHdr,
      ffiCachedForVer'       = ffiCachedForVer,
      staleFfiHit'           = staleFfiHit,
      providerVer'           = providerVer,
      gxtestCachedForVer'    = gxtestCachedForVer,
      gxtestTrackedSpec'     = gxtestTrackedSpec,
      staleGxtestHit'        = staleGxtestHit,
      buildFailed'           = buildFailed,
      workerSpawnState'      = workerSpawnState,
      orphanChildCount'      = orphanChildCount,
    }
  }

  // 3a. External fault removes lease file while agent is still live
  action actFaultRemoveLeaseFile: bool = all {
    leaseAgentAlive,
    leaseFileState != 0,
    leaseFileState'        = 0,
    leaseFilePins'         = Set(),
    leaseAgentAlive'       = leaseAgentAlive,
    leaseMemPins'          = leaseMemPins,
    leaseCorruptOrDropped' = leaseCorruptOrDropped,
    wallClock'             = wallClock,
    oldBlobPresent'        = oldBlobPresent,
    oldBlobMtime'          = oldBlobMtime,
    youngManPresent'       = youngManPresent,
    youngManMtime'         = youngManMtime,
    youngManDangling'      = youngManDangling,
    diskProjectionKeys'    = diskProjectionKeys,
    sessASnap'             = sessASnap,
    sessBSnap'             = sessBSnap,
    sessAFlushed'          = sessAFlushed,
    sessBFlushed'          = sessBFlushed,
    projLostUpdate'        = projLostUpdate,
    hdrVer'                = hdrVer,
    ffiCachedPublished'    = ffiCachedPublished,
    ffiCachedTrackedHdr'   = ffiCachedTrackedHdr,
    ffiCachedForVer'       = ffiCachedForVer,
    staleFfiHit'           = staleFfiHit,
    providerVer'           = providerVer,
    gxtestCachedForVer'    = gxtestCachedForVer,
    gxtestTrackedSpec'     = gxtestTrackedSpec,
    staleGxtestHit'        = staleGxtestHit,
    buildFailed'           = buildFailed,
    workerSpawnState'      = workerSpawnState,
    orphanChildCount'      = orphanChildCount,
  }

  // 3b. Safe `cas-lease-pin-many!`: appends only if lease exists (`create: #f`), else rewrites full header + all mem pins!
  action actSafeLeasePinMany(k: int): bool = {
    val nextMem = leaseMemPins.union(Set(k))
    all {
      leaseAgentAlive,
      leaseMemPins'          = nextMem,
      leaseFileState'        = 2, // always valid header + pins (self-healed if missing!)
      leaseFilePins'         = if (leaseFileState == 0) nextMem else leaseFilePins.union(Set(k)),
      leaseAgentAlive'       = leaseAgentAlive,
      leaseCorruptOrDropped' = leaseCorruptOrDropped,
      wallClock'             = wallClock,
      oldBlobPresent'        = oldBlobPresent,
      oldBlobMtime'          = oldBlobMtime,
      youngManPresent'       = youngManPresent,
      youngManMtime'         = youngManMtime,
      youngManDangling'      = youngManDangling,
      diskProjectionKeys'    = diskProjectionKeys,
      sessASnap'             = sessASnap,
      sessBSnap'             = sessBSnap,
      sessAFlushed'          = sessAFlushed,
      sessBFlushed'          = sessBFlushed,
      projLostUpdate'        = projLostUpdate,
      hdrVer'                = hdrVer,
      ffiCachedPublished'    = ffiCachedPublished,
      ffiCachedTrackedHdr'   = ffiCachedTrackedHdr,
      ffiCachedForVer'       = ffiCachedForVer,
      staleFfiHit'           = staleFfiHit,
      providerVer'           = providerVer,
      gxtestCachedForVer'    = gxtestCachedForVer,
      gxtestTrackedSpec'     = gxtestTrackedSpec,
      staleGxtestHit'        = staleGxtestHit,
      buildFailed'           = buildFailed,
      workerSpawnState'      = workerSpawnState,
      orphanChildCount'      = orphanChildCount,
    }
  }

  // 3c. Safe `cas-prune-dead-leases!`: never reaps a live PID's lease on header/IO error
  action actSafeLeasePruneScan: bool = all {
    // If file is headerless (state==3) and agent is alive, live-PID guard prevents reaping;
    // still, state==3 itself indicates headerless corruption!
    leaseCorruptOrDropped' = (leaseCorruptOrDropped or (leaseAgentAlive and leaseFileState == 3)),
    leaseFileState'        = if (not(leaseAgentAlive)) 0 else leaseFileState,
    leaseFilePins'         = if (not(leaseAgentAlive)) Set() else leaseFilePins,
    leaseAgentAlive'       = leaseAgentAlive,
    leaseMemPins'          = leaseMemPins,
    wallClock'             = wallClock,
    oldBlobPresent'        = oldBlobPresent,
    oldBlobMtime'          = oldBlobMtime,
    youngManPresent'       = youngManPresent,
    youngManMtime'         = youngManMtime,
    youngManDangling'      = youngManDangling,
    diskProjectionKeys'    = diskProjectionKeys,
    sessASnap'             = sessASnap,
    sessBSnap'             = sessBSnap,
    sessAFlushed'          = sessAFlushed,
    sessBFlushed'          = sessBFlushed,
    projLostUpdate'        = projLostUpdate,
    hdrVer'                = hdrVer,
    ffiCachedPublished'    = ffiCachedPublished,
    ffiCachedTrackedHdr'   = ffiCachedTrackedHdr,
    ffiCachedForVer'       = ffiCachedForVer,
    staleFfiHit'           = staleFfiHit,
    providerVer'           = providerVer,
    gxtestCachedForVer'    = gxtestCachedForVer,
    gxtestTrackedSpec'     = gxtestTrackedSpec,
    staleGxtestHit'        = staleGxtestHit,
    buildFailed'           = buildFailed,
    workerSpawnState'      = workerSpawnState,
    orphanChildCount'      = orphanChildCount,
  }

  // 4a. Adversary deletes header mid-compile (v1 -> 0) or restores updated header (0 -> 2)
  action actHdrVanishOrUpdate: bool = all {
    hdrVer < 2,
    hdrVer'                = if (hdrVer == 1) 0 else 2,
    ffiCachedPublished'    = ffiCachedPublished,
    ffiCachedTrackedHdr'   = ffiCachedTrackedHdr,
    ffiCachedForVer'       = ffiCachedForVer,
    staleFfiHit'           = staleFfiHit,
    wallClock'             = wallClock,
    oldBlobPresent'        = oldBlobPresent,
    oldBlobMtime'          = oldBlobMtime,
    youngManPresent'       = youngManPresent,
    youngManMtime'         = youngManMtime,
    youngManDangling'      = youngManDangling,
    diskProjectionKeys'    = diskProjectionKeys,
    sessASnap'             = sessASnap,
    sessBSnap'             = sessBSnap,
    sessAFlushed'          = sessAFlushed,
    sessBFlushed'          = sessBFlushed,
    projLostUpdate'        = projLostUpdate,
    leaseAgentAlive'       = leaseAgentAlive,
    leaseFileState'        = leaseFileState,
    leaseFilePins'         = leaseFilePins,
    leaseMemPins'          = leaseMemPins,
    leaseCorruptOrDropped' = leaseCorruptOrDropped,
    providerVer'           = providerVer,
    gxtestCachedForVer'    = gxtestCachedForVer,
    gxtestTrackedSpec'     = gxtestTrackedSpec,
    staleGxtestHit'        = staleGxtestHit,
    buildFailed'           = buildFailed,
    workerSpawnState'      = workerSpawnState,
    orphanChildCount'      = orphanChildCount,
  }

  // 4b. Safe `cas-parse-cc-depfile`: aborts publish if header vanished (hdrVer == 0), else publishes with tracked hdr
  action actSafeFfiDepfilePublish: bool = all {
    not(ffiCachedPublished),
    if (hdrVer > 0) all {
      ffiCachedPublished'  = true,
      ffiCachedTrackedHdr' = true,
      ffiCachedForVer'     = hdrVer,
    } else all {
      // Torn edit: refuse to publish incomplete depfile!
      ffiCachedPublished'  = false,
      ffiCachedTrackedHdr' = false,
      ffiCachedForVer'     = 0,
    },
    hdrVer'                = hdrVer,
    staleFfiHit'           = staleFfiHit,
    wallClock'             = wallClock,
    oldBlobPresent'        = oldBlobPresent,
    oldBlobMtime'          = oldBlobMtime,
    youngManPresent'       = youngManPresent,
    youngManMtime'         = youngManMtime,
    youngManDangling'      = youngManDangling,
    diskProjectionKeys'    = diskProjectionKeys,
    sessASnap'             = sessASnap,
    sessBSnap'             = sessBSnap,
    sessAFlushed'          = sessAFlushed,
    sessBFlushed'          = sessBFlushed,
    projLostUpdate'        = projLostUpdate,
    leaseAgentAlive'       = leaseAgentAlive,
    leaseFileState'        = leaseFileState,
    leaseFilePins'         = leaseFilePins,
    leaseMemPins'          = leaseMemPins,
    leaseCorruptOrDropped' = leaseCorruptOrDropped,
    providerVer'           = providerVer,
    gxtestCachedForVer'    = gxtestCachedForVer,
    gxtestTrackedSpec'     = gxtestTrackedSpec,
    staleGxtestHit'        = staleGxtestHit,
    buildFailed'           = buildFailed,
    workerSpawnState'      = workerSpawnState,
    orphanChildCount'      = orphanChildCount,
  }

  // 4c. FFI CAS lookup against current hdrVer
  action actFfiLookup: bool = {
    val hit = ffiCachedPublished and ((not(ffiCachedTrackedHdr)) or (ffiCachedForVer == hdrVer))
    all {
      hdrVer > 0,
      ffiCachedPublished,
      staleFfiHit'           = (staleFfiHit or (hit and (ffiCachedForVer != hdrVer))),
      hdrVer'                = hdrVer,
      ffiCachedPublished'    = ffiCachedPublished,
      ffiCachedTrackedHdr'   = ffiCachedTrackedHdr,
      ffiCachedForVer'       = ffiCachedForVer,
      wallClock'             = wallClock,
      oldBlobPresent'        = oldBlobPresent,
      oldBlobMtime'          = oldBlobMtime,
      youngManPresent'       = youngManPresent,
      youngManMtime'         = youngManMtime,
      youngManDangling'      = youngManDangling,
      diskProjectionKeys'    = diskProjectionKeys,
      sessASnap'             = sessASnap,
      sessBSnap'             = sessBSnap,
      sessAFlushed'          = sessAFlushed,
      sessBFlushed'          = sessBFlushed,
      projLostUpdate'        = projLostUpdate,
      leaseAgentAlive'       = leaseAgentAlive,
      leaseFileState'        = leaseFileState,
      leaseFilePins'         = leaseFilePins,
      leaseMemPins'          = leaseMemPins,
      leaseCorruptOrDropped' = leaseCorruptOrDropped,
      providerVer'           = providerVer,
      gxtestCachedForVer'    = gxtestCachedForVer,
      gxtestTrackedSpec'     = gxtestTrackedSpec,
      staleGxtestHit'        = staleGxtestHit,
      buildFailed'           = buildFailed,
      workerSpawnState'      = workerSpawnState,
      orphanChildCount'      = orphanChildCount,
    }
  }

  // 5a. Safe gxtest publish: walks `(spec: (:provider) ...)` in consumer `.ssi`, tracking providerVer
  action actSafeGxtestPublish: bool = all {
    gxtestCachedForVer == 0,
    gxtestCachedForVer'    = providerVer,
    gxtestTrackedSpec'     = true,
    providerVer'           = providerVer,
    staleGxtestHit'        = staleGxtestHit,
    wallClock'             = wallClock,
    oldBlobPresent'        = oldBlobPresent,
    oldBlobMtime'          = oldBlobMtime,
    youngManPresent'       = youngManPresent,
    youngManMtime'         = youngManMtime,
    youngManDangling'      = youngManDangling,
    diskProjectionKeys'    = diskProjectionKeys,
    sessASnap'             = sessASnap,
    sessBSnap'             = sessBSnap,
    sessAFlushed'          = sessAFlushed,
    sessBFlushed'          = sessBFlushed,
    projLostUpdate'        = projLostUpdate,
    leaseAgentAlive'       = leaseAgentAlive,
    leaseFileState'        = leaseFileState,
    leaseFilePins'         = leaseFilePins,
    leaseMemPins'          = leaseMemPins,
    leaseCorruptOrDropped' = leaseCorruptOrDropped,
    hdrVer'                = hdrVer,
    ffiCachedPublished'    = ffiCachedPublished,
    ffiCachedTrackedHdr'   = ffiCachedTrackedHdr,
    ffiCachedForVer'       = ffiCachedForVer,
    staleFfiHit'           = staleFfiHit,
    buildFailed'           = buildFailed,
    workerSpawnState'      = workerSpawnState,
    orphanChildCount'      = orphanChildCount,
  }

  // 5b. Edit transitive provider behind `(spec: (:provider) ...)`
  action actEditProviderBehindSpec: bool = all {
    providerVer == 1,
    providerVer'           = 2,
    gxtestCachedForVer'    = gxtestCachedForVer,
    gxtestTrackedSpec'     = gxtestTrackedSpec,
    staleGxtestHit'        = staleGxtestHit,
    wallClock'             = wallClock,
    oldBlobPresent'        = oldBlobPresent,
    oldBlobMtime'          = oldBlobMtime,
    youngManPresent'       = youngManPresent,
    youngManMtime'         = youngManMtime,
    youngManDangling'      = youngManDangling,
    diskProjectionKeys'    = diskProjectionKeys,
    sessASnap'             = sessASnap,
    sessBSnap'             = sessBSnap,
    sessAFlushed'          = sessAFlushed,
    sessBFlushed'          = sessBFlushed,
    projLostUpdate'        = projLostUpdate,
    leaseAgentAlive'       = leaseAgentAlive,
    leaseFileState'        = leaseFileState,
    leaseFilePins'         = leaseFilePins,
    leaseMemPins'          = leaseMemPins,
    leaseCorruptOrDropped' = leaseCorruptOrDropped,
    hdrVer'                = hdrVer,
    ffiCachedPublished'    = ffiCachedPublished,
    ffiCachedTrackedHdr'   = ffiCachedTrackedHdr,
    ffiCachedForVer'       = ffiCachedForVer,
    staleFfiHit'           = staleFfiHit,
    buildFailed'           = buildFailed,
    workerSpawnState'      = workerSpawnState,
    orphanChildCount'      = orphanChildCount,
  }

  // 5c. gxtest CAS lookup against current providerVer
  action actGxtestLookup: bool = {
    val hit = (gxtestCachedForVer > 0) and ((not(gxtestTrackedSpec)) or (gxtestCachedForVer == providerVer))
    all {
      gxtestCachedForVer > 0,
      staleGxtestHit'        = (staleGxtestHit or (hit and (gxtestCachedForVer != providerVer))),
      providerVer'           = providerVer,
      gxtestCachedForVer'    = gxtestCachedForVer,
      gxtestTrackedSpec'     = gxtestTrackedSpec,
      wallClock'             = wallClock,
      oldBlobPresent'        = oldBlobPresent,
      oldBlobMtime'          = oldBlobMtime,
      youngManPresent'       = youngManPresent,
      youngManMtime'         = youngManMtime,
      youngManDangling'      = youngManDangling,
      diskProjectionKeys'    = diskProjectionKeys,
      sessASnap'             = sessASnap,
      sessBSnap'             = sessBSnap,
      sessAFlushed'          = sessAFlushed,
      sessBFlushed'          = sessBFlushed,
      projLostUpdate'        = projLostUpdate,
      leaseAgentAlive'       = leaseAgentAlive,
      leaseFileState'        = leaseFileState,
      leaseFilePins'         = leaseFilePins,
      leaseMemPins'          = leaseMemPins,
      leaseCorruptOrDropped' = leaseCorruptOrDropped,
      hdrVer'                = hdrVer,
      ffiCachedPublished'    = ffiCachedPublished,
      ffiCachedTrackedHdr'   = ffiCachedTrackedHdr,
      ffiCachedForVer'       = ffiCachedForVer,
      staleFfiHit'           = staleFfiHit,
      buildFailed'           = buildFailed,
      workerSpawnState'      = workerSpawnState,
      orphanChildCount'      = orphanChildCount,
    }
  }

  // 6a. Worker begins spawning child outside state.mx
  action actWorkerStartSpawn: bool = all {
    workerSpawnState == 0,
    not(buildFailed),
    workerSpawnState'      = 1,
    buildFailed'           = buildFailed,
    orphanChildCount'      = orphanChildCount,
    wallClock'             = wallClock,
    oldBlobPresent'        = oldBlobPresent,
    oldBlobMtime'          = oldBlobMtime,
    youngManPresent'       = youngManPresent,
    youngManMtime'         = youngManMtime,
    youngManDangling'      = youngManDangling,
    diskProjectionKeys'    = diskProjectionKeys,
    sessASnap'             = sessASnap,
    sessBSnap'             = sessBSnap,
    sessAFlushed'          = sessAFlushed,
    sessBFlushed'          = sessBFlushed,
    projLostUpdate'        = projLostUpdate,
    leaseAgentAlive'       = leaseAgentAlive,
    leaseFileState'        = leaseFileState,
    leaseFilePins'         = leaseFilePins,
    leaseMemPins'          = leaseMemPins,
    leaseCorruptOrDropped' = leaseCorruptOrDropped,
    hdrVer'                = hdrVer,
    ffiCachedPublished'    = ffiCachedPublished,
    ffiCachedTrackedHdr'   = ffiCachedTrackedHdr,
    ffiCachedForVer'       = ffiCachedForVer,
    staleFfiHit'           = staleFfiHit,
    providerVer'           = providerVer,
    gxtestCachedForVer'    = gxtestCachedForVer,
    gxtestTrackedSpec'     = gxtestTrackedSpec,
    staleGxtestHit'        = staleGxtestHit,
  }

  // 6b. Concurrent peer fails build (`state.failed? = #t`)
  action actPeerFailBuild: bool = all {
    not(buildFailed),
    buildFailed'           = true,
    workerSpawnState'      = workerSpawnState,
    orphanChildCount'      = orphanChildCount,
    wallClock'             = wallClock,
    oldBlobPresent'        = oldBlobPresent,
    oldBlobMtime'          = oldBlobMtime,
    youngManPresent'       = youngManPresent,
    youngManMtime'         = youngManMtime,
    youngManDangling'      = youngManDangling,
    diskProjectionKeys'    = diskProjectionKeys,
    sessASnap'             = sessASnap,
    sessBSnap'             = sessBSnap,
    sessAFlushed'          = sessAFlushed,
    sessBFlushed'          = sessBFlushed,
    projLostUpdate'        = projLostUpdate,
    leaseAgentAlive'       = leaseAgentAlive,
    leaseFileState'        = leaseFileState,
    leaseFilePins'         = leaseFilePins,
    leaseMemPins'          = leaseMemPins,
    leaseCorruptOrDropped' = leaseCorruptOrDropped,
    hdrVer'                = hdrVer,
    ffiCachedPublished'    = ffiCachedPublished,
    ffiCachedTrackedHdr'   = ffiCachedTrackedHdr,
    ffiCachedForVer'       = ffiCachedForVer,
    staleFfiHit'           = staleFfiHit,
    providerVer'           = providerVer,
    gxtestCachedForVer'    = gxtestCachedForVer,
    gxtestTrackedSpec'     = gxtestTrackedSpec,
    staleGxtestHit'        = staleGxtestHit,
  }

  // 6c. Safe checkout registration: if `buildFailed`, terminates & reaps child cleanly (orphanChildCount stays 0!)
  action actSafeWorkerRegisterOrCleanup: bool = all {
    workerSpawnState == 1,
    workerSpawnState'      = if (buildFailed) 2 else 3,
    orphanChildCount'      = orphanChildCount,
    buildFailed'           = buildFailed,
    wallClock'             = wallClock,
    oldBlobPresent'        = oldBlobPresent,
    oldBlobMtime'          = oldBlobMtime,
    youngManPresent'       = youngManPresent,
    youngManMtime'         = youngManMtime,
    youngManDangling'      = youngManDangling,
    diskProjectionKeys'    = diskProjectionKeys,
    sessASnap'             = sessASnap,
    sessBSnap'             = sessBSnap,
    sessAFlushed'          = sessAFlushed,
    sessBFlushed'          = sessBFlushed,
    projLostUpdate'        = projLostUpdate,
    leaseAgentAlive'       = leaseAgentAlive,
    leaseFileState'        = leaseFileState,
    leaseFilePins'         = leaseFilePins,
    leaseMemPins'          = leaseMemPins,
    leaseCorruptOrDropped' = leaseCorruptOrDropped,
    hdrVer'                = hdrVer,
    ffiCachedPublished'    = ffiCachedPublished,
    ffiCachedTrackedHdr'   = ffiCachedTrackedHdr,
    ffiCachedForVer'       = ffiCachedForVer,
    staleFfiHit'           = staleFfiHit,
    providerVer'           = providerVer,
    gxtestCachedForVer'    = gxtestCachedForVer,
    gxtestTrackedSpec'     = gxtestTrackedSpec,
    staleGxtestHit'        = staleGxtestHit,
  }

  action step = any {
    actSafeProjectionFlush(1),
    actSafeProjectionFlush(2),
    actPublishYoungManWithDedupBlob,
    actSafeGcWithYoungManPin,
    actFaultRemoveLeaseFile,
    actSafeLeasePinMany(2),
    actSafeLeasePruneScan,
    actHdrVanishOrUpdate,
    actSafeFfiDepfilePublish,
    actFfiLookup,
    actSafeGxtestPublish,
    actEditProviderBehindSpec,
    actGxtestLookup,
    actWorkerStartSpawn,
    actPeerFailBuild,
    actSafeWorkerRegisterOrCleanup,
  }

  // --- ADVERSARIAL RED-TEAM NEGATIVE MUTANTS (each MUST trigger [violation]) ---

  // Mutant 1 (Bug R11-2): ProjectionSession blindly writes stale session-start snapshot -> clobbers peer package!
  action actNegProjectionBlindOverwrite: bool = all {
    sessAFlushed,
    not(sessBFlushed),
    diskProjectionKeys'    = sessBSnap.union(Set(2)), // overwrites Agent A's key 1!
    sessBFlushed'          = true,
    projLostUpdate'        = true,
    sessASnap'             = sessASnap,
    sessBSnap'             = sessBSnap,
    sessAFlushed'          = sessAFlushed,
    wallClock'             = wallClock,
    oldBlobPresent'        = oldBlobPresent,
    oldBlobMtime'          = oldBlobMtime,
    youngManPresent'       = youngManPresent,
    youngManMtime'         = youngManMtime,
    youngManDangling'      = youngManDangling,
    leaseAgentAlive'       = leaseAgentAlive,
    leaseFileState'        = leaseFileState,
    leaseFilePins'         = leaseFilePins,
    leaseMemPins'          = leaseMemPins,
    leaseCorruptOrDropped' = leaseCorruptOrDropped,
    hdrVer'                = hdrVer,
    ffiCachedPublished'    = ffiCachedPublished,
    ffiCachedTrackedHdr'   = ffiCachedTrackedHdr,
    ffiCachedForVer'       = ffiCachedForVer,
    staleFfiHit'           = staleFfiHit,
    providerVer'           = providerVer,
    gxtestCachedForVer'    = gxtestCachedForVer,
    gxtestTrackedSpec'     = gxtestTrackedSpec,
    staleGxtestHit'        = staleGxtestHit,
    buildFailed'           = buildFailed,
    workerSpawnState'      = workerSpawnState,
    orphanChildCount'      = orphanChildCount,
  }

  // Mutant 2 (Bug R11-3): Publish dedups onto old blob WITHOUT refreshing mtime, and GC ignores young manifest -> deletes old blob!
  action actNegPublishDedupNoTouch: bool = all {
    oldBlobPresent,
    not(youngManPresent),
    youngManPresent'       = true,
    youngManMtime'         = wallClock,
    oldBlobMtime'          = oldBlobMtime, // NOT refreshed (stays 1)!
    oldBlobPresent'        = oldBlobPresent,
    youngManDangling'      = youngManDangling,
    wallClock'             = wallClock,
    diskProjectionKeys'    = diskProjectionKeys,
    sessASnap'             = sessASnap,
    sessBSnap'             = sessBSnap,
    sessAFlushed'          = sessAFlushed,
    sessBFlushed'          = sessBFlushed,
    projLostUpdate'        = projLostUpdate,
    leaseAgentAlive'       = leaseAgentAlive,
    leaseFileState'        = leaseFileState,
    leaseFilePins'         = leaseFilePins,
    leaseMemPins'          = leaseMemPins,
    leaseCorruptOrDropped' = leaseCorruptOrDropped,
    hdrVer'                = hdrVer,
    ffiCachedPublished'    = ffiCachedPublished,
    ffiCachedTrackedHdr'   = ffiCachedTrackedHdr,
    ffiCachedForVer'       = ffiCachedForVer,
    staleFfiHit'           = staleFfiHit,
    providerVer'           = providerVer,
    gxtestCachedForVer'    = gxtestCachedForVer,
    gxtestTrackedSpec'     = gxtestTrackedSpec,
    staleGxtestHit'        = staleGxtestHit,
    buildFailed'           = buildFailed,
    workerSpawnState'      = workerSpawnState,
    orphanChildCount'      = orphanChildCount,
  }

  action actNegGcIgnoresYoungMan: bool = all {
    oldBlobPresent,
    youngManPresent,
    (wallClock - oldBlobMtime) >= GC_MIN_AGE,
    (wallClock - youngManMtime) < GC_MIN_AGE,
    oldBlobPresent'        = false, // Deleted out from under young manifest!
    youngManPresent'       = true,  // Step 3 skips young manifest -> dangling!
    youngManDangling'      = true,
    wallClock'             = wallClock,
    oldBlobMtime'          = oldBlobMtime,
    youngManMtime'         = youngManMtime,
    diskProjectionKeys'    = diskProjectionKeys,
    sessASnap'             = sessASnap,
    sessBSnap'             = sessBSnap,
    sessAFlushed'          = sessAFlushed,
    sessBFlushed'          = sessBFlushed,
    projLostUpdate'        = projLostUpdate,
    leaseAgentAlive'       = leaseAgentAlive,
    leaseFileState'        = leaseFileState,
    leaseFilePins'         = leaseFilePins,
    leaseMemPins'          = leaseMemPins,
    leaseCorruptOrDropped' = leaseCorruptOrDropped,
    hdrVer'                = hdrVer,
    ffiCachedPublished'    = ffiCachedPublished,
    ffiCachedTrackedHdr'   = ffiCachedTrackedHdr,
    ffiCachedForVer'       = ffiCachedForVer,
    staleFfiHit'           = staleFfiHit,
    providerVer'           = providerVer,
    gxtestCachedForVer'    = gxtestCachedForVer,
    gxtestTrackedSpec'     = gxtestTrackedSpec,
    staleGxtestHit'        = staleGxtestHit,
    buildFailed'           = buildFailed,
    workerSpawnState'      = workerSpawnState,
    orphanChildCount'      = orphanChildCount,
  }

  // Mutant 3 (Bug R11-4): `append-os-lease-pins!` uses `create: 'maybe` on missing file -> headerless lease!
  action actNegHeaderlessLeaseAppend: bool = all {
    leaseAgentAlive,
    leaseFileState == 0,
    leaseFileState'        = 3, // headerless `(pin ...)` created!
    leaseFilePins'         = Set(2),
    leaseMemPins'          = leaseMemPins.union(Set(2)),
    leaseAgentAlive'       = leaseAgentAlive,
    leaseCorruptOrDropped' = leaseCorruptOrDropped,
    wallClock'             = wallClock,
    oldBlobPresent'        = oldBlobPresent,
    oldBlobMtime'          = oldBlobMtime,
    youngManPresent'       = youngManPresent,
    youngManMtime'         = youngManMtime,
    youngManDangling'      = youngManDangling,
    diskProjectionKeys'    = diskProjectionKeys,
    sessASnap'             = sessASnap,
    sessBSnap'             = sessBSnap,
    sessAFlushed'          = sessAFlushed,
    sessBFlushed'          = sessBFlushed,
    projLostUpdate'        = projLostUpdate,
    hdrVer'                = hdrVer,
    ffiCachedPublished'    = ffiCachedPublished,
    ffiCachedTrackedHdr'   = ffiCachedTrackedHdr,
    ffiCachedForVer'       = ffiCachedForVer,
    staleFfiHit'           = staleFfiHit,
    providerVer'           = providerVer,
    gxtestCachedForVer'    = gxtestCachedForVer,
    gxtestTrackedSpec'     = gxtestTrackedSpec,
    staleGxtestHit'        = staleGxtestHit,
    buildFailed'           = buildFailed,
    workerSpawnState'      = workerSpawnState,
    orphanChildCount'      = orphanChildCount,
  }

  // Mutant 4 (Bug R11-5): Cancelled checkout sets `proc = #f` without killing child -> orphan leaked!
  action actNegCancelledCheckoutLeaksChild: bool = all {
    workerSpawnState == 1,
    buildFailed,
    workerSpawnState'      = 2,
    orphanChildCount'      = orphanChildCount + 1,
    buildFailed'           = buildFailed,
    wallClock'             = wallClock,
    oldBlobPresent'        = oldBlobPresent,
    oldBlobMtime'          = oldBlobMtime,
    youngManPresent'       = youngManPresent,
    youngManMtime'         = youngManMtime,
    youngManDangling'      = youngManDangling,
    diskProjectionKeys'    = diskProjectionKeys,
    sessASnap'             = sessASnap,
    sessBSnap'             = sessBSnap,
    sessAFlushed'          = sessAFlushed,
    sessBFlushed'          = sessBFlushed,
    projLostUpdate'        = projLostUpdate,
    leaseAgentAlive'       = leaseAgentAlive,
    leaseFileState'        = leaseFileState,
    leaseFilePins'         = leaseFilePins,
    leaseMemPins'          = leaseMemPins,
    leaseCorruptOrDropped' = leaseCorruptOrDropped,
    hdrVer'                = hdrVer,
    ffiCachedPublished'    = ffiCachedPublished,
    ffiCachedTrackedHdr'   = ffiCachedTrackedHdr,
    ffiCachedForVer'       = ffiCachedForVer,
    staleFfiHit'           = staleFfiHit,
    providerVer'           = providerVer,
    gxtestCachedForVer'    = gxtestCachedForVer,
    gxtestTrackedSpec'     = gxtestTrackedSpec,
    staleGxtestHit'        = staleGxtestHit,
  }

  // Mutant 5 (Bug R11-6): gxtest ignores `(spec: (:provider) ...)` in `.ssi` -> untracked transitive dependency!
  action actNegGxtestPublishDropsSpec: bool = all {
    gxtestCachedForVer == 0,
    gxtestCachedForVer'    = providerVer,
    gxtestTrackedSpec'     = false, // Dropped `(spec: ...)`!
    providerVer'           = providerVer,
    staleGxtestHit'        = staleGxtestHit,
    wallClock'             = wallClock,
    oldBlobPresent'        = oldBlobPresent,
    oldBlobMtime'          = oldBlobMtime,
    youngManPresent'       = youngManPresent,
    youngManMtime'         = youngManMtime,
    youngManDangling'      = youngManDangling,
    diskProjectionKeys'    = diskProjectionKeys,
    sessASnap'             = sessASnap,
    sessBSnap'             = sessBSnap,
    sessAFlushed'          = sessAFlushed,
    sessBFlushed'          = sessBFlushed,
    projLostUpdate'        = projLostUpdate,
    leaseAgentAlive'       = leaseAgentAlive,
    leaseFileState'        = leaseFileState,
    leaseFilePins'         = leaseFilePins,
    leaseMemPins'          = leaseMemPins,
    leaseCorruptOrDropped' = leaseCorruptOrDropped,
    hdrVer'                = hdrVer,
    ffiCachedPublished'    = ffiCachedPublished,
    ffiCachedTrackedHdr'   = ffiCachedTrackedHdr,
    ffiCachedForVer'       = ffiCachedForVer,
    staleFfiHit'           = staleFfiHit,
    buildFailed'           = buildFailed,
    workerSpawnState'      = workerSpawnState,
    orphanChildCount'      = orphanChildCount,
  }

  // Mutant 6 (Bug R11-7): `cas-parse-cc-depfile` silently omits vanished header -> publishes untracked FFI entry!
  action actNegDepfileOmitsMissingHdr: bool = all {
    not(ffiCachedPublished),
    hdrVer == 0, // Header vanished mid-compile after v1 compilation!
    ffiCachedPublished'    = true,
    ffiCachedTrackedHdr'   = false, // Silently dropped missing header!
    ffiCachedForVer'       = 1,
    hdrVer'                = hdrVer,
    staleFfiHit'           = staleFfiHit,
    wallClock'             = wallClock,
    oldBlobPresent'        = oldBlobPresent,
    oldBlobMtime'          = oldBlobMtime,
    youngManPresent'       = youngManPresent,
    youngManMtime'         = youngManMtime,
    youngManDangling'      = youngManDangling,
    diskProjectionKeys'    = diskProjectionKeys,
    sessASnap'             = sessASnap,
    sessBSnap'             = sessBSnap,
    sessAFlushed'          = sessAFlushed,
    sessBFlushed'          = sessBFlushed,
    projLostUpdate'        = projLostUpdate,
    leaseAgentAlive'       = leaseAgentAlive,
    leaseFileState'        = leaseFileState,
    leaseFilePins'         = leaseFilePins,
    leaseMemPins'          = leaseMemPins,
    leaseCorruptOrDropped' = leaseCorruptOrDropped,
    providerVer'           = providerVer,
    gxtestCachedForVer'    = gxtestCachedForVer,
    gxtestTrackedSpec'     = gxtestTrackedSpec,
    staleGxtestHit'        = staleGxtestHit,
    buildFailed'           = buildFailed,
    workerSpawnState'      = workerSpawnState,
    orphanChildCount'      = orphanChildCount,
  }

  action stepNegProjectionSessionBlindOverwrite = any { step, actNegProjectionBlindOverwrite }
  action stepNegGcDeletesDedupBlobOfYoungMan    = any { step, actNegPublishDedupNoTouch, actNegGcIgnoresYoungMan }
  action stepNegHeaderlessLeaseAppendReaped     = any { step, actNegHeaderlessLeaseAppend }
  action stepNegCancelledCheckoutLeaksChild     = any { step, actNegCancelledCheckoutLeaksChild }
  action stepNegGxtestIgnoresSpecImport         = any { step, actNegGxtestPublishDropsSpec }
  action stepNegDepfileDropsMissingHeader       = any { step, actNegDepfileOmitsMissingHdr }

  // --- SAFETY INVARIANTS ---

  val inv_ProjectionSessionZeroLostUpdates =
    not(projLostUpdate) and ((not(sessAFlushed and sessBFlushed)) or diskProjectionKeys == Set(1, 2))

  val inv_YoungManifestDedupBlobSurvivesGc =
    not(youngManDangling) and ((not(youngManPresent)) or oldBlobPresent)

  val inv_LiveOsLeaseNeverHeaderlessOrReaped =
    not(leaseCorruptOrDropped) and (leaseFileState != 3)

  val inv_FfiDepfileAndGxtestClosureSound =
    not(staleFfiHit) and not(staleGxtestHit)

  val inv_CancelledWorkerZeroOrphanProcesses =
    orphanChildCount == 0

  val inv_AllSafe = all {
    inv_ProjectionSessionZeroLostUpdates,
    inv_YoungManifestDedupBlobSurvivesGc,
    inv_LiveOsLeaseNeverHeaderlessOrReaped,
    inv_FfiDepfileAndGxtestClosureSound,
    inv_CancelledWorkerZeroOrphanProcesses,
  }
}

module cas_session_lease_dedup_closure_z3 {
  import cas_session_lease_dedup_closure.*
}
