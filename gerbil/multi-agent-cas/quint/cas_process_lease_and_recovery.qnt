// Multi-Process Quint Specification:
// OS-Level Process Leases, Concurrent Bucket GC, Fail-Open Self-Healing,
// Write-Through Refresh Drift Repair, and Crash-Safe Cooperative Locking
// for the Gerbil Content-Addressed Build Store (`:std/make/cas`).
//
// Models genuine OS-process state (monotonic PIDs, on-disk lease directory
// `$CAS_ROOT/leases/<pid>.lease`, on-disk blobs and manifests, kernel pipe
// lock ownership, and per-worker worktree projections) with ZERO synthetic
// violation flags. Every invariant is a pure state predicate over disk and
// process state, and every negative mutant omits a single real protocol
// safeguard to prove the invariants genuinely catch design flaws.

module cas_process_lease_and_recovery_proto {
  const NUM_WORKERS: int
  const NUM_VERS: int
  const MAX_PID: int

  pure val WORKERS = 1.to(NUM_WORKERS)
  pure val VERS = 1.to(NUM_VERS)

  // Per-worker OS process state
  // phase: "idle" | "waiting_lock" | "lookup" | "materializing" | "recomputing" | "refreshing" | "cache_error"
  var workerPid: int -> int            // current OS PID (0 when SIGKILL'd / not running)
  var nextPid: int                     // monotonic OS PID allocator
  var workerPhase: int -> str
  var workerTargetVer: int -> int      // version currently being built (0 when idle)
  var workerCompletedVer: int -> int   // version of last completed build (0 if none)
  var workerProjectedVal: int -> int   // actual artifact content projected in worker's worktree
  var workerLastOutcome: int -> str    // "none" | "hit" | "miss-cold" | "miss-changed" | "healed" | "refresh-clean" | "refresh-repaired"
  var workerLocalLeaseVer: int -> int  // process-local in-memory lease table (invisible to other OS PIDs!)

  // Kernel-backed cooperative build lock (0 = unlocked, >0 = holder OS PID)
  var lockHolderPid: int

  // On-disk CAS store (`$CAS_ROOT`)
  var blobPresent: int -> bool         // blob file for key v exists on disk
  var blobContent: int -> int          // actual on-disk bytes for key v (v = intact, 0 = corrupt/truncated)
  var manPresent: int -> bool          // manifest file for key v exists on disk
  var manTargetVal: int -> int         // artifact version recorded in manifest (v = accurate, !=v = drifted)

  // On-disk OS lease directory (`$CAS_ROOT/leases/<pid>.lease` -> pinned version)
  var diskLeases: int -> int           // maps OS PID -> pinned version (present in map iff lease file exists)
  var gcSweptAllDeadLeases: bool       // true immediately after a full GC lease scan

  pure def alivePids(wpid: int -> int): Set[int] =
    WORKERS.map(w => wpid.get(w)).filter(pid => pid > 0)

  pure def liveOsPinned(wpid: int -> int, dLeases: int -> int, v: int): bool =
    val alive = alivePids(wpid)
    dLeases.keys().exists(pid => alive.contains(pid) and dLeases.get(pid) == v)

  action init = all {
    workerPid' = WORKERS.mapBy(w => w),
    nextPid' = NUM_WORKERS + 1,
    workerPhase' = WORKERS.mapBy(_ => "idle"),
    workerTargetVer' = WORKERS.mapBy(_ => 0),
    workerCompletedVer' = WORKERS.mapBy(_ => 0),
    workerProjectedVal' = WORKERS.mapBy(_ => 0),
    workerLastOutcome' = WORKERS.mapBy(_ => "none"),
    workerLocalLeaseVer' = WORKERS.mapBy(_ => 0),
    lockHolderPid' = 0,
    blobPresent' = VERS.mapBy(_ => false).put(0, false),
    blobContent' = VERS.mapBy(_ => 0).put(0, 0),
    manPresent' = VERS.mapBy(_ => false).put(0, false),
    manTargetVal' = VERS.mapBy(_ => 0).put(0, 0),
    diskLeases' = Map(),
    gcSweptAllDeadLeases' = true,
  }

  // 1. Worker begins a build for version `v`.
  //    Acquires cooperative lock (or queues cleanly if held by another live OS PID).
  //    Writes OS-level lease file `$CAS_ROOT/leases/<pid>.lease` BEFORE accessing CAS.
  action workerStartBuild(w: int, v: int, refreshMode: bool): bool = all {
    workerPid.get(w) > 0,
    workerPhase.get(w) == "idle",
    val pid = workerPid.get(w)
    all {
      if (lockHolderPid == 0) all {
        lockHolderPid' = pid,
        workerPhase' = workerPhase.set(w, if (refreshMode) "refreshing" else "lookup"),
        workerTargetVer' = workerTargetVer.set(w, v),
        workerLocalLeaseVer' = workerLocalLeaseVer.set(w, v),
        diskLeases' = diskLeases.put(pid, v),
      } else all {
        lockHolderPid' = lockHolderPid,
        workerPhase' = workerPhase.set(w, "waiting_lock"),
        workerTargetVer' = workerTargetVer.set(w, v),
        workerLocalLeaseVer' = workerLocalLeaseVer,
        diskLeases' = diskLeases,
      },
      workerPid' = workerPid,
      nextPid' = nextPid,
      workerCompletedVer' = workerCompletedVer,
      workerProjectedVal' = workerProjectedVal,
      workerLastOutcome' = workerLastOutcome,
      blobPresent' = blobPresent,
      blobContent' = blobContent,
      manPresent' = manPresent,
      manTargetVal' = manTargetVal,
      gcSweptAllDeadLeases' = false,
    }
  }

  // 2. Queued worker acquires cooperative lock once holder releases or dies (kernel pipe EOF).
  action workerAcquireQueuedLock(w: int, refreshMode: bool): bool = all {
    workerPid.get(w) > 0,
    workerPhase.get(w) == "waiting_lock",
    lockHolderPid == 0,
    val pid = workerPid.get(w)
    val v = workerTargetVer.get(w)
    all {
      lockHolderPid' = pid,
      workerPhase' = workerPhase.set(w, if (refreshMode) "refreshing" else "lookup"),
      workerLocalLeaseVer' = workerLocalLeaseVer.set(w, v),
      diskLeases' = diskLeases.put(pid, v),
      workerPid' = workerPid,
      nextPid' = nextPid,
      workerTargetVer' = workerTargetVer,
      workerCompletedVer' = workerCompletedVer,
      workerProjectedVal' = workerProjectedVal,
      workerLastOutcome' = workerLastOutcome,
      blobPresent' = blobPresent,
      blobContent' = blobContent,
      manPresent' = manPresent,
      manTargetVal' = manTargetVal,
      gcSweptAllDeadLeases' = false,
    }
  }

  // 3. Lookup CAS entry under active OS lease:
  //    - Intact manifest + intact blob matching SHA-256 digest => proceed to materialize.
  //    - Missing or corrupt blob / mismatched manifest => Fail-Open Self-Heal:
  //      evict corrupted entry and fall back to clean recomputation (never enter cache_error).
  //    - Cold miss => proceed to recomputation.
  action workerLookupCas(w: int): bool = all {
    workerPid.get(w) > 0,
    workerPhase.get(w) == "lookup",
    lockHolderPid == workerPid.get(w),
    val v = workerTargetVer.get(w)
    val intactHit = manPresent.get(v) and manTargetVal.get(v) == v and
                    blobPresent.get(v) and blobContent.get(v) == v
    all {
      if (intactHit) all {
        workerPhase' = workerPhase.set(w, "materializing"),
        manPresent' = manPresent,
        manTargetVal' = manTargetVal,
        blobPresent' = blobPresent,
        blobContent' = blobContent,
        workerLastOutcome' = workerLastOutcome,
      } else if (manPresent.get(v)) all {
        // Fail-Open Self-Heal: evict broken manifest/blob and recompute.
        workerPhase' = workerPhase.set(w, "recomputing"),
        manPresent' = manPresent.set(v, false),
        manTargetVal' = manTargetVal.set(v, 0),
        blobPresent' = blobPresent.set(v, false),
        blobContent' = blobContent.set(v, 0),
        workerLastOutcome' = workerLastOutcome.set(w, "healed"),
      } else all {
        workerPhase' = workerPhase.set(w, "recomputing"),
        manPresent' = manPresent,
        manTargetVal' = manTargetVal,
        blobPresent' = blobPresent,
        blobContent' = blobContent,
        workerLastOutcome' = workerLastOutcome,
      },
      workerPid' = workerPid,
      nextPid' = nextPid,
      workerTargetVer' = workerTargetVer,
      workerCompletedVer' = workerCompletedVer,
      workerProjectedVal' = workerProjectedVal,
      workerLocalLeaseVer' = workerLocalLeaseVer,
      lockHolderPid' = lockHolderPid,
      diskLeases' = diskLeases,
      gcSweptAllDeadLeases' = false,
    }
  }

  // 4. Materialize verified blob into worktree via temp file + SHA-256 check + atomic rename.
  //    If external fault corrupted the blob between lookup and rename, catch and self-heal.
  action workerMaterializeHit(w: int): bool = all {
    workerPid.get(w) > 0,
    workerPhase.get(w) == "materializing",
    lockHolderPid == workerPid.get(w),
    val pid = workerPid.get(w)
    val v = workerTargetVer.get(w)
    val intact = blobPresent.get(v) and blobContent.get(v) == v and
                 manPresent.get(v) and manTargetVal.get(v) == v
    all {
      if (intact) all {
        workerPhase' = workerPhase.set(w, "idle"),
        workerTargetVer' = workerTargetVer.set(w, 0),
        workerCompletedVer' = workerCompletedVer.set(w, v),
        workerProjectedVal' = workerProjectedVal.set(w, blobContent.get(v)),
        workerLastOutcome' = workerLastOutcome.set(w, "hit"),
        workerLocalLeaseVer' = workerLocalLeaseVer.set(w, 0),
        lockHolderPid' = 0,
        diskLeases' = diskLeases.keys().exclude(Set(pid)).mapBy(k => diskLeases.get(k)),
        manPresent' = manPresent,
        manTargetVal' = manTargetVal,
        blobPresent' = blobPresent,
        blobContent' = blobContent,
      } else all {
        // Late corruption detected during temp-file verification before atomic rename:
        // quarantine corrupt entry and transition to clean recomputation.
        workerPhase' = workerPhase.set(w, "recomputing"),
        workerTargetVer' = workerTargetVer,
        workerCompletedVer' = workerCompletedVer,
        workerProjectedVal' = workerProjectedVal,
        workerLastOutcome' = workerLastOutcome.set(w, "healed"),
        workerLocalLeaseVer' = workerLocalLeaseVer,
        lockHolderPid' = lockHolderPid,
        diskLeases' = diskLeases,
        manPresent' = manPresent.set(v, false),
        manTargetVal' = manTargetVal.set(v, 0),
        blobPresent' = blobPresent.set(v, false),
        blobContent' = blobContent.set(v, 0),
      },
      workerPid' = workerPid,
      nextPid' = nextPid,
      gcSweptAllDeadLeases' = false,
    }
  }

  // 5. Recompute on miss or after self-heal, publish blob-before-manifest atomically,
  //    project atomically, and release OS lease + cooperative lock.
  action workerFinishRecompute(w: int): bool = all {
    workerPid.get(w) > 0,
    workerPhase.get(w) == "recomputing",
    lockHolderPid == workerPid.get(w),
    val pid = workerPid.get(w)
    val v = workerTargetVer.get(w)
    val outcome =
      if (workerLastOutcome.get(w) == "healed") "healed"
      else if (workerCompletedVer.get(w) == 0) "miss-cold"
      else "miss-changed"
    all {
      blobPresent' = blobPresent.set(v, true),
      blobContent' = blobContent.set(v, v),
      manPresent' = manPresent.set(v, true),
      manTargetVal' = manTargetVal.set(v, v),
      workerPhase' = workerPhase.set(w, "idle"),
      workerTargetVer' = workerTargetVer.set(w, 0),
      workerCompletedVer' = workerCompletedVer.set(w, v),
      workerProjectedVal' = workerProjectedVal.set(w, v),
      workerLastOutcome' = workerLastOutcome.set(w, outcome),
      workerLocalLeaseVer' = workerLocalLeaseVer.set(w, 0),
      lockHolderPid' = 0,
      diskLeases' = diskLeases.keys().exclude(Set(pid)).mapBy(k => diskLeases.get(k)),
      workerPid' = workerPid,
      nextPid' = nextPid,
      gcSweptAllDeadLeases' = false,
    }
  }

  // 6. Write-Through Refresh (`GERBIL_CAS=refresh`):
  //    Bypasses read-hit, compiles fresh `v`, compares against existing manifest,
  //    and atomically repairs any drift or corruption.
  action workerFinishRefresh(w: int): bool = all {
    workerPid.get(w) > 0,
    workerPhase.get(w) == "refreshing",
    lockHolderPid == workerPid.get(w),
    val pid = workerPid.get(w)
    val v = workerTargetVer.get(w)
    val drifted = manPresent.get(v) and
                  (manTargetVal.get(v) != v or not(blobPresent.get(v)) or blobContent.get(v) != v)
    all {
      blobPresent' = blobPresent.set(v, true),
      blobContent' = blobContent.set(v, v),
      manPresent' = manPresent.set(v, true),
      manTargetVal' = manTargetVal.set(v, v),
      workerPhase' = workerPhase.set(w, "idle"),
      workerTargetVer' = workerTargetVer.set(w, 0),
      workerCompletedVer' = workerCompletedVer.set(w, v),
      workerProjectedVal' = workerProjectedVal.set(w, v),
      workerLastOutcome' = workerLastOutcome.set(w, if (drifted) "refresh-repaired" else "refresh-clean"),
      workerLocalLeaseVer' = workerLocalLeaseVer.set(w, 0),
      lockHolderPid' = 0,
      diskLeases' = diskLeases.keys().exclude(Set(pid)).mapBy(k => diskLeases.get(k)),
      workerPid' = workerPid,
      nextPid' = nextPid,
      gcSweptAllDeadLeases' = false,
    }
  }

  // 7. Concurrent Bucket GC running in an independent OS process:
  //    - Scans `$CAS_ROOT/leases/*.lease`, verifies OS PID liveness (`kill(pid, 0)`),
  //      and unlinks every stale lease whose PID is dead (`ESRCH`).
  //    - Sweeps version `v` ONLY if no LIVE OS process lease pins `v`.
  action gcSweepWithOsLeases(v: int): bool = all {
    val alive = alivePids(workerPid)
    val liveLeases = diskLeases.keys().filter(pid => alive.contains(pid)).mapBy(pid => diskLeases.get(pid))
    val pinned = liveOsPinned(workerPid, liveLeases, v)
    val doSweep = not(pinned) and (blobPresent.get(v) or manPresent.get(v))
    all {
      diskLeases' = liveLeases,
      gcSweptAllDeadLeases' = true,
      blobPresent' = if (doSweep) blobPresent.set(v, false) else blobPresent,
      blobContent' = if (doSweep) blobContent.set(v, 0) else blobContent,
      manPresent' = if (doSweep) manPresent.set(v, false) else manPresent,
      manTargetVal' = if (doSweep) manTargetVal.set(v, 0) else manTargetVal,
      workerPid' = workerPid,
      nextPid' = nextPid,
      workerPhase' = workerPhase,
      workerTargetVer' = workerTargetVer,
      workerCompletedVer' = workerCompletedVer,
      workerProjectedVal' = workerProjectedVal,
      workerLastOutcome' = workerLastOutcome,
      workerLocalLeaseVer' = workerLocalLeaseVer,
      lockHolderPid' = lockHolderPid,
    }
  }

  // 8. OS Fault: `SIGKILL` worker `w` at any execution point.
  //    - Kernel immediately closes lock pipe fd => `lockHolderPid` released if held by `w`.
  //    - Process-local memory vanishes (`workerLocalLeaseVer[w] = 0`).
  //    - On-disk lease file `diskLeases[oldPid]` remains behind until GC probes `kill(oldPid, 0)`.
  action osSigkillWorker(w: int): bool = all {
    workerPid.get(w) > 0,
    val deadPid = workerPid.get(w)
    all {
      workerPid' = workerPid.set(w, 0),
      workerPhase' = workerPhase.set(w, "idle"),
      workerTargetVer' = workerTargetVer.set(w, 0),
      workerLocalLeaseVer' = workerLocalLeaseVer.set(w, 0),
      lockHolderPid' = if (lockHolderPid == deadPid) 0 else lockHolderPid,
      // On-disk lease file stays until GC reclaims dead PID!
      diskLeases' = diskLeases,
      nextPid' = nextPid,
      workerCompletedVer' = workerCompletedVer,
      workerProjectedVal' = workerProjectedVal,
      workerLastOutcome' = workerLastOutcome,
      blobPresent' = blobPresent,
      blobContent' = blobContent,
      manPresent' = manPresent,
      manTargetVal' = manTargetVal,
      gcSweptAllDeadLeases' = false,
    }
  }

  // 9. OS Respawn: Start worker `w` with a fresh monotonic PID.
  action osRespawnWorker(w: int): bool = all {
    workerPid.get(w) == 0,
    nextPid <= MAX_PID,
    workerPid' = workerPid.set(w, nextPid),
    nextPid' = nextPid + 1,
    workerPhase' = workerPhase.set(w, "idle"),
    workerTargetVer' = workerTargetVer.set(w, 0),
    workerLocalLeaseVer' = workerLocalLeaseVer.set(w, 0),
    workerCompletedVer' = workerCompletedVer,
    workerProjectedVal' = workerProjectedVal,
    workerLastOutcome' = workerLastOutcome,
    lockHolderPid' = lockHolderPid,
    blobPresent' = blobPresent,
    blobContent' = blobContent,
    manPresent' = manPresent,
    manTargetVal' = manTargetVal,
    diskLeases' = diskLeases,
    gcSweptAllDeadLeases' = false,
  }

  // 10. Storage Fault: Corrupt blob bytes on disk (bit-flip / truncated write).
  action storageCorruptBlob(v: int): bool = all {
    blobPresent.get(v),
    blobContent.get(v) != 0,
    blobContent' = blobContent.set(v, 0),
    workerPid' = workerPid,
    nextPid' = nextPid,
    workerPhase' = workerPhase,
    workerTargetVer' = workerTargetVer,
    workerCompletedVer' = workerCompletedVer,
    workerProjectedVal' = workerProjectedVal,
    workerLastOutcome' = workerLastOutcome,
    workerLocalLeaseVer' = workerLocalLeaseVer,
    lockHolderPid' = lockHolderPid,
    blobPresent' = blobPresent,
    manPresent' = manPresent,
    manTargetVal' = manTargetVal,
    diskLeases' = diskLeases,
    gcSweptAllDeadLeases' = false,
  }

  // 11. Storage Fault: External cache eviction removes unpinned blob while manifest lingers.
  action storageDropUnpinnedBlob(v: int): bool = all {
    blobPresent.get(v),
    not(liveOsPinned(workerPid, diskLeases, v)),
    blobPresent' = blobPresent.set(v, false),
    blobContent' = blobContent.set(v, 0),
    workerPid' = workerPid,
    nextPid' = nextPid,
    workerPhase' = workerPhase,
    workerTargetVer' = workerTargetVer,
    workerCompletedVer' = workerCompletedVer,
    workerProjectedVal' = workerProjectedVal,
    workerLastOutcome' = workerLastOutcome,
    workerLocalLeaseVer' = workerLocalLeaseVer,
    lockHolderPid' = lockHolderPid,
    manPresent' = manPresent,
    manTargetVal' = manTargetVal,
    diskLeases' = diskLeases,
    gcSweptAllDeadLeases' = false,
  }

  // 12. Storage Fault: Drifted / poisoned manifest entry (`manTargetVal[v] != v`).
  action storageInjectManifestDrift(v: int, wrongVal: int): bool = all {
    wrongVal != v,
    manPresent.get(v),
    manTargetVal.get(v) == v,
    manTargetVal' = manTargetVal.set(v, wrongVal),
    workerPid' = workerPid,
    nextPid' = nextPid,
    workerPhase' = workerPhase,
    workerTargetVer' = workerTargetVer,
    workerCompletedVer' = workerCompletedVer,
    workerProjectedVal' = workerProjectedVal,
    workerLastOutcome' = workerLastOutcome,
    workerLocalLeaseVer' = workerLocalLeaseVer,
    lockHolderPid' = lockHolderPid,
    blobPresent' = blobPresent,
    blobContent' = blobContent,
    manPresent' = manPresent,
    diskLeases' = diskLeases,
    gcSweptAllDeadLeases' = false,
  }

  action step = any {
    nondet w = oneOf(WORKERS)
    nondet v = oneOf(VERS)
    nondet ref = oneOf(Set(false, true))
    workerStartBuild(w, v, ref),
    nondet w = oneOf(WORKERS)
    nondet ref = oneOf(Set(false, true))
    workerAcquireQueuedLock(w, ref),
    nondet w = oneOf(WORKERS)
    workerLookupCas(w),
    nondet w = oneOf(WORKERS)
    workerMaterializeHit(w),
    nondet w = oneOf(WORKERS)
    workerFinishRecompute(w),
    nondet w = oneOf(WORKERS)
    workerFinishRefresh(w),
    nondet v = oneOf(VERS)
    gcSweepWithOsLeases(v),
    nondet w = oneOf(WORKERS)
    osSigkillWorker(w),
    nondet w = oneOf(WORKERS)
    osRespawnWorker(w),
    nondet v = oneOf(VERS)
    storageCorruptBlob(v),
    nondet v = oneOf(VERS)
    storageDropUnpinnedBlob(v),
    nondet v = oneOf(VERS)
    nondet wrong = oneOf(VERS)
    storageInjectManifestDrift(v, wrong),
  }

  // ==================== PURE STATE INVARIANTS (ZERO SYNTHETIC FLAGS) ====================

  // I1: Projection Integrity Across Hits, Self-Heals, Refresh, and SIGKILL —
  //     Every worker's projected artifact ALWAYS equals the exact semantic output
  //     of its last completed build (never corrupted, never drifted, never half-written).
  val inv_ProjectionIntegrity: bool =
    WORKERS.forall(w => workerProjectedVal.get(w) == workerCompletedVer.get(w))

  // I2: Fail-Open Cache Fault Isolation —
  //     No live worker ever enters `"cache_error"` due to a missing/corrupt blob,
  //     corrupt manifest, or cooperative lock contention.
  val inv_FailOpenNoCacheAbort: bool =
    WORKERS.forall(w => workerPhase.get(w) != "cache_error")

  // I3: OS-Level Cross-Process Lease Liveness Safety —
  //     Whenever a live worker is in `"materializing"` for version `v`, its OS lease
  //     is registered on disk and blob `v` has NOT been swept away by concurrent GC.
  val inv_OsLeasePreventsGcSweep: bool =
    WORKERS.forall(w =>
      (workerPid.get(w) > 0 and workerPhase.get(w) == "materializing") implies
        (diskLeases.keys().contains(workerPid.get(w)) and
         diskLeases.get(workerPid.get(w)) == workerTargetVer.get(w) and
         blobPresent.get(workerTargetVer.get(w)))
    )

  // I4: Dead-PID Lease Reclamation —
  //     Immediately after a full GC lease scan, zero on-disk lease files belong to dead PIDs.
  val inv_DeadPidLeasesReclaimed: bool =
    gcSweptAllDeadLeases implies
      diskLeases.keys().forall(pid => alivePids(workerPid).contains(pid))

  // I5: Crash-Safe Cooperative Lock Ownership —
  //     The cooperative lock is never held by a dead (`SIGKILL`'d) OS process.
  val inv_LockHolderAlive: bool =
    (lockHolderPid == 0) or alivePids(workerPid).contains(lockHolderPid)

  // I6: Causal Outcome Receipt Completeness —
  //     Every worker that has completed at least one build records an explicit causal outcome.
  val inv_CausalReceiptRecorded: bool =
    WORKERS.forall(w =>
      (workerCompletedVer.get(w) > 0) implies
        Set("hit", "miss-cold", "miss-changed", "healed", "refresh-clean", "refresh-repaired")
          .contains(workerLastOutcome.get(w))
    )

  val inv_AllSafe: bool = all {
    inv_ProjectionIntegrity,
    inv_FailOpenNoCacheAbort,
    inv_OsLeasePreventsGcSweep,
    inv_DeadPidLeasesReclaimed,
    inv_LockHolderAlive,
    inv_CausalReceiptRecorded,
  }

  // ==================== GENUINE PROTOCOL MUTANTS (OMITTING ONE SAFEGUARD EACH) ====================

  // Mutant 1: Cross-process GC checks only its OWN process-local lease table (ignoring diskLeases)
  //           -> genuinely deletes a blob being materialized by another live OS process!
  action buggyGcIgnoresOsLeases(gcWorker: int, v: int): bool = all {
    workerPid.get(gcWorker) > 0,
    workerLocalLeaseVer.get(gcWorker) != v,
    blobPresent.get(v) or manPresent.get(v),
    blobPresent' = blobPresent.set(v, false),
    blobContent' = blobContent.set(v, 0),
    manPresent' = manPresent.set(v, false),
    manTargetVal' = manTargetVal.set(v, 0),
    diskLeases' = diskLeases,
    gcSweptAllDeadLeases' = false,
    workerPid' = workerPid,
    nextPid' = nextPid,
    workerPhase' = workerPhase,
    workerTargetVer' = workerTargetVer,
    workerCompletedVer' = workerCompletedVer,
    workerProjectedVal' = workerProjectedVal,
    workerLastOutcome' = workerLastOutcome,
    workerLocalLeaseVer' = workerLocalLeaseVer,
    lockHolderPid' = lockHolderPid,
  }

  // Mutant 2: Fail-Closed lookup aborts build into `"cache_error"` on corrupt/missing blob.
  action buggyLookupFailClosed(w: int): bool = all {
    workerPid.get(w) > 0,
    workerPhase.get(w) == "lookup",
    lockHolderPid == workerPid.get(w),
    val pid = workerPid.get(w)
    val v = workerTargetVer.get(w)
    all {
      manPresent.get(v),
      not(blobPresent.get(v)) or blobContent.get(v) != v,
      workerPhase' = workerPhase.set(w, "cache_error"),
      lockHolderPid' = 0,
      workerLocalLeaseVer' = workerLocalLeaseVer.set(w, 0),
      diskLeases' = diskLeases.keys().exclude(Set(pid)).mapBy(k => diskLeases.get(k)),
      workerPid' = workerPid,
      nextPid' = nextPid,
      workerTargetVer' = workerTargetVer,
      workerCompletedVer' = workerCompletedVer,
      workerProjectedVal' = workerProjectedVal,
      workerLastOutcome' = workerLastOutcome,
      blobPresent' = blobPresent,
      blobContent' = blobContent,
      manPresent' = manPresent,
      manTargetVal' = manTargetVal,
      gcSweptAllDeadLeases' = false,
    }
  }

  // Mutant 3: GC sweeps without probing `kill(pid, 0)` on stale on-disk lease files.
  action buggyGcSkipsDeadPidProbe(v: int): bool = all {
    val pinned = diskLeases.keys().exists(pid => diskLeases.get(pid) == v)
    val doSweep = not(pinned) and (blobPresent.get(v) or manPresent.get(v))
    all {
      diskLeases' = diskLeases,
      gcSweptAllDeadLeases' = true,
      blobPresent' = if (doSweep) blobPresent.set(v, false) else blobPresent,
      blobContent' = if (doSweep) blobContent.set(v, 0) else blobContent,
      manPresent' = if (doSweep) manPresent.set(v, false) else manPresent,
      manTargetVal' = if (doSweep) manTargetVal.set(v, 0) else manTargetVal,
      workerPid' = workerPid,
      nextPid' = nextPid,
      workerPhase' = workerPhase,
      workerTargetVer' = workerTargetVer,
      workerCompletedVer' = workerCompletedVer,
      workerProjectedVal' = workerProjectedVal,
      workerLastOutcome' = workerLastOutcome,
      workerLocalLeaseVer' = workerLocalLeaseVer,
      lockHolderPid' = lockHolderPid,
    }
  }

  // Mutant 4: Materialization skips SHA-256 verification before atomic rename -> projects corrupt bytes!
  action buggyMaterializeSkipsDigestCheck(w: int): bool = all {
    workerPid.get(w) > 0,
    workerPhase.get(w) == "materializing",
    lockHolderPid == workerPid.get(w),
    val pid = workerPid.get(w)
    val v = workerTargetVer.get(w)
    all {
      blobPresent.get(v),
      workerPhase' = workerPhase.set(w, "idle"),
      workerTargetVer' = workerTargetVer.set(w, 0),
      workerCompletedVer' = workerCompletedVer.set(w, v),
      workerProjectedVal' = workerProjectedVal.set(w, blobContent.get(v)),
      workerLastOutcome' = workerLastOutcome.set(w, "hit"),
      workerLocalLeaseVer' = workerLocalLeaseVer.set(w, 0),
      lockHolderPid' = 0,
      diskLeases' = diskLeases.keys().exclude(Set(pid)).mapBy(k => diskLeases.get(k)),
      workerPid' = workerPid,
      nextPid' = nextPid,
      blobPresent' = blobPresent,
      blobContent' = blobContent,
      manPresent' = manPresent,
      manTargetVal' = manTargetVal,
      gcSweptAllDeadLeases' = false,
    }
  }

  // Mutant 5: Zero-timeout fail-fast lock aborts contending worker into `"cache_error"`.
  action buggyZeroTimeoutLockFailFast(w: int, v: int): bool = all {
    workerPid.get(w) > 0,
    workerPhase.get(w) == "idle",
    lockHolderPid != 0,
    workerPhase' = workerPhase.set(w, "cache_error"),
    workerPid' = workerPid,
    nextPid' = nextPid,
    workerTargetVer' = workerTargetVer,
    workerCompletedVer' = workerCompletedVer,
    workerProjectedVal' = workerProjectedVal,
    workerLastOutcome' = workerLastOutcome,
    workerLocalLeaseVer' = workerLocalLeaseVer,
    lockHolderPid' = lockHolderPid,
    blobPresent' = blobPresent,
    blobContent' = blobContent,
    manPresent' = manPresent,
    manTargetVal' = manTargetVal,
    diskLeases' = diskLeases,
    gcSweptAllDeadLeases' = false,
  }

  action stepNegGcIgnoresOsLeases = any {
    step,
    nondet gcW = oneOf(WORKERS)
    nondet v = oneOf(VERS)
    buggyGcIgnoresOsLeases(gcW, v),
  }

  action stepNegLookupFailClosed = any {
    step,
    nondet w = oneOf(WORKERS)
    buggyLookupFailClosed(w),
  }

  action stepNegGcSkipsDeadPidProbe = any {
    step,
    nondet v = oneOf(VERS)
    buggyGcSkipsDeadPidProbe(v),
  }

  action stepNegMaterializeSkipsDigestCheck = any {
    step,
    nondet w = oneOf(WORKERS)
    buggyMaterializeSkipsDigestCheck(w),
  }

  action stepNegZeroTimeoutLockFailFast = any {
    step,
    nondet w = oneOf(WORKERS)
    nondet v = oneOf(VERS)
    buggyZeroTimeoutLockFailFast(w, v),
  }
}

// High-volume 5-Worker / 12-Version / 24-PID instance for Rust trace exploration
module cas_process_lease_and_recovery {
  import cas_process_lease_and_recovery_proto(
    NUM_WORKERS = 5,
    NUM_VERS = 12,
    MAX_PID = 24
  ).*
}

// Compact 3-Worker / 3-Version / 6-PID instance for exhaustive Z3/Apalache symbolic verification
module cas_process_lease_and_recovery_z3 {
  import cas_process_lease_and_recovery_proto(
    NUM_WORKERS = 3,
    NUM_VERS = 3,
    MAX_PID = 6
  ).*
}
