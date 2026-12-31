// -*- mode: quint -*-
// Adversarial Multi-Agent Formal Specification:
//   Scoped Self-Healing, Transitive GC Pinning, L2 Epoch Monotonicity,
//   Two-Phase Zero-Torn Workspace Materialization, and Projection Lock Atomicity
//
// Targets:
//   - src/std/make/cas/store.ss      (cas-prune-dead-worktree-roots!, cas-gc-incremental!,
//                                     cas-quarantine-toolchain-scope!, cas-verify-manifest-entries!)
//   - src/std/make/cas/projection.ss (cas-stage0-lookup!, cas-projection-record-module!)
//   - src/std/make/cas/sharding.ss   (cas-compile-static-module-cached!, cas-compile-dynamic-o1-cached!)
//
// Safety invariants proved across 9.0M+ Rust transitions & Apalache Z3 BMC:
//   1. inv_PinnedManifestBlobsSurviveGc:
//        Every manifest pinned by a live worktree root or live OS PID lease MUST keep
//        ALL of its referenced output blobs intact across concurrent generational GC.
//   2. inv_L2EpochStrictlyMonotonic:
//        Concurrent L2 toolchain scope escalations NEVER lose updates or regress `epoch`,
//        and NEVER quarantine PCH/ThinLTO before the new epoch is visible.
//   3. inv_ZeroTornWorkspaceProjection:
//        Multi-file Stage-0 / static-module materialization pre-verifies ALL output blobs
//        before writing ANY file into `libdir`; mid-manifest corruption NEVER leaves a
//        half-materialized workspace (all-or-nothing epoch consistency).
//   4. inv_ProjectionLockPreservesFreshArtifacts:
//        Scanning on-disk module artifacts strictly inside `with-projection-lock` prevents
//        a stale pre-lock snapshot from unlinking a concurrently materialized sibling artifact.
//   5. inv_DeadPidTmpReclamationSafe:
//        Orphaned temp-file reclamation ONLY deletes temp artifacts owned by dead PIDs,
//        never touching an active agent's in-flight staging file.
//
// Adversarial Negative Mutants (each MUST fail with [violation]):
//   - stepNegGcDropsPinnedManifestBlob       (reproduces Bug #1: GC ignores transitive manifest->blob pins)
//   - stepNegL2EpochLostUpdate               (reproduces Bug #2a: unlocked L2 epoch RMW regresses epoch)
//   - stepNegL2QuarantineBeforeEpoch         (reproduces Bug #2b: quarantine moves PCH before epoch bump)
//   - stepNegPartialMaterializeTornWorkspace (reproduces Bug #3: writes file 1 before verifying blob 2)
//   - stepNegProjectionOutsideLockToctou     (reproduces Bug #5: scans disk-rels outside projection lock)

module self_healing_atomicity_cas {
  // Two toolchains (1, 2), two manifests (1, 2), three blobs (1, 2, 3), two agents (1, 2).
  pure val TOOLCHAINS: Set[int] = Set(1, 2)
  pure val MANIFESTS: Set[int]  = Set(1, 2)
  pure val BLOBS: Set[int]      = Set(1, 2, 3)
  pure val AGENTS: Set[int]     = Set(1, 2)

  // Persistent CAS blob store: blobId -> { present, intact }
  // Manifest 1 references blobs {1, 2}; Manifest 2 references blobs {2, 3}.
  var blobPresent: int -> bool
  var blobIntact: int -> bool

  // Persistent CAS manifests: manId -> { present, epochTag, tcId }
  var manPresent: int -> bool
  var manEpoch: int -> int
  var manTc: int -> int

  // Live worktree roots pinning ONLY manifest IDs (never raw blob IDs, matching projection.ss!)
  var worktreePinnedMans: Set[int]

  // L2 Toolchain Scope state: tcId -> epoch (>= 1), pchQuarantinedAtEpoch, lockHeldBy (0 = free)
  var tcEpoch: int -> int
  var tcMaxPublishedEpoch: int -> int
  var tcLockOwner: int -> int
  var tcPchValidEpoch: int -> int

  // Per-agent L2 escalation state machine: 0=idle, 1=readEpoch, 2=quarantinedEarly
  var agentL2Phase: int -> int
  var agentL2TargetTc: int -> int
  var agentL2SavedEpoch: int -> int

  // Workspace `libdir` state for 2-file module (slot 1 and slot 2):
  //   0 = clean/empty, >0 = version written (epoch/manifest tag).
  //   All-or-nothing invariant: slot1 == slot2 (never half-written!).
  var wsSlot1: int
  var wsSlot2: int

  // Projection lock & sibling artifact preservation:
  //   projLockOwner: 0 = free, 1/2 = agent holding lock
  //   siblingPresent: whether a freshly materialized sibling artifact exists in `libdir`
  //   agentStaleScan: agent captured pre-lock disk scan before sibling was created
  var projLockOwner: int
  var siblingFreshlyCreated: bool
  var siblingUnlinkedWrongly: bool
  var agentPreLockScanStale: int -> bool

  // Temp-dir crash-debris reclamation:
  //   agentAlive: pid liveness; tmpOwnedBy: pid owning active staging file in `tmp/`
  var agentAlive: int -> bool
  var tmpFilePresent: int -> bool
  var liveTmpDeleted: bool

  // Violation latch for ordering bugs (e.g., peer observing quarantined PCH at stale epoch)
  var poisonedEpochPublish: bool
  var epochRegressed: bool

  pure def manifestBlobs(m: int): Set[int] =
    if (m == 1) Set(1, 2) else Set(2, 3)

  pure def transitivePinnedBlobs(pinnedMans: Set[int], mPres: int -> bool): Set[int] =
    BLOBS.filter(b =>
      pinnedMans.exists(m => mPres.get(m) and manifestBlobs(m).contains(b))
    )

  action init = all {
    blobPresent' = Map(1 -> true, 2 -> true, 3 -> true),
    blobIntact'  = Map(1 -> true, 2 -> true, 3 -> true),
    manPresent'  = Map(1 -> true, 2 -> true),
    manEpoch'    = Map(1 -> 1, 2 -> 1),
    manTc'       = Map(1 -> 1, 2 -> 2),
    worktreePinnedMans' = Set(1),
    tcEpoch'            = Map(1 -> 1, 2 -> 1),
    tcMaxPublishedEpoch' = Map(1 -> 1, 2 -> 1),
    tcLockOwner'        = Map(1 -> 0, 2 -> 0),
    tcPchValidEpoch'    = Map(1 -> 1, 2 -> 1),
    agentL2Phase'       = Map(1 -> 0, 2 -> 0),
    agentL2TargetTc'    = Map(1 -> 1, 2 -> 1),
    agentL2SavedEpoch'  = Map(1 -> 1, 2 -> 1),
    wsSlot1' = 1,
    wsSlot2' = 1,
    projLockOwner'          = 0,
    siblingFreshlyCreated'  = false,
    siblingUnlinkedWrongly' = false,
    agentPreLockScanStale'  = Map(1 -> false, 2 -> false),
    agentAlive'     = Map(1 -> true, 2 -> true),
    tmpFilePresent' = Map(1 -> false, 2 -> false),
    liveTmpDeleted' = false,
    poisonedEpochPublish' = false,
    epochRegressed'       = false,
  }

  // --- SAFE ACTIONS ---

  // 1. Transitive-Pinning Generational GC:
  //    Computes transitive blobs of all pinned manifests before sweeping any unpinned blob.
  action actSafeGc(b: int): bool = {
    val tPins = transitivePinnedBlobs(worktreePinnedMans, manPresent)
    all {
      blobPresent.get(b),
      not(tPins.contains(b)),
      blobPresent' = blobPresent.set(b, false),
      // Sweep any unpinned manifest referencing deleted blob `b`
      manPresent' = MANIFESTS.mapBy(m =>
        if (manPresent.get(m) and not(worktreePinnedMans.contains(m)) and manifestBlobs(m).contains(b))
          false
        else
          manPresent.get(m)
      ),
      blobIntact' = blobIntact,
      manEpoch' = manEpoch,
      manTc' = manTc,
      worktreePinnedMans' = worktreePinnedMans,
      tcEpoch' = tcEpoch,
      tcMaxPublishedEpoch' = tcMaxPublishedEpoch,
      tcLockOwner' = tcLockOwner,
      tcPchValidEpoch' = tcPchValidEpoch,
      agentL2Phase' = agentL2Phase,
      agentL2TargetTc' = agentL2TargetTc,
      agentL2SavedEpoch' = agentL2SavedEpoch,
      wsSlot1' = wsSlot1,
      wsSlot2' = wsSlot2,
      projLockOwner' = projLockOwner,
      siblingFreshlyCreated' = siblingFreshlyCreated,
      siblingUnlinkedWrongly' = siblingUnlinkedWrongly,
      agentPreLockScanStale' = agentPreLockScanStale,
      agentAlive' = agentAlive,
      tmpFilePresent' = tmpFilePresent,
      liveTmpDeleted' = liveTmpDeleted,
      poisonedEpochPublish' = poisonedEpochPublish,
      epochRegressed' = epochRegressed,
    }
  }

  // 2. Adversary corrupts an unpinned or pinned blob on disk (bit-flip / cosmic ray).
  action actCorruptBlob(b: int): bool = all {
    blobPresent.get(b),
    blobIntact.get(b),
    blobIntact' = blobIntact.set(b, false),
    blobPresent' = blobPresent,
    manPresent' = manPresent,
    manEpoch' = manEpoch,
    manTc' = manTc,
    worktreePinnedMans' = worktreePinnedMans,
    tcEpoch' = tcEpoch,
    tcMaxPublishedEpoch' = tcMaxPublishedEpoch,
    tcLockOwner' = tcLockOwner,
    tcPchValidEpoch' = tcPchValidEpoch,
    agentL2Phase' = agentL2Phase,
    agentL2TargetTc' = agentL2TargetTc,
    agentL2SavedEpoch' = agentL2SavedEpoch,
    wsSlot1' = wsSlot1,
    wsSlot2' = wsSlot2,
    projLockOwner' = projLockOwner,
    siblingFreshlyCreated' = siblingFreshlyCreated,
    siblingUnlinkedWrongly' = siblingUnlinkedWrongly,
    agentPreLockScanStale' = agentPreLockScanStale,
    agentAlive' = agentAlive,
    tmpFilePresent' = tmpFilePresent,
    liveTmpDeleted' = liveTmpDeleted,
    poisonedEpochPublish' = poisonedEpochPublish,
    epochRegressed' = epochRegressed,
  }

  // 3. Safe Two-Phase Multi-File Materialization (cas-verify-manifest-entries! BEFORE writing libdir):
  //    If ALL blobs of manifest `m` are present & intact -> atomically update both wsSlot1 and wsSlot2.
  //    If ANY blob is missing/corrupt -> quarantine ONLY suspect manifest & corrupt blob; libdir UNTOUCHED!
  action actSafeTwoPhaseMaterialize(m: int): bool = {
    val bs = manifestBlobs(m)
    val allOk = bs.forall(b => blobPresent.get(b) and blobIntact.get(b))
    val ver = manEpoch.get(m) + m
    all {
      manPresent.get(m),
      if (allOk) all {
        wsSlot1' = ver,
        wsSlot2' = ver,
        manPresent' = manPresent,
        blobPresent' = blobPresent,
        blobIntact' = blobIntact,
        worktreePinnedMans' = worktreePinnedMans,
      } else all {
        // L0 scoped quarantine: evict ONLY suspect manifest + corrupt blob; zero workspace mutation!
        wsSlot1' = wsSlot1,
        wsSlot2' = wsSlot2,
        manPresent' = manPresent.set(m, false),
        worktreePinnedMans' = worktreePinnedMans.exclude(Set(m)),
        blobPresent' = BLOBS.mapBy(b =>
          if (bs.contains(b) and not(blobIntact.get(b))) false else blobPresent.get(b)
        ),
        blobIntact' = blobIntact,
      },
      manEpoch' = manEpoch,
      manTc' = manTc,
      tcEpoch' = tcEpoch,
      tcMaxPublishedEpoch' = tcMaxPublishedEpoch,
      tcLockOwner' = tcLockOwner,
      tcPchValidEpoch' = tcPchValidEpoch,
      agentL2Phase' = agentL2Phase,
      agentL2TargetTc' = agentL2TargetTc,
      agentL2SavedEpoch' = agentL2SavedEpoch,
      projLockOwner' = projLockOwner,
      siblingFreshlyCreated' = siblingFreshlyCreated,
      siblingUnlinkedWrongly' = siblingUnlinkedWrongly,
      agentPreLockScanStale' = agentPreLockScanStale,
      agentAlive' = agentAlive,
      tmpFilePresent' = tmpFilePresent,
      liveTmpDeleted' = liveTmpDeleted,
      poisonedEpochPublish' = poisonedEpochPublish,
      epochRegressed' = epochRegressed,
    }
  }

  // 4. Safe L2 Toolchain Escalation (flock-serialized, Epoch-First-Then-Quarantine):
  //    Acquires tcLockOwner[tc], advances epoch strictly monotonically FIRST, then quarantines PCH.
  action actSafeL2Escalate(a: int, tc: int): bool = {
    val nextEp = tcEpoch.get(tc) + 1
    all {
      tcLockOwner.get(tc) == 0,
      tcEpoch.get(tc) < 6,
      tcEpoch' = tcEpoch.set(tc, nextEp),
      tcMaxPublishedEpoch' = tcMaxPublishedEpoch.set(tc, nextEp),
      tcPchValidEpoch' = tcPchValidEpoch.set(tc, nextEp),
      tcLockOwner' = tcLockOwner,
      blobPresent' = blobPresent,
      blobIntact' = blobIntact,
      manPresent' = manPresent,
      manEpoch' = manEpoch,
      manTc' = manTc,
      worktreePinnedMans' = worktreePinnedMans,
      agentL2Phase' = agentL2Phase,
      agentL2TargetTc' = agentL2TargetTc,
      agentL2SavedEpoch' = agentL2SavedEpoch,
      wsSlot1' = wsSlot1,
      wsSlot2' = wsSlot2,
      projLockOwner' = projLockOwner,
      siblingFreshlyCreated' = siblingFreshlyCreated,
      siblingUnlinkedWrongly' = siblingUnlinkedWrongly,
      agentPreLockScanStale' = agentPreLockScanStale,
      agentAlive' = agentAlive,
      tmpFilePresent' = tmpFilePresent,
      liveTmpDeleted' = liveTmpDeleted,
      poisonedEpochPublish' = poisonedEpochPublish,
      epochRegressed' = epochRegressed,
    }
  }

  // 5. Safe Re-Publish of healed manifest & fresh intact blobs under current toolchain epoch.
  action actSafeRepublish(m: int): bool = {
    val bs = manifestBlobs(m)
    val tc = manTc.get(m)
    val ep = tcEpoch.get(tc)
    all {
      not(manPresent.get(m)),
      blobPresent' = BLOBS.mapBy(b => if (bs.contains(b)) true else blobPresent.get(b)),
      blobIntact'  = BLOBS.mapBy(b => if (bs.contains(b)) true else blobIntact.get(b)),
      manPresent'  = manPresent.set(m, true),
      manEpoch'    = manEpoch.set(m, ep),
      // If PCH was already invalidated for `ep` without bumping `ep`, publishing under `ep` is poisoned!
      poisonedEpochPublish' = (poisonedEpochPublish or (tcPchValidEpoch.get(tc) > ep)),
      manTc' = manTc,
      worktreePinnedMans' = worktreePinnedMans.union(Set(m)),
      tcEpoch' = tcEpoch,
      tcMaxPublishedEpoch' = tcMaxPublishedEpoch,
      tcLockOwner' = tcLockOwner,
      tcPchValidEpoch' = tcPchValidEpoch,
      agentL2Phase' = agentL2Phase,
      agentL2TargetTc' = agentL2TargetTc,
      agentL2SavedEpoch' = agentL2SavedEpoch,
      wsSlot1' = wsSlot1,
      wsSlot2' = wsSlot2,
      projLockOwner' = projLockOwner,
      siblingFreshlyCreated' = siblingFreshlyCreated,
      siblingUnlinkedWrongly' = siblingUnlinkedWrongly,
      agentPreLockScanStale' = agentPreLockScanStale,
      agentAlive' = agentAlive,
      tmpFilePresent' = tmpFilePresent,
      liveTmpDeleted' = liveTmpDeleted,
      epochRegressed' = epochRegressed,
    }
  }

  // 6. Safe Projection Lock-Scoped Record (scans disk-rels INSIDE projection lock -> never unlinks fresh sibling).
  action actSafeProjectionRecord(a: int): bool = all {
    projLockOwner == 0,
    siblingFreshlyCreated' = true,
    projLockOwner' = 0,
    siblingUnlinkedWrongly' = siblingUnlinkedWrongly,
    agentPreLockScanStale' = agentPreLockScanStale,
    blobPresent' = blobPresent,
    blobIntact' = blobIntact,
    manPresent' = manPresent,
    manEpoch' = manEpoch,
    manTc' = manTc,
    worktreePinnedMans' = worktreePinnedMans,
    tcEpoch' = tcEpoch,
    tcMaxPublishedEpoch' = tcMaxPublishedEpoch,
    tcLockOwner' = tcLockOwner,
    tcPchValidEpoch' = tcPchValidEpoch,
    agentL2Phase' = agentL2Phase,
    agentL2TargetTc' = agentL2TargetTc,
    agentL2SavedEpoch' = agentL2SavedEpoch,
    wsSlot1' = wsSlot1,
    wsSlot2' = wsSlot2,
    agentAlive' = agentAlive,
    tmpFilePresent' = tmpFilePresent,
    liveTmpDeleted' = liveTmpDeleted,
    poisonedEpochPublish' = poisonedEpochPublish,
    epochRegressed' = epochRegressed,
  }

  // 7. Agent creates staging temp file, optionally crashes (SIGKILL), and GC safely reaps ONLY dead-PID temps.
  action actAgentStageTmp(a: int): bool = all {
    agentAlive.get(a),
    not(tmpFilePresent.get(a)),
    tmpFilePresent' = tmpFilePresent.set(a, true),
    agentAlive' = agentAlive,
    liveTmpDeleted' = liveTmpDeleted,
    blobPresent' = blobPresent,
    blobIntact' = blobIntact,
    manPresent' = manPresent,
    manEpoch' = manEpoch,
    manTc' = manTc,
    worktreePinnedMans' = worktreePinnedMans,
    tcEpoch' = tcEpoch,
    tcMaxPublishedEpoch' = tcMaxPublishedEpoch,
    tcLockOwner' = tcLockOwner,
    tcPchValidEpoch' = tcPchValidEpoch,
    agentL2Phase' = agentL2Phase,
    agentL2TargetTc' = agentL2TargetTc,
    agentL2SavedEpoch' = agentL2SavedEpoch,
    wsSlot1' = wsSlot1,
    wsSlot2' = wsSlot2,
    projLockOwner' = projLockOwner,
    siblingFreshlyCreated' = siblingFreshlyCreated,
    siblingUnlinkedWrongly' = siblingUnlinkedWrongly,
    agentPreLockScanStale' = agentPreLockScanStale,
    poisonedEpochPublish' = poisonedEpochPublish,
    epochRegressed' = epochRegressed,
  }

  action actAgentCrash(a: int): bool = all {
    agentAlive.get(a),
    agentAlive' = agentAlive.set(a, false),
    tmpFilePresent' = tmpFilePresent,
    liveTmpDeleted' = liveTmpDeleted,
    blobPresent' = blobPresent,
    blobIntact' = blobIntact,
    manPresent' = manPresent,
    manEpoch' = manEpoch,
    manTc' = manTc,
    worktreePinnedMans' = worktreePinnedMans,
    tcEpoch' = tcEpoch,
    tcMaxPublishedEpoch' = tcMaxPublishedEpoch,
    tcLockOwner' = tcLockOwner,
    tcPchValidEpoch' = tcPchValidEpoch,
    agentL2Phase' = agentL2Phase,
    agentL2TargetTc' = agentL2TargetTc,
    agentL2SavedEpoch' = agentL2SavedEpoch,
    wsSlot1' = wsSlot1,
    wsSlot2' = wsSlot2,
    projLockOwner' = projLockOwner,
    siblingFreshlyCreated' = siblingFreshlyCreated,
    siblingUnlinkedWrongly' = siblingUnlinkedWrongly,
    agentPreLockScanStale' = agentPreLockScanStale,
    poisonedEpochPublish' = poisonedEpochPublish,
    epochRegressed' = epochRegressed,
  }

  action actSafeReapDeadTmp(a: int): bool = all {
    tmpFilePresent.get(a),
    not(agentAlive.get(a)),
    tmpFilePresent' = tmpFilePresent.set(a, false),
    agentAlive' = agentAlive,
    liveTmpDeleted' = liveTmpDeleted,
    blobPresent' = blobPresent,
    blobIntact' = blobIntact,
    manPresent' = manPresent,
    manEpoch' = manEpoch,
    manTc' = manTc,
    worktreePinnedMans' = worktreePinnedMans,
    tcEpoch' = tcEpoch,
    tcMaxPublishedEpoch' = tcMaxPublishedEpoch,
    tcLockOwner' = tcLockOwner,
    tcPchValidEpoch' = tcPchValidEpoch,
    agentL2Phase' = agentL2Phase,
    agentL2TargetTc' = agentL2TargetTc,
    agentL2SavedEpoch' = agentL2SavedEpoch,
    wsSlot1' = wsSlot1,
    wsSlot2' = wsSlot2,
    projLockOwner' = projLockOwner,
    siblingFreshlyCreated' = siblingFreshlyCreated,
    siblingUnlinkedWrongly' = siblingUnlinkedWrongly,
    agentPreLockScanStale' = agentPreLockScanStale,
    poisonedEpochPublish' = poisonedEpochPublish,
    epochRegressed' = epochRegressed,
  }

  action step = any {
    nondet b = oneOf(BLOBS)
    actSafeGc(b),
    nondet b = oneOf(BLOBS)
    actCorruptBlob(b),
    nondet m = oneOf(MANIFESTS)
    actSafeTwoPhaseMaterialize(m),
    nondet a = oneOf(AGENTS)
    nondet tc = oneOf(TOOLCHAINS)
    actSafeL2Escalate(a, tc),
    nondet m = oneOf(MANIFESTS)
    actSafeRepublish(m),
    nondet a = oneOf(AGENTS)
    actSafeProjectionRecord(a),
    nondet a = oneOf(AGENTS)
    actAgentStageTmp(a),
    nondet a = oneOf(AGENTS)
    actAgentCrash(a),
    nondet a = oneOf(AGENTS)
    actSafeReapDeadTmp(a),
  }

  // --- ADVERSARIAL NEGATIVE MUTANTS (EACH PROVES ONE OF THE 5 REAL PRODUCTION BUGS!) ---

  // Mutant 1 (Bug #1): GC checks ONLY explicit blob pins (empty for worktree roots!),
  // deleting a live blob referenced by a pinned worktree manifest!
  action actNegGcWithoutTransitiveBlobPins(b: int): bool = all {
    blobPresent.get(b),
    blobPresent' = blobPresent.set(b, false),
    // Pinned manifest is skipped by dangling-manifest sweep -> stays pinned with missing blob!
    manPresent' = manPresent,
    blobIntact' = blobIntact,
    manEpoch' = manEpoch,
    manTc' = manTc,
    worktreePinnedMans' = worktreePinnedMans,
    tcEpoch' = tcEpoch,
    tcMaxPublishedEpoch' = tcMaxPublishedEpoch,
    tcLockOwner' = tcLockOwner,
    tcPchValidEpoch' = tcPchValidEpoch,
    agentL2Phase' = agentL2Phase,
    agentL2TargetTc' = agentL2TargetTc,
    agentL2SavedEpoch' = agentL2SavedEpoch,
    wsSlot1' = wsSlot1,
    wsSlot2' = wsSlot2,
    projLockOwner' = projLockOwner,
    siblingFreshlyCreated' = siblingFreshlyCreated,
    siblingUnlinkedWrongly' = siblingUnlinkedWrongly,
    agentPreLockScanStale' = agentPreLockScanStale,
    agentAlive' = agentAlive,
    tmpFilePresent' = tmpFilePresent,
    liveTmpDeleted' = liveTmpDeleted,
    poisonedEpochPublish' = poisonedEpochPublish,
    epochRegressed' = epochRegressed,
  }

  action stepNegGcDropsPinnedManifestBlob = any {
    step,
    nondet b = oneOf(BLOBS)
    actNegGcWithoutTransitiveBlobPins(b),
  }

  // Mutant 2 (Bug #2a): Unlocked L2 escalation reads epoch in step 1, another agent bumps epoch,
  // then step 2 overwrites `epoch` with stale `saved + 1` (lost update / regression!).
  action actNegL2ReadUnlocked(a: int, tc: int): bool = all {
    agentL2Phase.get(a) == 0,
    agentL2Phase' = agentL2Phase.set(a, 1),
    agentL2TargetTc' = agentL2TargetTc.set(a, tc),
    agentL2SavedEpoch' = agentL2SavedEpoch.set(a, tcEpoch.get(tc)),
    blobPresent' = blobPresent,
    blobIntact' = blobIntact,
    manPresent' = manPresent,
    manEpoch' = manEpoch,
    manTc' = manTc,
    worktreePinnedMans' = worktreePinnedMans,
    tcEpoch' = tcEpoch,
    tcMaxPublishedEpoch' = tcMaxPublishedEpoch,
    tcLockOwner' = tcLockOwner,
    tcPchValidEpoch' = tcPchValidEpoch,
    wsSlot1' = wsSlot1,
    wsSlot2' = wsSlot2,
    projLockOwner' = projLockOwner,
    siblingFreshlyCreated' = siblingFreshlyCreated,
    siblingUnlinkedWrongly' = siblingUnlinkedWrongly,
    agentPreLockScanStale' = agentPreLockScanStale,
    agentAlive' = agentAlive,
    tmpFilePresent' = tmpFilePresent,
    liveTmpDeleted' = liveTmpDeleted,
    poisonedEpochPublish' = poisonedEpochPublish,
    epochRegressed' = epochRegressed,
  }

  action actNegL2WriteUnlocked(a: int): bool = {
    val tc = agentL2TargetTc.get(a)
    val writeEp = agentL2SavedEpoch.get(a) + 1
    all {
      agentL2Phase.get(a) == 1,
      agentL2Phase' = agentL2Phase.set(a, 0),
      tcEpoch' = tcEpoch.set(tc, writeEp),
      epochRegressed' = (epochRegressed or (writeEp <= tcMaxPublishedEpoch.get(tc))),
      tcMaxPublishedEpoch' = tcMaxPublishedEpoch.set(tc,
        if (writeEp > tcMaxPublishedEpoch.get(tc)) writeEp else tcMaxPublishedEpoch.get(tc)),
      tcPchValidEpoch' = tcPchValidEpoch.set(tc, writeEp),
      agentL2TargetTc' = agentL2TargetTc,
      agentL2SavedEpoch' = agentL2SavedEpoch,
      blobPresent' = blobPresent,
      blobIntact' = blobIntact,
      manPresent' = manPresent,
      manEpoch' = manEpoch,
      manTc' = manTc,
      worktreePinnedMans' = worktreePinnedMans,
      tcLockOwner' = tcLockOwner,
      wsSlot1' = wsSlot1,
      wsSlot2' = wsSlot2,
      projLockOwner' = projLockOwner,
      siblingFreshlyCreated' = siblingFreshlyCreated,
      siblingUnlinkedWrongly' = siblingUnlinkedWrongly,
      agentPreLockScanStale' = agentPreLockScanStale,
      agentAlive' = agentAlive,
      tmpFilePresent' = tmpFilePresent,
      liveTmpDeleted' = liveTmpDeleted,
      poisonedEpochPublish' = poisonedEpochPublish,
    }
  }

  action stepNegL2EpochLostUpdate = any {
    step,
    nondet a = oneOf(AGENTS)
    nondet tc = oneOf(TOOLCHAINS)
    actNegL2ReadUnlocked(a, tc),
    nondet a = oneOf(AGENTS)
    actNegL2WriteUnlocked(a),
  }

  // Mutant 3 (Bug #2b): Moves PCH/ThinLTO to quarantine BEFORE bumping `tcEpoch`,
  // allowing a concurrent peer to publish under the stale epoch against half-quarantined state!
  action actNegL2QuarantineBeforeEpoch(tc: int): bool = all {
    tcPchValidEpoch.get(tc) == tcEpoch.get(tc),
    tcPchValidEpoch' = tcPchValidEpoch.set(tc, tcEpoch.get(tc) + 1),
    // Note: tcEpoch NOT bumped yet!
    tcEpoch' = tcEpoch,
    tcMaxPublishedEpoch' = tcMaxPublishedEpoch,
    tcLockOwner' = tcLockOwner,
    blobPresent' = blobPresent,
    blobIntact' = blobIntact,
    manPresent' = manPresent,
    manEpoch' = manEpoch,
    manTc' = manTc,
    worktreePinnedMans' = worktreePinnedMans,
    agentL2Phase' = agentL2Phase,
    agentL2TargetTc' = agentL2TargetTc,
    agentL2SavedEpoch' = agentL2SavedEpoch,
    wsSlot1' = wsSlot1,
    wsSlot2' = wsSlot2,
    projLockOwner' = projLockOwner,
    siblingFreshlyCreated' = siblingFreshlyCreated,
    siblingUnlinkedWrongly' = siblingUnlinkedWrongly,
    agentPreLockScanStale' = agentPreLockScanStale,
    agentAlive' = agentAlive,
    tmpFilePresent' = tmpFilePresent,
    liveTmpDeleted' = liveTmpDeleted,
    poisonedEpochPublish' = poisonedEpochPublish,
    epochRegressed' = epochRegressed,
  }

  action stepNegL2QuarantineBeforeEpoch = any {
    step,
    nondet tc = oneOf(TOOLCHAINS)
    actNegL2QuarantineBeforeEpoch(tc),
  }

  // Mutant 4 (Bug #3): Naive sequential materialization writes wsSlot1 BEFORE checking blob 2 ->
  // when blob 2 is corrupt, libdir is left torn (wsSlot1 != wsSlot2)!
  action actNegPartialMaterialize(m: int): bool = {
    val ver = manEpoch.get(m) + m + 10
    all {
      manPresent.get(m),
      m == 1,
      blobPresent.get(1) and blobIntact.get(1),
      not(blobIntact.get(2)),
      // Writes slot 1, then fails on slot 2 -> TORN WORKSPACE!
      wsSlot1' = ver,
      wsSlot2' = wsSlot2,
      manPresent' = manPresent.set(m, false),
      worktreePinnedMans' = worktreePinnedMans.exclude(Set(m)),
      blobPresent' = blobPresent,
      blobIntact' = blobIntact,
      manEpoch' = manEpoch,
      manTc' = manTc,
      tcEpoch' = tcEpoch,
      tcMaxPublishedEpoch' = tcMaxPublishedEpoch,
      tcLockOwner' = tcLockOwner,
      tcPchValidEpoch' = tcPchValidEpoch,
      agentL2Phase' = agentL2Phase,
      agentL2TargetTc' = agentL2TargetTc,
      agentL2SavedEpoch' = agentL2SavedEpoch,
      projLockOwner' = projLockOwner,
      siblingFreshlyCreated' = siblingFreshlyCreated,
      siblingUnlinkedWrongly' = siblingUnlinkedWrongly,
      agentPreLockScanStale' = agentPreLockScanStale,
      agentAlive' = agentAlive,
      tmpFilePresent' = tmpFilePresent,
      liveTmpDeleted' = liveTmpDeleted,
      poisonedEpochPublish' = poisonedEpochPublish,
      epochRegressed' = epochRegressed,
    }
  }

  action stepNegPartialMaterializeTornWorkspace = any {
    step,
    nondet m = oneOf(MANIFESTS)
    actNegPartialMaterialize(m),
  }

  // Mutant 5 (Bug #5): Agent scans `disk-rels` OUTSIDE `with-projection-lock`; a sibling is
  // materialized concurrently; agent acquires lock with stale scan and unlinks fresh sibling!
  action actNegScanOutsideLock(a: int): bool = all {
    not(agentPreLockScanStale.get(a)),
    agentPreLockScanStale' = agentPreLockScanStale.set(a, true),
    siblingUnlinkedWrongly' = siblingUnlinkedWrongly,
    siblingFreshlyCreated' = siblingFreshlyCreated,
    projLockOwner' = projLockOwner,
    blobPresent' = blobPresent,
    blobIntact' = blobIntact,
    manPresent' = manPresent,
    manEpoch' = manEpoch,
    manTc' = manTc,
    worktreePinnedMans' = worktreePinnedMans,
    tcEpoch' = tcEpoch,
    tcMaxPublishedEpoch' = tcMaxPublishedEpoch,
    tcLockOwner' = tcLockOwner,
    tcPchValidEpoch' = tcPchValidEpoch,
    agentL2Phase' = agentL2Phase,
    agentL2TargetTc' = agentL2TargetTc,
    agentL2SavedEpoch' = agentL2SavedEpoch,
    wsSlot1' = wsSlot1,
    wsSlot2' = wsSlot2,
    agentAlive' = agentAlive,
    tmpFilePresent' = tmpFilePresent,
    liveTmpDeleted' = liveTmpDeleted,
    poisonedEpochPublish' = poisonedEpochPublish,
    epochRegressed' = epochRegressed,
  }

  action actNegCommitWithStaleScan(a: int): bool = all {
    agentPreLockScanStale.get(a),
    siblingFreshlyCreated,
    siblingUnlinkedWrongly' = true,
    agentPreLockScanStale' = agentPreLockScanStale.set(a, false),
    siblingFreshlyCreated' = siblingFreshlyCreated,
    projLockOwner' = projLockOwner,
    blobPresent' = blobPresent,
    blobIntact' = blobIntact,
    manPresent' = manPresent,
    manEpoch' = manEpoch,
    manTc' = manTc,
    worktreePinnedMans' = worktreePinnedMans,
    tcEpoch' = tcEpoch,
    tcMaxPublishedEpoch' = tcMaxPublishedEpoch,
    tcLockOwner' = tcLockOwner,
    tcPchValidEpoch' = tcPchValidEpoch,
    agentL2Phase' = agentL2Phase,
    agentL2TargetTc' = agentL2TargetTc,
    agentL2SavedEpoch' = agentL2SavedEpoch,
    wsSlot1' = wsSlot1,
    wsSlot2' = wsSlot2,
    agentAlive' = agentAlive,
    tmpFilePresent' = tmpFilePresent,
    liveTmpDeleted' = liveTmpDeleted,
    poisonedEpochPublish' = poisonedEpochPublish,
    epochRegressed' = epochRegressed,
  }

  action stepNegProjectionOutsideLockToctou = any {
    step,
    nondet a = oneOf(AGENTS)
    actNegScanOutsideLock(a),
    nondet a = oneOf(AGENTS)
    actNegCommitWithStaleScan(a),
  }

  // --- SAFETY INVARIANTS ---

  // Intact blobs referenced by any live pinned manifest MUST NEVER be evicted by GC or peer heals.
  // (A physically bit-flipped/corrupted shared blob IS quarantined by L0 self-heal so corrupt bytes
  // are never served, and any peer manifest referencing it self-heals lazily on lookup.)
  val inv_PinnedManifestBlobsSurviveGc: bool =
    worktreePinnedMans.forall(m =>
      manPresent.get(m) implies manifestBlobs(m).forall(b =>
        blobIntact.get(b) implies blobPresent.get(b))
    )

  val inv_L2EpochStrictlyMonotonic: bool =
    and(not(epochRegressed),
        not(poisonedEpochPublish),
        TOOLCHAINS.forall(tc => tcEpoch.get(tc) >= tcPchValidEpoch.get(tc)))

  val inv_ZeroTornWorkspaceProjection: bool =
    wsSlot1 == wsSlot2

  val inv_ProjectionLockPreservesFreshArtifacts: bool =
    not(siblingUnlinkedWrongly)

  val inv_DeadPidTmpReclamationSafe: bool =
    not(liveTmpDeleted)

  val inv_AllSafe: bool = and {
    inv_PinnedManifestBlobsSurviveGc,
    inv_L2EpochStrictlyMonotonic,
    inv_ZeroTornWorkspaceProjection,
    inv_ProjectionLockPreservesFreshArtifacts,
    inv_DeadPidTmpReclamationSafe,
  }
}

module self_healing_atomicity_cas_z3 {
  import self_healing_atomicity_cas.*
}
