// Multi-Agent Quint Specification:
// Scoped Atomic Self-Healing (L0..L3 Blast-Radius Ladder),
// Crash-Safe Quarantine with Lease-Aware Grace Periods, and
// Semantic Early-Cutoff Containment for `:std/make/cas`.
//
// Models real on-disk CAS state across multiple toolchains (PCH/ThinLTO),
// a Provider -> Consumer + Independent Sibling module DAG, monotonic artifact
// generations, atomic quarantine directories (`quarantine/<epoch>/`), and
// live worker OS leases. Zero synthetic violation flags; every invariant is a
// pure state predicate over disk and process state.

module cas_scoped_recovery_proto {
  const NUM_TOOLCHAINS: int
  const NUM_WORKERS: int
  const MAX_GENS: int
  const GRACE_EPOCHS: int
  const L2_FAULT_THRESHOLD: int

  // Module topology:
  //   1 = Provider module
  //   2 = Consumer module (depends on Provider 1's semantic interface digest)
  //   3 = Independent sibling module
  pure val NUM_MODULES = 3
  pure val TOOLCHAINS = 1.to(NUM_TOOLCHAINS)
  pure val MODULES = 1.to(NUM_MODULES)
  pure val WORKERS = 1.to(NUM_WORKERS)
  pure val ENTRIES = 1.to(NUM_TOOLCHAINS * NUM_MODULES)
  pure val GENS = 1.to(MAX_GENS)

  pure def entryId(t: int, m: int): int = (t - 1) * NUM_MODULES + m
  pure def entryToolchain(e: int): int = ((e - 1) / NUM_MODULES) + 1
  pure def entryModule(e: int): int = ((e - 1) % NUM_MODULES) + 1

  // Source tree state (shared across toolchains)
  var srcImplVer: int -> int        // module -> implementation revision
  var srcIfaceVer: int -> int       // module -> semantic .ssi/.ssxi interface revision

  // Toolchain-scoped native caches (`toolchains/<abi-key>/{pch,thinlto,epoch}`)
  var tcCacheHealthy: int -> bool   // true iff PCH/GCH and ThinLTO cache are uncorrupted
  var tcFaultCount: int -> int      // consecutive distinct-module L0 faults on toolchain t
  var tcEpoch: int -> int           // monotonic toolchain generation (bumped ONLY on L2 heal of t)

  // Active CAS manifest table: entryId(t, m) -> active generation id (0 = absent)
  var activeGen: int -> int

  // Monotonic artifact generation store (blobs + quarantine metadata)
  var nextGen: int
  var genPresent: int -> bool          // blob file exists on disk (active or quarantined)
  var genIntact: int -> bool           // blob passes SHA-256 verification
  var genQuarantineEpoch: int -> int   // 0 = active; >0 = epoch atomically moved to quarantine/
  var genOwnerEntry: int -> int        // entryId(t, m) that published this generation
  var genTcEpoch: int -> int           // toolchain epoch under which this generation was built
  var genBuiltImplVer: int -> int      // module impl revision baked into this generation
  var genBuiltDepIfaceVer: int -> int  // for module 2, provider interface revision baked in

  // Live worker OS leases & local workspace projection health (L3 scope)
  var workerLeaseGen: int -> int       // worker -> pinned generation id (0 = none)
  var workspaceCorrupt: int -> bool    // worker local stat-index / libdir corruption flag

  // Logical GC / Quarantine epoch
  var epoch: int

  // True iff generation `g` is still completely healthy, intact, and up-to-date
  // for entry `e = (t, m)` under a healthy toolchain `t`.
  pure def entryIsHealthyAndFresh(
    e: int,
    g: int,
    gPres: int -> bool,
    gIntact: int -> bool,
    gOwner: int -> int,
    gImpl: int -> int,
    gDepIface: int -> int,
    sImpl: int -> int,
    sIface: int -> int,
    tcOk: int -> bool,
    tcFaults: int -> int
  ): bool =
    val t = entryToolchain(e)
    val m = entryModule(e)
    g > 0
      and gPres.get(g)
      and gIntact.get(g)
      and gOwner.get(g) == e
      and gImpl.get(g) == sImpl.get(m)
      and (m != 2 or gDepIface.get(g) == sIface.get(1))
      and tcOk.get(t)
      and tcFaults.get(t) < L2_FAULT_THRESHOLD

  action init = all {
    srcImplVer' = MODULES.mapBy(_ => 1),
    srcIfaceVer' = MODULES.mapBy(_ => 1),
    tcCacheHealthy' = TOOLCHAINS.mapBy(_ => true),
    tcFaultCount' = TOOLCHAINS.mapBy(_ => 0),
    tcEpoch' = TOOLCHAINS.mapBy(_ => 1),
    activeGen' = ENTRIES.mapBy(e => e),
    nextGen' = (NUM_TOOLCHAINS * NUM_MODULES) + 1,
    genPresent' = GENS.mapBy(g => g <= NUM_TOOLCHAINS * NUM_MODULES).put(0, false),
    genIntact' = GENS.mapBy(g => g <= NUM_TOOLCHAINS * NUM_MODULES).put(0, false),
    genQuarantineEpoch' = GENS.mapBy(_ => 0).put(0, 0),
    genOwnerEntry' = GENS.mapBy(g => if (g <= NUM_TOOLCHAINS * NUM_MODULES) g else 0).put(0, 0),
    genTcEpoch' = GENS.mapBy(g => if (g <= NUM_TOOLCHAINS * NUM_MODULES) 1 else 0).put(0, 0),
    genBuiltImplVer' = GENS.mapBy(g => if (g <= NUM_TOOLCHAINS * NUM_MODULES) 1 else 0).put(0, 0),
    genBuiltDepIfaceVer' = GENS.mapBy(g => if (g <= NUM_TOOLCHAINS * NUM_MODULES) 1 else 0).put(0, 0),
    workerLeaseGen' = WORKERS.mapBy(_ => 0),
    workspaceCorrupt' = WORKERS.mapBy(_ => false),
    epoch' = 1,
  }

  // 1. Implementation-only edit on Provider module 1 (interface digest UNCHANGED!).
  //    Early Cutoff guarantees Consumer module 2 remains valid!
  action editProviderImplOnly: bool = all {
    srcImplVer.get(1) < 3,
    srcImplVer' = srcImplVer.set(1, srcImplVer.get(1) + 1),
    srcIfaceVer' = srcIfaceVer,
    tcCacheHealthy' = tcCacheHealthy,
    tcFaultCount' = tcFaultCount,
    tcEpoch' = tcEpoch,
    activeGen' = activeGen,
    nextGen' = nextGen,
    genPresent' = genPresent,
    genIntact' = genIntact,
    genQuarantineEpoch' = genQuarantineEpoch,
    genOwnerEntry' = genOwnerEntry,
    genTcEpoch' = genTcEpoch,
    genBuiltImplVer' = genBuiltImplVer,
    genBuiltDepIfaceVer' = genBuiltDepIfaceVer,
    workerLeaseGen' = workerLeaseGen,
    workspaceCorrupt' = workspaceCorrupt,
    epoch' = epoch,
  }

  // 2. Interface-breaking edit on Provider module 1 (interface digest CHANGES!).
  //    Allows L1 Module-Closure quarantine of Consumer module 2.
  action editProviderInterface: bool = all {
    srcIfaceVer.get(1) < 3,
    srcImplVer.get(1) < 3,
    srcImplVer' = srcImplVer.set(1, srcImplVer.get(1) + 1),
    srcIfaceVer' = srcIfaceVer.set(1, srcIfaceVer.get(1) + 1),
    tcCacheHealthy' = tcCacheHealthy,
    tcFaultCount' = tcFaultCount,
    tcEpoch' = tcEpoch,
    activeGen' = activeGen,
    nextGen' = nextGen,
    genPresent' = genPresent,
    genIntact' = genIntact,
    genQuarantineEpoch' = genQuarantineEpoch,
    genOwnerEntry' = genOwnerEntry,
    genTcEpoch' = genTcEpoch,
    genBuiltImplVer' = genBuiltImplVer,
    genBuiltDepIfaceVer' = genBuiltDepIfaceVer,
    workerLeaseGen' = workerLeaseGen,
    workspaceCorrupt' = workspaceCorrupt,
    epoch' = epoch,
  }

  // 3. Adversarial storage corruption of a single active blob (L0 fault trigger).
  action corruptSingleBlob(e: int): bool = all {
    val g = activeGen.get(e)
    all {
      g > 0,
      genIntact.get(g),
      genIntact' = genIntact.set(g, false),
      srcImplVer' = srcImplVer,
      srcIfaceVer' = srcIfaceVer,
      tcCacheHealthy' = tcCacheHealthy,
      tcFaultCount' = tcFaultCount,
    tcEpoch' = tcEpoch,
      activeGen' = activeGen,
      nextGen' = nextGen,
      genPresent' = genPresent,
      genQuarantineEpoch' = genQuarantineEpoch,
      genOwnerEntry' = genOwnerEntry,
    genTcEpoch' = genTcEpoch,
      genBuiltImplVer' = genBuiltImplVer,
      genBuiltDepIfaceVer' = genBuiltDepIfaceVer,
      workerLeaseGen' = workerLeaseGen,
      workspaceCorrupt' = workspaceCorrupt,
      epoch' = epoch,
    }
  }

  // 4. Adversarial corruption of toolchain t's PCH/ThinLTO cache (L2 fault trigger).
  action corruptToolchainCache(t: int): bool = all {
    tcCacheHealthy.get(t),
    tcCacheHealthy' = tcCacheHealthy.set(t, false),
    srcImplVer' = srcImplVer,
    srcIfaceVer' = srcIfaceVer,
    tcFaultCount' = tcFaultCount,
    tcEpoch' = tcEpoch,
    activeGen' = activeGen,
    nextGen' = nextGen,
    genPresent' = genPresent,
    genIntact' = genIntact,
    genQuarantineEpoch' = genQuarantineEpoch,
    genOwnerEntry' = genOwnerEntry,
    genTcEpoch' = genTcEpoch,
    genBuiltImplVer' = genBuiltImplVer,
    genBuiltDepIfaceVer' = genBuiltDepIfaceVer,
    workerLeaseGen' = workerLeaseGen,
    workspaceCorrupt' = workspaceCorrupt,
    epoch' = epoch,
  }

  // 5. Adversarial corruption of worker w's local workspace stat-index (L3 trigger).
  action corruptLocalWorkspace(w: int): bool = all {
    not(workspaceCorrupt.get(w)),
    workspaceCorrupt' = workspaceCorrupt.set(w, true),
    srcImplVer' = srcImplVer,
    srcIfaceVer' = srcIfaceVer,
    tcCacheHealthy' = tcCacheHealthy,
    tcFaultCount' = tcFaultCount,
    tcEpoch' = tcEpoch,
    activeGen' = activeGen,
    nextGen' = nextGen,
    genPresent' = genPresent,
    genIntact' = genIntact,
    genQuarantineEpoch' = genQuarantineEpoch,
    genOwnerEntry' = genOwnerEntry,
    genTcEpoch' = genTcEpoch,
    genBuiltImplVer' = genBuiltImplVer,
    genBuiltDepIfaceVer' = genBuiltDepIfaceVer,
    workerLeaseGen' = workerLeaseGen,
    epoch' = epoch,
  }

  // 6. Worker acquires an OS PID lease on an active generation before materializing.
  action workerAcquireLease(w: int, e: int): bool = all {
    workerLeaseGen.get(w) == 0,
    activeGen.get(e) > 0,
    workerLeaseGen' = workerLeaseGen.set(w, activeGen.get(e)),
    srcImplVer' = srcImplVer,
    srcIfaceVer' = srcIfaceVer,
    tcCacheHealthy' = tcCacheHealthy,
    tcFaultCount' = tcFaultCount,
    tcEpoch' = tcEpoch,
    activeGen' = activeGen,
    nextGen' = nextGen,
    genPresent' = genPresent,
    genIntact' = genIntact,
    genQuarantineEpoch' = genQuarantineEpoch,
    genOwnerEntry' = genOwnerEntry,
    genTcEpoch' = genTcEpoch,
    genBuiltImplVer' = genBuiltImplVer,
    genBuiltDepIfaceVer' = genBuiltDepIfaceVer,
    workspaceCorrupt' = workspaceCorrupt,
    epoch' = epoch,
  }

  // 7. Worker releases its OS PID lease (or OS SIGKILL reaps PID).
  action workerReleaseLease(w: int): bool = all {
    workerLeaseGen.get(w) > 0,
    workerLeaseGen' = workerLeaseGen.set(w, 0),
    srcImplVer' = srcImplVer,
    srcIfaceVer' = srcIfaceVer,
    tcCacheHealthy' = tcCacheHealthy,
    tcFaultCount' = tcFaultCount,
    tcEpoch' = tcEpoch,
    activeGen' = activeGen,
    nextGen' = nextGen,
    genPresent' = genPresent,
    genIntact' = genIntact,
    genQuarantineEpoch' = genQuarantineEpoch,
    genOwnerEntry' = genOwnerEntry,
    genTcEpoch' = genTcEpoch,
    genBuiltImplVer' = genBuiltImplVer,
    genBuiltDepIfaceVer' = genBuiltDepIfaceVer,
    workspaceCorrupt' = workspaceCorrupt,
    epoch' = epoch,
  }

  // 8. L0 Atomic Artifact Heal:
  //    Detects corrupted blob on entry `e = (t, m)`. Atomically moves ONLY `g`
  //    into `quarantine/<epoch>/` (preserving disk bytes for active leases!),
  //    records a toolchain fault tick, and leaves all other entries untouched.
  action healL0QuarantineArtifact(e: int): bool = all {
    val g = activeGen.get(e)
    val t = entryToolchain(e)
    all {
      g > 0,
      not(genIntact.get(g)),
      activeGen' = activeGen.set(e, 0),
      genQuarantineEpoch' = genQuarantineEpoch.set(g, epoch),
      tcFaultCount' = tcFaultCount.set(t, tcFaultCount.get(t) + 1),
      tcEpoch' = tcEpoch,
      epoch' = epoch + 1,
      srcImplVer' = srcImplVer,
      srcIfaceVer' = srcIfaceVer,
      tcCacheHealthy' = tcCacheHealthy,
      nextGen' = nextGen,
      genPresent' = genPresent,
      genIntact' = genIntact,
      genOwnerEntry' = genOwnerEntry,
    genTcEpoch' = genTcEpoch,
      genBuiltImplVer' = genBuiltImplVer,
      genBuiltDepIfaceVer' = genBuiltDepIfaceVer,
      workerLeaseGen' = workerLeaseGen,
      workspaceCorrupt' = workspaceCorrupt,
    }
  }

  // 9. L1 Module-Closure Rebuild with Early-Cutoff Containment:
  //    Rebuilds entry `e = (t, m)` cleanly (blob-first, then atomic manifest publish).
  //    If rebuilding Provider (m=1) and Consumer (m=2) has a stale interface dependency
  //    (`genBuiltDepIfaceVer != srcIfaceVer(1)`), atomically quarantines Consumer (t, 2).
  //    If Provider's interface digest did NOT change, Consumer (t, 2) is UNTOUCHED (Early Cutoff!).
  //    Independent Sibling (t, 3) and all other toolchains are ALWAYS untouched.
  action rebuildModuleWithEarlyCutoff(e: int): bool = all {
    val t = entryToolchain(e)
    val m = entryModule(e)
    val oldG = activeGen.get(e)
    val needsBuild = oldG == 0
      or not(genIntact.get(oldG))
      or genBuiltImplVer.get(oldG) != srcImplVer.get(m)
      or (m == 2 and genBuiltDepIfaceVer.get(oldG) != srcIfaceVer.get(1))
    val consE = entryId(t, 2)
    val consG = activeGen.get(consE)
    val invalidateConsumer = (m == 1) and consG > 0 and (genBuiltDepIfaceVer.get(consG) != srcIfaceVer.get(1))
    val newG = nextGen
    all {
      tcCacheHealthy.get(t),
      needsBuild,
      nextGen <= MAX_GENS,
      nextGen' = nextGen + 1,
      genPresent' = genPresent.set(newG, true),
      genIntact' = genIntact.set(newG, true),
      genOwnerEntry' = genOwnerEntry.set(newG, e),
      genTcEpoch' = genTcEpoch.set(newG, tcEpoch.get(t)),
      genBuiltImplVer' = genBuiltImplVer.set(newG, srcImplVer.get(m)),
      genBuiltDepIfaceVer' = genBuiltDepIfaceVer.set(newG, if (m == 2) srcIfaceVer.get(1) else 0),
      activeGen' =
        val a1 = activeGen.set(e, newG)
        if (invalidateConsumer) a1.set(consE, 0) else a1,
      genQuarantineEpoch' =
        val q0 = genQuarantineEpoch.set(newG, 0)
        val q1 = if (oldG > 0) q0.set(oldG, epoch) else q0
        if (invalidateConsumer) q1.set(consG, epoch) else q1,
      // Healthy publish resets consecutive toolchain fault escalation counter
      tcFaultCount' = tcFaultCount.set(t, 0),
      tcEpoch' = tcEpoch,
      epoch' = epoch + 1,
      srcImplVer' = srcImplVer,
      srcIfaceVer' = srcIfaceVer,
      tcCacheHealthy' = tcCacheHealthy,
      workerLeaseGen' = workerLeaseGen,
      workspaceCorrupt' = workspaceCorrupt,
    }
  }

  // 10. L2 Toolchain-Scoped Atomic Quarantine & Rebuild:
  //     Triggered ONLY when toolchain `t`'s PCH/ThinLTO cache is corrupted OR
  //     consecutive faults reach `L2_FAULT_THRESHOLD`. Atomically quarantines
  //     ONLY entries belonging to toolchain `t` and restores `tcCacheHealthy(t)`.
  //     Toolchain `t' != t` is 100% untouched!
  action healL2ToolchainScope(t: int): bool = all {
    not(tcCacheHealthy.get(t)) or tcFaultCount.get(t) >= L2_FAULT_THRESHOLD,
    val tcEntries = ENTRIES.filter(e => entryToolchain(e) == t)
    val tcActiveGens = tcEntries.map(e => activeGen.get(e)).filter(g => g > 0)
    all {
      tcCacheHealthy' = tcCacheHealthy.set(t, true),
      tcFaultCount' = tcFaultCount.set(t, 0),
      tcEpoch' = tcEpoch.set(t, tcEpoch.get(t) + 1),
      activeGen' = ENTRIES.mapBy(e => if (entryToolchain(e) == t) 0 else activeGen.get(e)),
      genQuarantineEpoch' = GENS.mapBy(g =>
        if (tcActiveGens.contains(g)) epoch else genQuarantineEpoch.get(g)
      ).put(0, 0),
      epoch' = epoch + 1,
      srcImplVer' = srcImplVer,
      srcIfaceVer' = srcIfaceVer,
      nextGen' = nextGen,
      genPresent' = genPresent,
      genIntact' = genIntact,
      genOwnerEntry' = genOwnerEntry,
      genTcEpoch' = genTcEpoch,
      genBuiltImplVer' = genBuiltImplVer,
      genBuiltDepIfaceVer' = genBuiltDepIfaceVer,
      workerLeaseGen' = workerLeaseGen,
      workspaceCorrupt' = workspaceCorrupt,
    }
  }

  // 11. L3 Workspace-Scoped Recovery:
  //     Resets ONLY worker `w`'s local stat-index/projection.
  //     Shared CAS entries and other workers' workspaces are 100% untouched.
  action healL3WorkspaceLocal(w: int): bool = all {
    workspaceCorrupt.get(w),
    workspaceCorrupt' = workspaceCorrupt.set(w, false),
    srcImplVer' = srcImplVer,
    srcIfaceVer' = srcIfaceVer,
    tcCacheHealthy' = tcCacheHealthy,
    tcFaultCount' = tcFaultCount,
    tcEpoch' = tcEpoch,
    activeGen' = activeGen,
    nextGen' = nextGen,
    genPresent' = genPresent,
    genIntact' = genIntact,
    genQuarantineEpoch' = genQuarantineEpoch,
    genOwnerEntry' = genOwnerEntry,
    genTcEpoch' = genTcEpoch,
    genBuiltImplVer' = genBuiltImplVer,
    genBuiltDepIfaceVer' = genBuiltDepIfaceVer,
    workerLeaseGen' = workerLeaseGen,
    epoch' = epoch,
  }

  // 12. Deferred Quarantine GC Sweep:
  //     Physically deletes a quarantined generation `g` ONLY when:
  //       (a) `g` is in quarantine (`genQuarantineEpoch(g) > 0`),
  //       (b) grace period elapsed (`epoch >= genQuarantineEpoch(g) + GRACE_EPOCHS`),
  //       (c) NO live worker holds an OS lease pinning `g`, AND
  //       (d) NO active manifest points to `g`.
  action gcPurgeExpiredQuarantine(g: int): bool = all {
    genPresent.get(g),
    genQuarantineEpoch.get(g) > 0,
    epoch >= genQuarantineEpoch.get(g) + GRACE_EPOCHS,
    WORKERS.forall(w => workerLeaseGen.get(w) != g),
    ENTRIES.forall(e => activeGen.get(e) != g),
    genPresent' = genPresent.set(g, false),
    srcImplVer' = srcImplVer,
    srcIfaceVer' = srcIfaceVer,
    tcCacheHealthy' = tcCacheHealthy,
    tcFaultCount' = tcFaultCount,
    tcEpoch' = tcEpoch,
    activeGen' = activeGen,
    nextGen' = nextGen,
    genIntact' = genIntact,
    genQuarantineEpoch' = genQuarantineEpoch,
    genOwnerEntry' = genOwnerEntry,
    genTcEpoch' = genTcEpoch,
    genBuiltImplVer' = genBuiltImplVer,
    genBuiltDepIfaceVer' = genBuiltDepIfaceVer,
    workerLeaseGen' = workerLeaseGen,
    workspaceCorrupt' = workspaceCorrupt,
    epoch' = epoch,
  }

  // 13. Epoch advance (models passage of time / build epochs for grace expiry).
  action advanceEpoch: bool = all {
    epoch < 12,
    epoch' = epoch + 1,
    srcImplVer' = srcImplVer,
    srcIfaceVer' = srcIfaceVer,
    tcCacheHealthy' = tcCacheHealthy,
    tcFaultCount' = tcFaultCount,
    tcEpoch' = tcEpoch,
    activeGen' = activeGen,
    nextGen' = nextGen,
    genPresent' = genPresent,
    genIntact' = genIntact,
    genQuarantineEpoch' = genQuarantineEpoch,
    genOwnerEntry' = genOwnerEntry,
    genTcEpoch' = genTcEpoch,
    genBuiltImplVer' = genBuiltImplVer,
    genBuiltDepIfaceVer' = genBuiltDepIfaceVer,
    workerLeaseGen' = workerLeaseGen,
    workspaceCorrupt' = workspaceCorrupt,
  }

  action step = any {
    editProviderImplOnly,
    editProviderInterface,
    nondet e = oneOf(ENTRIES)
    corruptSingleBlob(e),
    nondet t = oneOf(TOOLCHAINS)
    corruptToolchainCache(t),
    nondet w = oneOf(WORKERS)
    corruptLocalWorkspace(w),
    nondet w = oneOf(WORKERS)
    nondet e = oneOf(ENTRIES)
    workerAcquireLease(w, e),
    nondet w = oneOf(WORKERS)
    workerReleaseLease(w),
    nondet e = oneOf(ENTRIES)
    healL0QuarantineArtifact(e),
    nondet e = oneOf(ENTRIES)
    rebuildModuleWithEarlyCutoff(e),
    nondet t = oneOf(TOOLCHAINS)
    healL2ToolchainScope(t),
    nondet w = oneOf(WORKERS)
    healL3WorkspaceLocal(w),
    nondet g = oneOf(GENS)
    gcPurgeExpiredQuarantine(g),
    advanceEpoch,
  }

  // =========================================================================
  // Pure State-Predicate Safety Invariants (ZERO synthetic flags!)
  // =========================================================================

  // I1: No Dangling Active Manifest — every active manifest points to an extant,
  //     non-quarantined blob belonging to that exact entry.
  val inv_NoDanglingActiveManifest: bool =
    ENTRIES.forall(e =>
      val g = activeGen.get(e)
      g == 0 or (genPresent.get(g) and genQuarantineEpoch.get(g) == 0 and genOwnerEntry.get(g) == e)
    )

  // I2: Quarantine Grace-Period & Lease Safety — no generation pinned by a live
  //     worker lease is ever purged, and no quarantined generation is purged
  //     before `GRACE_EPOCHS` have elapsed.
  val inv_QuarantineGracePeriodSafety: bool =
    WORKERS.forall(w =>
      val g = workerLeaseGen.get(w)
      g == 0 or genPresent.get(g)
    ) and GENS.forall(g =>
      (not(genPresent.get(g)) and genQuarantineEpoch.get(g) > 0)
        implies (epoch >= genQuarantineEpoch.get(g) + GRACE_EPOCHS)
    )

  // I3: Zero Collateral Eviction — no generation `g` that is STILL intact,
  //     up-to-date with its source & dependency interface, and belongs to the
  //     CURRENT toolchain epoch (`genTcEpoch(g) == tcEpoch(t)`) is EVER
  //     quarantined without being superseded by a newer active generation!
  val inv_ZeroCollateralEviction: bool =
    GENS.forall(g =>
      (genQuarantineEpoch.get(g) > 0 and genOwnerEntry.get(g) > 0) implies (
        val e = genOwnerEntry.get(g)
        val t = entryToolchain(e)
        val m = entryModule(e)
        not(genIntact.get(g))
          or genBuiltImplVer.get(g) != srcImplVer.get(m)
          or (m == 2 and genBuiltDepIfaceVer.get(g) != srcIfaceVer.get(1))
          or activeGen.get(e) > g
          or genTcEpoch.get(g) < tcEpoch.get(t)
      )
    )

  // I4: Early-Cutoff Containment — specifically for Consumer module 2:
  //     within the current toolchain epoch (`genTcEpoch(g) == tcEpoch(t)`),
  //     if Provider 1's interface never changed (`genBuiltDepIfaceVer(g) == srcIfaceVer(1)`),
  //     an intact, up-to-date Consumer 2 MUST NOT be quarantined!
  val inv_EarlyCutoffContainment: bool =
    TOOLCHAINS.forall(t =>
      val consE = entryId(t, 2)
      GENS.forall(g =>
        (genOwnerEntry.get(g) == consE
          and genQuarantineEpoch.get(g) > 0
          and genTcEpoch.get(g) == tcEpoch.get(t)) implies (
          not(genIntact.get(g))
            or genBuiltImplVer.get(g) != srcImplVer.get(2)
            or genBuiltDepIfaceVer.get(g) != srcIfaceVer.get(1)
            or activeGen.get(consE) > g
        )
      )
    )

  // I5: Cross-Toolchain Isolation — whenever Toolchain `t` has not undergone an
  //     L2 toolchain-scope heal (`tcEpoch(t) == 1`) and Independent Sibling 3's
  //     blob was never corrupted, Sibling 3 MUST remain active regardless of
  //     any L0/L1/L2 faults on other toolchains or L3 local workspace resets!
  val inv_CrossToolchainIsolation: bool =
    TOOLCHAINS.forall(t =>
      val sibE = entryId(t, 3)
      (tcEpoch.get(t) == 1
        and GENS.forall(g => genOwnerEntry.get(g) == sibE implies genIntact.get(g)))
        implies (activeGen.get(sibE) > 0)
    )

  val inv_AllSafe: bool =
    inv_NoDanglingActiveManifest
      and inv_QuarantineGracePeriodSafety
      and inv_ZeroCollateralEviction
      and inv_EarlyCutoffContainment
      and inv_CrossToolchainIsolation

  // =========================================================================
  // Red-Team Negative Mutants (must ALL be killed by inv_AllSafe!)
  // =========================================================================

  // Mutant 1: Global CAS wipe on a single blob corruption (destroys healthy Toolchain 2!)
  action negGlobalWipeOnCorrupt(e: int): bool = all {
    val g = activeGen.get(e)
    all {
      g > 0,
      not(genIntact.get(g)),
      activeGen' = ENTRIES.mapBy(_ => 0),
      genQuarantineEpoch' = GENS.mapBy(gid =>
        if (ENTRIES.exists(e2 => activeGen.get(e2) == gid)) epoch else genQuarantineEpoch.get(gid)
      ).put(0, 0),
      tcFaultCount' = tcFaultCount,
    tcEpoch' = tcEpoch,
      epoch' = epoch + 1,
      srcImplVer' = srcImplVer,
      srcIfaceVer' = srcIfaceVer,
      tcCacheHealthy' = tcCacheHealthy,
      nextGen' = nextGen,
      genPresent' = genPresent,
      genIntact' = genIntact,
      genOwnerEntry' = genOwnerEntry,
    genTcEpoch' = genTcEpoch,
      genBuiltImplVer' = genBuiltImplVer,
      genBuiltDepIfaceVer' = genBuiltDepIfaceVer,
      workerLeaseGen' = workerLeaseGen,
      workspaceCorrupt' = workspaceCorrupt,
    }
  }

  // Mutant 2: Blind cascade invalidation of Consumer 2 ignoring Early Cutoff
  //           even when Provider 1's interface digest did NOT change!
  action negCascadeWithoutEarlyCutoff(t: int): bool = all {
    val provE = entryId(t, 1)
    val consE = entryId(t, 2)
    val oldG = activeGen.get(provE)
    val consG = activeGen.get(consE)
    val newG = nextGen
    all {
      tcCacheHealthy.get(t),
      oldG > 0,
      consG > 0,
      genBuiltImplVer.get(oldG) != srcImplVer.get(1),
      genBuiltDepIfaceVer.get(consG) == srcIfaceVer.get(1),
      nextGen <= MAX_GENS,
      nextGen' = nextGen + 1,
      genPresent' = genPresent.set(newG, true),
      genIntact' = genIntact.set(newG, true),
      genOwnerEntry' = genOwnerEntry.set(newG, provE),
      genTcEpoch' = genTcEpoch.set(newG, tcEpoch.get(t)),
      genBuiltImplVer' = genBuiltImplVer.set(newG, srcImplVer.get(1)),
      genBuiltDepIfaceVer' = genBuiltDepIfaceVer.set(newG, 0),
      // BUG: blindly quarantines Consumer 2 despite matching interface digest!
      activeGen' = activeGen.set(provE, newG).set(consE, 0),
      genQuarantineEpoch' = genQuarantineEpoch.set(newG, 0).set(oldG, epoch).set(consG, epoch),
      tcFaultCount' = tcFaultCount.set(t, 0),
      tcEpoch' = tcEpoch,
      epoch' = epoch + 1,
      srcImplVer' = srcImplVer,
      srcIfaceVer' = srcIfaceVer,
      tcCacheHealthy' = tcCacheHealthy,
      workerLeaseGen' = workerLeaseGen,
      workspaceCorrupt' = workspaceCorrupt,
    }
  }

  // Mutant 3: GC purges quarantined generation immediately while a live worker pins it!
  action negImmediatePurgePinnedQuarantine(g: int): bool = all {
    genPresent.get(g),
    genQuarantineEpoch.get(g) > 0,
    WORKERS.exists(w => workerLeaseGen.get(w) == g),
    genPresent' = genPresent.set(g, false),
    srcImplVer' = srcImplVer,
    srcIfaceVer' = srcIfaceVer,
    tcCacheHealthy' = tcCacheHealthy,
    tcFaultCount' = tcFaultCount,
    tcEpoch' = tcEpoch,
    activeGen' = activeGen,
    nextGen' = nextGen,
    genIntact' = genIntact,
    genQuarantineEpoch' = genQuarantineEpoch,
    genOwnerEntry' = genOwnerEntry,
    genTcEpoch' = genTcEpoch,
    genBuiltImplVer' = genBuiltImplVer,
    genBuiltDepIfaceVer' = genBuiltDepIfaceVer,
    workerLeaseGen' = workerLeaseGen,
    workspaceCorrupt' = workspaceCorrupt,
    epoch' = epoch,
  }

  // Mutant 4: Healer unlinks corrupted blob BEFORE quarantining its active manifest!
  action negPurgeBlobBeforeManifest(e: int): bool = all {
    val g = activeGen.get(e)
    all {
      g > 0,
      not(genIntact.get(g)),
      genPresent.get(g),
      genPresent' = genPresent.set(g, false),
      // BUG: activeGen still points to g!
      activeGen' = activeGen,
      srcImplVer' = srcImplVer,
      srcIfaceVer' = srcIfaceVer,
      tcCacheHealthy' = tcCacheHealthy,
      tcFaultCount' = tcFaultCount,
    tcEpoch' = tcEpoch,
      nextGen' = nextGen,
      genIntact' = genIntact,
      genQuarantineEpoch' = genQuarantineEpoch,
      genOwnerEntry' = genOwnerEntry,
    genTcEpoch' = genTcEpoch,
      genBuiltImplVer' = genBuiltImplVer,
      genBuiltDepIfaceVer' = genBuiltDepIfaceVer,
      workerLeaseGen' = workerLeaseGen,
      workspaceCorrupt' = workspaceCorrupt,
      epoch' = epoch,
    }
  }

  // Mutant 5: L3 local workspace recovery nukes healthy sibling in shared CAS!
  action negL3WipesSharedCas(w: int, t: int): bool = all {
    val sibE = entryId(t, 3)
    val sibG = activeGen.get(sibE)
    all {
      workspaceCorrupt.get(w),
      sibG > 0,
      workspaceCorrupt' = workspaceCorrupt.set(w, false),
      activeGen' = activeGen.set(sibE, 0),
      genQuarantineEpoch' = genQuarantineEpoch.set(sibG, epoch),
      epoch' = epoch + 1,
      srcImplVer' = srcImplVer,
      srcIfaceVer' = srcIfaceVer,
      tcCacheHealthy' = tcCacheHealthy,
      tcFaultCount' = tcFaultCount,
    tcEpoch' = tcEpoch,
      nextGen' = nextGen,
      genPresent' = genPresent,
      genIntact' = genIntact,
      genOwnerEntry' = genOwnerEntry,
    genTcEpoch' = genTcEpoch,
      genBuiltImplVer' = genBuiltImplVer,
      genBuiltDepIfaceVer' = genBuiltDepIfaceVer,
      workerLeaseGen' = workerLeaseGen,
    }
  }

  action stepNegGlobalWipeOnCorrupt = any {
    step,
    nondet e = oneOf(ENTRIES)
    negGlobalWipeOnCorrupt(e),
  }

  action stepNegCascadeWithoutEarlyCutoff = any {
    step,
    nondet t = oneOf(TOOLCHAINS)
    negCascadeWithoutEarlyCutoff(t),
  }

  action stepNegImmediatePurgePinnedQuarantine = any {
    step,
    nondet g = oneOf(GENS)
    negImmediatePurgePinnedQuarantine(g),
  }

  action stepNegPurgeBlobBeforeManifest = any {
    step,
    nondet e = oneOf(ENTRIES)
    negPurgeBlobBeforeManifest(e),
  }

  action stepNegL3WipesSharedCas = any {
    step,
    nondet w = oneOf(WORKERS)
    nondet t = oneOf(TOOLCHAINS)
    negL3WipesSharedCas(w, t),
  }
}

module cas_scoped_recovery_and_quarantine {
  import cas_scoped_recovery_proto(
    NUM_TOOLCHAINS = 2,
    NUM_WORKERS = 2,
    MAX_GENS = 14,
    GRACE_EPOCHS = 2,
    L2_FAULT_THRESHOLD = 2
  ).*
}

module cas_scoped_recovery_and_quarantine_z3 {
  import cas_scoped_recovery_proto(
    NUM_TOOLCHAINS = 2,
    NUM_WORKERS = 2,
    MAX_GENS = 6,
    GRACE_EPOCHS = 2,
    L2_FAULT_THRESHOLD = 2
  ).*
}
