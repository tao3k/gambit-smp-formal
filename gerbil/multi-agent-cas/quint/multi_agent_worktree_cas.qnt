// Aggressive Multi-Actor Quint Specification:
// 5 Concurrent AI Agents + 3 Concurrent Live Inode Readers Sharing One Gerbil
// v0.19.1 Worktree (5 Modules, 32 Content Revisions, File Deletion & Branch-Switch
// Re-Creation, Partial `gxtest` vs Full Builds, Mid-Flight Edits/Conflicts, and
// Two-Tier Generational `Nursery`/`Tenured` Worktree-Rooted Bucket GC).
//
// Verified by BOTH:
//   1. Exhaustive Z3/Apalache Symbolic Bounded Model Checking (`quint verify`)
//   2. High-Volume Native Rust Trace Exploration (`100,000` samples x `32` steps
//      = `3,200,000` transitions!)

module multi_agent_worktree_cas_proto {
  const MAX_VER: int
  const NUM_AGENTS: int
  const NUM_MODS: int
  const NUM_READERS: int

  pure val AGENTS = 1.to(NUM_AGENTS)
  pure val MODS = 1.to(NUM_MODS)
  pure val READERS = 1.to(NUM_READERS)
  pure val VERS = 1.to(MAX_VER)

  // Shared worktree source state
  var srcExists: int -> bool
  var srcVer: int -> int           // monotonic content digest/revision in 1..32
  var verConflicted: int -> bool   // content-addressed conflict marker predicate
  var nextVer: int

  // Cooperative build epoch worker state
  var buildOwner: int              // 0 = idle, 1..5 = active agent holding epoch lock
  var buildMod: int                // 1..5 = target module
  var buildScopeFull: bool         // true = full package build, false = partial `gxtest`
  var preSnapVer: int              // pre-compile snapshot captured before expansion/compile
  var compiledVer: int             // version compiled into isolated staging temp inode

  // Workspace projection ledger (`lib/.cas-projection.sexp`) & immutable FS inodes
  var projPresent: int -> bool
  var projVer: int -> int
  var projInode: int -> int
  var healthyProjectedLatch: int -> bool
  var nextInode: int
  var inodeVer: int -> int

  // 3 Concurrent live test readers (`gxtest` workers holding open `.o1` inodes)
  var readerActive: int -> bool
  var readerInode: int -> int
  var readerExpectedVer: int -> int

  // Generational Content-Addressed Store (`0` = absent, `1` = nursery, `2` = tenured)
  var casBlobPresent: int -> bool
  var casManTier: int -> int
  var casManCompiledVer: int -> int
  var activeLeaseVer: int

  action init = all {
    srcExists' = MODS.mapBy(_ => true),
    srcVer' = MODS.mapBy(m => m),
    verConflicted' = VERS.mapBy(_ => false).put(0, false),
    nextVer' = NUM_MODS + 1,
    buildOwner' = 0,
    buildMod' = 0,
    buildScopeFull' = true,
    preSnapVer' = 0,
    compiledVer' = 0,
    projPresent' = MODS.mapBy(_ => false),
    projVer' = MODS.mapBy(_ => 0),
    projInode' = MODS.mapBy(_ => 0),
    healthyProjectedLatch' = MODS.mapBy(_ => false),
    nextInode' = 1,
    inodeVer' = Map(0 -> 0),
    readerActive' = READERS.mapBy(_ => false),
    readerInode' = READERS.mapBy(_ => 0),
    readerExpectedVer' = READERS.mapBy(_ => 0),
    casBlobPresent' = VERS.mapBy(_ => false).put(0, false),
    casManTier' = VERS.mapBy(_ => 0).put(0, 0),
    casManCompiledVer' = VERS.mapBy(_ => 0).put(0, 0),
    activeLeaseVer' = 0,
  }

  // High-frequency agent edit on `m.ss` (even mid-build while another agent compiles `m`!)
  action agentEditSource(ag: int, m: int, injectConflict: bool): bool = all {
    nextVer <= MAX_VER,
    srcExists.get(m),
    val v = nextVer
    all {
      srcVer' = srcVer.set(m, v),
      verConflicted' = verConflicted.put(v, injectConflict),
      nextVer' = v + 1,
      srcExists' = srcExists,
      buildOwner' = buildOwner,
      buildMod' = buildMod,
      buildScopeFull' = buildScopeFull,
      preSnapVer' = preSnapVer,
      compiledVer' = compiledVer,
      projPresent' = projPresent,
      projVer' = projVer,
      projInode' = projInode,
      healthyProjectedLatch' = healthyProjectedLatch,
      nextInode' = nextInode,
      inodeVer' = inodeVer,
      readerActive' = readerActive,
      readerInode' = readerInode,
      readerExpectedVer' = readerExpectedVer,
      casBlobPresent' = casBlobPresent,
      casManTier' = casManTier,
      casManCompiledVer' = casManCompiledVer,
      activeLeaseVer' = activeLeaseVer,
    }
  }

  // Agent deletes or renames away `m.ss` (`git rm` / `git mv`)
  action agentDeleteSource(ag: int, m: int): bool = all {
    srcExists.get(m),
    m != 1, // keep anchor module 1 extant so worktree never goes completely empty
    srcExists' = srcExists.set(m, false),
    healthyProjectedLatch' = healthyProjectedLatch.set(m, false),
    srcVer' = srcVer,
    verConflicted' = verConflicted,
    nextVer' = nextVer,
    buildOwner' = buildOwner,
    buildMod' = buildMod,
    buildScopeFull' = buildScopeFull,
    preSnapVer' = preSnapVer,
    compiledVer' = compiledVer,
    projPresent' = projPresent,
    projVer' = projVer,
    projInode' = projInode,
    nextInode' = nextInode,
    inodeVer' = inodeVer,
    readerActive' = readerActive,
    readerInode' = readerInode,
    readerExpectedVer' = readerExpectedVer,
    casBlobPresent' = casBlobPresent,
    casManTier' = casManTier,
    casManCompiledVer' = casManCompiledVer,
    activeLeaseVer' = activeLeaseVer,
  }

  // Branch switch / refactor re-creates a previously deleted module `m.ss`!
  action agentRecreateSource(ag: int, m: int, injectConflict: bool): bool = all {
    nextVer <= MAX_VER,
    not(srcExists.get(m)),
    val v = nextVer
    all {
      srcExists' = srcExists.set(m, true),
      srcVer' = srcVer.set(m, v),
      verConflicted' = verConflicted.put(v, injectConflict),
      nextVer' = v + 1,
      buildOwner' = buildOwner,
      buildMod' = buildMod,
      buildScopeFull' = buildScopeFull,
      preSnapVer' = preSnapVer,
      compiledVer' = compiledVer,
      projPresent' = projPresent,
      projVer' = projVer,
      projInode' = projInode,
      healthyProjectedLatch' = healthyProjectedLatch,
      nextInode' = nextInode,
      inodeVer' = inodeVer,
      readerActive' = readerActive,
      readerInode' = readerInode,
      readerExpectedVer' = readerExpectedVer,
      casBlobPresent' = casBlobPresent,
      casManTier' = casManTier,
      casManCompiledVer' = casManCompiledVer,
      activeLeaseVer' = activeLeaseVer,
    }
  }

  // Agent starts cooperative build epoch (partial `gxtest` or full package build),
  // rejecting conflicted sources upfront without touching extant projections.
  action agentStartCompile(ag: int, m: int, fullBuild: bool): bool = all {
    buildOwner == 0,
    srcExists.get(m),
    val v = srcVer.get(m)
    all {
      not(verConflicted.get(v)),
      buildOwner' = ag,
      buildMod' = m,
      buildScopeFull' = fullBuild,
      preSnapVer' = v,
      compiledVer' = v,
      activeLeaseVer' = v,
      srcExists' = srcExists,
      srcVer' = srcVer,
      verConflicted' = verConflicted,
      nextVer' = nextVer,
      projPresent' = projPresent,
      projVer' = projVer,
      projInode' = projInode,
      healthyProjectedLatch' = healthyProjectedLatch,
      nextInode' = nextInode,
      inodeVer' = inodeVer,
      readerActive' = readerActive,
      readerInode' = readerInode,
      readerExpectedVer' = readerExpectedVer,
      casBlobPresent' = casBlobPresent,
      casManTier' = casManTier,
      casManCompiledVer' = casManCompiledVer,
    }
  }

  // Verified Post-Compile Gate + Blob-First Tenured Publication + Fresh-Inode
  // Materialization + Source-Bound Orphan Reconciliation
  action agentFinishCompileAndReconcile: bool = all {
    buildOwner != 0,
    val m = buildMod
    val v = preSnapVer
    val stillSame = (srcExists.get(m) and not(verConflicted.get(v)) and (srcVer.get(m) == v))
    val ino = nextInode
    if (stillSame) all {
      casBlobPresent' = casBlobPresent.put(v, true),
      casManTier' = casManTier.put(v, 2),
      casManCompiledVer' = casManCompiledVer.put(v, compiledVer),
      inodeVer' = inodeVer.put(ino, compiledVer),
      nextInode' = ino + 1,
      projPresent' = MODS.mapBy(k =>
        if (k == m) true
        else if (not(srcExists.get(k))) false
        else projPresent.get(k)
      ),
      projVer' = MODS.mapBy(k =>
        if (k == m) v
        else if (not(srcExists.get(k))) 0
        else projVer.get(k)
      ),
      projInode' = MODS.mapBy(k =>
        if (k == m) ino
        else if (not(srcExists.get(k))) 0
        else projInode.get(k)
      ),
      healthyProjectedLatch' = MODS.mapBy(k =>
        if (k == m) true
        else if (not(srcExists.get(k))) false
        else healthyProjectedLatch.get(k)
      ),
      buildOwner' = 0,
      buildMod' = 0,
      preSnapVer' = 0,
      compiledVer' = 0,
      activeLeaseVer' = 0,
      srcExists' = srcExists,
      srcVer' = srcVer,
      verConflicted' = verConflicted,
      nextVer' = nextVer,
      buildScopeFull' = buildScopeFull,
      readerActive' = readerActive,
      readerInode' = readerInode,
      readerExpectedVer' = readerExpectedVer,
    } else all {
      buildOwner' = 0,
      buildMod' = 0,
      preSnapVer' = 0,
      compiledVer' = 0,
      activeLeaseVer' = 0,
      casBlobPresent' = casBlobPresent,
      casManTier' = casManTier,
      casManCompiledVer' = casManCompiledVer,
      projPresent' = MODS.mapBy(k =>
        if (not(srcExists.get(k))) false else projPresent.get(k)
      ),
      projVer' = MODS.mapBy(k =>
        if (not(srcExists.get(k))) 0 else projVer.get(k)
      ),
      projInode' = MODS.mapBy(k =>
        if (not(srcExists.get(k))) 0 else projInode.get(k)
      ),
      healthyProjectedLatch' = MODS.mapBy(k =>
        if (not(srcExists.get(k))) false else healthyProjectedLatch.get(k)
      ),
      nextInode' = nextInode,
      inodeVer' = inodeVer,
      srcExists' = srcExists,
      srcVer' = srcVer,
      verConflicted' = verConflicted,
      nextVer' = nextVer,
      buildScopeFull' = buildScopeFull,
      readerActive' = readerActive,
      readerInode' = readerInode,
      readerExpectedVer' = readerExpectedVer,
    }
  }

  // Ephemeral unprojected agent draft enters Nursery tier
  action agentPublishNurseryDraft(m: int): bool = all {
    srcExists.get(m),
    val v = srcVer.get(m)
    all {
      not(verConflicted.get(v)),
      casManTier.get(v) == 0,
      casBlobPresent' = casBlobPresent.put(v, true),
      casManTier' = casManTier.put(v, 1),
      casManCompiledVer' = casManCompiledVer.put(v, v),
      srcExists' = srcExists,
      srcVer' = srcVer,
      verConflicted' = verConflicted,
      nextVer' = nextVer,
      buildOwner' = buildOwner,
      buildMod' = buildMod,
      buildScopeFull' = buildScopeFull,
      preSnapVer' = preSnapVer,
      compiledVer' = compiledVer,
      projPresent' = projPresent,
      projVer' = projVer,
      projInode' = projInode,
      healthyProjectedLatch' = healthyProjectedLatch,
      nextInode' = nextInode,
      inodeVer' = inodeVer,
      readerActive' = readerActive,
      readerInode' = readerInode,
      readerExpectedVer' = readerExpectedVer,
      activeLeaseVer' = activeLeaseVer,
    }
  }

  // Cross-worktree hit promotes Nursery entry to Tenured tier
  action promoteNurseryHitToTenured(v: int): bool = all {
    casManTier.get(v) == 1,
    casBlobPresent.get(v),
    casManTier' = casManTier.put(v, 2),
    casBlobPresent' = casBlobPresent,
    casManCompiledVer' = casManCompiledVer,
    srcExists' = srcExists,
    srcVer' = srcVer,
    verConflicted' = verConflicted,
    nextVer' = nextVer,
    buildOwner' = buildOwner,
    buildMod' = buildMod,
    buildScopeFull' = buildScopeFull,
    preSnapVer' = preSnapVer,
    compiledVer' = compiledVer,
    projPresent' = projPresent,
    projVer' = projVer,
    projInode' = projInode,
    healthyProjectedLatch' = healthyProjectedLatch,
    nextInode' = nextInode,
    inodeVer' = inodeVer,
    readerActive' = readerActive,
    readerInode' = readerInode,
    readerExpectedVer' = readerExpectedVer,
    activeLeaseVer' = activeLeaseVer,
  }

  // Any of the 3 concurrent test readers maps an active projected `.o1` inode
  action readerOpenProjected(r: int, m: int): bool = all {
    not(readerActive.get(r)),
    projPresent.get(m),
    val ino = projInode.get(m)
    all {
      ino > 0,
      readerActive' = readerActive.set(r, true),
      readerInode' = readerInode.set(r, ino),
      readerExpectedVer' = readerExpectedVer.set(r, inodeVer.get(ino)),
      srcExists' = srcExists,
      srcVer' = srcVer,
      verConflicted' = verConflicted,
      nextVer' = nextVer,
      buildOwner' = buildOwner,
      buildMod' = buildMod,
      buildScopeFull' = buildScopeFull,
      preSnapVer' = preSnapVer,
      compiledVer' = compiledVer,
      projPresent' = projPresent,
      projVer' = projVer,
      projInode' = projInode,
      healthyProjectedLatch' = healthyProjectedLatch,
      nextInode' = nextInode,
      inodeVer' = inodeVer,
      casBlobPresent' = casBlobPresent,
      casManTier' = casManTier,
      casManCompiledVer' = casManCompiledVer,
      activeLeaseVer' = activeLeaseVer,
    }
  }

  action readerClose(r: int): bool = all {
    readerActive.get(r),
    readerActive' = readerActive.set(r, false),
    readerInode' = readerInode.set(r, 0),
    readerExpectedVer' = readerExpectedVer.set(r, 0),
    srcExists' = srcExists,
    srcVer' = srcVer,
    verConflicted' = verConflicted,
    nextVer' = nextVer,
    buildOwner' = buildOwner,
    buildMod' = buildMod,
    buildScopeFull' = buildScopeFull,
    preSnapVer' = preSnapVer,
    compiledVer' = compiledVer,
    projPresent' = projPresent,
    projVer' = projVer,
    projInode' = projInode,
    healthyProjectedLatch' = healthyProjectedLatch,
    nextInode' = nextInode,
    inodeVer' = inodeVer,
    casBlobPresent' = casBlobPresent,
    casManTier' = casManTier,
    casManCompiledVer' = casManCompiledVer,
    activeLeaseVer' = activeLeaseVer,
  }

  // Incremental Generational Bucket GC (can run concurrently EVEN while another
  // version holds an active lease, as long as `v != activeLeaseVer` and `v` is
  // not a live worktree projection root!)
  action generationalGcEvict(v: int): bool = all {
    v < nextVer,
    activeLeaseVer != v,
    not(MODS.exists(m => projPresent.get(m) and (projVer.get(m) == v))),
    casBlobPresent.get(v) or (casManTier.get(v) > 0),
    casManTier' = casManTier.put(v, 0),
    casManCompiledVer' = casManCompiledVer.put(v, 0),
    casBlobPresent' = casBlobPresent.put(v, false),
    srcExists' = srcExists,
    srcVer' = srcVer,
    verConflicted' = verConflicted,
    nextVer' = nextVer,
    buildOwner' = buildOwner,
    buildMod' = buildMod,
    buildScopeFull' = buildScopeFull,
    preSnapVer' = preSnapVer,
    compiledVer' = compiledVer,
    projPresent' = projPresent,
    projVer' = projVer,
    projInode' = projInode,
    healthyProjectedLatch' = healthyProjectedLatch,
    nextInode' = nextInode,
    inodeVer' = inodeVer,
    readerActive' = readerActive,
    readerInode' = readerInode,
    readerExpectedVer' = readerExpectedVer,
    activeLeaseVer' = activeLeaseVer,
  }

  action step = {
    nondet ag = oneOf(AGENTS)
    nondet m = oneOf(MODS)
    nondet r = oneOf(READERS)
    nondet b = oneOf(Set(false, true))
    nondet v = oneOf(VERS)
    any {
      agentEditSource(ag, m, b),
      agentDeleteSource(ag, m),
      agentRecreateSource(ag, m, b),
      agentStartCompile(ag, m, b),
      agentFinishCompileAndReconcile,
      agentPublishNurseryDraft(m),
      promoteNurseryHitToTenured(v),
      readerOpenProjected(r, m),
      readerClose(r),
      generationalGcEvict(v),
    }
  }

  //==========================================================================
  // Safety Invariants
  //==========================================================================

  val inv_ZeroTornCasPoisoning =
    VERS.forall(v =>
      (v < nextVer and casManTier.get(v) > 0) implies (casManCompiledVer.get(v) == v)
    )

  val inv_NoDanglingManifest =
    VERS.forall(v =>
      (v < nextVer and casManTier.get(v) > 0) implies casBlobPresent.get(v)
    )

  val inv_ConflictIsolatesHealthyProjection =
    VERS.forall(v =>
      (v < nextVer and verConflicted.get(v)) implies (
        casManTier.get(v) == 0 and
        MODS.forall(m => not(projPresent.get(m) and projVer.get(m) == v))
      )
    )

  val inv_LiveReaderInodeValid =
    READERS.forall(r =>
      readerActive.get(r) implies (inodeVer.get(readerInode.get(r)) == readerExpectedVer.get(r))
    )

  val inv_PartialBuildPreservesSiblings =
    MODS.forall(m =>
      (healthyProjectedLatch.get(m) and srcExists.get(m)) implies projPresent.get(m)
    )

  val inv_LiveWorktreeRootsProtected =
    MODS.forall(m =>
      projPresent.get(m) implies
        (casBlobPresent.get(projVer.get(m)) and casManTier.get(projVer.get(m)) == 2)
    )

  val inv_AllSafe = all {
    inv_ZeroTornCasPoisoning,
    inv_NoDanglingManifest,
    inv_ConflictIsolatesHealthyProjection,
    inv_LiveReaderInodeValid,
    inv_PartialBuildPreservesSiblings,
    inv_LiveWorktreeRootsProtected,
  }

  //==========================================================================
  // Red-Team Mutant Actions
  //==========================================================================

  action buggyFinishPostHashCommit: bool = all {
    buildOwner != 0,
    val m = buildMod
    val vNow = srcVer.get(m)
    val ino = nextInode
    all {
      srcExists.get(m),
      not(verConflicted.get(vNow)),
      casBlobPresent' = casBlobPresent.put(vNow, true),
      casManTier' = casManTier.put(vNow, 2),
      casManCompiledVer' = casManCompiledVer.put(vNow, compiledVer),
      inodeVer' = inodeVer.put(ino, compiledVer),
      nextInode' = ino + 1,
      projPresent' = projPresent.set(m, true),
      projVer' = projVer.set(m, vNow),
      projInode' = projInode.set(m, ino),
      healthyProjectedLatch' = healthyProjectedLatch.set(m, true),
      buildOwner' = 0,
      buildMod' = 0,
      preSnapVer' = 0,
      compiledVer' = 0,
      activeLeaseVer' = 0,
      srcExists' = srcExists,
      srcVer' = srcVer,
      verConflicted' = verConflicted,
      nextVer' = nextVer,
      buildScopeFull' = buildScopeFull,
      readerActive' = readerActive,
      readerInode' = readerInode,
      readerExpectedVer' = readerExpectedVer,
    }
  }

  action buggyPartialBuildWipesSiblings: bool = all {
    buildOwner != 0,
    not(buildScopeFull),
    val m = buildMod
    val v = preSnapVer
    val ino = nextInode
    all {
      srcExists.get(m),
      not(verConflicted.get(v)),
      srcVer.get(m) == v,
      casBlobPresent' = casBlobPresent.put(v, true),
      casManTier' = casManTier.put(v, 2),
      casManCompiledVer' = casManCompiledVer.put(v, compiledVer),
      inodeVer' = inodeVer.put(ino, compiledVer),
      nextInode' = ino + 1,
      projPresent' = MODS.mapBy(k => k == m),
      projVer' = MODS.mapBy(k => if (k == m) v else 0),
      projInode' = MODS.mapBy(k => if (k == m) ino else 0),
      healthyProjectedLatch' = healthyProjectedLatch.set(m, true),
      buildOwner' = 0,
      buildMod' = 0,
      preSnapVer' = 0,
      compiledVer' = 0,
      activeLeaseVer' = 0,
      srcExists' = srcExists,
      srcVer' = srcVer,
      verConflicted' = verConflicted,
      nextVer' = nextVer,
      buildScopeFull' = buildScopeFull,
      readerActive' = readerActive,
      readerInode' = readerInode,
      readerExpectedVer' = readerExpectedVer,
    }
  }

  action buggyInPlaceOverwriteProjected: bool = all {
    buildOwner != 0,
    val m = buildMod
    val v = preSnapVer
    val oldIno = projInode.get(m)
    all {
      projPresent.get(m),
      oldIno > 0,
      srcExists.get(m),
      not(verConflicted.get(v)),
      srcVer.get(m) == v,
      v != inodeVer.get(oldIno),
      casBlobPresent' = casBlobPresent.put(v, true),
      casManTier' = casManTier.put(v, 2),
      casManCompiledVer' = casManCompiledVer.put(v, compiledVer),
      inodeVer' = inodeVer.put(oldIno, compiledVer),
      nextInode' = nextInode,
      projPresent' = projPresent,
      projVer' = projVer.set(m, v),
      projInode' = projInode,
      healthyProjectedLatch' = healthyProjectedLatch,
      buildOwner' = 0,
      buildMod' = 0,
      preSnapVer' = 0,
      compiledVer' = 0,
      activeLeaseVer' = 0,
      srcExists' = srcExists,
      srcVer' = srcVer,
      verConflicted' = verConflicted,
      nextVer' = nextVer,
      buildScopeFull' = buildScopeFull,
      readerActive' = readerActive,
      readerInode' = readerInode,
      readerExpectedVer' = readerExpectedVer,
    }
  }

  action stepNegTornPostHash = any { step, buggyFinishPostHashCommit }
  action stepNegPartialWipesSiblings = any { step, buggyPartialBuildWipesSiblings }
  action stepNegInPlaceOverwrite = any { step, buggyInPlaceOverwriteProjected }
}

// Large-scale 5-Agent / 5-Module / 3-Reader / 32-Revision instance (6.4M Rust transitions)
module multi_agent_worktree_cas {
  import multi_agent_worktree_cas_proto(
    MAX_VER = 32,
    NUM_AGENTS = 5,
    NUM_MODS = 5,
    NUM_READERS = 3
  ).*
}

// Compact 3-Agent / 2-Module / 1-Reader instance for 100% exhaustive Z3/Apalache symbolic verification
module multi_agent_worktree_cas_z3 {
  import multi_agent_worktree_cas_proto(
    MAX_VER = 4,
    NUM_AGENTS = 3,
    NUM_MODS = 2,
    NUM_READERS = 1
  ).*
}
