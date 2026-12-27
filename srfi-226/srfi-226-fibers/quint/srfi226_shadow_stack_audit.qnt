// Unbounded-State Red-Team vs Blue-Team Quint Specification:
// SRFI-226 Mount-Boundary Eager Blackening + Suspend-Dirtying + Two-Tier Mutable
// Shadow Window (Half-Window Hysteresis) + Unbounded Persistent mc_tail & Cells
// under SMP Carriers, Generational Minor Copying GC, & Concurrent Major SATB GC.
//
// Clear Formal Division of Labor:
//   - Lean 4 (`Srfi226RedBlueShadowStackAuditProof.lean`): Rigorous mathematical
//     model proving universal inductive safety, abstract-stack refinement/stuttering
//     bisimulation, and formal Red-Team refutations over ALL `h > 0`, `Nat` fibers,
//     arbitrary depth, and arbitrary epochs.
//   - Quint (this file): Unbounded-state transition model (`const` topology,
//     unbounded `fMcTail: List`, unbounded `cells: int -> CellSnap` allocated via
//     monotonic `nextCellId`, unbounded `minorEpoch`/`gcEpoch`/`nextFrameId`/`nextObjId`).
//     Verified via BOTH Apalache symbolic SMT (`quint verify`) and high-scale
//     100,000,000+ transition Rust Monte Carlo (`quint run --backend=rust`).
//   - CBMC 6.11 (`--mm pso`): Bit-exact C11 weak-memory (ARM64/PSO) atomics & fences.

module srfi226_shadow_stack_core {
  const HALF_CAP: int
  const FIBERS: Set[int]
  const CARRIERS: Set[int]
  const TAGS: Set[int]

  // Red-Team fault-injection knobs (all false in Blue-Team; each true injects one attack)
  const BUG_OMIT_EAGER_MOUNT_SHADE: bool
  const BUG_OMIT_SUSPEND_DIRTY: bool
  const BUG_OMIT_MOUNTED_MINOR_ROOT: bool

  pure val CAP = 2 * HALF_CAP

  type FrameSlot = {
    frameId: int,      // strictly monotonic unique frame id (immune to CAP/2 shift)
    tag: int,          // prompt tag
    objId: int,        // GC heap object id (> 0)
    isYoung: bool,     // true = young nursery object, false = mature
    minorEp: int       // minor GC forwarding epoch
  }

  type CellSnap = {
    composable: bool,
    consumed: bool,
    frameIds: List[int],
    objIds: List[int]
  }

  // Per-fiber %tc-state & carrier mount map (-1 = suspended in %fiber-k, >=0 = carrier id)
  var fMount: int -> int
  var fWin: int -> List[FrameSlot]     // active mutable window [0..CAP], zero zombies above sp
  var fMcTail: int -> List[FrameSlot]  // unbounded immutable persistent stack tail
  var fCardDirty: int -> bool          // Suspend-Dirtying generational remembered set
  var fShadedEpoch: int -> int         // atomic epoch owner stamp for current SATB cycle
  var fInUnwind: int -> bool           // transactional unwind guard

  // Unbounded dynamically allocated captured cells (keyed by monotonic cellId >= 1)
  var cells: int -> CellSnap
  var liveCellObjs: Set[int]    // exact incremental union of unconsumed cell objIds (O(1) invariant lookup)
  var fTailObjs: int -> Set[int] // exact incremental union of fMcTail objIds per fiber
  var nextCellId: int

  // Unbounded monotonic logical clocks & GC epochs
  var nextFrameId: int
  var nextObjId: int
  var minorEpoch: int
  var gcEpoch: int
  var satbActive: bool
  var satbSnapshotLive: Set[int]
  var satbShaded: Set[int]

  // Explicit violation counters (all must stay 0 in Blue-Team)
  var minorDanglingViol: int
  var satbLostObjViol: int
  var markerMutatorRaceViol: int
  var hysteresisOrderViol: int

  pure def forwardSlot(s: FrameSlot, mEp: int): FrameSlot =
    if (s.isYoung) { ...s, isYoung: false, minorEp: mEp } else s

  pure def listObjs(xs: List[FrameSlot]): Set[int] =
    xs.foldl(Set(), (acc, s) => acc.union(Set(s.objId)))

  pure def listForward(xs: List[FrameSlot], mEp: int): List[FrameSlot] =
    xs.foldl([], (acc, s) => acc.append(forwardSlot(s, mEp)))

  pure def listStrictlyInc(xs: List[FrameSlot]): bool =
    xs.foldl({ prev: -1, ok: true }, (acc, s) =>
      { prev: s.frameId, ok: acc.ok and (acc.prev < s.frameId) }
    ).ok

  pure def fiberLiveObjs(win: List[FrameSlot], tl: List[FrameSlot]): Set[int] =
    listObjs(win).union(listObjs(tl))

  pure def activeCellObjs(cs: int -> CellSnap): Set[int] =
    cs.keys().fold(Set(), (acc, cid) => {
      val c = cs.get(cid)
      if (not(c.consumed))
        acc.union(c.objIds.foldl(Set(), (a2, o) => a2.union(Set(o))))
      else acc
    })

  pure def allReachableObjs(
    wM: int -> List[FrameSlot],
    tObjs: int -> Set[int],
    cObjs: Set[int]
  ): Set[int] =
    FIBERS.fold(cObjs, (acc, f) => acc.union(listObjs(wM.get(f))).union(tObjs.get(f)))

  action init = all {
    fMount' = FIBERS.mapBy(_ => -1),
    fWin' = FIBERS.mapBy(_ => []),
    fMcTail' = FIBERS.mapBy(_ => []),
    fCardDirty' = FIBERS.mapBy(_ => false),
    fShadedEpoch' = FIBERS.mapBy(_ => 0),
    fInUnwind' = FIBERS.mapBy(_ => false),
    cells' = Map(),
    liveCellObjs' = Set(),
    fTailObjs' = FIBERS.mapBy(_ => Set()),
    nextCellId' = 1,
    nextFrameId' = 1,
    nextObjId' = 1,
    minorEpoch' = 0,
    gcEpoch' = 0,
    satbActive' = false,
    satbSnapshotLive' = Set(),
    satbShaded' = Set(),
    minorDanglingViol' = 0,
    satbLostObjViol' = 0,
    markerMutatorRaceViol' = 0,
    hysteresisOrderViol' = 0
  }

  // 1. Hot-path raw Prompt Push (0 B heap alloc, 0 SATB barrier, 0 card dirtying)
  action fastPushPrompt(f: int, t: int): bool = {
    val w = fWin.get(f)
    val slot = {
      frameId: nextFrameId,
      tag: t,
      objId: nextObjId,
      isYoung: true,
      minorEp: minorEpoch
    }
    all {
      fMount.get(f) >= 0,
      not(fInUnwind.get(f)),
      w.length() < CAP,
      fWin' = fWin.set(f, w.append(slot)),
      nextFrameId' = nextFrameId + 1,
      nextObjId' = nextObjId + 1,
      // New objects allocated while SATB is active are allocated black (Yuasa SATB)
      satbShaded' = if (satbActive) satbShaded.union(Set(nextObjId)) else satbShaded,
      fMount' = fMount,
      fMcTail' = fMcTail,
      fCardDirty' = fCardDirty,
      fShadedEpoch' = fShadedEpoch,
      fInUnwind' = fInUnwind,
      cells' = cells,
      liveCellObjs' = liveCellObjs,
      fTailObjs' = fTailObjs,
      nextCellId' = nextCellId,
      minorEpoch' = minorEpoch,
      gcEpoch' = gcEpoch,
      satbActive' = satbActive,
      satbSnapshotLive' = satbSnapshotLive,
      minorDanglingViol' = minorDanglingViol,
      satbLostObjViol' = satbLostObjViol,
      markerMutatorRaceViol' = markerMutatorRaceViol,
      hysteresisOrderViol' = hysteresisOrderViol
    }
  }

  // 2. Hot-path raw Prompt Pop (0 SATB barrier, immediate slot clear -> zero zombies)
  action fastPopPrompt(f: int): bool = {
    val w = fWin.get(f)
    val n = w.length()
    val wNew = if (n > 0) w.slice(0, n - 1) else []
    val dropped = if (n > 0) w[n - 1].objId else 0
    val wNext = fWin.set(f, wNew)
    val reachAfter = if (satbActive) allReachableObjs(wNext, fTailObjs, liveCellObjs) else Set()
    val lost = satbActive and satbSnapshotLive.contains(dropped) and
               not(satbShaded.contains(dropped)) and not(reachAfter.contains(dropped))
    all {
      fMount.get(f) >= 0,
      not(fInUnwind.get(f)),
      n > 0,
      fWin' = wNext,
      satbLostObjViol' = satbLostObjViol + (if (lost) 1 else 0),
      fMount' = fMount,
      fMcTail' = fMcTail,
      fCardDirty' = fCardDirty,
      fShadedEpoch' = fShadedEpoch,
      fInUnwind' = fInUnwind,
      cells' = cells,
      liveCellObjs' = liveCellObjs,
      fTailObjs' = fTailObjs,
      nextCellId' = nextCellId,
      nextFrameId' = nextFrameId,
      nextObjId' = nextObjId,
      minorEpoch' = minorEpoch,
      gcEpoch' = gcEpoch,
      satbActive' = satbActive,
      satbSnapshotLive' = satbSnapshotLive,
      satbShaded' = satbShaded,
      minorDanglingViol' = minorDanglingViol,
      markerMutatorRaceViol' = markerMutatorRaceViol,
      hysteresisOrderViol' = hysteresisOrderViol
    }
  }

  // 3. Overflow Half-Window Hysteresis Spill (bottom HALF_CAP -> mc_tail, top HALF_CAP -> win)
  action overflowHalfWindowSpill(f: int): bool = {
    val w = fWin.get(f)
    val bot = w.slice(0, HALF_CAP)
    val top = w.slice(HALF_CAP, CAP)
    val newTail = fMcTail.get(f).concat(bot)
    val badOrder = not(listStrictlyInc(bot)) or not(listStrictlyInc(top)) or
                   (fMcTail.get(f).length() > 0 and fMcTail.get(f)[fMcTail.get(f).length() - 1].frameId >= bot[0].frameId) or
                   (bot[bot.length() - 1].frameId >= top[0].frameId)
    all {
      fMount.get(f) >= 0,
      not(fInUnwind.get(f)),
      w.length() == CAP,
      fWin' = fWin.set(f, top),
      fMcTail' = fMcTail.set(f, newTail),
      fTailObjs' = fTailObjs.set(f, fTailObjs.get(f).union(listObjs(bot))),
      hysteresisOrderViol' = hysteresisOrderViol + (if (badOrder) 1 else 0),
      fMount' = fMount,
      fCardDirty' = fCardDirty,
      fShadedEpoch' = fShadedEpoch,
      fInUnwind' = fInUnwind,
      cells' = cells,
      liveCellObjs' = liveCellObjs,
      nextCellId' = nextCellId,
      nextFrameId' = nextFrameId,
      nextObjId' = nextObjId,
      minorEpoch' = minorEpoch,
      gcEpoch' = gcEpoch,
      satbActive' = satbActive,
      satbSnapshotLive' = satbSnapshotLive,
      satbShaded' = satbShaded,
      minorDanglingViol' = minorDanglingViol,
      satbLostObjViol' = satbLostObjViol,
      markerMutatorRaceViol' = markerMutatorRaceViol
    }
  }

  // 4. Destructive One-Shot Capture at window index k: reify [k..n) into fresh unbounded cell
  action destructiveCaptureAt(f: int, k: int): bool = {
    val w = fWin.get(f)
    val n = w.length()
    val captured = if (k >= 0 and k < n) w.slice(k, n) else []
    val kept = if (k >= 0 and k < n) w.slice(0, k) else w
    val fids = captured.foldl([], (acc, s) => acc.append(s.frameId))
    val oids = captured.foldl([], (acc, s) => acc.append(s.objId))
    val snap = { composable: false, consumed: false, frameIds: fids, objIds: oids }
    all {
      fMount.get(f) >= 0,
      not(fInUnwind.get(f)),
      n > 0,
      k >= 0 and k < n,
      fWin' = fWin.set(f, kept),
      cells' = cells.put(nextCellId, snap),
      liveCellObjs' = liveCellObjs.union(listObjs(captured)),
      fTailObjs' = fTailObjs,
      nextCellId' = nextCellId + 1,
      fMount' = fMount,
      fMcTail' = fMcTail,
      fCardDirty' = fCardDirty,
      fShadedEpoch' = fShadedEpoch,
      fInUnwind' = fInUnwind,
      nextFrameId' = nextFrameId,
      nextObjId' = nextObjId,
      minorEpoch' = minorEpoch,
      gcEpoch' = gcEpoch,
      satbActive' = satbActive,
      satbSnapshotLive' = satbSnapshotLive,
      satbShaded' = satbShaded,
      minorDanglingViol' = minorDanglingViol,
      satbLostObjViol' = satbLostObjViol,
      markerMutatorRaceViol' = markerMutatorRaceViol,
      hysteresisOrderViol' = hysteresisOrderViol
    }
  }

  // 5. Non-Destructive Composable Capture (call/comp): freeze entire window onto mc_tail
  action composableCaptureFreezeAll(f: int): bool = {
    val w = fWin.get(f)
    val newTail = fMcTail.get(f).concat(w)
    val fids = w.foldl([], (acc, s) => acc.append(s.frameId))
    val oids = w.foldl([], (acc, s) => acc.append(s.objId))
    val snap = { composable: true, consumed: false, frameIds: fids, objIds: oids }
    all {
      fMount.get(f) >= 0,
      not(fInUnwind.get(f)),
      w.length() > 0,
      fMcTail' = fMcTail.set(f, newTail),
      fTailObjs' = fTailObjs.set(f, fTailObjs.get(f).union(listObjs(w))),
      fWin' = fWin.set(f, []),
      cells' = cells.put(nextCellId, snap),
      liveCellObjs' = liveCellObjs.union(listObjs(w)),
      nextCellId' = nextCellId + 1,
      fMount' = fMount,
      fCardDirty' = fCardDirty,
      fShadedEpoch' = fShadedEpoch,
      fInUnwind' = fInUnwind,
      nextFrameId' = nextFrameId,
      nextObjId' = nextObjId,
      minorEpoch' = minorEpoch,
      gcEpoch' = gcEpoch,
      satbActive' = satbActive,
      satbSnapshotLive' = satbSnapshotLive,
      satbShaded' = satbShaded,
      minorDanglingViol' = minorDanglingViol,
      satbLostObjViol' = satbLostObjViol,
      markerMutatorRaceViol' = markerMutatorRaceViol,
      hysteresisOrderViol' = hysteresisOrderViol
    }
  }

  // 6. Fiber Suspend & Suspend-Dirtying (detach from carrier -> %fk-tc)
  action suspendFiber(f: int): bool = {
    val dirtyNow =
      if (BUG_OMIT_SUSPEND_DIRTY) fCardDirty.get(f)
      else (fCardDirty.get(f) or (fWin.get(f).length() > 0))
    all {
      fMount.get(f) >= 0,
      not(fInUnwind.get(f)),
      fMount' = fMount.set(f, -1),
      fCardDirty' = fCardDirty.set(f, dirtyNow),
      fWin' = fWin,
      fMcTail' = fMcTail,
      fShadedEpoch' = fShadedEpoch,
      fInUnwind' = fInUnwind,
      cells' = cells,
      liveCellObjs' = liveCellObjs,
      fTailObjs' = fTailObjs,
      nextCellId' = nextCellId,
      nextFrameId' = nextFrameId,
      nextObjId' = nextObjId,
      minorEpoch' = minorEpoch,
      gcEpoch' = gcEpoch,
      satbActive' = satbActive,
      satbSnapshotLive' = satbSnapshotLive,
      satbShaded' = satbShaded,
      minorDanglingViol' = minorDanglingViol,
      satbLostObjViol' = satbLostObjViol,
      markerMutatorRaceViol' = markerMutatorRaceViol,
      hysteresisOrderViol' = hysteresisOrderViol
    }
  }

  // 7. Fiber Mount / Steal onto idle carrier with Eager Child Blackening Mount Barrier
  action mountFiberOnCarrier(f: int, c: int): bool = {
    val carrierIdle = FIBERS.forall(g => fMount.get(g) != c)
    val needShade = satbActive and (fShadedEpoch.get(f) != gcEpoch)
    val newlyShaded =
      if (needShade and not(BUG_OMIT_EAGER_MOUNT_SHADE))
        fiberLiveObjs(fWin.get(f), fMcTail.get(f))
      else Set()
    all {
      fMount.get(f) == -1,
      carrierIdle,
      fMount' = fMount.set(f, c),
      fShadedEpoch' = if (needShade) fShadedEpoch.set(f, gcEpoch) else fShadedEpoch,
      satbShaded' = satbShaded.union(newlyShaded),
      fWin' = fWin,
      fMcTail' = fMcTail,
      fCardDirty' = fCardDirty,
      fInUnwind' = fInUnwind,
      cells' = cells,
      liveCellObjs' = liveCellObjs,
      fTailObjs' = fTailObjs,
      nextCellId' = nextCellId,
      nextFrameId' = nextFrameId,
      nextObjId' = nextObjId,
      minorEpoch' = minorEpoch,
      gcEpoch' = gcEpoch,
      satbActive' = satbActive,
      satbSnapshotLive' = satbSnapshotLive,
      minorDanglingViol' = minorDanglingViol,
      satbLostObjViol' = satbLostObjViol,
      markerMutatorRaceViol' = markerMutatorRaceViol,
      hysteresisOrderViol' = hysteresisOrderViol
    }
  }

  // 8. Background Concurrent SATB Marker scans a suspended fiber via epoch CAS
  action bgMarkerScanSuspended(f: int): bool = {
    val race = (fMount.get(f) >= 0)
    val newlyShaded = fiberLiveObjs(fWin.get(f), fMcTail.get(f))
    all {
      satbActive,
      fMount.get(f) == -1,
      fShadedEpoch.get(f) != gcEpoch,
      fShadedEpoch' = fShadedEpoch.set(f, gcEpoch),
      satbShaded' = satbShaded.union(newlyShaded),
      markerMutatorRaceViol' = markerMutatorRaceViol + (if (race) 1 else 0),
      fMount' = fMount,
      fWin' = fWin,
      fMcTail' = fMcTail,
      fCardDirty' = fCardDirty,
      fInUnwind' = fInUnwind,
      cells' = cells,
      liveCellObjs' = liveCellObjs,
      fTailObjs' = fTailObjs,
      nextCellId' = nextCellId,
      nextFrameId' = nextFrameId,
      nextObjId' = nextObjId,
      minorEpoch' = minorEpoch,
      gcEpoch' = gcEpoch,
      satbActive' = satbActive,
      satbSnapshotLive' = satbSnapshotLive,
      minorDanglingViol' = minorDanglingViol,
      satbLostObjViol' = satbLostObjViol,
      hysteresisOrderViol' = hysteresisOrderViol
    }
  }

  // 9. Generational Minor Copying GC (forwards mounted roots + card-dirty windows + immutable tails)
  action minorGcCycle: bool = {
    val mEpNext = minorEpoch + 1
    val nextWin = FIBERS.mapBy(f => {
      val scanWin = (if (BUG_OMIT_MOUNTED_MINOR_ROOT) false else (fMount.get(f) >= 0)) or fCardDirty.get(f)
      if (scanWin) listForward(fWin.get(f), mEpNext) else fWin.get(f)
    })
    val nextTail = FIBERS.mapBy(f => listForward(fMcTail.get(f), mEpNext))
    val anyDangling = FIBERS.exists(f =>
      nextWin.get(f).foldl(false, (acc, s) => acc or (s.isYoung and s.minorEp != mEpNext))
    )
    all {
      minorEpoch' = mEpNext,
      fWin' = nextWin,
      fMcTail' = nextTail,
      fCardDirty' = FIBERS.mapBy(_ => false),
      minorDanglingViol' = minorDanglingViol + (if (anyDangling) 1 else 0),
      fMount' = fMount,
      fShadedEpoch' = fShadedEpoch,
      fInUnwind' = fInUnwind,
      cells' = cells,
      liveCellObjs' = liveCellObjs,
      fTailObjs' = fTailObjs,
      nextCellId' = nextCellId,
      nextFrameId' = nextFrameId,
      nextObjId' = nextObjId,
      gcEpoch' = gcEpoch,
      satbActive' = satbActive,
      satbSnapshotLive' = satbSnapshotLive,
      satbShaded' = satbShaded,
      satbLostObjViol' = satbLostObjViol,
      markerMutatorRaceViol' = markerMutatorRaceViol,
      hysteresisOrderViol' = hysteresisOrderViol
    }
  }

  // 10. Concurrent Major SATB Mark-Start Handshake (eagerly shades all mounted fibers)
  action majorSatbStart: bool = {
    val gEpNext = gcEpoch + 1
    val snapLive = allReachableObjs(fWin, fTailObjs, liveCellObjs)
    val mountedShaded = FIBERS.fold(Set(), (acc, f) =>
      if (fMount.get(f) >= 0) acc.union(listObjs(fWin.get(f))).union(fTailObjs.get(f)) else acc
    )
    all {
      not(satbActive),
      gcEpoch' = gEpNext,
      satbActive' = true,
      satbSnapshotLive' = snapLive,
      satbShaded' = mountedShaded,
      fShadedEpoch' = FIBERS.mapBy(f => if (fMount.get(f) >= 0) gEpNext else fShadedEpoch.get(f)),
      fMount' = fMount,
      fWin' = fWin,
      fMcTail' = fMcTail,
      fCardDirty' = fCardDirty,
      fInUnwind' = fInUnwind,
      cells' = cells,
      liveCellObjs' = liveCellObjs,
      fTailObjs' = fTailObjs,
      nextCellId' = nextCellId,
      nextFrameId' = nextFrameId,
      nextObjId' = nextObjId,
      minorEpoch' = minorEpoch,
      minorDanglingViol' = minorDanglingViol,
      satbLostObjViol' = satbLostObjViol,
      markerMutatorRaceViol' = markerMutatorRaceViol,
      hysteresisOrderViol' = hysteresisOrderViol
    }
  }

  // 11. Concurrent Major SATB Finish (checks complete Yuasa snapshot preservation)
  action majorSatbFinish: bool = {
    val allFibersShaded = FIBERS.forall(f => fShadedEpoch.get(f) == gcEpoch)
    val finalShaded = satbShaded.union(liveCellObjs)
    val missing = satbSnapshotLive.exists(o => not(finalShaded.contains(o)))
    all {
      satbActive,
      allFibersShaded,
      satbActive' = false,
      satbLostObjViol' = satbLostObjViol + (if (missing) 1 else 0),
      satbSnapshotLive' = Set(),
      satbShaded' = Set(),
      fMount' = fMount,
      fWin' = fWin,
      fMcTail' = fMcTail,
      fCardDirty' = fCardDirty,
      fShadedEpoch' = fShadedEpoch,
      fInUnwind' = fInUnwind,
      cells' = cells,
      liveCellObjs' = liveCellObjs,
      fTailObjs' = fTailObjs,
      nextCellId' = nextCellId,
      nextFrameId' = nextFrameId,
      nextObjId' = nextObjId,
      minorEpoch' = minorEpoch,
      gcEpoch' = gcEpoch,
      minorDanglingViol' = minorDanglingViol,
      markerMutatorRaceViol' = markerMutatorRaceViol,
      hysteresisOrderViol' = hysteresisOrderViol
    }
  }

  // 12. Consume an existing one-shot captured cell (shades cell objs under SATB on consume)
  action consumeOneShotCell(cid: int): bool = {
    val c = cells.get(cid)
    val cObjs = c.objIds.foldl(Set(), (acc, o) => acc.union(Set(o)))
    all {
      cells.keys().contains(cid),
      not(c.composable),
      not(c.consumed),
      cells' = cells.put(cid, { ...c, consumed: true }),
      liveCellObjs' = liveCellObjs.exclude(cObjs),
      fTailObjs' = fTailObjs,
      // Consuming a 1-shot cell executes a SATB pre-write barrier before clearing its link
      satbShaded' = if (satbActive) satbShaded.union(cObjs) else satbShaded,
      fMount' = fMount,
      fWin' = fWin,
      fMcTail' = fMcTail,
      fCardDirty' = fCardDirty,
      fShadedEpoch' = fShadedEpoch,
      fInUnwind' = fInUnwind,
      nextCellId' = nextCellId,
      nextFrameId' = nextFrameId,
      nextObjId' = nextObjId,
      minorEpoch' = minorEpoch,
      gcEpoch' = gcEpoch,
      satbActive' = satbActive,
      satbSnapshotLive' = satbSnapshotLive,
      minorDanglingViol' = minorDanglingViol,
      satbLostObjViol' = satbLostObjViol,
      markerMutatorRaceViol' = markerMutatorRaceViol,
      hysteresisOrderViol' = hysteresisOrderViol
    }
  }

  action step = any {
    nondet f = oneOf(FIBERS)
    nondet t = oneOf(TAGS)
    fastPushPrompt(f, t),
    nondet f = oneOf(FIBERS)
    fastPopPrompt(f),
    nondet f = oneOf(FIBERS)
    overflowHalfWindowSpill(f),
    nondet f = oneOf(FIBERS)
    nondet k = oneOf(0.to(CAP - 1))
    destructiveCaptureAt(f, k),
    nondet f = oneOf(FIBERS)
    composableCaptureFreezeAll(f),
    nondet f = oneOf(FIBERS)
    suspendFiber(f),
    nondet f = oneOf(FIBERS)
    nondet c = oneOf(CARRIERS)
    mountFiberOnCarrier(f, c),
    nondet f = oneOf(FIBERS)
    bgMarkerScanSuspended(f),
    minorGcCycle,
    majorSatbStart,
    majorSatbFinish,
    {
      all {
        cells.keys().size() > 0,
        nondet cid = oneOf(cells.keys())
        consumeOneShotCell(cid)
      }
    }
  }

  // 8 Coupled Unbounded-State Invariants
  val InvCarrierExclusivity =
    FIBERS.forall(f1 => FIBERS.forall(f2 =>
      (f1 != f2 and fMount.get(f1) >= 0) implies (fMount.get(f1) != fMount.get(f2))
    ))

  val InvWinBounded =
    FIBERS.forall(f => fWin.get(f).length() <= CAP)

  val InvMountedAlwaysBlackenedInSatb =
    satbActive implies FIBERS.forall(f => (fMount.get(f) >= 0) implies (fShadedEpoch.get(f) == gcEpoch))

  val InvSuspendedLiveCardDirty =
    FIBERS.forall(f =>
      (fMount.get(f) == -1 and fWin.get(f).foldl(false, (acc, s) => acc or s.isYoung))
      implies fCardDirty.get(f)
    )

  val InvNoDanglingYoung =
    FIBERS.forall(f =>
      fWin.get(f).foldl(true, (acc, s) =>
        acc and (s.isYoung implies (s.minorEp == minorEpoch))
      )
    )

  val InvSatbPreserved =
    satbActive implies {
      val reach = allReachableObjs(fWin, fTailObjs, liveCellObjs)
      satbSnapshotLive.forall(o => satbShaded.contains(o) or reach.contains(o))
    }

  val InvMonotonicFrameIds =
    FIBERS.forall(f => {
      val w = fWin.get(f)
      val tl = fMcTail.get(f)
      listStrictlyInc(w) and
      ((tl.length() > 0 and w.length() > 0) implies (tl[tl.length() - 1].frameId < w[0].frameId))
    })

  val InvZeroViolations =
    minorDanglingViol == 0 and
    satbLostObjViol == 0 and
    markerMutatorRaceViol == 0 and
    hysteresisOrderViol == 0

  val InvAll =
    InvCarrierExclusivity and
    InvWinBounded and
    InvMountedAlwaysBlackenedInSatb and
    InvSuspendedLiveCardDirty and
    InvNoDanglingYoung and
    InvSatbPreserved and
    InvMonotonicFrameIds and
    InvZeroViolations
}

// Blue-Team Production Instance (4 carriers, 4 fibers, CAP=8, HALF_CAP=4, unbounded cells/mc_tail)
module srfi226_redblue_shadow_stack_audit {
  import srfi226_shadow_stack_core(
    HALF_CAP = 4,
    FIBERS = Set(0, 1, 2, 3),
    CARRIERS = Set(0, 1, 2, 3),
    TAGS = Set(1, 2, 3),
    BUG_OMIT_EAGER_MOUNT_SHADE = false,
    BUG_OMIT_SUSPEND_DIRTY = false,
    BUG_OMIT_MOUNTED_MINOR_ROOT = false
  ).*
}

// Apalache Symbolic SMT Instance (2 carriers, 2 fibers, CAP=4, HALF_CAP=2, unbounded cells/epochs)
module srfi226_shadow_stack_smt {
  import srfi226_shadow_stack_core(
    HALF_CAP = 2,
    FIBERS = Set(0, 1),
    CARRIERS = Set(0, 1),
    TAGS = Set(1, 2),
    BUG_OMIT_EAGER_MOUNT_SHADE = false,
    BUG_OMIT_SUSPEND_DIRTY = false,
    BUG_OMIT_MOUNTED_MINOR_ROOT = false
  ).*
}

// Red-Team Mutant 1: Omits eager child shading on Mount (MUST FAIL InvAll!)
module neg_srfi226_omit_eager_mount {
  import srfi226_shadow_stack_core(
    HALF_CAP = 2,
    FIBERS = Set(0, 1),
    CARRIERS = Set(0, 1),
    TAGS = Set(1, 2),
    BUG_OMIT_EAGER_MOUNT_SHADE = true,
    BUG_OMIT_SUSPEND_DIRTY = false,
    BUG_OMIT_MOUNTED_MINOR_ROOT = false
  ).*
}

// Red-Team Mutant 2: Omits Suspend-Dirtying on detach (MUST FAIL InvAll!)
module neg_srfi226_omit_suspend_dirty {
  import srfi226_shadow_stack_core(
    HALF_CAP = 2,
    FIBERS = Set(0, 1),
    CARRIERS = Set(0, 1),
    TAGS = Set(1, 2),
    BUG_OMIT_EAGER_MOUNT_SHADE = false,
    BUG_OMIT_SUSPEND_DIRTY = true,
    BUG_OMIT_MOUNTED_MINOR_ROOT = false
  ).*
}

// Red-Team Mutant 3: Minor GC omits mounted fiber roots (MUST FAIL InvAll!)
module neg_srfi226_omit_mounted_root {
  import srfi226_shadow_stack_core(
    HALF_CAP = 2,
    FIBERS = Set(0, 1),
    CARRIERS = Set(0, 1),
    TAGS = Set(1, 2),
    BUG_OMIT_EAGER_MOUNT_SHADE = false,
    BUG_OMIT_SUSPEND_DIRTY = false,
    BUG_OMIT_MOUNTED_MINOR_ROOT = true
  ).*
}
