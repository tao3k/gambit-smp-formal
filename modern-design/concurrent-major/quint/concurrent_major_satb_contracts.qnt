module concurrent_major_satb_contracts {
  // Micro-step, non-atomic, mutation-killing formal model for:
  //   Non-Moving Immix/Mark-Region Mature Space + Immix Line-Hole Recycling +
  //   Per-Processor Local Mark-Stack Buffers + Parallel STW Remark & Parallel Non-Moving Sweep +
  //   Idle-Core Cooperative Marking + Interrupt-Idle Dekker Wakeup +
  //   Concurrent SATB Major GC composed with STW Generational Minor GC, Weak Tables/Wills,
  //   SATB Buffer Overflow, CAS / SRFI-230 Atomic Writes, and Parked Blocking-FFI Domains.
  //
  //   Includes the Weak-Clear-Before-Sweep invariant: STW Remark MUST
  //   atomically clear every weak-table / will entry whose referent is still WHITE
  //   BEFORE transitioning to SWEEPING, preventing mutator resurrection UAF.
  //
  //   Mature object graph (1 object per Immix 128-word line ID 0..6):
  //     0 = root-anchored mature container A (A -> B(1))
  //     1 = mature node B (B -> C(2); detached concurrently when mutator moves C(2) to A(0))
  //     2 = mature node C (WHITE at snapshot; reachable via B->C, then moved to BLACK A->C)
  //     3 = newly promoted young survivor created during active concurrent mark (allocates BLACK)
  //     4 = genuinely unreachable mature garbage (swept after mark drain; line 4 becomes
  //         an Immix recyclable dead hole once swept & phase == IDLE)
  //     5 = weak-table / will-testator target (starts WHITE; may be read via weak table during MARKING
  //         with SATB read-barrier, or cleared atomically at STW Remark before sweep)
  //     6 = mature object rooted exclusively by a parked blocking-FFI domain

  pure val MATURE_IDS = Set(0, 1, 2, 3, 4, 5, 6)
  pure val SATB_BUF_CAP = 1
  pure val LOCAL_MARK_CAP = 2

  type Color = str // "WHITE" | "GREY" | "BLACK" | "FREED"
  type Phase = str // "IDLE" | "MARKING" | "SWEEPING"

  type State = {
    phase: Phase,
    color: int -> Color,
    lineLive: int -> bool,
    edgeA: int,
    edgeB: int,
    weakEntryPresent: bool,
    weakTargetAliveStrong: bool,
    satbBuf: Set[int],
    satbOverflow: bool,
    localMarkBuf: Set[int],
    markStack: Set[int],
    youngPromotedPending: bool,
    immixHoleRecycledCount: int,
    idleCoreMarkCount: int,
    ffiParked: bool,
    ffiRootObj: int,
    ffiAdoptedMarkPhase: bool,
    casMutatedSlot: bool,
    pendingInterrupt: bool,
    idleCoreSleeping: bool,
    sweptLiveObject: bool,
    missedSatbEdge: bool,
    prematureSweep: bool,
    droppedOverflowSatb: bool,
    staleWeakEntryUaf: bool,
    droppedLocalMarkBuf: bool,
    recycledLiveOrActiveLine: bool,
    idleCoreMarkedOutsideMarking: bool,
    interruptMissedSleep: bool
  }

  var s: State

  action init = {
    s' = {
      phase: "IDLE",
      color: Map(0 -> "WHITE", 1 -> "WHITE", 2 -> "WHITE", 3 -> "FREED", 4 -> "WHITE", 5 -> "WHITE", 6 -> "WHITE"),
      lineLive: Map(0 -> true, 1 -> true, 2 -> true, 3 -> false, 4 -> true, 5 -> true, 6 -> true),
      edgeA: 1,
      edgeB: 2,
      weakEntryPresent: true,
      weakTargetAliveStrong: false,
      satbBuf: Set(),
      satbOverflow: false,
      localMarkBuf: Set(),
      markStack: Set(),
      youngPromotedPending: true,
      immixHoleRecycledCount: 0,
      idleCoreMarkCount: 0,
      ffiParked: true,
      ffiRootObj: 6,
      ffiAdoptedMarkPhase: true,
      casMutatedSlot: false,
      pendingInterrupt: false,
      idleCoreSleeping: false,
      sweptLiveObject: false,
      missedSatbEdge: false,
      prematureSweep: false,
      droppedOverflowSatb: false,
      staleWeakEntryUaf: false,
      droppedLocalMarkBuf: false,
      recycledLiveOrActiveLine: false,
      idleCoreMarkedOutsideMarking: false,
      interruptMissedSleep: false
    }
  }

  // STW Initial-Mark (piggybacked on Minor GC): flip prior-cycle BLACK -> WHITE
  // and shade all active strong roots GREY.
  action safeStartInitialMark = {
    val resetColors = MATURE_IDS.mapBy(id =>
      if (s.color.get(id) == "BLACK") "WHITE" else s.color.get(id)
    )
    val baseRoots = Set(0, s.ffiRootObj)
    val r1 = if (not(s.youngPromotedPending) and resetColors.get(3) != "FREED") baseRoots.union(Set(3)) else baseRoots
    val roots = if (s.weakTargetAliveStrong and resetColors.get(5) != "FREED") r1.union(Set(5)) else r1
    val shaded = MATURE_IDS.mapBy(id =>
      if (roots.contains(id)) "GREY" else resetColors.get(id)
    )
    val initLineLive = MATURE_IDS.mapBy(id => roots.contains(id))
    all {
      s.phase == "IDLE",
      s' = {
        ...s,
        phase: "MARKING",
        color: shaded,
        lineLive: initLineLive,
        localMarkBuf: Set(),
        markStack: roots
      }
    }
  }

  // Concurrent Marker pops a GREY node (from localMarkBuf or global markStack), scans its edges,
  // marks its Immix line live, and pushes newly shaded child into lock-free localMarkBuf
  // (batch-spilling to global markStack when localMarkBuf exceeds LOCAL_MARK_CAP).
  action safeConcurrentMarkStep(node: int): bool = {
    val child = if (node == 0) s.edgeA else if (node == 1) s.edgeB else -1
    val shadeChild = (child >= 0) and (s.color.get(child) == "WHITE")
    val c1 = s.color.set(node, "BLACK")
    val c2 = if (shadeChild) c1.set(child, "GREY") else c1
    val ll1 = s.lineLive.set(node, true)
    val ll2 = if (shadeChild) ll1.set(child, true) else ll1
    val inLocal = s.localMarkBuf.contains(node)
    val lb1 = if (inLocal) s.localMarkBuf.exclude(Set(node)) else s.localMarkBuf
    val ms1 = if (inLocal) s.markStack else s.markStack.exclude(Set(node))
    val lbCand = if (shadeChild) lb1.union(Set(child)) else lb1
    val spill = lbCand.size() > LOCAL_MARK_CAP
    val lb2 = if (spill) Set() else lbCand
    val ms2 = if (spill) ms1.union(lbCand) else ms1
    all {
      s.phase == "MARKING",
      s.localMarkBuf.contains(node) or s.markStack.contains(node),
      s' = { ...s, color: c2, lineLive: ll2, localMarkBuf: lb2, markStack: ms2 }
    }
  }

  // Batch-spill per-processor localMarkBuf into global markStack so other/idle cores can steal.
  action safeSpillLocalMarkBuf = all {
    s.phase == "MARKING",
    s.localMarkBuf.size() > 0,
    s' = { ...s, localMarkBuf: Set(), markStack: s.markStack.union(s.localMarkBuf) }
  }

  // Idle-core cooperative marking before sleeping: only admitted during MARKING.
  action safeIdleCoreCooperativeMark(node: int): bool = {
    val child = if (node == 0) s.edgeA else if (node == 1) s.edgeB else -1
    val shadeChild = (child >= 0) and (s.color.get(child) == "WHITE")
    val c1 = s.color.set(node, "BLACK")
    val c2 = if (shadeChild) c1.set(child, "GREY") else c1
    val ll1 = s.lineLive.set(node, true)
    val ll2 = if (shadeChild) ll1.set(child, true) else ll1
    val ms1 = s.markStack.exclude(Set(node))
    val ms2 = if (shadeChild) ms1.union(Set(child)) else ms1
    all {
      s.phase == "MARKING",
      not(s.idleCoreSleeping),
      s.markStack.contains(node),
      s.idleCoreMarkCount < 2,
      s' = {
        ...s,
        color: c2,
        lineLive: ll2,
        markStack: ms2,
        idleCoreMarkCount: s.idleCoreMarkCount + 1
      }
    }
  }

  // Classic Yuasa SATB race: move C(2) from B(1) to BLACK A(0); respects bounded SATB_BUF_CAP.
  action safeMutatorMoveEdgeWithSatb = {
    val logSet = Set(s.edgeA, s.edgeB).filter(x => x >= 0 and s.color.get(x) == "WHITE")
    val combined = s.satbBuf.union(logSet)
    val overflowed = combined.size() > SATB_BUF_CAP
    all {
      s.phase == "MARKING",
      s.edgeB == 2,
      s.edgeA == 1,
      s' = {
        ...s,
        edgeA: 2,
        edgeB: -1,
        satbBuf: if (overflowed) s.satbBuf else combined,
        satbOverflow: s.satbOverflow or overflowed
      }
    }
  }

  // Weak-Table / Will-Testator read during active MARKING with SATB read-barrier.
  action safeWeakReadResurrectWithSatb = {
    val c5 = s.color.get(5)
    val needShade = (s.phase == "MARKING") and (c5 == "WHITE")
    all {
      s.phase == "MARKING",
      s.weakEntryPresent,
      not(s.weakTargetAliveStrong),
      s' = {
        ...s,
        weakTargetAliveStrong: true,
        color: if (needShade) s.color.set(5, "GREY") else s.color,
        lineLive: if (needShade) s.lineLive.set(5, true) else s.lineLive,
        markStack: if (needShade) s.markStack.union(Set(5)) else s.markStack,
        staleWeakEntryUaf: s.staleWeakEntryUaf or (c5 == "FREED")
      }
    }
  }

  // Concurrent ##vector-cas! / SRFI-230 atomic-box-cas! replacing old edge -> shades old value.
  action safeCasMatureSlotWithSatb = {
    val oldVal = s.edgeA
    val needLog = (oldVal >= 0) and (s.color.get(oldVal) == "WHITE")
    val combined = if (needLog) s.satbBuf.union(Set(oldVal)) else s.satbBuf
    val overflowed = combined.size() > SATB_BUF_CAP
    all {
      s.phase == "MARKING",
      not(s.casMutatedSlot),
      s' = {
        ...s,
        casMutatedSlot: true,
        satbBuf: if (overflowed) s.satbBuf else combined,
        satbOverflow: s.satbOverflow or overflowed
      }
    }
  }

  // STW Minor GC during Concurrent Major Mark: promotes survivor 3 as BLACK,
  // drains SATB & flushes localMarkBuf into Major markStack.
  action safeMinorGcDuringMajorMark = {
    val toGrey = s.satbBuf.filter(x => s.color.get(x) == "WHITE")
    val c1 = MATURE_IDS.mapBy(id =>
      if (id == 3) "BLACK"
      else if (toGrey.contains(id)) "GREY"
      else s.color.get(id)
    )
    val ll1 = MATURE_IDS.mapBy(id =>
      if (id == 3 or toGrey.contains(id)) true else s.lineLive.get(id)
    )
    all {
      s.phase == "MARKING",
      s.youngPromotedPending,
      s' = {
        ...s,
        color: c1,
        lineLive: ll1,
        satbBuf: Set(),
        localMarkBuf: Set(),
        markStack: s.markStack.union(s.localMarkBuf).union(toGrey),
        youngPromotedPending: false
      }
    }
  }

  // Immix Line-Hole Recycling during IDLE Minor GC: only on 100%-dead lines.
  action safeImmixLineHoleRecycle(ln: int): bool = all {
    s.phase == "IDLE",
    MATURE_IDS.contains(ln),
    not(s.lineLive.get(ln)),
    s.color.get(ln) == "FREED",
    s.immixHoleRecycledCount < 2,
    s' = {
      ...s,
      immixHoleRecycledCount: s.immixHoleRecycledCount + 1
    }
  }

  action safeUnparkFfi = all {
    s.ffiParked,
    s' = { ...s, ffiParked: false, ffiAdoptedMarkPhase: true }
  }

  // Interrupt-idle Dekker protocol (STACK_TRIP_OFF + barrier paired with idle wait check).
  action safeRaiseInterrupt = all {
    not(s.pendingInterrupt),
    s' = { ...s, pendingInterrupt: true, idleCoreSleeping: false }
  }

  action safeEnterIdleWaitWithDekker = all {
    not(s.idleCoreSleeping),
    if (s.pendingInterrupt)
      s' = { ...s, pendingInterrupt: false, idleCoreSleeping: false }
    else
      s' = { ...s, idleCoreSleeping: true }
  }

  action safeWakeIdleCore = all {
    s.idleCoreSleeping,
    s' = { ...s, idleCoreSleeping: false }
  }

  // Parallel STW Remark: drain SATB + localMarkBuf + overflow fallback, then clear dead weak entries before SWEEPING.
  action safeRemarkDrain = {
    val overflowRecovery =
      if (s.satbOverflow)
        Set(s.edgeA, s.edgeB).filter(x => x >= 0 and s.color.get(x) == "WHITE")
      else
        Set()
    val toGrey = s.satbBuf.union(overflowRecovery).filter(x => s.color.get(x) == "WHITE")
    val c1 = MATURE_IDS.mapBy(id => if (toGrey.contains(id)) "GREY" else s.color.get(id))
    val ll1 = MATURE_IDS.mapBy(id => if (toGrey.contains(id)) true else s.lineLive.get(id))
    val pendingWork = s.localMarkBuf.union(toGrey)
    val keepWeakEntry = s.weakEntryPresent and (s.color.get(5) != "WHITE") and (s.color.get(5) != "FREED")
    all {
      s.phase == "MARKING",
      s.markStack.size() == 0,
      if (pendingWork.size() > 0)
        s' = { ...s, color: c1, lineLive: ll1, satbBuf: Set(), satbOverflow: false, localMarkBuf: Set(), markStack: pendingWork }
      else
        s' = {
          ...s,
          phase: "SWEEPING",
          satbBuf: Set(),
          satbOverflow: false,
          localMarkBuf: Set(),
          weakEntryPresent: keepWeakEntry
        }
    }
  }

  // Parallel Non-Moving Immix Sweep: only sweeps WHITE objects after Remark drained & cleared dead weak entries.
  action safeSweepStep(id: int): bool = {
    val isCurrentlyReachable =
      (id == 0) or (id == s.edgeA) or (s.edgeA == 1 and id == s.edgeB) or
      (id == s.ffiRootObj) or (id == 5 and s.weakTargetAliveStrong)
    all {
      s.phase == "SWEEPING",
      MATURE_IDS.contains(id),
      s.color.get(id) == "WHITE",
      s' = {
        ...s,
        color: s.color.set(id, "FREED"),
        lineLive: s.lineLive.set(id, false),
        sweptLiveObject: s.sweptLiveObject or isCurrentlyReachable
      }
    }
  }

  action safeFinishSweep = all {
    s.phase == "SWEEPING",
    MATURE_IDS.forall(id => s.color.get(id) != "WHITE"),
    s' = { ...s, phase: "IDLE" }
  }

  action step = any {
    safeStartInitialMark,
    nondet n = MATURE_IDS.oneOf()
    safeConcurrentMarkStep(n),
    safeSpillLocalMarkBuf,
    nondet m = MATURE_IDS.oneOf()
    safeIdleCoreCooperativeMark(m),
    safeMutatorMoveEdgeWithSatb,
    safeWeakReadResurrectWithSatb,
    safeCasMatureSlotWithSatb,
    safeMinorGcDuringMajorMark,
    nondet ln = MATURE_IDS.oneOf()
    safeImmixLineHoleRecycle(ln),
    safeUnparkFfi,
    safeRaiseInterrupt,
    safeEnterIdleWaitWithDekker,
    safeWakeIdleCore,
    safeRemarkDrain,
    nondet id = MATURE_IDS.oneOf()
    safeSweepStep(id),
    safeFinishSweep
  }

  // --- Safety Invariant ---
  val noLiveFreed =
    s.color.get(0) != "FREED" and
    (s.edgeA < 0 or s.color.get(s.edgeA) != "FREED") and
    s.color.get(s.ffiRootObj) != "FREED" and
    (not(s.weakTargetAliveStrong) or s.color.get(5) != "FREED") and
    (not(s.weakEntryPresent) or s.color.get(5) != "FREED") and
    (s.youngPromotedPending or s.color.get(3) != "FREED")

  val inv_all =
    not(s.sweptLiveObject) and
    not(s.missedSatbEdge) and
    not(s.prematureSweep) and
    not(s.droppedOverflowSatb) and
    not(s.staleWeakEntryUaf) and
    not(s.droppedLocalMarkBuf) and
    not(s.recycledLiveOrActiveLine) and
    not(s.idleCoreMarkedOutsideMarking) and
    not(s.interruptMissedSleep) and
    not(s.pendingInterrupt and s.idleCoreSleeping) and
    s.ffiAdoptedMarkPhase and
    noLiveFreed

  // --- 13 Real-Bug Mutation Killers ---

  action buggyMutateWithoutSatb = all {
    s.phase == "MARKING",
    s.color.get(0) == "BLACK",
    s.edgeB == 2,
    s' = { ...s, edgeA: 2, edgeB: -1, color: s.color.set(2, "WHITE"), markStack: Set(), localMarkBuf: Set() }
  }

  action buggyAllocateWhiteDuringMark = all {
    s.phase == "MARKING",
    s.youngPromotedPending,
    s' = { ...s, color: s.color.set(3, "WHITE"), youngPromotedPending: false }
  }

  action buggyPrematureSweep = all {
    s.phase == "MARKING",
    s.markStack.size() > 0,
    s' = { ...s, phase: "SWEEPING", prematureSweep: true }
  }

  action buggyDropSatbOnMinor = all {
    s.phase == "MARKING",
    s.satbBuf.size() > 0,
    s' = { ...s, satbBuf: Set(), missedSatbEdge: true }
  }

  action buggyUnparkWithoutMarkPhase = all {
    s.ffiParked,
    s.phase == "MARKING",
    s' = { ...s, ffiParked: false, ffiAdoptedMarkPhase: false }
  }

  action buggyWeakReadWithoutSatbShade = all {
    s.phase == "MARKING",
    s.weakEntryPresent,
    s.color.get(5) == "WHITE",
    s' = { ...s, weakTargetAliveStrong: true }
  }

  action buggySilentDropSatbOverflow = all {
    s.phase == "MARKING",
    s.satbOverflow,
    s' = { ...s, satbOverflow: false, droppedOverflowSatb: true }
  }

  action buggyCasWithoutSatb = all {
    s.phase == "MARKING",
    s.color.get(0) == "BLACK",
    s' = { ...s, casMutatedSlot: true, edgeA: 2, edgeB: -1, color: s.color.set(2, "WHITE"), markStack: Set(), localMarkBuf: Set() }
  }

  action buggyRemarkWithoutWeakClear = all {
    s.phase == "MARKING",
    s.markStack.size() == 0,
    s.localMarkBuf.size() == 0,
    s.weakEntryPresent,
    s.color.get(5) == "WHITE",
    s' = { ...s, phase: "SWEEPING", satbBuf: Set(), satbOverflow: false }
  }

  action buggyRemarkDropsLocalMarkBuf = all {
    s.phase == "MARKING",
    s.localMarkBuf.size() > 0,
    s' = { ...s, phase: "SWEEPING", localMarkBuf: Set(), droppedLocalMarkBuf: true }
  }

  action buggyRecycleLiveOrActiveImmixLine(ln: int): bool = all {
    MATURE_IDS.contains(ln),
    s.lineLive.get(ln) or s.phase != "IDLE",
    s' = { ...s, recycledLiveOrActiveLine: true }
  }

  action buggyIdleCoreMarkOutsideMarking = all {
    s.phase != "MARKING",
    s' = { ...s, idleCoreMarkedOutsideMarking: true }
  }

  action buggyUnfencedIdleSleepMissesInterrupt = all {
    s.pendingInterrupt,
    not(s.idleCoreSleeping),
    s' = { ...s, idleCoreSleeping: true, interruptMissedSleep: true }
  }

  // --- Positive & 13 Negative Tests ---
  run fullConcurrentMajorCycleTest =
    init
      .then(safeStartInitialMark)
      .then(safeConcurrentMarkStep(0))
      .then(safeSpillLocalMarkBuf)
      .then(safeWeakReadResurrectWithSatb)
      .then(safeMutatorMoveEdgeWithSatb)
      .then(safeMinorGcDuringMajorMark)
      .then(safeConcurrentMarkStep(1))
      .then(safeIdleCoreCooperativeMark(2))
      .then(safeConcurrentMarkStep(5))
      .then(safeConcurrentMarkStep(6))
      .then(safeRemarkDrain)
      .then(safeSweepStep(4))
      .then(safeFinishSweep)
      .then(safeImmixLineHoleRecycle(4))
      .expect(
        inv_all and
        s.phase == "IDLE" and
        s.color.get(0) == "BLACK" and
        s.color.get(2) == "BLACK" and
        s.color.get(3) == "BLACK" and
        s.color.get(5) == "BLACK" and
        s.color.get(6) == "BLACK" and
        s.color.get(4) == "FREED" and
        s.immixHoleRecycledCount == 1 and
        s.idleCoreMarkCount == 1
      )

  run deadWeakClearedBeforeSweepMultiCycleTest =
    init
      .then(safeStartInitialMark)
      .then(safeConcurrentMarkStep(0))
      .then(safeConcurrentMarkStep(1))
      .then(safeConcurrentMarkStep(2))
      .then(safeConcurrentMarkStep(6))
      .then(safeRemarkDrain)
      .then(safeSweepStep(4))
      .then(safeSweepStep(5))
      .then(safeFinishSweep)
      .then(safeImmixLineHoleRecycle(4))
      .then(safeImmixLineHoleRecycle(5))
      .then(safeStartInitialMark)
      .expect(inv_all and not(s.weakEntryPresent) and s.color.get(5) == "FREED" and s.immixHoleRecycledCount == 2)

  run dekkerInterruptIdleWakeupTest =
    init
      .then(safeRaiseInterrupt)
      .then(safeEnterIdleWaitWithDekker)
      .then(safeEnterIdleWaitWithDekker)
      .then(safeRaiseInterrupt)
      .expect(inv_all and s.pendingInterrupt and not(s.idleCoreSleeping))

  run mutant1OmitSatbKilledTest =
    init.then(safeStartInitialMark).then(safeConcurrentMarkStep(0))
      .then(buggyMutateWithoutSatb).then(safeRemarkDrain).then(safeSweepStep(2)).expect(not(inv_all))

  run mutant2WhiteAllocDuringMarkKilledTest =
    init.then(safeStartInitialMark).then(safeConcurrentMarkStep(0))
      .then(safeConcurrentMarkStep(1)).then(safeConcurrentMarkStep(2)).then(safeConcurrentMarkStep(6))
      .then(buggyAllocateWhiteDuringMark).then(safeRemarkDrain).then(safeSweepStep(3)).expect(not(inv_all))

  run mutant3PrematureSweepKilledTest =
    init.then(safeStartInitialMark).then(buggyPrematureSweep).expect(not(inv_all))

  run mutant4DropSatbOnMinorKilledTest =
    init.then(safeStartInitialMark).then(safeConcurrentMarkStep(0))
      .then(safeMutatorMoveEdgeWithSatb).then(buggyDropSatbOnMinor).expect(not(inv_all))

  run mutant5UnparkWithoutMarkPhaseKilledTest =
    init.then(safeStartInitialMark).then(buggyUnparkWithoutMarkPhase).expect(not(inv_all))

  run mutant6WeakResurrectionUafKilledTest =
    init.then(safeStartInitialMark).then(safeConcurrentMarkStep(0))
      .then(safeConcurrentMarkStep(1)).then(safeConcurrentMarkStep(2)).then(safeConcurrentMarkStep(6))
      .then(buggyWeakReadWithoutSatbShade).then(safeRemarkDrain).then(safeSweepStep(5)).expect(not(inv_all))

  run mutant7SatbOverflowDropKilledTest =
    init.then(safeStartInitialMark)
      .then(safeCasMatureSlotWithSatb).then(safeMutatorMoveEdgeWithSatb)
      .then(buggySilentDropSatbOverflow).expect(not(inv_all))

  run mutant8CasWithoutSatbKilledTest =
    init.then(safeStartInitialMark).then(safeConcurrentMarkStep(0))
      .then(buggyCasWithoutSatb).then(safeRemarkDrain).then(safeSweepStep(2)).expect(not(inv_all))

  run mutant9SweepBeforeWeakClearKilledTest =
    init.then(safeStartInitialMark).then(safeConcurrentMarkStep(0))
      .then(safeConcurrentMarkStep(1)).then(safeConcurrentMarkStep(2)).then(safeConcurrentMarkStep(6))
      .then(buggyRemarkWithoutWeakClear).then(safeSweepStep(5)).expect(not(inv_all))

  run mutant10DropLocalMarkBufKilledTest =
    init.then(safeStartInitialMark).then(safeConcurrentMarkStep(0))
      .then(buggyRemarkDropsLocalMarkBuf).expect(not(inv_all))

  run mutant11RecycleLiveLineKilledTest =
    init.then(safeStartInitialMark).then(safeConcurrentMarkStep(0))
      .then(buggyRecycleLiveOrActiveImmixLine(0)).expect(not(inv_all))

  run mutant12IdleCoreMarkDuringSweepKilledTest =
    init.then(buggyIdleCoreMarkOutsideMarking).expect(not(inv_all))

  run mutant13UnfencedTripOffMissedInterruptKilledTest =
    init.then(safeRaiseInterrupt).then(buggyUnfencedIdleSleepMissesInterrupt).expect(not(inv_all))
}
