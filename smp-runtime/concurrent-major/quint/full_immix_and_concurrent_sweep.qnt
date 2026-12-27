module full_immix_and_concurrent_sweep {
  // Paper-Backed Formal Model for:
  //   1. Full-Section 1 MiB Non-Moving Immix Mature Space (100% payload, ZERO 2x semispace tax)
  //   2. Multi-Hole Immix Recycling (up to 8 holes per mature section)
  //   3. NO-STW Concurrent Major Sweep (VCGC ISMM '98 / OCaml 5 ICFP '20 / LXR PLDI '22)
  //      with atomic section claim cursor, UNSWEPT/SWEEPING/SWEPT state machine,
  //      and strict weak-table clearing BEFORE concurrent sweep begins.

  pure val FULL_SECTION_CARDS = 128 // 100% of 1 MiB block (2x old half-section!)
  pure val NUM_SECS = 3             // 3 snapshotted mature sections 0..2
  pure val MAX_HOLES = 8

  type Phase = str      // "IDLE" | "MARKING" | "REMARK_DONE_SWEEPING"
  type SweepState = str // "UNSWEPT" | "SWEEPING" | "SWEPT"

  type State = {
    phase: Phase,
    weakCleared: bool,
    sweepCursor: int,
    sweepDone: int,
    secState: int -> SweepState,
    secSweepCount: int -> int,
    secHoles: int -> int,
    matureReserveFactor: int, // 1 = full-section Immix (0% 2x tax); 2 = semispace tax bug
    claimedUnsweptHoleBug: bool,
    sweptBeforeWeakClearBug: bool,
    doubleSweepBug: bool,
    stwSawSweepingBug: bool,
    splitBarrierDeadlockBug: bool,
    steps: int
  }

  var s: State

  action init = {
    s' = {
      phase: "IDLE",
      weakCleared: true,
      sweepCursor: 0,
      sweepDone: 0,
      secState: Map(0 -> "SWEPT", 1 -> "SWEPT", 2 -> "SWEPT"),
      secSweepCount: Map(0 -> 0, 1 -> 0, 2 -> 0),
      secHoles: Map(0 -> 2, 1 -> 1, 2 -> 3),
      matureReserveFactor: 1,
      claimedUnsweptHoleBug: false,
      sweptBeforeWeakClearBug: false,
      doubleSweepBug: false,
      stwSawSweepingBug: false,
      splitBarrierDeadlockBug: false,
      steps: 0
    }
  }

  // Initial Mark starts concurrent SATB marking and clears prior hole lists
  action startConcurrentMark = all {
    s.phase == "IDLE",
    s.steps < 18,
    s' = {
      ...s,
      phase: "MARKING",
      weakCleared: false,
      sweepCursor: 0,
      sweepDone: 0,
      secState: Map(0 -> "UNSWEPT", 1 -> "UNSWEPT", 2 -> "UNSWEPT"),
      secSweepCount: Map(0 -> 0, 1 -> 0, 2 -> 0),
      secHoles: Map(0 -> 0, 1 -> 0, 2 -> 0),
      steps: s.steps + 1
    }
  }

  // STW Remark Phase B: strictly clears weak tables & wills, disarms SATB,
  // publishes atomic sweep cursor = 0, and releases mutators into CONCURRENT_SWEEP!
  action finishStwRemarkStartConcurrentSweep = all {
    s.phase == "MARKING",
    s.steps < 18,
    s' = {
      ...s,
      phase: "REMARK_DONE_SWEEPING",
      weakCleared: true,
      sweepCursor: 0,
      sweepDone: 0,
      steps: s.steps + 1
    }
  }

  // Concurrent Sweep Step (runs outside STW in ___heap_limit or idle core):
  // atomically claims next section idx = sweepCursor, sweeps it completely before
  // any safepoint (so SWEEPING never persists across STW), and records 1..MAX_HOLES holes.
  action concurrentSweepOneSection(holesFound: int): bool = {
    val idx = s.sweepCursor
    all {
      s.phase == "REMARK_DONE_SWEEPING",
      idx < NUM_SECS,
      Set(0, 2, 4, 8).contains(holesFound),
      s.steps < 18,
      s' = {
        ...s,
        sweepCursor: idx + 1,
        sweepDone: s.sweepDone + 1,
        secState: s.secState.set(idx, "SWEPT"),
        secSweepCount: s.secSweepCount.set(idx, s.secSweepCount.get(idx) + 1),
        secHoles: s.secHoles.set(idx, holesFound),
        steps: s.steps + 1
      }
    }
  }

  // STW Minor GC during CONCURRENT_SWEEP: can safely claim a hole ONLY from SWEPT sections!
  action minorGcClaimSweptHole(idx: int): bool = all {
    s.phase == "REMARK_DONE_SWEEPING" or s.phase == "IDLE",
    Set(0, 1, 2).contains(idx),
    s.secState.get(idx) == "SWEPT",
    s.secHoles.get(idx) > 0,
    s.steps < 18,
    s' = {
      ...s,
      secHoles: s.secHoles.set(idx, s.secHoles.get(idx) - 1),
      steps: s.steps + 1
    }
  }

  // Phase R-D finalize at Minor STW once all snapshotted sections are concurrently swept
  action finalizeSweepToIdle = all {
    s.phase == "REMARK_DONE_SWEEPING",
    s.sweepDone == NUM_SECS,
    s.steps < 18,
    s' = {
      ...s,
      phase: "IDLE",
      steps: s.steps + 1
    }
  }

  action stepSafe = any {
    startConcurrentMark,
    finishStwRemarkStartConcurrentSweep,
    nondet h = oneOf(Set(0, 2, 4, 8))
    concurrentSweepOneSection(h),
    nondet idx = oneOf(Set(0, 1, 2))
    minorGcClaimSweptHole(idx),
    finalizeSweepToIdle
  }

  // === MUTANT 1: Minor GC claims hole from an UNSWEPT section during CONCURRENT_SWEEP ===
  action mutClaimUnsweptHoleDuringSweep = all {
    s.phase == "REMARK_DONE_SWEEPING",
    s.secState.get(2) == "UNSWEPT",
    s.steps < 18,
    s' = { ...s, claimedUnsweptHoleBug: true, steps: s.steps + 1 }
  }
  action stepMutClaimUnsweptHoleDuringSweep = any { mutClaimUnsweptHoleDuringSweep, stepSafe }

  // === MUTANT 2: Starts concurrent sweep BEFORE Remark clears weak tables ===
  action mutSweepBeforeWeakClear = all {
    s.phase == "MARKING",
    not(s.weakCleared),
    s.steps < 18,
    s' = {
      ...s,
      phase: "REMARK_DONE_SWEEPING",
      sweptBeforeWeakClearBug: true,
      steps: s.steps + 1
    }
  }
  action stepMutSweepBeforeWeakClear = any { mutSweepBeforeWeakClear, stepSafe }

  // === MUTANT 3: Two sweepers claim the same section without atomic cursor ===
  action mutDoubleSweepClaim = all {
    s.phase == "REMARK_DONE_SWEEPING",
    s.secState.get(0) == "SWEPT",
    s.steps < 18,
    s' = {
      ...s,
      secSweepCount: s.secSweepCount.set(0, s.secSweepCount.get(0) + 1),
      doubleSweepBug: true,
      steps: s.steps + 1
    }
  }
  action stepMutDoubleSweepClaim = any { mutDoubleSweepClaim, stepSafe }

  // === MUTANT 4: Legacy 2x semispace reserve tax on non-moving Immix mature sections ===
  action mutHalfSpaceReserveTax = all {
    s.matureReserveFactor == 1,
    s.steps < 18,
    s' = { ...s, matureReserveFactor: 2, steps: s.steps + 1 }
  }
  action stepMutHalfSpaceReserveTax = any { mutHalfSpaceReserveTax, stepSafe }

  // === MUTANT 5: Per-worker conditional BARRIER on mutable sweepDone -> split-barrier deadlock ===
  action mutSplitBarrierOnSweepDone = all {
    s.phase == "REMARK_DONE_SWEEPING",
    s.sweepDone < NUM_SECS,
    s.steps < 18,
    s' = { ...s, splitBarrierDeadlockBug: true, steps: s.steps + 1 }
  }
  action stepMutSplitBarrierOnSweepDone = any { mutSplitBarrierOnSweepDone, stepSafe }

  // === INVARIANTS ===
  val invNoHalfSpaceWaste: bool = s.matureReserveFactor == 1

  val invWeakClearedBeforeConcurrentSweep: bool =
    not(s.sweptBeforeWeakClearBug) and
    ((s.phase == "REMARK_DONE_SWEEPING") implies s.weakCleared)

  val invConcurrentSweepDisjointness: bool =
    not(s.claimedUnsweptHoleBug) and
    not(s.doubleSweepBug) and
    not(s.stwSawSweepingBug) and
    not(s.splitBarrierDeadlockBug) and
    Set(0, 1, 2).forall(i => s.secSweepCount.get(i) <= 1 and s.secState.get(i) != "SWEEPING")

  val invMultiHoleBound: bool =
    Set(0, 1, 2).forall(i => s.secHoles.get(i) >= 0 and s.secHoles.get(i) <= MAX_HOLES)

  val invAll: bool = and {
    invNoHalfSpaceWaste,
    invWeakClearedBeforeConcurrentSweep,
    invConcurrentSweepDisjointness,
    invMultiHoleBound
  }

  action step = stepSafe
}
