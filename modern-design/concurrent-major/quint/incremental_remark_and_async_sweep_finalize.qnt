// -*- mode: Bluespec; -*-
// Bounded-Budget Incremental STW Remark Bounce, Post-Snapshot Catch-Up Seeding,
// and Zero-STW Concurrent Sweep Finalization Protocol.
//
// Models:
//   1. `prev_young` post-snapshot catch-up seeding on Minor GC during
//      CONCURRENT_MARK so live snapshotted mature objects reachable only through
//      overflow young sections are seeded into the concurrent mark queue before
//      `saw_prev_young` is cleared (preventing both lost live objects and
//      multi-millisecond STW Remark drain cliffs).
//   2. Bounded-budget STW Remark (`stepRemarkDrainBounded`): drains at most
//      `REMARK_BUDGET` items inline; if quiescence > 0 and bounces < MAX_BOUNCES
//      and not overdue, aborts Remark cleanly back to `CONCURRENT_MARK` while
//      keeping `satb_armed == true` and NEVER clearing weak tables or moving
//      wills. Guaranteed termination via `bounces == MAX_BOUNCES` or `overdue`.
//   3. Zero-STW `CONCURRENT_SWEEP -> IDLE` finalization (`stepAsyncSweepFinalize`)
//      strictly gated on `sweep_done == sweep_limit && dead_sec_count == 0`,
//      preserving structural msection-list immutability outside STW.

module incremental_remark_and_async_sweep_finalize {
  // Major GC phases:
  //   0 = IDLE
  //   2 = CONCURRENT_MARK
  //   3 = REMARK
  //   4 = CONCURRENT_SWEEP
  //   5 = SWEEP_FINALIZE (STW unlink of dead_sec_count > 0)
  pure val PHASE_IDLE           = 0
  pure val PHASE_CONCURRENT_MRK = 2
  pure val PHASE_REMARK         = 3
  pure val PHASE_CONCURRENT_SWP = 4
  pure val PHASE_SWEEP_FINALIZE = 5

  pure val MAX_BOUNCES   = 2
  pure val SWEEP_LIMIT   = 2

  var phase: int
  var satb_armed: bool
  // Live snapshotted mature object X initially reachable only via prev_young
  var x_in_prev_young: bool
  var x_in_post_snap: bool
  var saw_prev_young: bool
  var x_marked: bool
  // Remaining grey work in concurrent mark queue (0..3)
  var mark_q: int
  // Remark bounce counter (0..MAX_BOUNCES)
  var remark_bounces: int
  var overdue: bool
  // Weak-table & will finalization flags
  var weak_cleared: bool
  var wills_processed: bool
  // Sweep counters
  var sweep_done: int
  var dead_sec_count: int
  var unlinked_dead_leak: bool
  var lost_live_x: bool

  action init = all {
    phase' = PHASE_CONCURRENT_MRK,
    satb_armed' = true,
    x_in_prev_young' = true,
    x_in_post_snap' = false,
    saw_prev_young' = true,
    x_marked' = false,
    mark_q' = 2,
    remark_bounces' = 0,
    overdue' = false,
    weak_cleared' = false,
    wills_processed' = false,
    sweep_done' = 0,
    dead_sec_count' = 0,
    unlinked_dead_leak' = false,
    lost_live_x' = false,
  }

  // Concurrent mark slice drains 1 unit of grey work.
  action stepConcurrentMarkSlice = all {
    phase == PHASE_CONCURRENT_MRK,
    mark_q > 0,
    mark_q' = mark_q - 1,
    phase' = phase,
    satb_armed' = satb_armed,
    x_in_prev_young' = x_in_prev_young,
    x_in_post_snap' = x_in_post_snap,
    saw_prev_young' = saw_prev_young,
    x_marked' = x_marked,
    remark_bounces' = remark_bounces,
    overdue' = overdue,
    weak_cleared' = weak_cleared,
    wills_processed' = wills_processed,
    sweep_done' = sweep_done,
    dead_sec_count' = dead_sec_count,
    unlinked_dead_leak' = unlinked_dead_leak,
    lost_live_x' = lost_live_x,
  }

  // Minor GC during CONCURRENT_MARK promotes prev_young -> post_snap and
  // immediately seeds post_snap edges (marking X and adding its subgraph)
  // before clearing saw_prev_young.
  action stepMinorPromoteAndSeedPostSnap = all {
    phase == PHASE_CONCURRENT_MRK,
    x_in_prev_young,
    x_in_prev_young' = false,
    x_in_post_snap' = true,
    saw_prev_young' = false,
    x_marked' = true,
    mark_q' = if (mark_q < 3) mark_q + 1 else 3,
    phase' = phase,
    satb_armed' = satb_armed,
    remark_bounces' = remark_bounces,
    overdue' = overdue,
    weak_cleared' = weak_cleared,
    wills_processed' = wills_processed,
    sweep_done' = sweep_done,
    dead_sec_count' = dead_sec_count,
    unlinked_dead_leak' = unlinked_dead_leak,
    lost_live_x' = lost_live_x,
  }

  action enterStwRemark(satb_storm: bool): bool = all {
    phase == PHASE_CONCURRENT_MRK,
    mark_q == 0 or overdue,
    phase' = PHASE_REMARK,
    x_in_prev_young' = false,
    x_in_post_snap' = (x_in_post_snap or x_in_prev_young),
    saw_prev_young' = false,
    // Remark Phase A post-snap + SATB drain discovers x or concurrent SATB storm work (2 units).
    x_marked' = if (x_in_prev_young or x_in_post_snap) true else x_marked,
    mark_q' = if ((not(x_marked) and (x_in_prev_young or x_in_post_snap)) or satb_storm) 2 else mark_q,
    satb_armed' = satb_armed,
    remark_bounces' = remark_bounces,
    overdue' = overdue,
    weak_cleared' = weak_cleared,
    wills_processed' = wills_processed,
    sweep_done' = sweep_done,
    dead_sec_count' = dead_sec_count,
    unlinked_dead_leak' = unlinked_dead_leak,
    lost_live_x' = lost_live_x,
  }

  // Enter STW Remark when mark_q reaches 0 (or overdue) while CONCURRENT_MARK.
  // If x was still in prev_young, this Minor GC promotes it to post_snap first.
  action stepEnterStwRemark = {
    nondet satb_storm = oneOf(Set(false, true))
    enterStwRemark(satb_storm)
  }

  // Bounded-budget Remark Phase A bounce: after draining 1 bounded slice, work
  // still remains (mark_q > 1) and bounces < MAX_BOUNCES and not overdue ->
  // bounce cleanly back to CONCURRENT_MARK with satb_armed KEPT true and
  // weak tables / wills UNTOUCHED!
  action stepRemarkBounceToMark = all {
    phase == PHASE_REMARK,
    mark_q > 1,
    not(overdue),
    remark_bounces < MAX_BOUNCES,
    phase' = PHASE_CONCURRENT_MRK,
    mark_q' = mark_q - 1,
    remark_bounces' = remark_bounces + 1,
    satb_armed' = true,
    weak_cleared' = false,
    wills_processed' = false,
    x_in_prev_young' = x_in_prev_young,
    x_in_post_snap' = x_in_post_snap,
    saw_prev_young' = saw_prev_young,
    x_marked' = x_marked,
    overdue' = overdue,
    sweep_done' = sweep_done,
    dead_sec_count' = dead_sec_count,
    unlinked_dead_leak' = unlinked_dead_leak,
    lost_live_x' = lost_live_x,
  }

  // Complete STW Remark (either bounded drain emptied mark_q <= 1, OR overdue,
  // OR remark_bounces == MAX_BOUNCES forces full inline drain). Disarms SATB,
  // clears weak tables & processes wills atomically, and starts CONCURRENT_SWEEP.
  action stepRemarkCompleteToSweep = all {
    phase == PHASE_REMARK,
    mark_q <= 1 or overdue or remark_bounces >= MAX_BOUNCES,
    phase' = PHASE_CONCURRENT_SWP,
    mark_q' = 0,
    satb_armed' = false,
    weak_cleared' = true,
    wills_processed' = true,
    sweep_done' = 0,
    dead_sec_count' = 0,
    x_in_prev_young' = x_in_prev_young,
    x_in_post_snap' = x_in_post_snap,
    saw_prev_young' = saw_prev_young,
    x_marked' = x_marked,
    remark_bounces' = remark_bounces,
    overdue' = overdue,
    unlinked_dead_leak' = unlinked_dead_leak,
    lost_live_x' = not(x_marked),
  }

  // Zero-STW RM_SYNC2 -> CONCURRENT_SWEEP skip strictly gated on:
  //   mark_q == 0 && !saw_prev_young && !x_in_prev_young
  action stepAsyncRm2SkipToSweep = all {
    phase == PHASE_CONCURRENT_MRK,
    mark_q == 0,
    not(saw_prev_young),
    not(x_in_prev_young),
    phase' = PHASE_CONCURRENT_SWP,
    satb_armed' = false,
    weak_cleared' = false,
    wills_processed' = false,
    sweep_done' = 0,
    dead_sec_count' = 0,
    x_in_prev_young' = x_in_prev_young,
    x_in_post_snap' = x_in_post_snap,
    saw_prev_young' = saw_prev_young,
    x_marked' = x_marked,
    mark_q' = mark_q,
    remark_bounces' = remark_bounces,
    overdue' = overdue,
    unlinked_dead_leak' = unlinked_dead_leak,
    lost_live_x' = not(x_marked),
  }

  // Concurrent sweep of a live mature section (dead_sec_count unchanged).
  action stepSweepSliceLive = all {
    phase == PHASE_CONCURRENT_SWP,
    sweep_done < SWEEP_LIMIT,
    sweep_done' = sweep_done + 1,
    dead_sec_count' = dead_sec_count,
    phase' = phase,
    satb_armed' = satb_armed,
    x_in_prev_young' = x_in_prev_young,
    x_in_post_snap' = x_in_post_snap,
    saw_prev_young' = saw_prev_young,
    x_marked' = x_marked,
    mark_q' = mark_q,
    remark_bounces' = remark_bounces,
    overdue' = overdue,
    weak_cleared' = weak_cleared,
    wills_processed' = wills_processed,
    unlinked_dead_leak' = unlinked_dead_leak,
    lost_live_x' = lost_live_x,
  }

  // Concurrent sweep of a 100%-dead mature section (increments dead_sec_count
  // BEFORE incrementing sweep_done).
  action stepSweepSliceDead = all {
    phase == PHASE_CONCURRENT_SWP,
    sweep_done < SWEEP_LIMIT,
    dead_sec_count' = dead_sec_count + 1,
    sweep_done' = sweep_done + 1,
    phase' = phase,
    satb_armed' = satb_armed,
    x_in_prev_young' = x_in_prev_young,
    x_in_post_snap' = x_in_post_snap,
    saw_prev_young' = saw_prev_young,
    x_marked' = x_marked,
    mark_q' = mark_q,
    remark_bounces' = remark_bounces,
    overdue' = overdue,
    weak_cleared' = weak_cleared,
    wills_processed' = wills_processed,
    unlinked_dead_leak' = unlinked_dead_leak,
    lost_live_x' = lost_live_x,
  }

  // Zero-STW CONCURRENT_SWEEP -> IDLE finalization strictly when dead_sec_count == 0.
  action stepAsyncSweepFinalizeSafe = all {
    phase == PHASE_CONCURRENT_SWP,
    sweep_done == SWEEP_LIMIT,
    dead_sec_count == 0,
    phase' = PHASE_IDLE,
    remark_bounces' = 0,
    overdue' = false,
    weak_cleared' = false,
    wills_processed' = false,
    sweep_done' = 0,
    dead_sec_count' = 0,
    satb_armed' = satb_armed,
    x_in_prev_young' = x_in_prev_young,
    x_in_post_snap' = x_in_post_snap,
    saw_prev_young' = saw_prev_young,
    x_marked' = x_marked,
    mark_q' = mark_q,
    unlinked_dead_leak' = unlinked_dead_leak,
    lost_live_x' = lost_live_x,
  }

  // STW SWEEP_FINALIZE when dead_sec_count > 0: unlinks dead sections safely.
  action stepStwSweepFinalize = all {
    phase == PHASE_CONCURRENT_SWP,
    sweep_done == SWEEP_LIMIT,
    dead_sec_count > 0,
    phase' = PHASE_IDLE,
    remark_bounces' = 0,
    overdue' = false,
    weak_cleared' = false,
    wills_processed' = false,
    sweep_done' = 0,
    dead_sec_count' = 0,
    satb_armed' = satb_armed,
    x_in_prev_young' = x_in_prev_young,
    x_in_post_snap' = x_in_post_snap,
    saw_prev_young' = saw_prev_young,
    x_marked' = x_marked,
    mark_q' = mark_q,
    unlinked_dead_leak' = unlinked_dead_leak,
    lost_live_x' = lost_live_x,
  }

  // Mature growth raises overdue pressure.
  action stepBecomeOverdue = all {
    phase == PHASE_CONCURRENT_MRK,
    not(overdue),
    overdue' = true,
    phase' = phase,
    satb_armed' = satb_armed,
    x_in_prev_young' = x_in_prev_young,
    x_in_post_snap' = x_in_post_snap,
    saw_prev_young' = saw_prev_young,
    x_marked' = x_marked,
    mark_q' = mark_q,
    remark_bounces' = remark_bounces,
    weak_cleared' = weak_cleared,
    wills_processed' = wills_processed,
    sweep_done' = sweep_done,
    dead_sec_count' = dead_sec_count,
    unlinked_dead_leak' = unlinked_dead_leak,
    lost_live_x' = lost_live_x,
  }

  action step = any {
    stepConcurrentMarkSlice,
    stepMinorPromoteAndSeedPostSnap,
    stepEnterStwRemark,
    stepRemarkBounceToMark,
    stepRemarkCompleteToSweep,
    stepAsyncRm2SkipToSweep,
    stepSweepSliceLive,
    stepSweepSliceDead,
    stepAsyncSweepFinalizeSafe,
    stepStwSweepFinalize,
    stepBecomeOverdue,
  }

  // ---------------- Safety Invariants ----------------

  val invSatbArmedDuringMarkOrRemark =
    (phase == PHASE_CONCURRENT_MRK or phase == PHASE_REMARK) implies satb_armed

  val invNoPrematureWeakClearOnBounce =
    (phase == PHASE_CONCURRENT_MRK or phase == PHASE_REMARK) implies (not(weak_cleared) and not(wills_processed))

  val invPrevYoungRootPreserved = not(lost_live_x)

  val invAsyncSweepFinalizeZeroDeadOnly = not(unlinked_dead_leak)

  val invBoundedRemarkTermination = remark_bounces <= MAX_BOUNCES

  val invAll = all {
    invSatbArmedDuringMarkOrRemark,
    invNoPrematureWeakClearOnBounce,
    invPrevYoungRootPreserved,
    invAsyncSweepFinalizeZeroDeadOnly,
    invBoundedRemarkTermination,
  }

  val inv = invAll

  // ---------------- Adversarial Mutants ----------------

  // Mutant 1: Remark bounce accidentally disarms SATB before returning to MARK.
  action mutBounceDisarmsSatb = all {
    phase == PHASE_REMARK,
    mark_q > 1,
    not(overdue),
    remark_bounces < MAX_BOUNCES,
    phase' = PHASE_CONCURRENT_MRK,
    mark_q' = mark_q - 1,
    remark_bounces' = remark_bounces + 1,
    satb_armed' = false,
    weak_cleared' = false,
    wills_processed' = false,
    x_in_prev_young' = x_in_prev_young,
    x_in_post_snap' = x_in_post_snap,
    saw_prev_young' = saw_prev_young,
    x_marked' = x_marked,
    overdue' = overdue,
    sweep_done' = sweep_done,
    dead_sec_count' = dead_sec_count,
    unlinked_dead_leak' = unlinked_dead_leak,
    lost_live_x' = lost_live_x,
  }

  // Mutant 2: Remark clears weak tables BEFORE deciding to bounce to MARK.
  action mutBounceClearsWeakEarly = all {
    phase == PHASE_REMARK,
    mark_q > 1,
    not(overdue),
    remark_bounces < MAX_BOUNCES,
    phase' = PHASE_CONCURRENT_MRK,
    mark_q' = mark_q - 1,
    remark_bounces' = remark_bounces + 1,
    satb_armed' = true,
    weak_cleared' = true,
    wills_processed' = true,
    x_in_prev_young' = x_in_prev_young,
    x_in_post_snap' = x_in_post_snap,
    saw_prev_young' = saw_prev_young,
    x_marked' = x_marked,
    overdue' = overdue,
    sweep_done' = sweep_done,
    dead_sec_count' = dead_sec_count,
    unlinked_dead_leak' = unlinked_dead_leak,
    lost_live_x' = lost_live_x,
  }

  // Mutant 3: Async sweep finalizer transitions CONCURRENT_SWEEP -> IDLE
  // without checking dead_sec_count == 0, leaking unlinked dead sections.
  action mutAsyncFinalizeWithDeadSecs = all {
    phase == PHASE_CONCURRENT_SWP,
    sweep_done == SWEEP_LIMIT,
    dead_sec_count > 0,
    phase' = PHASE_IDLE,
    unlinked_dead_leak' = true,
    remark_bounces' = 0,
    overdue' = false,
    weak_cleared' = false,
    wills_processed' = false,
    sweep_done' = 0,
    dead_sec_count' = dead_sec_count,
    satb_armed' = satb_armed,
    x_in_prev_young' = x_in_prev_young,
    x_in_post_snap' = x_in_post_snap,
    saw_prev_young' = saw_prev_young,
    x_marked' = x_marked,
    mark_q' = mark_q,
    lost_live_x' = lost_live_x,
  }

  // Mutant 4: Minor GC promotes prev_young -> post_snap and clears saw_prev_young
  // WITHOUT seeding post_snap, allowing async RM_SYNC2 to sweep unmarked live X!
  action mutSkipPrevYoungPostSnapSeed = all {
    phase == PHASE_CONCURRENT_MRK,
    x_in_prev_young,
    x_in_prev_young' = false,
    x_in_post_snap' = true,
    saw_prev_young' = false,
    x_marked' = false,
    mark_q' = mark_q,
    phase' = phase,
    satb_armed' = satb_armed,
    remark_bounces' = remark_bounces,
    overdue' = overdue,
    weak_cleared' = weak_cleared,
    wills_processed' = wills_processed,
    sweep_done' = sweep_done,
    dead_sec_count' = dead_sec_count,
    unlinked_dead_leak' = unlinked_dead_leak,
    lost_live_x' = lost_live_x,
  }

  // Mutant 5: Remark bounces past MAX_BOUNCES, violating bounded termination.
  action mutUnboundedRemarkBounce = all {
    phase == PHASE_REMARK,
    mark_q > 1,
    remark_bounces >= MAX_BOUNCES,
    phase' = PHASE_CONCURRENT_MRK,
    remark_bounces' = remark_bounces + 1,
    satb_armed' = true,
    weak_cleared' = false,
    wills_processed' = false,
    x_in_prev_young' = x_in_prev_young,
    x_in_post_snap' = x_in_post_snap,
    saw_prev_young' = saw_prev_young,
    x_marked' = x_marked,
    mark_q' = mark_q,
    overdue' = overdue,
    sweep_done' = sweep_done,
    dead_sec_count' = dead_sec_count,
    unlinked_dead_leak' = unlinked_dead_leak,
    lost_live_x' = lost_live_x,
  }

  action stepMutBounceDisarmsSatb = any { step, mutBounceDisarmsSatb }
  action stepMutBounceClearsWeakEarly = any { step, mutBounceClearsWeakEarly }
  action stepMutAsyncFinalizeWithDeadSecs = any { step, mutAsyncFinalizeWithDeadSecs }
  action stepMutSkipPrevYoungPostSnapSeed = any { step, mutSkipPrevYoungPostSnapSeed }
  action stepMutUnboundedRemarkBounce = any { step, mutUnboundedRemarkBounce }

  // ---------------- Deterministic Smoke & Red-Team Tests ----------------

  run remarkBounceThenZeroStwFinalizeTest = {
    init
      .then(stepConcurrentMarkSlice)
      .then(stepConcurrentMarkSlice)
      .then(enterStwRemark(false))
      .then(stepRemarkBounceToMark)
      .then(stepConcurrentMarkSlice)
      .then(enterStwRemark(false))
      .then(stepRemarkCompleteToSweep)
      .then(stepSweepSliceLive)
      .then(stepSweepSliceLive)
      .then(stepAsyncSweepFinalizeSafe)
      .expect(phase == PHASE_IDLE and invAll)
  }

  run prevYoungCatchupThenZeroStwRm2Test = {
    init
      .then(stepMinorPromoteAndSeedPostSnap)
      .then(stepConcurrentMarkSlice)
      .then(stepConcurrentMarkSlice)
      .then(stepConcurrentMarkSlice)
      .then(stepAsyncRm2SkipToSweep)
      .then(stepSweepSliceLive)
      .then(stepSweepSliceLive)
      .then(stepAsyncSweepFinalizeSafe)
      .expect(phase == PHASE_IDLE and x_marked and invAll)
  }

  run deadSectionForcesStwSweepFinalizeTest = {
    init
      .then(stepMinorPromoteAndSeedPostSnap)
      .then(stepConcurrentMarkSlice)
      .then(stepConcurrentMarkSlice)
      .then(stepConcurrentMarkSlice)
      .then(stepAsyncRm2SkipToSweep)
      .then(stepSweepSliceDead)
      .then(stepSweepSliceLive)
      .then(stepStwSweepFinalize)
      .expect(phase == PHASE_IDLE and invAll)
  }
}
