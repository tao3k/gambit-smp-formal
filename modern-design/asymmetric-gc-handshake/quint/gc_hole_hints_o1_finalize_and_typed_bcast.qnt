// Quint model for Immix O(H)/O(1)-empty hole_sec_hints_[], true O(1) Zero-STW
// sweep finalization, Remark leaf-still fast-skip, typed SHM SPMC Seqlock
// broadcast, and compile-time boxed-return bridge rejection.
module gc_hole_hints_o1_finalize_and_typed_bcast {
  var phase: int          // 0=IDLE, 1=SWEEP, 2=REMARK
  var hole_secs: int      // actual mature sections with >= 1 hole
  var hint_count: int     // recorded entries in hole_sec_hints_[]
  var hint_overflow: bool
  var dangling_hint: bool
  var sweep_live_tracked: int
  var sweep_live_actual: int
  var sweep_reclaim_tracked: int
  var sweep_reclaim_actual: int
  var still_ptr_count: int
  var missed_ptr_still: bool
  var bcast_ver: int      // even = stable, odd = writer active
  var bcast_torn_ok: bool
  var boxed_bridge_ok: bool

  action init = all {
    phase' = 0,
    hole_secs' = 0,
    hint_count' = 0,
    hint_overflow' = false,
    dangling_hint' = false,
    sweep_live_tracked' = 0,
    sweep_live_actual' = 0,
    sweep_reclaim_tracked' = 0,
    sweep_reclaim_actual' = 0,
    still_ptr_count' = 1,
    missed_ptr_still' = false,
    bcast_ver' = 0,
    bcast_torn_ok' = false,
    boxed_bridge_ok' = false,
  }

  action startSweep = all {
    phase == 0,
    phase' = 1,
    hole_secs' = 0,
    hint_count' = 0,
    hint_overflow' = false,
    dangling_hint' = dangling_hint,
    sweep_live_tracked' = 2,
    sweep_live_actual' = 2,
    sweep_reclaim_tracked' = 0,
    sweep_reclaim_actual' = 0,
    still_ptr_count' = still_ptr_count,
    missed_ptr_still' = missed_ptr_still,
    bcast_ver' = bcast_ver,
    bcast_torn_ok' = bcast_torn_ok,
    boxed_bridge_ok' = boxed_bridge_ok,
  }

  action sweepSectionWithHole = all {
    phase == 1,
    hole_secs < 4,
    phase' = phase,
    hole_secs' = hole_secs + 1,
    hint_count' = if (hint_count < 3) hint_count + 1 else hint_count,
    hint_overflow' = (hint_overflow or (hint_count >= 3)),
    dangling_hint' = dangling_hint,
    sweep_live_tracked' = sweep_live_tracked + 3,
    sweep_live_actual' = sweep_live_actual + 3,
    sweep_reclaim_tracked' = sweep_reclaim_tracked,
    sweep_reclaim_actual' = sweep_reclaim_actual,
    still_ptr_count' = still_ptr_count,
    missed_ptr_still' = missed_ptr_still,
    bcast_ver' = bcast_ver,
    bcast_torn_ok' = bcast_torn_ok,
    boxed_bridge_ok' = boxed_bridge_ok,
  }

  action sweepSectionEvacQueued = all {
    phase == 1,
    phase' = phase,
    hole_secs' = hole_secs,
    hint_count' = hint_count,
    hint_overflow' = hint_overflow,
    dangling_hint' = dangling_hint,
    sweep_live_tracked' = sweep_live_tracked + 1,
    sweep_live_actual' = sweep_live_actual + 1,
    sweep_reclaim_tracked' = sweep_reclaim_tracked + 7,
    sweep_reclaim_actual' = sweep_reclaim_actual + 7,
    still_ptr_count' = still_ptr_count,
    missed_ptr_still' = missed_ptr_still,
    bcast_ver' = bcast_ver,
    bcast_torn_ok' = bcast_torn_ok,
    boxed_bridge_ok' = boxed_bridge_ok,
  }

  action minorPromoteDuringSweep = all {
    phase == 1,
    phase' = phase,
    hole_secs' = hole_secs,
    hint_count' = hint_count,
    hint_overflow' = hint_overflow,
    dangling_hint' = dangling_hint,
    sweep_live_tracked' = sweep_live_tracked + 2,
    sweep_live_actual' = sweep_live_actual + 2,
    sweep_reclaim_tracked' = sweep_reclaim_tracked,
    sweep_reclaim_actual' = sweep_reclaim_actual,
    still_ptr_count' = still_ptr_count,
    missed_ptr_still' = missed_ptr_still,
    bcast_ver' = bcast_ver,
    bcast_torn_ok' = bcast_torn_ok,
    boxed_bridge_ok' = boxed_bridge_ok,
  }

  action finalizeSweepO1 = all {
    phase == 1,
    phase' = 0,
    hole_secs' = hole_secs,
    hint_count' = hint_count,
    hint_overflow' = hint_overflow,
    dangling_hint' = dangling_hint,
    sweep_live_tracked' = sweep_live_tracked,
    sweep_live_actual' = sweep_live_actual,
    sweep_reclaim_tracked' = sweep_reclaim_tracked,
    sweep_reclaim_actual' = sweep_reclaim_actual,
    still_ptr_count' = still_ptr_count,
    missed_ptr_still' = missed_ptr_still,
    bcast_ver' = bcast_ver,
    bcast_torn_ok' = bcast_torn_ok,
    boxed_bridge_ok' = boxed_bridge_ok,
  }

  action compactAndContractSafe = all {
    phase == 0,
    phase' = phase,
    hole_secs' = 0,
    hint_count' = 0,
    hint_overflow' = false,
    dangling_hint' = false,
    sweep_live_tracked' = sweep_live_tracked,
    sweep_live_actual' = sweep_live_actual,
    sweep_reclaim_tracked' = sweep_reclaim_tracked,
    sweep_reclaim_actual' = sweep_reclaim_actual,
    still_ptr_count' = still_ptr_count,
    missed_ptr_still' = missed_ptr_still,
    bcast_ver' = bcast_ver,
    bcast_torn_ok' = bcast_torn_ok,
    boxed_bridge_ok' = boxed_bridge_ok,
  }

  action remarkScanStillSafe = all {
    phase == 0,
    phase' = phase,
    hole_secs' = hole_secs,
    hint_count' = hint_count,
    hint_overflow' = hint_overflow,
    dangling_hint' = dangling_hint,
    sweep_live_tracked' = sweep_live_tracked,
    sweep_live_actual' = sweep_live_actual,
    sweep_reclaim_tracked' = sweep_reclaim_tracked,
    sweep_reclaim_actual' = sweep_reclaim_actual,
    still_ptr_count' = if (still_ptr_count > 0) 0 else 1,
    missed_ptr_still' = false,
    bcast_ver' = bcast_ver,
    bcast_torn_ok' = bcast_torn_ok,
    boxed_bridge_ok' = boxed_bridge_ok,
  }

  action bcastTypedPublishStep = all {
    phase' = phase,
    hole_secs' = hole_secs,
    hint_count' = hint_count,
    hint_overflow' = hint_overflow,
    dangling_hint' = dangling_hint,
    sweep_live_tracked' = sweep_live_tracked,
    sweep_live_actual' = sweep_live_actual,
    sweep_reclaim_tracked' = sweep_reclaim_tracked,
    sweep_reclaim_actual' = sweep_reclaim_actual,
    still_ptr_count' = still_ptr_count,
    missed_ptr_still' = missed_ptr_still,
    bcast_ver' = (bcast_ver + 1) % 8,
    bcast_torn_ok' = bcast_torn_ok,
    boxed_bridge_ok' = boxed_bridge_ok,
  }

  action step = any {
    startSweep,
    sweepSectionWithHole,
    sweepSectionEvacQueued,
    minorPromoteDuringSweep,
    finalizeSweepO1,
    compactAndContractSafe,
    remarkScanStillSafe,
    bcastTypedPublishStep,
  }

  val inv = all {
    (hint_overflow or (hole_secs <= hint_count)),
    not(dangling_hint),
    sweep_live_tracked == sweep_live_actual,
    sweep_reclaim_tracked == sweep_reclaim_actual,
    not(missed_ptr_still),
    not(bcast_torn_ok),
    not(boxed_bridge_ok),
  }

  // --- 6 Negative Adversarial Mutants (all MUST violate `inv`) ---

  action MUTANT_HOLE_HINT_SKIP_PUBLISH = all {
    phase == 1,
    phase' = phase,
    hole_secs' = hole_secs + 1,
    hint_count' = hint_count,
    hint_overflow' = false,
    dangling_hint' = dangling_hint,
    sweep_live_tracked' = sweep_live_tracked,
    sweep_live_actual' = sweep_live_actual,
    sweep_reclaim_tracked' = sweep_reclaim_tracked,
    sweep_reclaim_actual' = sweep_reclaim_actual,
    still_ptr_count' = still_ptr_count,
    missed_ptr_still' = missed_ptr_still,
    bcast_ver' = bcast_ver,
    bcast_torn_ok' = bcast_torn_ok,
    boxed_bridge_ok' = boxed_bridge_ok,
  }

  action MUTANT_HOLE_HINT_DANGLING_CONTRACT = all {
    phase == 0,
    phase' = phase,
    hole_secs' = hole_secs,
    hint_count' = hint_count,
    hint_overflow' = hint_overflow,
    dangling_hint' = true,
    sweep_live_tracked' = sweep_live_tracked,
    sweep_live_actual' = sweep_live_actual,
    sweep_reclaim_tracked' = sweep_reclaim_tracked,
    sweep_reclaim_actual' = sweep_reclaim_actual,
    still_ptr_count' = still_ptr_count,
    missed_ptr_still' = missed_ptr_still,
    bcast_ver' = bcast_ver,
    bcast_torn_ok' = bcast_torn_ok,
    boxed_bridge_ok' = boxed_bridge_ok,
  }

  action MUTANT_O1_FINALIZE_DROP_PROMO = all {
    phase == 1,
    phase' = phase,
    hole_secs' = hole_secs,
    hint_count' = hint_count,
    hint_overflow' = hint_overflow,
    dangling_hint' = dangling_hint,
    sweep_live_tracked' = sweep_live_tracked,
    sweep_live_actual' = sweep_live_actual + 2,
    sweep_reclaim_tracked' = sweep_reclaim_tracked,
    sweep_reclaim_actual' = sweep_reclaim_actual,
    still_ptr_count' = still_ptr_count,
    missed_ptr_still' = missed_ptr_still,
    bcast_ver' = bcast_ver,
    bcast_torn_ok' = bcast_torn_ok,
    boxed_bridge_ok' = boxed_bridge_ok,
  }

  action MUTANT_REMARK_SKIP_PTR_STILLS = all {
    still_ptr_count > 0,
    phase' = phase,
    hole_secs' = hole_secs,
    hint_count' = hint_count,
    hint_overflow' = hint_overflow,
    dangling_hint' = dangling_hint,
    sweep_live_tracked' = sweep_live_tracked,
    sweep_live_actual' = sweep_live_actual,
    sweep_reclaim_tracked' = sweep_reclaim_tracked,
    sweep_reclaim_actual' = sweep_reclaim_actual,
    still_ptr_count' = still_ptr_count,
    missed_ptr_still' = true,
    bcast_ver' = bcast_ver,
    bcast_torn_ok' = bcast_torn_ok,
    boxed_bridge_ok' = boxed_bridge_ok,
  }

  action MUTANT_BCAST_TYPED_ACCEPT_TORN = all {
    bcast_ver % 2 == 1,
    phase' = phase,
    hole_secs' = hole_secs,
    hint_count' = hint_count,
    hint_overflow' = hint_overflow,
    dangling_hint' = dangling_hint,
    sweep_live_tracked' = sweep_live_tracked,
    sweep_live_actual' = sweep_live_actual,
    sweep_reclaim_tracked' = sweep_reclaim_tracked,
    sweep_reclaim_actual' = sweep_reclaim_actual,
    still_ptr_count' = still_ptr_count,
    missed_ptr_still' = missed_ptr_still,
    bcast_ver' = bcast_ver,
    bcast_torn_ok' = true,
    boxed_bridge_ok' = boxed_bridge_ok,
  }

  action MUTANT_BRIDGE_ALLOW_BOXED_RET = all {
    phase' = phase,
    hole_secs' = hole_secs,
    hint_count' = hint_count,
    hint_overflow' = hint_overflow,
    dangling_hint' = dangling_hint,
    sweep_live_tracked' = sweep_live_tracked,
    sweep_live_actual' = sweep_live_actual,
    sweep_reclaim_tracked' = sweep_reclaim_tracked,
    sweep_reclaim_actual' = sweep_reclaim_actual,
    still_ptr_count' = still_ptr_count,
    missed_ptr_still' = missed_ptr_still,
    bcast_ver' = bcast_ver,
    bcast_torn_ok' = bcast_torn_ok,
    boxed_bridge_ok' = true,
  }

  action step_mut_hole_skip = any { step, MUTANT_HOLE_HINT_SKIP_PUBLISH }
  action step_mut_hole_dangling = any { step, MUTANT_HOLE_HINT_DANGLING_CONTRACT }
  action step_mut_o1_drop_promo = any { step, MUTANT_O1_FINALIZE_DROP_PROMO }
  action step_mut_remark_skip_ptr = any { step, MUTANT_REMARK_SKIP_PTR_STILLS }
  action step_mut_bcast_torn = any { step, MUTANT_BCAST_TYPED_ACCEPT_TORN }
  action step_mut_bridge_boxed = any { step, MUTANT_BRIDGE_ALLOW_BOXED_RET }
}
