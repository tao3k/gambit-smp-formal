// Quint specification for Route B Core GC Optimizations:
//   - B1: Conservative-init + sweep-cleared `___GC_SEC_HAS_PTRS` leaf-section skip
//   - B2: Bounded multi-PLAB (`K <= 4`) during `CONCURRENT_SWEEP`
//   - B3: Bounded zero-STW in-place dead-section hole recycling + parallel Remark weak clearing
//
// Calibrated with 6 adversarial mutants (`MUTANT_ID` 1..6).

module gc_leaf_skip_plab_sweep {
  pure val MUTANT_ID : int = 0
  pure val MAX_PLABS : int = 4
  pure val MAX_INPLACE_DEAD : int = 4

  var has_ptrs_flag : bool
  var actual_ptrs : bool
  var evac_missed_ptr : bool
  var plab_count : int
  var plab_overlaps_snap : bool
  var in_concurrent_sweep : bool
  var weak_cleared : bool
  var weak_race : bool
  var recycled_dead_count : int
  var dead_recycle_with_live : bool
  var max_heap_bounded : bool
  var dead_recycle_under_max_heap : bool

  action init = all {
    has_ptrs_flag' = true,
    actual_ptrs' = true,
    evac_missed_ptr' = false,
    plab_count' = 0,
    plab_overlaps_snap' = false,
    in_concurrent_sweep' = false,
    weak_cleared' = false,
    weak_race' = false,
    recycled_dead_count' = 0,
    dead_recycle_with_live' = false,
    max_heap_bounded' = false,
    dead_recycle_under_max_heap' = false,
  }

  action toggle_max_heap = all {
    max_heap_bounded' = not(max_heap_bounded),
    has_ptrs_flag' = has_ptrs_flag,
    actual_ptrs' = actual_ptrs,
    evac_missed_ptr' = evac_missed_ptr,
    plab_count' = plab_count,
    plab_overlaps_snap' = plab_overlaps_snap,
    in_concurrent_sweep' = in_concurrent_sweep,
    weak_cleared' = weak_cleared,
    weak_race' = weak_race,
    recycled_dead_count' = recycled_dead_count,
    dead_recycle_with_live' = dead_recycle_with_live,
    dead_recycle_under_max_heap' = dead_recycle_under_max_heap,
  }

  // B1: Non-moving sweep re-derives exact has_ptrs_flag
  action sweep_recompute_leaf = all {
    if (MUTANT_ID == 1) {
      // Mutant 1: blindly clear has_ptrs_flag even when live pointers remain
      has_ptrs_flag' = false
    } else {
      has_ptrs_flag' = actual_ptrs
    },
    actual_ptrs' = actual_ptrs,
    evac_missed_ptr' = evac_missed_ptr,
    plab_count' = plab_count,
    plab_overlaps_snap' = plab_overlaps_snap,
    in_concurrent_sweep' = in_concurrent_sweep,
    weak_cleared' = weak_cleared,
    weak_race' = weak_race,
    recycled_dead_count' = recycled_dead_count,
    dead_recycle_with_live' = dead_recycle_with_live,
    max_heap_bounded' = max_heap_bounded,
    dead_recycle_under_max_heap' = dead_recycle_under_max_heap,
  }

  // B1: Hole claim for promotion re-arms has_ptrs_flag conservatively
  action claim_immix_hole = all {
    actual_ptrs' = true,
    has_ptrs_flag' = if (MUTANT_ID == 2) has_ptrs_flag else true,
    evac_missed_ptr' = evac_missed_ptr,
    plab_count' = plab_count,
    plab_overlaps_snap' = plab_overlaps_snap,
    in_concurrent_sweep' = in_concurrent_sweep,
    weak_cleared' = weak_cleared,
    weak_race' = weak_race,
    recycled_dead_count' = recycled_dead_count,
    dead_recycle_with_live' = dead_recycle_with_live,
    max_heap_bounded' = max_heap_bounded,
    dead_recycle_under_max_heap' = dead_recycle_under_max_heap,
  }

  // B1: MINOR_EVAC skips section iff has_ptrs_flag == false
  action minor_evac_step = all {
    evac_missed_ptr' = (evac_missed_ptr or (not(has_ptrs_flag) and actual_ptrs)),
    has_ptrs_flag' = has_ptrs_flag,
    actual_ptrs' = actual_ptrs,
    plab_count' = plab_count,
    plab_overlaps_snap' = plab_overlaps_snap,
    in_concurrent_sweep' = in_concurrent_sweep,
    weak_cleared' = weak_cleared,
    weak_race' = weak_race,
    recycled_dead_count' = recycled_dead_count,
    dead_recycle_with_live' = dead_recycle_with_live,
    max_heap_bounded' = max_heap_bounded,
    dead_recycle_under_max_heap' = dead_recycle_under_max_heap,
  }

  // B2: Acquire bounded PLAB during CONCURRENT_SWEEP from virgin young tail
  action acquire_plab = all {
    plab_count < MAX_PLABS,
    plab_count' = plab_count + 1,
    plab_overlaps_snap' = if (MUTANT_ID == 3 and in_concurrent_sweep) true else plab_overlaps_snap,
    has_ptrs_flag' = has_ptrs_flag,
    actual_ptrs' = actual_ptrs,
    evac_missed_ptr' = evac_missed_ptr,
    in_concurrent_sweep' = in_concurrent_sweep,
    weak_cleared' = weak_cleared,
    weak_race' = weak_race,
    recycled_dead_count' = recycled_dead_count,
    dead_recycle_with_live' = dead_recycle_with_live,
    max_heap_bounded' = max_heap_bounded,
    dead_recycle_under_max_heap' = dead_recycle_under_max_heap,
  }

  // B3: Parallel Remark weak-table clear strictly before CONCURRENT_SWEEP
  action remark_parallel_clear_weak = all {
    not(in_concurrent_sweep),
    weak_cleared' = true,
    has_ptrs_flag' = has_ptrs_flag,
    actual_ptrs' = actual_ptrs,
    evac_missed_ptr' = evac_missed_ptr,
    plab_count' = plab_count,
    plab_overlaps_snap' = plab_overlaps_snap,
    in_concurrent_sweep' = in_concurrent_sweep,
    weak_race' = weak_race,
    recycled_dead_count' = recycled_dead_count,
    dead_recycle_with_live' = dead_recycle_with_live,
    max_heap_bounded' = max_heap_bounded,
    dead_recycle_under_max_heap' = dead_recycle_under_max_heap,
  }

  action enter_concurrent_sweep = all {
    (MUTANT_ID == 4 or weak_cleared),
    weak_race' = if (MUTANT_ID == 4) (weak_race or not(weak_cleared)) else weak_race,
    in_concurrent_sweep' = true,
    has_ptrs_flag' = has_ptrs_flag,
    actual_ptrs' = actual_ptrs,
    evac_missed_ptr' = evac_missed_ptr,
    plab_count' = plab_count,
    plab_overlaps_snap' = plab_overlaps_snap,
    weak_cleared' = weak_cleared,
    recycled_dead_count' = recycled_dead_count,
    dead_recycle_with_live' = dead_recycle_with_live,
    max_heap_bounded' = max_heap_bounded,
    dead_recycle_under_max_heap' = dead_recycle_under_max_heap,
  }

  // B3: Bounded zero-STW in-place dead-section hole recycling
  action recycle_dead_inplace = all {
    in_concurrent_sweep,
    recycled_dead_count < MAX_INPLACE_DEAD,
    (MUTANT_ID == 6 or not(max_heap_bounded)),
    dead_recycle_with_live' = if (MUTANT_ID == 5) (dead_recycle_with_live or actual_ptrs) else dead_recycle_with_live,
    dead_recycle_under_max_heap' = if (MUTANT_ID == 6) (dead_recycle_under_max_heap or max_heap_bounded) else dead_recycle_under_max_heap,
    actual_ptrs' = if (MUTANT_ID == 5) actual_ptrs else false,
    has_ptrs_flag' = false,
    recycled_dead_count' = recycled_dead_count + 1,
    evac_missed_ptr' = evac_missed_ptr,
    plab_count' = plab_count,
    plab_overlaps_snap' = plab_overlaps_snap,
    in_concurrent_sweep' = in_concurrent_sweep,
    weak_cleared' = weak_cleared,
    weak_race' = weak_race,
    max_heap_bounded' = max_heap_bounded,
  }

  action stw_commit_reset = all {
    plab_count' = 0,
    in_concurrent_sweep' = false,
    weak_cleared' = false,
    recycled_dead_count' = 0,
    has_ptrs_flag' = has_ptrs_flag,
    actual_ptrs' = actual_ptrs,
    evac_missed_ptr' = evac_missed_ptr,
    plab_overlaps_snap' = plab_overlaps_snap,
    weak_race' = weak_race,
    dead_recycle_with_live' = dead_recycle_with_live,
    max_heap_bounded' = max_heap_bounded,
    dead_recycle_under_max_heap' = dead_recycle_under_max_heap,
  }

  action step = any {
    toggle_max_heap,
    sweep_recompute_leaf,
    claim_immix_hole,
    minor_evac_step,
    acquire_plab,
    remark_parallel_clear_weak,
    enter_concurrent_sweep,
    recycle_dead_inplace,
    stw_commit_reset,
  }

  val inv_leaf_skip_sound = not(evac_missed_ptr) and (not(has_ptrs_flag) implies not(actual_ptrs))
  val inv_plab_disjoint = (plab_count <= MAX_PLABS) and not(plab_overlaps_snap)
  val inv_weak_precedes_sweep = not(weak_race)
  val inv_dead_recycle_safe =
    (recycled_dead_count <= MAX_INPLACE_DEAD) and
    not(dead_recycle_with_live) and
    not(dead_recycle_under_max_heap)

  val inv_all =
    inv_leaf_skip_sound and
    inv_plab_disjoint and
    inv_weak_precedes_sweep and
    inv_dead_recycle_safe
}
