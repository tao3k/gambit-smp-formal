// Quint specification for Route 1 Core GC Optimizations:
//   - O(dirty) CAS-deduplicated dirty_sec_hints_[] with minor_scan_dirty dedup guard
//   - Heap contraction invalidates hints via dirty_sec_hint_overflow_
//   - Parallel SATB overflow recovery drains fully before clearing satb_overflow_
//   - Exact still_ptr_count_ / still_weak_count_ O(1) skip soundness
//   - Tight max_heap disjoint-nursery conservation
//
// Calibrated with 6 adversarial mutants (`MUTANT_ID` 1..6).

module gc_dirty_sec_hints_and_max_heap {
  pure val MUTANT_ID : int = 0
  pure val HINT_CAP : int = 4
  pure val MAX_SECS : int = 16

  var card_dirty : bool
  var in_hint : bool
  var hint_count : int
  var hint_overflow : bool
  var missed_dirty : bool
  var dup_scan_race : bool
  var stale_shrink_ptr : bool
  var still_ptrs : int
  var still_ptr_count : int
  var missed_still_evac : bool
  var satb_overflow : bool
  var satb_undrained_clear : bool
  var assigned_secs : int
  var overflow_reserve : int
  var heap_bound_exceeded : bool

  action init = all {
    card_dirty' = false,
    in_hint' = false,
    hint_count' = 0,
    hint_overflow' = false,
    missed_dirty' = false,
    dup_scan_race' = false,
    stale_shrink_ptr' = false,
    still_ptrs' = 0,
    still_ptr_count' = 0,
    missed_still_evac' = false,
    satb_overflow' = false,
    satb_undrained_clear' = false,
    assigned_secs' = 10,
    overflow_reserve' = 2,
    heap_bound_exceeded' = false,
  }

  action dirty_mature_card = all {
    card_dirty' = true,
    if (MUTANT_ID == 1) all {
      // Mutant 1: direct card_dirty_any=1 write bypassing dirty_sec_hints_
      in_hint' = in_hint,
      hint_count' = hint_count,
      hint_overflow' = hint_overflow,
    } else if (not(card_dirty)) {
      if (hint_count < HINT_CAP) all {
        in_hint' = true,
        hint_count' = hint_count + 1,
        hint_overflow' = hint_overflow,
      } else all {
        in_hint' = in_hint,
        hint_count' = hint_count + 1,
        hint_overflow' = true,
      }
    } else all {
      in_hint' = in_hint,
      hint_count' = hint_count,
      hint_overflow' = hint_overflow,
    },
    missed_dirty' = missed_dirty,
    dup_scan_race' = dup_scan_race,
    stale_shrink_ptr' = stale_shrink_ptr,
    still_ptrs' = still_ptrs,
    still_ptr_count' = still_ptr_count,
    missed_still_evac' = missed_still_evac,
    satb_overflow' = satb_overflow,
    satb_undrained_clear' = satb_undrained_clear,
    assigned_secs' = assigned_secs,
    overflow_reserve' = overflow_reserve,
    heap_bound_exceeded' = heap_bound_exceeded,
  }

  action minor_gc_snapshot_and_scan = all {
    missed_dirty' = (missed_dirty or (card_dirty and not(in_hint) and not(hint_overflow))),
    dup_scan_race' = if (MUTANT_ID == 2 and in_hint) true else dup_scan_race,
    card_dirty' = false,
    in_hint' = false,
    hint_count' = 0,
    hint_overflow' = false,
    stale_shrink_ptr' = stale_shrink_ptr,
    still_ptrs' = still_ptrs,
    still_ptr_count' = still_ptr_count,
    missed_still_evac' = missed_still_evac,
    satb_overflow' = satb_overflow,
    satb_undrained_clear' = satb_undrained_clear,
    assigned_secs' = assigned_secs,
    overflow_reserve' = overflow_reserve,
    heap_bound_exceeded' = heap_bound_exceeded,
  }

  action contract_msections = all {
    if (MUTANT_ID == 3) all {
      // Mutant 3: shrink sections without invalidating hint table
      hint_overflow' = hint_overflow,
      stale_shrink_ptr' = (stale_shrink_ptr or (hint_count > 0 and not(hint_overflow))),
    } else all {
      hint_overflow' = true,
      stale_shrink_ptr' = stale_shrink_ptr,
    },
    card_dirty' = card_dirty,
    in_hint' = in_hint,
    hint_count' = hint_count,
    missed_dirty' = missed_dirty,
    dup_scan_race' = dup_scan_race,
    still_ptrs' = still_ptrs,
    still_ptr_count' = still_ptr_count,
    missed_still_evac' = missed_still_evac,
    satb_overflow' = satb_overflow,
    satb_undrained_clear' = satb_undrained_clear,
    assigned_secs' = assigned_secs,
    overflow_reserve' = overflow_reserve,
    heap_bound_exceeded' = heap_bound_exceeded,
  }

  action promote_ptr_still = {
    val next_ptrs = still_ptrs + 1
    val next_cnt = if (MUTANT_ID == 4) still_ptr_count else still_ptr_count + 1
    all {
      still_ptrs' = next_ptrs,
      still_ptr_count' = next_cnt,
      missed_still_evac' = (missed_still_evac or ((next_ptrs > 0) and (next_cnt == 0))),
      card_dirty' = card_dirty,
      in_hint' = in_hint,
      hint_count' = hint_count,
      hint_overflow' = hint_overflow,
      missed_dirty' = missed_dirty,
      dup_scan_race' = dup_scan_race,
      stale_shrink_ptr' = stale_shrink_ptr,
      satb_overflow' = satb_overflow,
      satb_undrained_clear' = satb_undrained_clear,
      assigned_secs' = assigned_secs,
      overflow_reserve' = overflow_reserve,
      heap_bound_exceeded' = heap_bound_exceeded,
    }
  }

  action satb_overflow_and_remark = all {
    satb_overflow' = false,
    satb_undrained_clear' = if (MUTANT_ID == 5) true else satb_undrained_clear,
    card_dirty' = card_dirty,
    in_hint' = in_hint,
    hint_count' = hint_count,
    hint_overflow' = hint_overflow,
    missed_dirty' = missed_dirty,
    dup_scan_race' = dup_scan_race,
    stale_shrink_ptr' = stale_shrink_ptr,
    still_ptrs' = still_ptrs,
    still_ptr_count' = still_ptr_count,
    missed_still_evac' = missed_still_evac,
    assigned_secs' = assigned_secs,
    overflow_reserve' = overflow_reserve,
    heap_bound_exceeded' = heap_bound_exceeded,
  }

  action fill_assigned_nursery = all {
    if (MUTANT_ID == 6) all {
      // Mutant 6: exceed max_heap bound while filling nursery
      assigned_secs' = MAX_SECS + 1,
      heap_bound_exceeded' = true,
    } else all {
      // Filling already-assigned disjoint heap_msection adds 0 to assigned_secs
      assigned_secs' = assigned_secs,
      heap_bound_exceeded' = (heap_bound_exceeded or ((assigned_secs + overflow_reserve) > MAX_SECS)),
    },
    card_dirty' = card_dirty,
    in_hint' = in_hint,
    hint_count' = hint_count,
    hint_overflow' = hint_overflow,
    missed_dirty' = missed_dirty,
    dup_scan_race' = dup_scan_race,
    stale_shrink_ptr' = stale_shrink_ptr,
    still_ptrs' = still_ptrs,
    still_ptr_count' = still_ptr_count,
    missed_still_evac' = missed_still_evac,
    satb_overflow' = satb_overflow,
    satb_undrained_clear' = satb_undrained_clear,
    overflow_reserve' = overflow_reserve,
  }

  action step = any {
    dirty_mature_card,
    minor_gc_snapshot_and_scan,
    contract_msections,
    promote_ptr_still,
    satb_overflow_and_remark,
    fill_assigned_nursery,
  }

  val inv_no_missed_dirty_sec = not(missed_dirty)
  val inv_no_dup_scan_race = not(dup_scan_race)
  val inv_no_stale_shrink_ptr = not(stale_shrink_ptr)
  val inv_no_missed_still_evac = not(missed_still_evac)
  val inv_no_undrained_satb_clear = not(satb_undrained_clear)
  val inv_max_heap_conserved = not(heap_bound_exceeded)

  val inv = and {
    inv_no_missed_dirty_sec,
    inv_no_dup_scan_race,
    inv_no_stale_shrink_ptr,
    inv_no_missed_still_evac,
    inv_no_undrained_satb_clear,
    inv_max_heap_conserved,
  }
}
