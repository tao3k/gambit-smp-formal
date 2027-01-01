// -*- mode: quint -*-
// Generational & SMP GC Policy Continuity, Coarse-Still Card Re-Specialization,
// and Local-Nursery Eden-Spill Business-Logic Audit (Quint Model + 4 Mutants).

module gc_policy_continuity_and_card_respec_smp {
  // Mutant toggles (all false in the verified production design).
  const BUG_BINARY_MAX_HEAP_EVAC: bool
  const BUG_COARSE_STILL_PINNING: bool
  const BUG_NO_EDEN_SPILL: bool
  const BUG_YIELD_SPIN_UNDER_EVAC_PENDING: bool

  pure val CAP_SECS = 2048
  pure val DENSE_LIMIT = 128

  var max_heap_bounded: bool
  var total_secs: int
  var mature_secs: int
  var surv_secs: int
  var free_eden_secs: int
  var evac_pending: bool
  var spurious_bounded_evac: bool
  var still_coarse_dirty: bool
  var still_coarse_pinned: bool
  var spurious_micro_stw: bool

  pure def bounded_evac_tight(bounded: bool, cap: int, total: int, mat: int, surv: int): bool =
    if (not(bounded)) false
    else if (cap <= 0) true
    else (mat + surv + 16 >= cap or total + (mat / 8) + 16 >= cap)

  pure def should_schedule_evac(bounded: bool, cap: int, total: int, mat: int, surv: int,
                                queued: int, live_words: int): bool =
    if (queued <= 0) false
    else if (BUG_BINARY_MAX_HEAP_EVAC)
      if (bounded) queued >= 1
      else false // unbounded defers for 2-cycle tracking
    else
      val tight = bounded_evac_tight(bounded, cap, total, mat, surv)
      if (tight) queued >= 1
      else false // ample headroom preserves unbounded 2-cycle tracking deferral

  action init = all {
    max_heap_bounded' = true,
    total_secs' = 600,
    mature_secs' = 300,
    surv_secs' = 16,
    free_eden_secs' = 200,
    evac_pending' = false,
    spurious_bounded_evac' = false,
    still_coarse_dirty' = false,
    still_coarse_pinned' = false,
    spurious_micro_stw' = false,
  }

  action finish_major_sweep = {
    nondet queued = oneOf(Set(1, 64, 1000))
    nondet live_w = oneOf(Set(40000000, 60000000))
    val tight = bounded_evac_tight(max_heap_bounded, CAP_SECS, total_secs, mature_secs, surv_secs)
    val sched = should_schedule_evac(max_heap_bounded, CAP_SECS, total_secs, mature_secs, surv_secs, queued, live_w)
    val expected_unbounded = should_schedule_evac(false, 0, total_secs, mature_secs, surv_secs, queued, live_w)
    all {
      evac_pending' = sched,
      spurious_bounded_evac' = (spurious_bounded_evac or (not(tight) and sched and not(expected_unbounded))),
      max_heap_bounded' = max_heap_bounded,
      total_secs' = total_secs,
      mature_secs' = mature_secs,
      surv_secs' = surv_secs,
      free_eden_secs' = free_eden_secs,
      still_coarse_dirty' = still_coarse_dirty,
      still_coarse_pinned' = still_coarse_pinned,
      spurious_micro_stw' = spurious_micro_stw,
    }
  }

  action still_dense_write_overflow = all {
    still_coarse_dirty' = true,
    max_heap_bounded' = max_heap_bounded,
    total_secs' = total_secs,
    mature_secs' = mature_secs,
    surv_secs' = surv_secs,
    free_eden_secs' = free_eden_secs,
    evac_pending' = evac_pending,
    spurious_bounded_evac' = spurious_bounded_evac,
    still_coarse_pinned' = still_coarse_pinned,
    spurious_micro_stw' = spurious_micro_stw,
  }

  action minor_scan_coarse_still = {
    nondet surv_cards = oneOf(Set(0, 1, 8))
    val respecialized = not(BUG_COARSE_STILL_PINNING)
    all {
      still_coarse_dirty,
      still_coarse_dirty' = if (respecialized) false else (surv_cards > 0),
      still_coarse_pinned' = (still_coarse_pinned or (surv_cards > 0 and surv_cards < DENSE_LIMIT and not(respecialized))),
      max_heap_bounded' = max_heap_bounded,
      total_secs' = total_secs,
      mature_secs' = mature_secs,
      surv_secs' = surv_secs,
      free_eden_secs' = free_eden_secs,
      evac_pending' = evac_pending,
      spurious_bounded_evac' = spurious_bounded_evac,
      spurious_micro_stw' = spurious_micro_stw,
    }
  }

  action local_nursery_non_major_decline = {
    val can_spill = free_eden_secs > 0
    val spilled = can_spill and not(BUG_NO_EDEN_SPILL)
    all {
      free_eden_secs' = if (spilled) free_eden_secs - 1 else free_eden_secs,
      spurious_micro_stw' = (spurious_micro_stw or (can_spill and not(spilled))),
      max_heap_bounded' = max_heap_bounded,
      total_secs' = total_secs,
      mature_secs' = mature_secs,
      surv_secs' = surv_secs,
      evac_pending' = evac_pending,
      spurious_bounded_evac' = spurious_bounded_evac,
      still_coarse_dirty' = still_coarse_dirty,
      still_coarse_pinned' = still_coarse_pinned,
    }
  }

  action local_nursery_fallback_pacing_check = {
    val yields = if (BUG_YIELD_SPIN_UNDER_EVAC_PENDING) true else not(evac_pending)
    all {
      evac_pending,
      spurious_micro_stw' = (spurious_micro_stw or (evac_pending and yields)),
      max_heap_bounded' = max_heap_bounded,
      total_secs' = total_secs,
      mature_secs' = mature_secs,
      surv_secs' = surv_secs,
      free_eden_secs' = free_eden_secs,
      evac_pending' = evac_pending,
      spurious_bounded_evac' = spurious_bounded_evac,
      still_coarse_dirty' = still_coarse_dirty,
      still_coarse_pinned' = still_coarse_pinned,
    }
  }

  action arm_evac_under_tight_pressure = all {
    evac_pending' = true,
    max_heap_bounded' = max_heap_bounded,
    total_secs' = total_secs,
    mature_secs' = mature_secs,
    surv_secs' = surv_secs,
    free_eden_secs' = free_eden_secs,
    spurious_bounded_evac' = spurious_bounded_evac,
    still_coarse_dirty' = still_coarse_dirty,
    still_coarse_pinned' = still_coarse_pinned,
    spurious_micro_stw' = spurious_micro_stw,
  }

  action step = any {
    finish_major_sweep,
    still_dense_write_overflow,
    minor_scan_coarse_still,
    local_nursery_non_major_decline,
    arm_evac_under_tight_pressure,
    local_nursery_fallback_pacing_check,
  }

  val inv_no_spurious_bounded_evac = not(spurious_bounded_evac)
  val inv_no_coarse_still_pinning = not(still_coarse_pinned)
  val inv_no_micro_stw_storm = not(spurious_micro_stw)
  val inv_all = inv_no_spurious_bounded_evac and inv_no_coarse_still_pinning and inv_no_micro_stw_storm
}

module gc_policy_continuity_safe {
  import gc_policy_continuity_and_card_respec_smp(
    BUG_BINARY_MAX_HEAP_EVAC = false,
    BUG_COARSE_STILL_PINNING = false,
    BUG_NO_EDEN_SPILL = false,
    BUG_YIELD_SPIN_UNDER_EVAC_PENDING = false
  ).*
}

module gc_policy_mutant_binary_max_heap_evac {
  import gc_policy_continuity_and_card_respec_smp(
    BUG_BINARY_MAX_HEAP_EVAC = true,
    BUG_COARSE_STILL_PINNING = false,
    BUG_NO_EDEN_SPILL = false,
    BUG_YIELD_SPIN_UNDER_EVAC_PENDING = false
  ).*
}

module gc_policy_mutant_coarse_still_pinning {
  import gc_policy_continuity_and_card_respec_smp(
    BUG_BINARY_MAX_HEAP_EVAC = false,
    BUG_COARSE_STILL_PINNING = true,
    BUG_NO_EDEN_SPILL = false,
    BUG_YIELD_SPIN_UNDER_EVAC_PENDING = false
  ).*
}

module gc_policy_mutant_no_eden_spill {
  import gc_policy_continuity_and_card_respec_smp(
    BUG_BINARY_MAX_HEAP_EVAC = false,
    BUG_COARSE_STILL_PINNING = false,
    BUG_NO_EDEN_SPILL = true,
    BUG_YIELD_SPIN_UNDER_EVAC_PENDING = false
  ).*
}

module gc_policy_mutant_yield_spin_under_evac_pending {
  import gc_policy_continuity_and_card_respec_smp(
    BUG_BINARY_MAX_HEAP_EVAC = false,
    BUG_COARSE_STILL_PINNING = false,
    BUG_NO_EDEN_SPILL = false,
    BUG_YIELD_SPIN_UNDER_EVAC_PENDING = true
  ).*
}
