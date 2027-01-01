// AUTO-GENERATED from generational-gc/gc-business-logic/lean/GcBusinessQuintSpecs.lean
// Single-source LeanPoo.Quint POO prototype + 5 oracle-preserving real-bug mutants.

module gc_business_logic_contracts {
  var cap_secs: int
  var mat_secs: int
  var surv_secs: int
  var eden_secs: int
  var confirmed_live: int
  var anchor_live: int
  var idle_backoff: int
  var zero_gc_active: bool
  var satb_active: int
  var global_escaped_arena: bool
  var enclave_trapped: bool
  var still_overflow: bool
  var still_retained_overflow: bool
  var immix_cap_lines: int
  var immix_live_lines: int
  var immix_avail_lines: int
  var immix_consumed_lines: int
  var immix_double_claimed: bool

  action init = all {
    cap_secs' = 20,
    mat_secs' = 6,
    surv_secs' = 2,
    eden_secs' = 2,
    confirmed_live' = 100,
    anchor_live' = 100,
    idle_backoff' = 0,
    zero_gc_active' = false,
    satb_active' = 0,
    global_escaped_arena' = false,
    enclave_trapped' = false,
    still_overflow' = false,
    still_retained_overflow' = false,
    immix_cap_lines' = 8,
    immix_live_lines' = 2,
    immix_avail_lines' = 6,
    immix_consumed_lines' = 0,
    immix_double_claimed' = false,
  }

  action alloc_eden_within_cap: bool = all {
    (((mat_secs + (surv_secs + (eden_secs + 1))) + (2 * surv_secs)) <= cap_secs),
    eden_secs' = (eden_secs + 1),
    cap_secs' = cap_secs, mat_secs' = mat_secs, surv_secs' = surv_secs, confirmed_live' = confirmed_live, anchor_live' = anchor_live, idle_backoff' = idle_backoff,
    zero_gc_active' = zero_gc_active, satb_active' = satb_active, global_escaped_arena' = global_escaped_arena, enclave_trapped' = enclave_trapped, still_overflow' = still_overflow, still_retained_overflow' = still_retained_overflow,
    immix_cap_lines' = immix_cap_lines, immix_live_lines' = immix_live_lines, immix_avail_lines' = immix_avail_lines, immix_consumed_lines' = immix_consumed_lines, immix_double_claimed' = immix_double_claimed,
  }

  action promote_eden_to_surv: bool = all {
    (eden_secs > 0),
    (((mat_secs + (surv_secs + eden_secs)) + (2 * (surv_secs + 1))) <= cap_secs),
    eden_secs' = (eden_secs - 1),
    surv_secs' = (surv_secs + 1),
    cap_secs' = cap_secs, mat_secs' = mat_secs, confirmed_live' = confirmed_live, anchor_live' = anchor_live, idle_backoff' = idle_backoff, zero_gc_active' = zero_gc_active,
    satb_active' = satb_active, global_escaped_arena' = global_escaped_arena, enclave_trapped' = enclave_trapped, still_overflow' = still_overflow, still_retained_overflow' = still_retained_overflow, immix_cap_lines' = immix_cap_lines,
    immix_live_lines' = immix_live_lines, immix_avail_lines' = immix_avail_lines, immix_consumed_lines' = immix_consumed_lines, immix_double_claimed' = immix_double_claimed,
  }

  action evacuate_surv_to_mature: bool = all {
    (surv_secs > 0),
    ((mat_secs + 2) <= cap_secs),
    surv_secs' = (surv_secs - 1),
    mat_secs' = (mat_secs + 2),
    cap_secs' = cap_secs, eden_secs' = eden_secs, confirmed_live' = confirmed_live, anchor_live' = anchor_live, idle_backoff' = idle_backoff, zero_gc_active' = zero_gc_active,
    satb_active' = satb_active, global_escaped_arena' = global_escaped_arena, enclave_trapped' = enclave_trapped, still_overflow' = still_overflow, still_retained_overflow' = still_retained_overflow, immix_cap_lines' = immix_cap_lines,
    immix_live_lines' = immix_live_lines, immix_avail_lines' = immix_avail_lines, immix_consumed_lines' = immix_consumed_lines, immix_double_claimed' = immix_double_claimed,
  }

  action major_confirm_drift_step: bool = {
    val next_live = (confirmed_live + 9)
    all {
      (confirmed_live < 145),
      confirmed_live' = next_live,
      anchor_live' = (if ((((next_live * 10) >= (anchor_live * 9)) and ((next_live * 10) <= (anchor_live * 11)))) anchor_live else next_live),
      idle_backoff' = (if ((((next_live * 10) >= (anchor_live * 9)) and ((next_live * 10) <= (anchor_live * 11)))) (if ((idle_backoff < 4)) (idle_backoff + 1) else 4) else 0),
      cap_secs' = cap_secs, mat_secs' = mat_secs, surv_secs' = surv_secs, eden_secs' = eden_secs, zero_gc_active' = zero_gc_active, satb_active' = satb_active,
      global_escaped_arena' = global_escaped_arena, enclave_trapped' = enclave_trapped, still_overflow' = still_overflow, still_retained_overflow' = still_retained_overflow, immix_cap_lines' = immix_cap_lines, immix_live_lines' = immix_live_lines,
      immix_avail_lines' = immix_avail_lines, immix_consumed_lines' = immix_consumed_lines, immix_double_claimed' = immix_double_claimed,
    }
  }

  action enter_zero_gc_enclave: bool = all {
    not(zero_gc_active),
    zero_gc_active' = true,
    satb_active' = 1,
    cap_secs' = cap_secs, mat_secs' = mat_secs, surv_secs' = surv_secs, eden_secs' = eden_secs, confirmed_live' = confirmed_live, anchor_live' = anchor_live,
    idle_backoff' = idle_backoff, global_escaped_arena' = global_escaped_arena, enclave_trapped' = enclave_trapped, still_overflow' = still_overflow, still_retained_overflow' = still_retained_overflow, immix_cap_lines' = immix_cap_lines,
    immix_live_lines' = immix_live_lines, immix_avail_lines' = immix_avail_lines, immix_consumed_lines' = immix_consumed_lines, immix_double_claimed' = immix_double_claimed,
  }

  action native_set_glo_arena_into_imm_slot: bool = all {
    zero_gc_active,
    enclave_trapped' = true,
    zero_gc_active' = false,
    satb_active' = 0,
    cap_secs' = cap_secs, mat_secs' = mat_secs, surv_secs' = surv_secs, eden_secs' = eden_secs, confirmed_live' = confirmed_live, anchor_live' = anchor_live,
    idle_backoff' = idle_backoff, global_escaped_arena' = global_escaped_arena, still_overflow' = still_overflow, still_retained_overflow' = still_retained_overflow, immix_cap_lines' = immix_cap_lines, immix_live_lines' = immix_live_lines,
    immix_avail_lines' = immix_avail_lines, immix_consumed_lines' = immix_consumed_lines, immix_double_claimed' = immix_double_claimed,
  }

  action major_sweep_frees_still: bool = all {
    not(still_overflow),
    still_overflow' = true,
    still_retained_overflow' = true,
    cap_secs' = cap_secs, mat_secs' = mat_secs, surv_secs' = surv_secs, eden_secs' = eden_secs, confirmed_live' = confirmed_live, anchor_live' = anchor_live,
    idle_backoff' = idle_backoff, zero_gc_active' = zero_gc_active, satb_active' = satb_active, global_escaped_arena' = global_escaped_arena, enclave_trapped' = enclave_trapped, immix_cap_lines' = immix_cap_lines,
    immix_live_lines' = immix_live_lines, immix_avail_lines' = immix_avail_lines, immix_consumed_lines' = immix_consumed_lines, immix_double_claimed' = immix_double_claimed,
  }

  action minor_gc_clean_reset_wb_caches: bool = all {
    still_overflow,
    still_overflow' = false,
    still_retained_overflow' = false,
    cap_secs' = cap_secs, mat_secs' = mat_secs, surv_secs' = surv_secs, eden_secs' = eden_secs, confirmed_live' = confirmed_live, anchor_live' = anchor_live,
    idle_backoff' = idle_backoff, zero_gc_active' = zero_gc_active, satb_active' = satb_active, global_escaped_arena' = global_escaped_arena, enclave_trapped' = enclave_trapped, immix_cap_lines' = immix_cap_lines,
    immix_live_lines' = immix_live_lines, immix_avail_lines' = immix_avail_lines, immix_consumed_lines' = immix_consumed_lines, immix_double_claimed' = immix_double_claimed,
  }

  action immix_claim_hole_line: bool = all {
    (immix_avail_lines > 0),
    immix_avail_lines' = (immix_avail_lines - 1),
    immix_consumed_lines' = (immix_consumed_lines + 1),
    cap_secs' = cap_secs, mat_secs' = mat_secs, surv_secs' = surv_secs, eden_secs' = eden_secs, confirmed_live' = confirmed_live, anchor_live' = anchor_live,
    idle_backoff' = idle_backoff, zero_gc_active' = zero_gc_active, satb_active' = satb_active, global_escaped_arena' = global_escaped_arena, enclave_trapped' = enclave_trapped, still_overflow' = still_overflow,
    still_retained_overflow' = still_retained_overflow, immix_cap_lines' = immix_cap_lines, immix_live_lines' = immix_live_lines, immix_double_claimed' = immix_double_claimed,
  }

  action step = any {
    alloc_eden_within_cap,
    promote_eden_to_surv,
    evacuate_surv_to_mature,
    major_confirm_drift_step,
    enter_zero_gc_enclave,
    native_set_glo_arena_into_imm_slot,
    major_sweep_frees_still,
    minor_gc_clean_reset_wb_caches,
    immix_claim_hole_line,
  }

  val no_reserve_overcommit = not((((mat_secs + (surv_secs + eden_secs)) + (2 * surv_secs)) > cap_secs))
  val no_slow_drift_backoff_arbitrage = not(((idle_backoff > 0) and ((confirmed_live * 10) > (anchor_live * 11))))
  val no_zero_gc_enclave_escape = not(((global_escaped_arena and not(enclave_trapped)) or (zero_gc_active and (satb_active != 1))))
  val no_sticky_still_hints_overflow = not((still_overflow and not(still_retained_overflow)))
  val no_immix_line_conservation_broken = not((((immix_live_lines + (immix_avail_lines + immix_consumed_lines)) != immix_cap_lines) or immix_double_claimed))

  val invAll = all {
    no_reserve_overcommit,
    no_slow_drift_backoff_arbitrage,
    no_zero_gc_enclave_escape,
    no_sticky_still_hints_overflow,
    no_immix_line_conservation_broken,
  }

  run safeGcBusinessLifecycleTest =
    init
      .then(alloc_eden_within_cap)
      .then(promote_eden_to_surv)
      .then(evacuate_surv_to_mature)
      .then(major_confirm_drift_step)
      .then(major_confirm_drift_step)
      .then(enter_zero_gc_enclave)
      .then(native_set_glo_arena_into_imm_slot)
      .then(major_sweep_frees_still)
      .then(minor_gc_clean_reset_wb_caches)
      .then(immix_claim_hole_line)
      .expect(invAll)
}

module neg_mutator_cap_reserve_overcommit {
  var cap_secs: int
  var mat_secs: int
  var surv_secs: int
  var eden_secs: int
  var confirmed_live: int
  var anchor_live: int
  var idle_backoff: int
  var zero_gc_active: bool
  var satb_active: int
  var global_escaped_arena: bool
  var enclave_trapped: bool
  var still_overflow: bool
  var still_retained_overflow: bool
  var immix_cap_lines: int
  var immix_live_lines: int
  var immix_avail_lines: int
  var immix_consumed_lines: int
  var immix_double_claimed: bool

  action init = all {
    cap_secs' = 20,
    mat_secs' = 6,
    surv_secs' = 2,
    eden_secs' = 2,
    confirmed_live' = 100,
    anchor_live' = 100,
    idle_backoff' = 0,
    zero_gc_active' = false,
    satb_active' = 0,
    global_escaped_arena' = false,
    enclave_trapped' = false,
    still_overflow' = false,
    still_retained_overflow' = false,
    immix_cap_lines' = 8,
    immix_live_lines' = 2,
    immix_avail_lines' = 6,
    immix_consumed_lines' = 0,
    immix_double_claimed' = false,
  }

  action alloc_eden_within_cap: bool = all {
    ((mat_secs + (surv_secs + (eden_secs + 1))) <= cap_secs),
    eden_secs' = (eden_secs + 1),
    cap_secs' = cap_secs, mat_secs' = mat_secs, surv_secs' = surv_secs, confirmed_live' = confirmed_live, anchor_live' = anchor_live, idle_backoff' = idle_backoff,
    zero_gc_active' = zero_gc_active, satb_active' = satb_active, global_escaped_arena' = global_escaped_arena, enclave_trapped' = enclave_trapped, still_overflow' = still_overflow, still_retained_overflow' = still_retained_overflow,
    immix_cap_lines' = immix_cap_lines, immix_live_lines' = immix_live_lines, immix_avail_lines' = immix_avail_lines, immix_consumed_lines' = immix_consumed_lines, immix_double_claimed' = immix_double_claimed,
  }

  action promote_eden_to_surv: bool = all {
    (eden_secs > 0),
    (((mat_secs + (surv_secs + eden_secs)) + (2 * (surv_secs + 1))) <= cap_secs),
    eden_secs' = (eden_secs - 1),
    surv_secs' = (surv_secs + 1),
    cap_secs' = cap_secs, mat_secs' = mat_secs, confirmed_live' = confirmed_live, anchor_live' = anchor_live, idle_backoff' = idle_backoff, zero_gc_active' = zero_gc_active,
    satb_active' = satb_active, global_escaped_arena' = global_escaped_arena, enclave_trapped' = enclave_trapped, still_overflow' = still_overflow, still_retained_overflow' = still_retained_overflow, immix_cap_lines' = immix_cap_lines,
    immix_live_lines' = immix_live_lines, immix_avail_lines' = immix_avail_lines, immix_consumed_lines' = immix_consumed_lines, immix_double_claimed' = immix_double_claimed,
  }

  action evacuate_surv_to_mature: bool = all {
    (surv_secs > 0),
    ((mat_secs + 2) <= cap_secs),
    surv_secs' = (surv_secs - 1),
    mat_secs' = (mat_secs + 2),
    cap_secs' = cap_secs, eden_secs' = eden_secs, confirmed_live' = confirmed_live, anchor_live' = anchor_live, idle_backoff' = idle_backoff, zero_gc_active' = zero_gc_active,
    satb_active' = satb_active, global_escaped_arena' = global_escaped_arena, enclave_trapped' = enclave_trapped, still_overflow' = still_overflow, still_retained_overflow' = still_retained_overflow, immix_cap_lines' = immix_cap_lines,
    immix_live_lines' = immix_live_lines, immix_avail_lines' = immix_avail_lines, immix_consumed_lines' = immix_consumed_lines, immix_double_claimed' = immix_double_claimed,
  }

  action major_confirm_drift_step: bool = {
    val next_live = (confirmed_live + 9)
    all {
      (confirmed_live < 145),
      confirmed_live' = next_live,
      anchor_live' = (if ((((next_live * 10) >= (anchor_live * 9)) and ((next_live * 10) <= (anchor_live * 11)))) anchor_live else next_live),
      idle_backoff' = (if ((((next_live * 10) >= (anchor_live * 9)) and ((next_live * 10) <= (anchor_live * 11)))) (if ((idle_backoff < 4)) (idle_backoff + 1) else 4) else 0),
      cap_secs' = cap_secs, mat_secs' = mat_secs, surv_secs' = surv_secs, eden_secs' = eden_secs, zero_gc_active' = zero_gc_active, satb_active' = satb_active,
      global_escaped_arena' = global_escaped_arena, enclave_trapped' = enclave_trapped, still_overflow' = still_overflow, still_retained_overflow' = still_retained_overflow, immix_cap_lines' = immix_cap_lines, immix_live_lines' = immix_live_lines,
      immix_avail_lines' = immix_avail_lines, immix_consumed_lines' = immix_consumed_lines, immix_double_claimed' = immix_double_claimed,
    }
  }

  action enter_zero_gc_enclave: bool = all {
    not(zero_gc_active),
    zero_gc_active' = true,
    satb_active' = 1,
    cap_secs' = cap_secs, mat_secs' = mat_secs, surv_secs' = surv_secs, eden_secs' = eden_secs, confirmed_live' = confirmed_live, anchor_live' = anchor_live,
    idle_backoff' = idle_backoff, global_escaped_arena' = global_escaped_arena, enclave_trapped' = enclave_trapped, still_overflow' = still_overflow, still_retained_overflow' = still_retained_overflow, immix_cap_lines' = immix_cap_lines,
    immix_live_lines' = immix_live_lines, immix_avail_lines' = immix_avail_lines, immix_consumed_lines' = immix_consumed_lines, immix_double_claimed' = immix_double_claimed,
  }

  action native_set_glo_arena_into_imm_slot: bool = all {
    zero_gc_active,
    enclave_trapped' = true,
    zero_gc_active' = false,
    satb_active' = 0,
    cap_secs' = cap_secs, mat_secs' = mat_secs, surv_secs' = surv_secs, eden_secs' = eden_secs, confirmed_live' = confirmed_live, anchor_live' = anchor_live,
    idle_backoff' = idle_backoff, global_escaped_arena' = global_escaped_arena, still_overflow' = still_overflow, still_retained_overflow' = still_retained_overflow, immix_cap_lines' = immix_cap_lines, immix_live_lines' = immix_live_lines,
    immix_avail_lines' = immix_avail_lines, immix_consumed_lines' = immix_consumed_lines, immix_double_claimed' = immix_double_claimed,
  }

  action major_sweep_frees_still: bool = all {
    not(still_overflow),
    still_overflow' = true,
    still_retained_overflow' = true,
    cap_secs' = cap_secs, mat_secs' = mat_secs, surv_secs' = surv_secs, eden_secs' = eden_secs, confirmed_live' = confirmed_live, anchor_live' = anchor_live,
    idle_backoff' = idle_backoff, zero_gc_active' = zero_gc_active, satb_active' = satb_active, global_escaped_arena' = global_escaped_arena, enclave_trapped' = enclave_trapped, immix_cap_lines' = immix_cap_lines,
    immix_live_lines' = immix_live_lines, immix_avail_lines' = immix_avail_lines, immix_consumed_lines' = immix_consumed_lines, immix_double_claimed' = immix_double_claimed,
  }

  action minor_gc_clean_reset_wb_caches: bool = all {
    still_overflow,
    still_overflow' = false,
    still_retained_overflow' = false,
    cap_secs' = cap_secs, mat_secs' = mat_secs, surv_secs' = surv_secs, eden_secs' = eden_secs, confirmed_live' = confirmed_live, anchor_live' = anchor_live,
    idle_backoff' = idle_backoff, zero_gc_active' = zero_gc_active, satb_active' = satb_active, global_escaped_arena' = global_escaped_arena, enclave_trapped' = enclave_trapped, immix_cap_lines' = immix_cap_lines,
    immix_live_lines' = immix_live_lines, immix_avail_lines' = immix_avail_lines, immix_consumed_lines' = immix_consumed_lines, immix_double_claimed' = immix_double_claimed,
  }

  action immix_claim_hole_line: bool = all {
    (immix_avail_lines > 0),
    immix_avail_lines' = (immix_avail_lines - 1),
    immix_consumed_lines' = (immix_consumed_lines + 1),
    cap_secs' = cap_secs, mat_secs' = mat_secs, surv_secs' = surv_secs, eden_secs' = eden_secs, confirmed_live' = confirmed_live, anchor_live' = anchor_live,
    idle_backoff' = idle_backoff, zero_gc_active' = zero_gc_active, satb_active' = satb_active, global_escaped_arena' = global_escaped_arena, enclave_trapped' = enclave_trapped, still_overflow' = still_overflow,
    still_retained_overflow' = still_retained_overflow, immix_cap_lines' = immix_cap_lines, immix_live_lines' = immix_live_lines, immix_double_claimed' = immix_double_claimed,
  }

  action step = any {
    alloc_eden_within_cap,
    promote_eden_to_surv,
    evacuate_surv_to_mature,
    major_confirm_drift_step,
    enter_zero_gc_enclave,
    native_set_glo_arena_into_imm_slot,
    major_sweep_frees_still,
    minor_gc_clean_reset_wb_caches,
    immix_claim_hole_line,
  }

  val no_reserve_overcommit = not((((mat_secs + (surv_secs + eden_secs)) + (2 * surv_secs)) > cap_secs))
  val no_slow_drift_backoff_arbitrage = not(((idle_backoff > 0) and ((confirmed_live * 10) > (anchor_live * 11))))
  val no_zero_gc_enclave_escape = not(((global_escaped_arena and not(enclave_trapped)) or (zero_gc_active and (satb_active != 1))))
  val no_sticky_still_hints_overflow = not((still_overflow and not(still_retained_overflow)))
  val no_immix_line_conservation_broken = not((((immix_live_lines + (immix_avail_lines + immix_consumed_lines)) != immix_cap_lines) or immix_double_claimed))

  val invAll = all {
    no_reserve_overcommit,
    no_slow_drift_backoff_arbitrage,
    no_zero_gc_enclave_escape,
    no_sticky_still_hints_overflow,
    no_immix_line_conservation_broken,
  }

  run safeGcBusinessLifecycleTest =
    init
      .then(alloc_eden_within_cap)
      .then(promote_eden_to_surv)
      .then(evacuate_surv_to_mature)
      .then(major_confirm_drift_step)
      .then(major_confirm_drift_step)
      .then(enter_zero_gc_enclave)
      .then(native_set_glo_arena_into_imm_slot)
      .then(major_sweep_frees_still)
      .then(minor_gc_clean_reset_wb_caches)
      .then(immix_claim_hole_line)
      .expect(invAll)
}

module neg_slow_drift_backoff_arbitrage {
  var cap_secs: int
  var mat_secs: int
  var surv_secs: int
  var eden_secs: int
  var confirmed_live: int
  var anchor_live: int
  var idle_backoff: int
  var zero_gc_active: bool
  var satb_active: int
  var global_escaped_arena: bool
  var enclave_trapped: bool
  var still_overflow: bool
  var still_retained_overflow: bool
  var immix_cap_lines: int
  var immix_live_lines: int
  var immix_avail_lines: int
  var immix_consumed_lines: int
  var immix_double_claimed: bool

  action init = all {
    cap_secs' = 20,
    mat_secs' = 6,
    surv_secs' = 2,
    eden_secs' = 2,
    confirmed_live' = 100,
    anchor_live' = 100,
    idle_backoff' = 0,
    zero_gc_active' = false,
    satb_active' = 0,
    global_escaped_arena' = false,
    enclave_trapped' = false,
    still_overflow' = false,
    still_retained_overflow' = false,
    immix_cap_lines' = 8,
    immix_live_lines' = 2,
    immix_avail_lines' = 6,
    immix_consumed_lines' = 0,
    immix_double_claimed' = false,
  }

  action alloc_eden_within_cap: bool = all {
    (((mat_secs + (surv_secs + (eden_secs + 1))) + (2 * surv_secs)) <= cap_secs),
    eden_secs' = (eden_secs + 1),
    cap_secs' = cap_secs, mat_secs' = mat_secs, surv_secs' = surv_secs, confirmed_live' = confirmed_live, anchor_live' = anchor_live, idle_backoff' = idle_backoff,
    zero_gc_active' = zero_gc_active, satb_active' = satb_active, global_escaped_arena' = global_escaped_arena, enclave_trapped' = enclave_trapped, still_overflow' = still_overflow, still_retained_overflow' = still_retained_overflow,
    immix_cap_lines' = immix_cap_lines, immix_live_lines' = immix_live_lines, immix_avail_lines' = immix_avail_lines, immix_consumed_lines' = immix_consumed_lines, immix_double_claimed' = immix_double_claimed,
  }

  action promote_eden_to_surv: bool = all {
    (eden_secs > 0),
    (((mat_secs + (surv_secs + eden_secs)) + (2 * (surv_secs + 1))) <= cap_secs),
    eden_secs' = (eden_secs - 1),
    surv_secs' = (surv_secs + 1),
    cap_secs' = cap_secs, mat_secs' = mat_secs, confirmed_live' = confirmed_live, anchor_live' = anchor_live, idle_backoff' = idle_backoff, zero_gc_active' = zero_gc_active,
    satb_active' = satb_active, global_escaped_arena' = global_escaped_arena, enclave_trapped' = enclave_trapped, still_overflow' = still_overflow, still_retained_overflow' = still_retained_overflow, immix_cap_lines' = immix_cap_lines,
    immix_live_lines' = immix_live_lines, immix_avail_lines' = immix_avail_lines, immix_consumed_lines' = immix_consumed_lines, immix_double_claimed' = immix_double_claimed,
  }

  action evacuate_surv_to_mature: bool = all {
    (surv_secs > 0),
    ((mat_secs + 2) <= cap_secs),
    surv_secs' = (surv_secs - 1),
    mat_secs' = (mat_secs + 2),
    cap_secs' = cap_secs, eden_secs' = eden_secs, confirmed_live' = confirmed_live, anchor_live' = anchor_live, idle_backoff' = idle_backoff, zero_gc_active' = zero_gc_active,
    satb_active' = satb_active, global_escaped_arena' = global_escaped_arena, enclave_trapped' = enclave_trapped, still_overflow' = still_overflow, still_retained_overflow' = still_retained_overflow, immix_cap_lines' = immix_cap_lines,
    immix_live_lines' = immix_live_lines, immix_avail_lines' = immix_avail_lines, immix_consumed_lines' = immix_consumed_lines, immix_double_claimed' = immix_double_claimed,
  }

  action major_confirm_drift_step: bool = {
    val next_live = (confirmed_live + 9)
    all {
      (confirmed_live < 145),
      confirmed_live' = next_live,
      idle_backoff' = (if ((((next_live * 10) >= (confirmed_live * 9)) and ((next_live * 10) <= (confirmed_live * 11)))) (if ((idle_backoff < 4)) (idle_backoff + 1) else 4) else 0),
      cap_secs' = cap_secs, mat_secs' = mat_secs, surv_secs' = surv_secs, eden_secs' = eden_secs, anchor_live' = anchor_live, zero_gc_active' = zero_gc_active,
      satb_active' = satb_active, global_escaped_arena' = global_escaped_arena, enclave_trapped' = enclave_trapped, still_overflow' = still_overflow, still_retained_overflow' = still_retained_overflow, immix_cap_lines' = immix_cap_lines,
      immix_live_lines' = immix_live_lines, immix_avail_lines' = immix_avail_lines, immix_consumed_lines' = immix_consumed_lines, immix_double_claimed' = immix_double_claimed,
    }
  }

  action enter_zero_gc_enclave: bool = all {
    not(zero_gc_active),
    zero_gc_active' = true,
    satb_active' = 1,
    cap_secs' = cap_secs, mat_secs' = mat_secs, surv_secs' = surv_secs, eden_secs' = eden_secs, confirmed_live' = confirmed_live, anchor_live' = anchor_live,
    idle_backoff' = idle_backoff, global_escaped_arena' = global_escaped_arena, enclave_trapped' = enclave_trapped, still_overflow' = still_overflow, still_retained_overflow' = still_retained_overflow, immix_cap_lines' = immix_cap_lines,
    immix_live_lines' = immix_live_lines, immix_avail_lines' = immix_avail_lines, immix_consumed_lines' = immix_consumed_lines, immix_double_claimed' = immix_double_claimed,
  }

  action native_set_glo_arena_into_imm_slot: bool = all {
    zero_gc_active,
    enclave_trapped' = true,
    zero_gc_active' = false,
    satb_active' = 0,
    cap_secs' = cap_secs, mat_secs' = mat_secs, surv_secs' = surv_secs, eden_secs' = eden_secs, confirmed_live' = confirmed_live, anchor_live' = anchor_live,
    idle_backoff' = idle_backoff, global_escaped_arena' = global_escaped_arena, still_overflow' = still_overflow, still_retained_overflow' = still_retained_overflow, immix_cap_lines' = immix_cap_lines, immix_live_lines' = immix_live_lines,
    immix_avail_lines' = immix_avail_lines, immix_consumed_lines' = immix_consumed_lines, immix_double_claimed' = immix_double_claimed,
  }

  action major_sweep_frees_still: bool = all {
    not(still_overflow),
    still_overflow' = true,
    still_retained_overflow' = true,
    cap_secs' = cap_secs, mat_secs' = mat_secs, surv_secs' = surv_secs, eden_secs' = eden_secs, confirmed_live' = confirmed_live, anchor_live' = anchor_live,
    idle_backoff' = idle_backoff, zero_gc_active' = zero_gc_active, satb_active' = satb_active, global_escaped_arena' = global_escaped_arena, enclave_trapped' = enclave_trapped, immix_cap_lines' = immix_cap_lines,
    immix_live_lines' = immix_live_lines, immix_avail_lines' = immix_avail_lines, immix_consumed_lines' = immix_consumed_lines, immix_double_claimed' = immix_double_claimed,
  }

  action minor_gc_clean_reset_wb_caches: bool = all {
    still_overflow,
    still_overflow' = false,
    still_retained_overflow' = false,
    cap_secs' = cap_secs, mat_secs' = mat_secs, surv_secs' = surv_secs, eden_secs' = eden_secs, confirmed_live' = confirmed_live, anchor_live' = anchor_live,
    idle_backoff' = idle_backoff, zero_gc_active' = zero_gc_active, satb_active' = satb_active, global_escaped_arena' = global_escaped_arena, enclave_trapped' = enclave_trapped, immix_cap_lines' = immix_cap_lines,
    immix_live_lines' = immix_live_lines, immix_avail_lines' = immix_avail_lines, immix_consumed_lines' = immix_consumed_lines, immix_double_claimed' = immix_double_claimed,
  }

  action immix_claim_hole_line: bool = all {
    (immix_avail_lines > 0),
    immix_avail_lines' = (immix_avail_lines - 1),
    immix_consumed_lines' = (immix_consumed_lines + 1),
    cap_secs' = cap_secs, mat_secs' = mat_secs, surv_secs' = surv_secs, eden_secs' = eden_secs, confirmed_live' = confirmed_live, anchor_live' = anchor_live,
    idle_backoff' = idle_backoff, zero_gc_active' = zero_gc_active, satb_active' = satb_active, global_escaped_arena' = global_escaped_arena, enclave_trapped' = enclave_trapped, still_overflow' = still_overflow,
    still_retained_overflow' = still_retained_overflow, immix_cap_lines' = immix_cap_lines, immix_live_lines' = immix_live_lines, immix_double_claimed' = immix_double_claimed,
  }

  action step = any {
    alloc_eden_within_cap,
    promote_eden_to_surv,
    evacuate_surv_to_mature,
    major_confirm_drift_step,
    enter_zero_gc_enclave,
    native_set_glo_arena_into_imm_slot,
    major_sweep_frees_still,
    minor_gc_clean_reset_wb_caches,
    immix_claim_hole_line,
  }

  val no_reserve_overcommit = not((((mat_secs + (surv_secs + eden_secs)) + (2 * surv_secs)) > cap_secs))
  val no_slow_drift_backoff_arbitrage = not(((idle_backoff > 0) and ((confirmed_live * 10) > (anchor_live * 11))))
  val no_zero_gc_enclave_escape = not(((global_escaped_arena and not(enclave_trapped)) or (zero_gc_active and (satb_active != 1))))
  val no_sticky_still_hints_overflow = not((still_overflow and not(still_retained_overflow)))
  val no_immix_line_conservation_broken = not((((immix_live_lines + (immix_avail_lines + immix_consumed_lines)) != immix_cap_lines) or immix_double_claimed))

  val invAll = all {
    no_reserve_overcommit,
    no_slow_drift_backoff_arbitrage,
    no_zero_gc_enclave_escape,
    no_sticky_still_hints_overflow,
    no_immix_line_conservation_broken,
  }

  run safeGcBusinessLifecycleTest =
    init
      .then(alloc_eden_within_cap)
      .then(promote_eden_to_surv)
      .then(evacuate_surv_to_mature)
      .then(major_confirm_drift_step)
      .then(major_confirm_drift_step)
      .then(enter_zero_gc_enclave)
      .then(native_set_glo_arena_into_imm_slot)
      .then(major_sweep_frees_still)
      .then(minor_gc_clean_reset_wb_caches)
      .then(immix_claim_hole_line)
      .expect(invAll)
}

module neg_native_set_glo_zero_gc_escape {
  var cap_secs: int
  var mat_secs: int
  var surv_secs: int
  var eden_secs: int
  var confirmed_live: int
  var anchor_live: int
  var idle_backoff: int
  var zero_gc_active: bool
  var satb_active: int
  var global_escaped_arena: bool
  var enclave_trapped: bool
  var still_overflow: bool
  var still_retained_overflow: bool
  var immix_cap_lines: int
  var immix_live_lines: int
  var immix_avail_lines: int
  var immix_consumed_lines: int
  var immix_double_claimed: bool

  action init = all {
    cap_secs' = 20,
    mat_secs' = 6,
    surv_secs' = 2,
    eden_secs' = 2,
    confirmed_live' = 100,
    anchor_live' = 100,
    idle_backoff' = 0,
    zero_gc_active' = false,
    satb_active' = 0,
    global_escaped_arena' = false,
    enclave_trapped' = false,
    still_overflow' = false,
    still_retained_overflow' = false,
    immix_cap_lines' = 8,
    immix_live_lines' = 2,
    immix_avail_lines' = 6,
    immix_consumed_lines' = 0,
    immix_double_claimed' = false,
  }

  action alloc_eden_within_cap: bool = all {
    (((mat_secs + (surv_secs + (eden_secs + 1))) + (2 * surv_secs)) <= cap_secs),
    eden_secs' = (eden_secs + 1),
    cap_secs' = cap_secs, mat_secs' = mat_secs, surv_secs' = surv_secs, confirmed_live' = confirmed_live, anchor_live' = anchor_live, idle_backoff' = idle_backoff,
    zero_gc_active' = zero_gc_active, satb_active' = satb_active, global_escaped_arena' = global_escaped_arena, enclave_trapped' = enclave_trapped, still_overflow' = still_overflow, still_retained_overflow' = still_retained_overflow,
    immix_cap_lines' = immix_cap_lines, immix_live_lines' = immix_live_lines, immix_avail_lines' = immix_avail_lines, immix_consumed_lines' = immix_consumed_lines, immix_double_claimed' = immix_double_claimed,
  }

  action promote_eden_to_surv: bool = all {
    (eden_secs > 0),
    (((mat_secs + (surv_secs + eden_secs)) + (2 * (surv_secs + 1))) <= cap_secs),
    eden_secs' = (eden_secs - 1),
    surv_secs' = (surv_secs + 1),
    cap_secs' = cap_secs, mat_secs' = mat_secs, confirmed_live' = confirmed_live, anchor_live' = anchor_live, idle_backoff' = idle_backoff, zero_gc_active' = zero_gc_active,
    satb_active' = satb_active, global_escaped_arena' = global_escaped_arena, enclave_trapped' = enclave_trapped, still_overflow' = still_overflow, still_retained_overflow' = still_retained_overflow, immix_cap_lines' = immix_cap_lines,
    immix_live_lines' = immix_live_lines, immix_avail_lines' = immix_avail_lines, immix_consumed_lines' = immix_consumed_lines, immix_double_claimed' = immix_double_claimed,
  }

  action evacuate_surv_to_mature: bool = all {
    (surv_secs > 0),
    ((mat_secs + 2) <= cap_secs),
    surv_secs' = (surv_secs - 1),
    mat_secs' = (mat_secs + 2),
    cap_secs' = cap_secs, eden_secs' = eden_secs, confirmed_live' = confirmed_live, anchor_live' = anchor_live, idle_backoff' = idle_backoff, zero_gc_active' = zero_gc_active,
    satb_active' = satb_active, global_escaped_arena' = global_escaped_arena, enclave_trapped' = enclave_trapped, still_overflow' = still_overflow, still_retained_overflow' = still_retained_overflow, immix_cap_lines' = immix_cap_lines,
    immix_live_lines' = immix_live_lines, immix_avail_lines' = immix_avail_lines, immix_consumed_lines' = immix_consumed_lines, immix_double_claimed' = immix_double_claimed,
  }

  action major_confirm_drift_step: bool = {
    val next_live = (confirmed_live + 9)
    all {
      (confirmed_live < 145),
      confirmed_live' = next_live,
      anchor_live' = (if ((((next_live * 10) >= (anchor_live * 9)) and ((next_live * 10) <= (anchor_live * 11)))) anchor_live else next_live),
      idle_backoff' = (if ((((next_live * 10) >= (anchor_live * 9)) and ((next_live * 10) <= (anchor_live * 11)))) (if ((idle_backoff < 4)) (idle_backoff + 1) else 4) else 0),
      cap_secs' = cap_secs, mat_secs' = mat_secs, surv_secs' = surv_secs, eden_secs' = eden_secs, zero_gc_active' = zero_gc_active, satb_active' = satb_active,
      global_escaped_arena' = global_escaped_arena, enclave_trapped' = enclave_trapped, still_overflow' = still_overflow, still_retained_overflow' = still_retained_overflow, immix_cap_lines' = immix_cap_lines, immix_live_lines' = immix_live_lines,
      immix_avail_lines' = immix_avail_lines, immix_consumed_lines' = immix_consumed_lines, immix_double_claimed' = immix_double_claimed,
    }
  }

  action enter_zero_gc_enclave: bool = all {
    not(zero_gc_active),
    zero_gc_active' = true,
    satb_active' = 1,
    cap_secs' = cap_secs, mat_secs' = mat_secs, surv_secs' = surv_secs, eden_secs' = eden_secs, confirmed_live' = confirmed_live, anchor_live' = anchor_live,
    idle_backoff' = idle_backoff, global_escaped_arena' = global_escaped_arena, enclave_trapped' = enclave_trapped, still_overflow' = still_overflow, still_retained_overflow' = still_retained_overflow, immix_cap_lines' = immix_cap_lines,
    immix_live_lines' = immix_live_lines, immix_avail_lines' = immix_avail_lines, immix_consumed_lines' = immix_consumed_lines, immix_double_claimed' = immix_double_claimed,
  }

  action native_set_glo_arena_into_imm_slot: bool = all {
    zero_gc_active,
    global_escaped_arena' = true,
    enclave_trapped' = false,
    cap_secs' = cap_secs, mat_secs' = mat_secs, surv_secs' = surv_secs, eden_secs' = eden_secs, confirmed_live' = confirmed_live, anchor_live' = anchor_live,
    idle_backoff' = idle_backoff, zero_gc_active' = zero_gc_active, satb_active' = satb_active, still_overflow' = still_overflow, still_retained_overflow' = still_retained_overflow, immix_cap_lines' = immix_cap_lines,
    immix_live_lines' = immix_live_lines, immix_avail_lines' = immix_avail_lines, immix_consumed_lines' = immix_consumed_lines, immix_double_claimed' = immix_double_claimed,
  }

  action major_sweep_frees_still: bool = all {
    not(still_overflow),
    still_overflow' = true,
    still_retained_overflow' = true,
    cap_secs' = cap_secs, mat_secs' = mat_secs, surv_secs' = surv_secs, eden_secs' = eden_secs, confirmed_live' = confirmed_live, anchor_live' = anchor_live,
    idle_backoff' = idle_backoff, zero_gc_active' = zero_gc_active, satb_active' = satb_active, global_escaped_arena' = global_escaped_arena, enclave_trapped' = enclave_trapped, immix_cap_lines' = immix_cap_lines,
    immix_live_lines' = immix_live_lines, immix_avail_lines' = immix_avail_lines, immix_consumed_lines' = immix_consumed_lines, immix_double_claimed' = immix_double_claimed,
  }

  action minor_gc_clean_reset_wb_caches: bool = all {
    still_overflow,
    still_overflow' = false,
    still_retained_overflow' = false,
    cap_secs' = cap_secs, mat_secs' = mat_secs, surv_secs' = surv_secs, eden_secs' = eden_secs, confirmed_live' = confirmed_live, anchor_live' = anchor_live,
    idle_backoff' = idle_backoff, zero_gc_active' = zero_gc_active, satb_active' = satb_active, global_escaped_arena' = global_escaped_arena, enclave_trapped' = enclave_trapped, immix_cap_lines' = immix_cap_lines,
    immix_live_lines' = immix_live_lines, immix_avail_lines' = immix_avail_lines, immix_consumed_lines' = immix_consumed_lines, immix_double_claimed' = immix_double_claimed,
  }

  action immix_claim_hole_line: bool = all {
    (immix_avail_lines > 0),
    immix_avail_lines' = (immix_avail_lines - 1),
    immix_consumed_lines' = (immix_consumed_lines + 1),
    cap_secs' = cap_secs, mat_secs' = mat_secs, surv_secs' = surv_secs, eden_secs' = eden_secs, confirmed_live' = confirmed_live, anchor_live' = anchor_live,
    idle_backoff' = idle_backoff, zero_gc_active' = zero_gc_active, satb_active' = satb_active, global_escaped_arena' = global_escaped_arena, enclave_trapped' = enclave_trapped, still_overflow' = still_overflow,
    still_retained_overflow' = still_retained_overflow, immix_cap_lines' = immix_cap_lines, immix_live_lines' = immix_live_lines, immix_double_claimed' = immix_double_claimed,
  }

  action step = any {
    alloc_eden_within_cap,
    promote_eden_to_surv,
    evacuate_surv_to_mature,
    major_confirm_drift_step,
    enter_zero_gc_enclave,
    native_set_glo_arena_into_imm_slot,
    major_sweep_frees_still,
    minor_gc_clean_reset_wb_caches,
    immix_claim_hole_line,
  }

  val no_reserve_overcommit = not((((mat_secs + (surv_secs + eden_secs)) + (2 * surv_secs)) > cap_secs))
  val no_slow_drift_backoff_arbitrage = not(((idle_backoff > 0) and ((confirmed_live * 10) > (anchor_live * 11))))
  val no_zero_gc_enclave_escape = not(((global_escaped_arena and not(enclave_trapped)) or (zero_gc_active and (satb_active != 1))))
  val no_sticky_still_hints_overflow = not((still_overflow and not(still_retained_overflow)))
  val no_immix_line_conservation_broken = not((((immix_live_lines + (immix_avail_lines + immix_consumed_lines)) != immix_cap_lines) or immix_double_claimed))

  val invAll = all {
    no_reserve_overcommit,
    no_slow_drift_backoff_arbitrage,
    no_zero_gc_enclave_escape,
    no_sticky_still_hints_overflow,
    no_immix_line_conservation_broken,
  }

  run safeGcBusinessLifecycleTest =
    init
      .then(alloc_eden_within_cap)
      .then(promote_eden_to_surv)
      .then(evacuate_surv_to_mature)
      .then(major_confirm_drift_step)
      .then(major_confirm_drift_step)
      .then(enter_zero_gc_enclave)
      .then(native_set_glo_arena_into_imm_slot)
      .then(major_sweep_frees_still)
      .then(minor_gc_clean_reset_wb_caches)
      .then(immix_claim_hole_line)
      .expect(invAll)
}

module neg_sticky_still_hints_overflow {
  var cap_secs: int
  var mat_secs: int
  var surv_secs: int
  var eden_secs: int
  var confirmed_live: int
  var anchor_live: int
  var idle_backoff: int
  var zero_gc_active: bool
  var satb_active: int
  var global_escaped_arena: bool
  var enclave_trapped: bool
  var still_overflow: bool
  var still_retained_overflow: bool
  var immix_cap_lines: int
  var immix_live_lines: int
  var immix_avail_lines: int
  var immix_consumed_lines: int
  var immix_double_claimed: bool

  action init = all {
    cap_secs' = 20,
    mat_secs' = 6,
    surv_secs' = 2,
    eden_secs' = 2,
    confirmed_live' = 100,
    anchor_live' = 100,
    idle_backoff' = 0,
    zero_gc_active' = false,
    satb_active' = 0,
    global_escaped_arena' = false,
    enclave_trapped' = false,
    still_overflow' = false,
    still_retained_overflow' = false,
    immix_cap_lines' = 8,
    immix_live_lines' = 2,
    immix_avail_lines' = 6,
    immix_consumed_lines' = 0,
    immix_double_claimed' = false,
  }

  action alloc_eden_within_cap: bool = all {
    (((mat_secs + (surv_secs + (eden_secs + 1))) + (2 * surv_secs)) <= cap_secs),
    eden_secs' = (eden_secs + 1),
    cap_secs' = cap_secs, mat_secs' = mat_secs, surv_secs' = surv_secs, confirmed_live' = confirmed_live, anchor_live' = anchor_live, idle_backoff' = idle_backoff,
    zero_gc_active' = zero_gc_active, satb_active' = satb_active, global_escaped_arena' = global_escaped_arena, enclave_trapped' = enclave_trapped, still_overflow' = still_overflow, still_retained_overflow' = still_retained_overflow,
    immix_cap_lines' = immix_cap_lines, immix_live_lines' = immix_live_lines, immix_avail_lines' = immix_avail_lines, immix_consumed_lines' = immix_consumed_lines, immix_double_claimed' = immix_double_claimed,
  }

  action promote_eden_to_surv: bool = all {
    (eden_secs > 0),
    (((mat_secs + (surv_secs + eden_secs)) + (2 * (surv_secs + 1))) <= cap_secs),
    eden_secs' = (eden_secs - 1),
    surv_secs' = (surv_secs + 1),
    cap_secs' = cap_secs, mat_secs' = mat_secs, confirmed_live' = confirmed_live, anchor_live' = anchor_live, idle_backoff' = idle_backoff, zero_gc_active' = zero_gc_active,
    satb_active' = satb_active, global_escaped_arena' = global_escaped_arena, enclave_trapped' = enclave_trapped, still_overflow' = still_overflow, still_retained_overflow' = still_retained_overflow, immix_cap_lines' = immix_cap_lines,
    immix_live_lines' = immix_live_lines, immix_avail_lines' = immix_avail_lines, immix_consumed_lines' = immix_consumed_lines, immix_double_claimed' = immix_double_claimed,
  }

  action evacuate_surv_to_mature: bool = all {
    (surv_secs > 0),
    ((mat_secs + 2) <= cap_secs),
    surv_secs' = (surv_secs - 1),
    mat_secs' = (mat_secs + 2),
    cap_secs' = cap_secs, eden_secs' = eden_secs, confirmed_live' = confirmed_live, anchor_live' = anchor_live, idle_backoff' = idle_backoff, zero_gc_active' = zero_gc_active,
    satb_active' = satb_active, global_escaped_arena' = global_escaped_arena, enclave_trapped' = enclave_trapped, still_overflow' = still_overflow, still_retained_overflow' = still_retained_overflow, immix_cap_lines' = immix_cap_lines,
    immix_live_lines' = immix_live_lines, immix_avail_lines' = immix_avail_lines, immix_consumed_lines' = immix_consumed_lines, immix_double_claimed' = immix_double_claimed,
  }

  action major_confirm_drift_step: bool = {
    val next_live = (confirmed_live + 9)
    all {
      (confirmed_live < 145),
      confirmed_live' = next_live,
      anchor_live' = (if ((((next_live * 10) >= (anchor_live * 9)) and ((next_live * 10) <= (anchor_live * 11)))) anchor_live else next_live),
      idle_backoff' = (if ((((next_live * 10) >= (anchor_live * 9)) and ((next_live * 10) <= (anchor_live * 11)))) (if ((idle_backoff < 4)) (idle_backoff + 1) else 4) else 0),
      cap_secs' = cap_secs, mat_secs' = mat_secs, surv_secs' = surv_secs, eden_secs' = eden_secs, zero_gc_active' = zero_gc_active, satb_active' = satb_active,
      global_escaped_arena' = global_escaped_arena, enclave_trapped' = enclave_trapped, still_overflow' = still_overflow, still_retained_overflow' = still_retained_overflow, immix_cap_lines' = immix_cap_lines, immix_live_lines' = immix_live_lines,
      immix_avail_lines' = immix_avail_lines, immix_consumed_lines' = immix_consumed_lines, immix_double_claimed' = immix_double_claimed,
    }
  }

  action enter_zero_gc_enclave: bool = all {
    not(zero_gc_active),
    zero_gc_active' = true,
    satb_active' = 1,
    cap_secs' = cap_secs, mat_secs' = mat_secs, surv_secs' = surv_secs, eden_secs' = eden_secs, confirmed_live' = confirmed_live, anchor_live' = anchor_live,
    idle_backoff' = idle_backoff, global_escaped_arena' = global_escaped_arena, enclave_trapped' = enclave_trapped, still_overflow' = still_overflow, still_retained_overflow' = still_retained_overflow, immix_cap_lines' = immix_cap_lines,
    immix_live_lines' = immix_live_lines, immix_avail_lines' = immix_avail_lines, immix_consumed_lines' = immix_consumed_lines, immix_double_claimed' = immix_double_claimed,
  }

  action native_set_glo_arena_into_imm_slot: bool = all {
    zero_gc_active,
    enclave_trapped' = true,
    zero_gc_active' = false,
    satb_active' = 0,
    cap_secs' = cap_secs, mat_secs' = mat_secs, surv_secs' = surv_secs, eden_secs' = eden_secs, confirmed_live' = confirmed_live, anchor_live' = anchor_live,
    idle_backoff' = idle_backoff, global_escaped_arena' = global_escaped_arena, still_overflow' = still_overflow, still_retained_overflow' = still_retained_overflow, immix_cap_lines' = immix_cap_lines, immix_live_lines' = immix_live_lines,
    immix_avail_lines' = immix_avail_lines, immix_consumed_lines' = immix_consumed_lines, immix_double_claimed' = immix_double_claimed,
  }

  action major_sweep_frees_still: bool = all {
    not(still_overflow),
    still_overflow' = true,
    still_retained_overflow' = true,
    cap_secs' = cap_secs, mat_secs' = mat_secs, surv_secs' = surv_secs, eden_secs' = eden_secs, confirmed_live' = confirmed_live, anchor_live' = anchor_live,
    idle_backoff' = idle_backoff, zero_gc_active' = zero_gc_active, satb_active' = satb_active, global_escaped_arena' = global_escaped_arena, enclave_trapped' = enclave_trapped, immix_cap_lines' = immix_cap_lines,
    immix_live_lines' = immix_live_lines, immix_avail_lines' = immix_avail_lines, immix_consumed_lines' = immix_consumed_lines, immix_double_claimed' = immix_double_claimed,
  }

  action minor_gc_clean_reset_wb_caches: bool = all {
    still_overflow,
    still_overflow' = (still_overflow or false),
    still_retained_overflow' = false,
    cap_secs' = cap_secs, mat_secs' = mat_secs, surv_secs' = surv_secs, eden_secs' = eden_secs, confirmed_live' = confirmed_live, anchor_live' = anchor_live,
    idle_backoff' = idle_backoff, zero_gc_active' = zero_gc_active, satb_active' = satb_active, global_escaped_arena' = global_escaped_arena, enclave_trapped' = enclave_trapped, immix_cap_lines' = immix_cap_lines,
    immix_live_lines' = immix_live_lines, immix_avail_lines' = immix_avail_lines, immix_consumed_lines' = immix_consumed_lines, immix_double_claimed' = immix_double_claimed,
  }

  action immix_claim_hole_line: bool = all {
    (immix_avail_lines > 0),
    immix_avail_lines' = (immix_avail_lines - 1),
    immix_consumed_lines' = (immix_consumed_lines + 1),
    cap_secs' = cap_secs, mat_secs' = mat_secs, surv_secs' = surv_secs, eden_secs' = eden_secs, confirmed_live' = confirmed_live, anchor_live' = anchor_live,
    idle_backoff' = idle_backoff, zero_gc_active' = zero_gc_active, satb_active' = satb_active, global_escaped_arena' = global_escaped_arena, enclave_trapped' = enclave_trapped, still_overflow' = still_overflow,
    still_retained_overflow' = still_retained_overflow, immix_cap_lines' = immix_cap_lines, immix_live_lines' = immix_live_lines, immix_double_claimed' = immix_double_claimed,
  }

  action step = any {
    alloc_eden_within_cap,
    promote_eden_to_surv,
    evacuate_surv_to_mature,
    major_confirm_drift_step,
    enter_zero_gc_enclave,
    native_set_glo_arena_into_imm_slot,
    major_sweep_frees_still,
    minor_gc_clean_reset_wb_caches,
    immix_claim_hole_line,
  }

  val no_reserve_overcommit = not((((mat_secs + (surv_secs + eden_secs)) + (2 * surv_secs)) > cap_secs))
  val no_slow_drift_backoff_arbitrage = not(((idle_backoff > 0) and ((confirmed_live * 10) > (anchor_live * 11))))
  val no_zero_gc_enclave_escape = not(((global_escaped_arena and not(enclave_trapped)) or (zero_gc_active and (satb_active != 1))))
  val no_sticky_still_hints_overflow = not((still_overflow and not(still_retained_overflow)))
  val no_immix_line_conservation_broken = not((((immix_live_lines + (immix_avail_lines + immix_consumed_lines)) != immix_cap_lines) or immix_double_claimed))

  val invAll = all {
    no_reserve_overcommit,
    no_slow_drift_backoff_arbitrage,
    no_zero_gc_enclave_escape,
    no_sticky_still_hints_overflow,
    no_immix_line_conservation_broken,
  }

  run safeGcBusinessLifecycleTest =
    init
      .then(alloc_eden_within_cap)
      .then(promote_eden_to_surv)
      .then(evacuate_surv_to_mature)
      .then(major_confirm_drift_step)
      .then(major_confirm_drift_step)
      .then(enter_zero_gc_enclave)
      .then(native_set_glo_arena_into_imm_slot)
      .then(major_sweep_frees_still)
      .then(minor_gc_clean_reset_wb_caches)
      .then(immix_claim_hole_line)
      .expect(invAll)
}

module neg_immix_double_claim_hole {
  var cap_secs: int
  var mat_secs: int
  var surv_secs: int
  var eden_secs: int
  var confirmed_live: int
  var anchor_live: int
  var idle_backoff: int
  var zero_gc_active: bool
  var satb_active: int
  var global_escaped_arena: bool
  var enclave_trapped: bool
  var still_overflow: bool
  var still_retained_overflow: bool
  var immix_cap_lines: int
  var immix_live_lines: int
  var immix_avail_lines: int
  var immix_consumed_lines: int
  var immix_double_claimed: bool

  action init = all {
    cap_secs' = 20,
    mat_secs' = 6,
    surv_secs' = 2,
    eden_secs' = 2,
    confirmed_live' = 100,
    anchor_live' = 100,
    idle_backoff' = 0,
    zero_gc_active' = false,
    satb_active' = 0,
    global_escaped_arena' = false,
    enclave_trapped' = false,
    still_overflow' = false,
    still_retained_overflow' = false,
    immix_cap_lines' = 8,
    immix_live_lines' = 2,
    immix_avail_lines' = 6,
    immix_consumed_lines' = 0,
    immix_double_claimed' = false,
  }

  action alloc_eden_within_cap: bool = all {
    (((mat_secs + (surv_secs + (eden_secs + 1))) + (2 * surv_secs)) <= cap_secs),
    eden_secs' = (eden_secs + 1),
    cap_secs' = cap_secs, mat_secs' = mat_secs, surv_secs' = surv_secs, confirmed_live' = confirmed_live, anchor_live' = anchor_live, idle_backoff' = idle_backoff,
    zero_gc_active' = zero_gc_active, satb_active' = satb_active, global_escaped_arena' = global_escaped_arena, enclave_trapped' = enclave_trapped, still_overflow' = still_overflow, still_retained_overflow' = still_retained_overflow,
    immix_cap_lines' = immix_cap_lines, immix_live_lines' = immix_live_lines, immix_avail_lines' = immix_avail_lines, immix_consumed_lines' = immix_consumed_lines, immix_double_claimed' = immix_double_claimed,
  }

  action promote_eden_to_surv: bool = all {
    (eden_secs > 0),
    (((mat_secs + (surv_secs + eden_secs)) + (2 * (surv_secs + 1))) <= cap_secs),
    eden_secs' = (eden_secs - 1),
    surv_secs' = (surv_secs + 1),
    cap_secs' = cap_secs, mat_secs' = mat_secs, confirmed_live' = confirmed_live, anchor_live' = anchor_live, idle_backoff' = idle_backoff, zero_gc_active' = zero_gc_active,
    satb_active' = satb_active, global_escaped_arena' = global_escaped_arena, enclave_trapped' = enclave_trapped, still_overflow' = still_overflow, still_retained_overflow' = still_retained_overflow, immix_cap_lines' = immix_cap_lines,
    immix_live_lines' = immix_live_lines, immix_avail_lines' = immix_avail_lines, immix_consumed_lines' = immix_consumed_lines, immix_double_claimed' = immix_double_claimed,
  }

  action evacuate_surv_to_mature: bool = all {
    (surv_secs > 0),
    ((mat_secs + 2) <= cap_secs),
    surv_secs' = (surv_secs - 1),
    mat_secs' = (mat_secs + 2),
    cap_secs' = cap_secs, eden_secs' = eden_secs, confirmed_live' = confirmed_live, anchor_live' = anchor_live, idle_backoff' = idle_backoff, zero_gc_active' = zero_gc_active,
    satb_active' = satb_active, global_escaped_arena' = global_escaped_arena, enclave_trapped' = enclave_trapped, still_overflow' = still_overflow, still_retained_overflow' = still_retained_overflow, immix_cap_lines' = immix_cap_lines,
    immix_live_lines' = immix_live_lines, immix_avail_lines' = immix_avail_lines, immix_consumed_lines' = immix_consumed_lines, immix_double_claimed' = immix_double_claimed,
  }

  action major_confirm_drift_step: bool = {
    val next_live = (confirmed_live + 9)
    all {
      (confirmed_live < 145),
      confirmed_live' = next_live,
      anchor_live' = (if ((((next_live * 10) >= (anchor_live * 9)) and ((next_live * 10) <= (anchor_live * 11)))) anchor_live else next_live),
      idle_backoff' = (if ((((next_live * 10) >= (anchor_live * 9)) and ((next_live * 10) <= (anchor_live * 11)))) (if ((idle_backoff < 4)) (idle_backoff + 1) else 4) else 0),
      cap_secs' = cap_secs, mat_secs' = mat_secs, surv_secs' = surv_secs, eden_secs' = eden_secs, zero_gc_active' = zero_gc_active, satb_active' = satb_active,
      global_escaped_arena' = global_escaped_arena, enclave_trapped' = enclave_trapped, still_overflow' = still_overflow, still_retained_overflow' = still_retained_overflow, immix_cap_lines' = immix_cap_lines, immix_live_lines' = immix_live_lines,
      immix_avail_lines' = immix_avail_lines, immix_consumed_lines' = immix_consumed_lines, immix_double_claimed' = immix_double_claimed,
    }
  }

  action enter_zero_gc_enclave: bool = all {
    not(zero_gc_active),
    zero_gc_active' = true,
    satb_active' = 1,
    cap_secs' = cap_secs, mat_secs' = mat_secs, surv_secs' = surv_secs, eden_secs' = eden_secs, confirmed_live' = confirmed_live, anchor_live' = anchor_live,
    idle_backoff' = idle_backoff, global_escaped_arena' = global_escaped_arena, enclave_trapped' = enclave_trapped, still_overflow' = still_overflow, still_retained_overflow' = still_retained_overflow, immix_cap_lines' = immix_cap_lines,
    immix_live_lines' = immix_live_lines, immix_avail_lines' = immix_avail_lines, immix_consumed_lines' = immix_consumed_lines, immix_double_claimed' = immix_double_claimed,
  }

  action native_set_glo_arena_into_imm_slot: bool = all {
    zero_gc_active,
    enclave_trapped' = true,
    zero_gc_active' = false,
    satb_active' = 0,
    cap_secs' = cap_secs, mat_secs' = mat_secs, surv_secs' = surv_secs, eden_secs' = eden_secs, confirmed_live' = confirmed_live, anchor_live' = anchor_live,
    idle_backoff' = idle_backoff, global_escaped_arena' = global_escaped_arena, still_overflow' = still_overflow, still_retained_overflow' = still_retained_overflow, immix_cap_lines' = immix_cap_lines, immix_live_lines' = immix_live_lines,
    immix_avail_lines' = immix_avail_lines, immix_consumed_lines' = immix_consumed_lines, immix_double_claimed' = immix_double_claimed,
  }

  action major_sweep_frees_still: bool = all {
    not(still_overflow),
    still_overflow' = true,
    still_retained_overflow' = true,
    cap_secs' = cap_secs, mat_secs' = mat_secs, surv_secs' = surv_secs, eden_secs' = eden_secs, confirmed_live' = confirmed_live, anchor_live' = anchor_live,
    idle_backoff' = idle_backoff, zero_gc_active' = zero_gc_active, satb_active' = satb_active, global_escaped_arena' = global_escaped_arena, enclave_trapped' = enclave_trapped, immix_cap_lines' = immix_cap_lines,
    immix_live_lines' = immix_live_lines, immix_avail_lines' = immix_avail_lines, immix_consumed_lines' = immix_consumed_lines, immix_double_claimed' = immix_double_claimed,
  }

  action minor_gc_clean_reset_wb_caches: bool = all {
    still_overflow,
    still_overflow' = false,
    still_retained_overflow' = false,
    cap_secs' = cap_secs, mat_secs' = mat_secs, surv_secs' = surv_secs, eden_secs' = eden_secs, confirmed_live' = confirmed_live, anchor_live' = anchor_live,
    idle_backoff' = idle_backoff, zero_gc_active' = zero_gc_active, satb_active' = satb_active, global_escaped_arena' = global_escaped_arena, enclave_trapped' = enclave_trapped, immix_cap_lines' = immix_cap_lines,
    immix_live_lines' = immix_live_lines, immix_avail_lines' = immix_avail_lines, immix_consumed_lines' = immix_consumed_lines, immix_double_claimed' = immix_double_claimed,
  }

  action immix_claim_hole_line: bool = all {
    (immix_avail_lines > 0),
    immix_consumed_lines' = (immix_consumed_lines + 1),
    immix_double_claimed' = true,
    cap_secs' = cap_secs, mat_secs' = mat_secs, surv_secs' = surv_secs, eden_secs' = eden_secs, confirmed_live' = confirmed_live, anchor_live' = anchor_live,
    idle_backoff' = idle_backoff, zero_gc_active' = zero_gc_active, satb_active' = satb_active, global_escaped_arena' = global_escaped_arena, enclave_trapped' = enclave_trapped, still_overflow' = still_overflow,
    still_retained_overflow' = still_retained_overflow, immix_cap_lines' = immix_cap_lines, immix_live_lines' = immix_live_lines, immix_avail_lines' = immix_avail_lines,
  }

  action step = any {
    alloc_eden_within_cap,
    promote_eden_to_surv,
    evacuate_surv_to_mature,
    major_confirm_drift_step,
    enter_zero_gc_enclave,
    native_set_glo_arena_into_imm_slot,
    major_sweep_frees_still,
    minor_gc_clean_reset_wb_caches,
    immix_claim_hole_line,
  }

  val no_reserve_overcommit = not((((mat_secs + (surv_secs + eden_secs)) + (2 * surv_secs)) > cap_secs))
  val no_slow_drift_backoff_arbitrage = not(((idle_backoff > 0) and ((confirmed_live * 10) > (anchor_live * 11))))
  val no_zero_gc_enclave_escape = not(((global_escaped_arena and not(enclave_trapped)) or (zero_gc_active and (satb_active != 1))))
  val no_sticky_still_hints_overflow = not((still_overflow and not(still_retained_overflow)))
  val no_immix_line_conservation_broken = not((((immix_live_lines + (immix_avail_lines + immix_consumed_lines)) != immix_cap_lines) or immix_double_claimed))

  val invAll = all {
    no_reserve_overcommit,
    no_slow_drift_backoff_arbitrage,
    no_zero_gc_enclave_escape,
    no_sticky_still_hints_overflow,
    no_immix_line_conservation_broken,
  }

  run safeGcBusinessLifecycleTest =
    init
      .then(alloc_eden_within_cap)
      .then(promote_eden_to_surv)
      .then(evacuate_surv_to_mature)
      .then(major_confirm_drift_step)
      .then(major_confirm_drift_step)
      .then(enter_zero_gc_enclave)
      .then(native_set_glo_arena_into_imm_slot)
      .then(major_sweep_frees_still)
      .then(minor_gc_clean_reset_wb_caches)
      .then(immix_claim_hole_line)
      .expect(invAll)
}
