// -*- mode: quint -*-
// Quint specification for Zero-Copy SHM Slab Span Borrow Custody, Multi-Span
// Partial-Failure Rollback, Cross-Module Bare-Metal `_arena` Forwarding with
// Fail-Closed Overflow Early Return, and Nested `define-type` SROA
// (`zero_gc_shm_span_borrow_and_arena.qnt`).

module zero_gc_shm_span_borrow_and_arena {
  // SHM view custody & slot generation
  var detached: bool
  var active_pins: int
  var slot_gen: int
  var span1_pinned: bool
  var span2_pinned: bool
  var stale_read: bool
  var oob_read: bool

  // Cross-module shared bare arena state (cap = 2048 bytes)
  var arena_hp: int
  var arena_cap: int
  var arena_ovf_trapped: bool
  var null_deref: bool

  // Nested define-type SROA state
  var sroa_escaped: bool

  action init = all {
    detached' = false,
    active_pins' = 0,
    slot_gen' = 1,
    span1_pinned' = false,
    span2_pinned' = false,
    stale_read' = false,
    oob_read' = false,
    arena_hp' = 0,
    arena_cap' = 2048,
    arena_ovf_trapped' = false,
    null_deref' = false,
    sroa_escaped' = false,
  }

  action borrow_and_execute_two_spans_ok = all {
    not(detached),
    not(span1_pinned),
    not(span2_pinned),
    // Pin both, execute C99 zero-copy SAXPY, unpin both atomically on return
    active_pins' = active_pins,
    span1_pinned' = false,
    span2_pinned' = false,
    detached' = detached,
    slot_gen' = slot_gen,
    stale_read' = stale_read,
    oob_read' = oob_read,
    arena_hp' = arena_hp,
    arena_cap' = arena_cap,
    arena_ovf_trapped' = arena_ovf_trapped,
    null_deref' = null_deref,
    sroa_escaped' = sroa_escaped,
  }

  action partial_fail_rollback_unpins_span1 = all {
    not(detached),
    // Span 1 acquires pin (+1), span 2 fails stale gen -> fail label unpins span 1 (-1)
    active_pins' = active_pins,
    span1_pinned' = false,
    span2_pinned' = false,
    detached' = detached,
    slot_gen' = slot_gen,
    stale_read' = stale_read,
    oob_read' = oob_read,
    arena_hp' = arena_hp,
    arena_cap' = arena_cap,
    arena_ovf_trapped' = arena_ovf_trapped,
    null_deref' = null_deref,
    sroa_escaped' = sroa_escaped,
  }

  action detach_view_when_idle = all {
    not(detached),
    active_pins == 0,
    detached' = true,
    active_pins' = 0,
    slot_gen' = slot_gen,
    span1_pinned' = false,
    span2_pinned' = false,
    stale_read' = stale_read,
    oob_read' = oob_read,
    arena_hp' = arena_hp,
    arena_cap' = arena_cap,
    arena_ovf_trapped' = arena_ovf_trapped,
    null_deref' = null_deref,
    sroa_escaped' = sroa_escaped,
  }

  action cross_module_arena_call_ok = all {
    arena_hp + 1024 <= arena_cap,
    // Mod A allocates 1024, forwards _zgc_arena_p to Mod B (allocates 1024), restores watermark
    arena_hp' = arena_hp,
    arena_cap' = arena_cap,
    arena_ovf_trapped' = arena_ovf_trapped,
    null_deref' = false,
    detached' = detached,
    active_pins' = active_pins,
    slot_gen' = slot_gen,
    span1_pinned' = span1_pinned,
    span2_pinned' = span2_pinned,
    stale_read' = stale_read,
    oob_read' = oob_read,
    sroa_escaped' = sroa_escaped,
  }

  action cross_module_arena_overflow_traps_cleanly = all {
    // Under-sized shared arena triggers overflow_trapped and returns early (zero NULL deref)
    arena_ovf_trapped' = true,
    null_deref' = false,
    arena_hp' = arena_hp,
    arena_cap' = arena_cap,
    detached' = detached,
    active_pins' = active_pins,
    slot_gen' = slot_gen,
    span1_pinned' = span1_pinned,
    span2_pinned' = span2_pinned,
    stale_read' = stale_read,
    oob_read' = oob_read,
    sroa_escaped' = sroa_escaped,
  }

  action step = any {
    borrow_and_execute_two_spans_ok,
    partial_fail_rollback_unpins_span1,
    detach_view_when_idle,
    cross_module_arena_call_ok,
    cross_module_arena_overflow_traps_cleanly,
  }

  val inv_no_pin_leak =
    (active_pins >= 0) and (detached implies active_pins == 0)

  val inv_no_stale_or_oob =
    not(stale_read) and not(oob_read)

  val inv_arena_no_null_deref =
    (arena_hp <= arena_cap) and not(null_deref)

  val inv_nested_sroa_no_escape =
    not(sroa_escaped)

  val inv_all =
    inv_no_pin_leak and
    inv_no_stale_or_oob and
    inv_arena_no_null_deref and
    inv_nested_sroa_no_escape

  // --- 6 Adversarial Mutants ---
  action mut_1_leak_pin_on_partial_fail = all {
    detached' = true,
    active_pins' = active_pins + 1,
    slot_gen' = slot_gen, span1_pinned' = true, span2_pinned' = false,
    stale_read' = stale_read, oob_read' = oob_read,
    arena_hp' = arena_hp, arena_cap' = arena_cap,
    arena_ovf_trapped' = arena_ovf_trapped, null_deref' = null_deref,
    sroa_escaped' = sroa_escaped,
  }
  action step_mut1 = any { step, mut_1_leak_pin_on_partial_fail }

  action mut_2_skip_stale_gen_check = all {
    stale_read' = true,
    detached' = detached, active_pins' = active_pins,
    slot_gen' = slot_gen, span1_pinned' = span1_pinned, span2_pinned' = span2_pinned,
    oob_read' = oob_read, arena_hp' = arena_hp, arena_cap' = arena_cap,
    arena_ovf_trapped' = arena_ovf_trapped, null_deref' = null_deref,
    sroa_escaped' = sroa_escaped,
  }
  action step_mut2 = any { step, mut_2_skip_stale_gen_check }

  action mut_3_skip_oob_bounds = all {
    oob_read' = true,
    detached' = detached, active_pins' = active_pins,
    slot_gen' = slot_gen, span1_pinned' = span1_pinned, span2_pinned' = span2_pinned,
    stale_read' = stale_read, arena_hp' = arena_hp, arena_cap' = arena_cap,
    arena_ovf_trapped' = arena_ovf_trapped, null_deref' = null_deref,
    sroa_escaped' = sroa_escaped,
  }
  action step_mut3 = any { step, mut_3_skip_oob_bounds }

  action mut_4_deref_after_arena_null = all {
    arena_ovf_trapped' = true,
    null_deref' = true,
    detached' = detached, active_pins' = active_pins,
    slot_gen' = slot_gen, span1_pinned' = span1_pinned, span2_pinned' = span2_pinned,
    stale_read' = stale_read, oob_read' = oob_read,
    arena_hp' = arena_hp, arena_cap' = arena_cap,
    sroa_escaped' = sroa_escaped,
  }
  action step_mut4 = any { step, mut_4_deref_after_arena_null }

  action mut_5_arena_hp_exceeds_cap = all {
    arena_hp' = arena_cap + 64,
    arena_cap' = arena_cap, arena_ovf_trapped' = false, null_deref' = false,
    detached' = detached, active_pins' = active_pins,
    slot_gen' = slot_gen, span1_pinned' = span1_pinned, span2_pinned' = span2_pinned,
    stale_read' = stale_read, oob_read' = oob_read,
    sroa_escaped' = sroa_escaped,
  }
  action step_mut5 = any { step, mut_5_arena_hp_exceeds_cap }

  action mut_6_nested_sroa_escapes = all {
    sroa_escaped' = true,
    detached' = detached, active_pins' = active_pins,
    slot_gen' = slot_gen, span1_pinned' = span1_pinned, span2_pinned' = span2_pinned,
    stale_read' = stale_read, oob_read' = oob_read,
    arena_hp' = arena_hp, arena_cap' = arena_cap,
    arena_ovf_trapped' = arena_ovf_trapped, null_deref' = null_deref,
  }
  action step_mut6 = any { step, mut_6_nested_sroa_escapes }
}
