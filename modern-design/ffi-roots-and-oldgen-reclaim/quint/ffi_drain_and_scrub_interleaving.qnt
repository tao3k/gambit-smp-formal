// Multi-actor concurrent interleaving model for FFI Owner-Drain Custody
// (2 FFI workers + 1 Drain controller + 1 STW-GC coordinator racing on borrow
// counts, drain state, and raw-F64 register scrubbing before GC safepoints).
// Unbounded partition/alignment laws live in `lean/OldGenPartitionAndReclaimLaws.lean`.

module ffi_drain_and_scrub_interleaving {
  var phase: int          // 0=active, 1=draining, 2=closed
  var w1_borrowed: bool
  var w2_borrowed: bool
  var w1_raw_f64: bool
  var w2_raw_f64: bool
  var gc_active: bool

  action init = all {
    phase' = 0,
    w1_borrowed' = false,
    w2_borrowed' = false,
    w1_raw_f64' = false,
    w2_raw_f64' = false,
    gc_active' = false,
  }

  action w1_enter_ffi = all {
    phase == 0,
    not(gc_active),
    not(w1_borrowed),
    w1_borrowed' = true,
    w1_raw_f64' = true,
    w2_borrowed' = w2_borrowed,
    w2_raw_f64' = w2_raw_f64,
    phase' = phase,
    gc_active' = gc_active,
  }

  action w1_scrub_f64 = all {
    w1_raw_f64,
    not(gc_active),
    w1_raw_f64' = false,
    w1_borrowed' = w1_borrowed,
    w2_borrowed' = w2_borrowed,
    w2_raw_f64' = w2_raw_f64,
    phase' = phase,
    gc_active' = gc_active,
  }

  action w1_exit_ffi = all {
    w1_borrowed,
    not(w1_raw_f64),
    w1_borrowed' = false,
    w1_raw_f64' = w1_raw_f64,
    w2_borrowed' = w2_borrowed,
    w2_raw_f64' = w2_raw_f64,
    phase' = phase,
    gc_active' = gc_active,
  }

  action w2_enter_ffi = all {
    phase == 0,
    not(gc_active),
    not(w2_borrowed),
    w2_borrowed' = true,
    w2_raw_f64' = true,
    w1_borrowed' = w1_borrowed,
    w1_raw_f64' = w1_raw_f64,
    phase' = phase,
    gc_active' = gc_active,
  }

  action w2_scrub_f64 = all {
    w2_raw_f64,
    not(gc_active),
    w2_raw_f64' = false,
    w2_borrowed' = w2_borrowed,
    w1_borrowed' = w1_borrowed,
    w1_raw_f64' = w1_raw_f64,
    phase' = phase,
    gc_active' = gc_active,
  }

  action w2_exit_ffi = all {
    w2_borrowed,
    not(w2_raw_f64),
    w2_borrowed' = false,
    w2_raw_f64' = w2_raw_f64,
    w1_borrowed' = w1_borrowed,
    w1_raw_f64' = w1_raw_f64,
    phase' = phase,
    gc_active' = gc_active,
  }

  action controller_begin_drain = all {
    phase == 0,
    not(gc_active),
    phase' = 1,
    w1_borrowed' = w1_borrowed,
    w2_borrowed' = w2_borrowed,
    w1_raw_f64' = w1_raw_f64,
    w2_raw_f64' = w2_raw_f64,
    gc_active' = gc_active,
  }

  action controller_finish_drain = all {
    phase == 1,
    not(w1_borrowed),
    not(w2_borrowed),
    phase' = 2,
    w1_borrowed' = w1_borrowed,
    w2_borrowed' = w2_borrowed,
    w1_raw_f64' = w1_raw_f64,
    w2_raw_f64' = w2_raw_f64,
    gc_active' = gc_active,
  }

  action gc_enter_safepoint = all {
    phase == 0,
    not(gc_active),
    not(w1_raw_f64),
    not(w2_raw_f64),
    gc_active' = true,
    phase' = phase,
    w1_borrowed' = w1_borrowed,
    w2_borrowed' = w2_borrowed,
    w1_raw_f64' = w1_raw_f64,
    w2_raw_f64' = w2_raw_f64,
  }

  action gc_exit_safepoint = all {
    gc_active,
    gc_active' = false,
    phase' = phase,
    w1_borrowed' = w1_borrowed,
    w2_borrowed' = w2_borrowed,
    w1_raw_f64' = w1_raw_f64,
    w2_raw_f64' = w2_raw_f64,
  }

  action stutter_closed = all {
    phase == 2,
    phase' = phase,
    w1_borrowed' = w1_borrowed,
    w2_borrowed' = w2_borrowed,
    w1_raw_f64' = w1_raw_f64,
    w2_raw_f64' = w2_raw_f64,
    gc_active' = gc_active,
  }

  action step = any {
    w1_enter_ffi, w1_scrub_f64, w1_exit_ffi,
    w2_enter_ffi, w2_scrub_f64, w2_exit_ffi,
    controller_begin_drain, controller_finish_drain,
    gc_enter_safepoint, gc_exit_safepoint,
    stutter_closed,
  }

  val inv_no_raw_f64_in_gc = gc_active implies (not(w1_raw_f64) and not(w2_raw_f64))
  val inv_drain_excludes_gc = phase != 0 implies not(gc_active)
  val inv_closed_zero_borrows = phase == 2 implies (not(w1_borrowed) and not(w2_borrowed))
  val inv_all = inv_no_raw_f64_in_gc and inv_drain_excludes_gc and inv_closed_zero_borrows

  // Red-team mutants
  action mutant_unscrubbed_f64_at_gc = all {
    w1_raw_f64,
    gc_active' = true,
    phase' = phase,
    w1_borrowed' = w1_borrowed,
    w2_borrowed' = w2_borrowed,
    w1_raw_f64' = w1_raw_f64,
    w2_raw_f64' = w2_raw_f64,
  }

  action mutant_reentry_during_drain = all {
    phase == 1,
    gc_active' = true,
    phase' = phase,
    w1_borrowed' = w1_borrowed,
    w2_borrowed' = w2_borrowed,
    w1_raw_f64' = w1_raw_f64,
    w2_raw_f64' = w2_raw_f64,
  }

  action mutant_close_with_live_borrow = all {
    phase == 1,
    w1_borrowed,
    phase' = 2,
    w1_borrowed' = w1_borrowed,
    w2_borrowed' = w2_borrowed,
    w1_raw_f64' = w1_raw_f64,
    w2_raw_f64' = w2_raw_f64,
    gc_active' = gc_active,
  }

  action step_mutant_f64          = any { step, mutant_unscrubbed_f64_at_gc }
  action step_mutant_drain_gc     = any { step, mutant_reentry_during_drain }
  action step_mutant_close_borrow = any { step, mutant_close_with_live_borrow }
}
