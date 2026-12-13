// Multi-actor concurrent interleaving model for Binding Read Activation:
// Reader actor + Writer actor + Closer/Freezer actor racing on fast-read
// activation, generation invalidation, and freeze-before-close teardown.
// Unbounded refinement laws live in `lean/BindingActivationLaws.lean`.

module binding_activation_interleaving {
  var phase: int           // 0=active, 1=frozen, 2=closed
  var fast_ready: bool
  var canonical_val: int
  var fast_val: int
  var active_readers: int
  var stale_read: bool
  var uaf_on_close: bool

  action init = all {
    phase' = 0,
    fast_ready' = true,
    canonical_val' = 1,
    fast_val' = 1,
    active_readers' = 0,
    stale_read' = false,
    uaf_on_close' = false,
  }

  action reader_enter = all {
    phase == 0,
    active_readers < 2,
    val observed = if (fast_ready) fast_val else canonical_val
    all {
      active_readers' = active_readers + 1,
      stale_read' = if (observed != canonical_val) true else stale_read,
      phase' = phase, fast_ready' = fast_ready,
      canonical_val' = canonical_val, fast_val' = fast_val, uaf_on_close' = uaf_on_close,
    }
  }

  action reader_exit = all {
    active_readers > 0,
    active_readers' = active_readers - 1,
    phase' = phase, fast_ready' = fast_ready,
    canonical_val' = canonical_val, fast_val' = fast_val,
    stale_read' = stale_read, uaf_on_close' = uaf_on_close,
  }

  // Writer invalidates fast_ready BEFORE updating canonical_val, then republishes fast_val
  action writer_invalidate_and_update = all {
    phase == 0,
    canonical_val < 3,
    fast_ready' = false,
    canonical_val' = canonical_val + 1,
    fast_val' = fast_val,
    phase' = phase, active_readers' = active_readers,
    stale_read' = stale_read, uaf_on_close' = uaf_on_close,
  }

  action writer_republish_fast = all {
    phase == 0,
    not(fast_ready),
    fast_val' = canonical_val,
    fast_ready' = true,
    canonical_val' = canonical_val,
    phase' = phase, active_readers' = active_readers,
    stale_read' = stale_read, uaf_on_close' = uaf_on_close,
  }

  action closer_freeze = all {
    phase == 0,
    phase' = 1,
    fast_ready' = false,
    canonical_val' = canonical_val, fast_val' = fast_val,
    active_readers' = active_readers, stale_read' = stale_read, uaf_on_close' = uaf_on_close,
  }

  action closer_finish_close = all {
    phase == 1,
    active_readers == 0,
    phase' = 2,
    fast_ready' = false,
    canonical_val' = canonical_val, fast_val' = fast_val,
    active_readers' = active_readers, stale_read' = stale_read, uaf_on_close' = uaf_on_close,
  }

  action stutter_closed = all {
    phase == 2,
    phase' = phase, fast_ready' = fast_ready, canonical_val' = canonical_val,
    fast_val' = fast_val, active_readers' = active_readers,
    stale_read' = stale_read, uaf_on_close' = uaf_on_close,
  }

  action step = any {
    reader_enter, reader_exit,
    writer_invalidate_and_update, writer_republish_fast,
    closer_freeze, closer_finish_close, stutter_closed,
  }

  val inv_no_stale_fast_read = not(stale_read) and (fast_ready implies (phase == 0 and fast_val == canonical_val))
  val inv_no_uaf_close = not(uaf_on_close) and (phase == 2 implies active_readers == 0)
  val inv_all = inv_no_stale_fast_read and inv_no_uaf_close

  // Red-team mutants
  action mutant_write_without_invalidating_fast = all {
    phase == 0,
    fast_ready,
    canonical_val < 3,
    canonical_val' = canonical_val + 1,
    fast_ready' = true,
    fast_val' = fast_val,
    phase' = phase, active_readers' = active_readers,
    stale_read' = stale_read, uaf_on_close' = uaf_on_close,
  }

  action mutant_close_without_draining_readers = all {
    phase == 1,
    active_readers > 0,
    phase' = 2,
    uaf_on_close' = true,
    fast_ready' = false,
    canonical_val' = canonical_val, fast_val' = fast_val,
    active_readers' = active_readers, stale_read' = stale_read,
  }

  action mutant_freeze_keeps_fast_ready = all {
    phase == 0,
    fast_ready,
    phase' = 1,
    fast_ready' = true,
    canonical_val' = canonical_val, fast_val' = fast_val,
    active_readers' = active_readers, stale_read' = stale_read, uaf_on_close' = uaf_on_close,
  }

  action step_mutant_stale_fast  = any { step, mutant_write_without_invalidating_fast }
  action step_mutant_close_uaf   = any { step, mutant_close_without_draining_readers }
  action step_mutant_freeze_fast = any { step, mutant_freeze_keeps_fast_ready }
}
