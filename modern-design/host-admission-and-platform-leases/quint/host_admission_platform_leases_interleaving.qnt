// Multi-actor interleaving model for compiled host admission (post-GC cursor
// reload) and platform target-lease allocator-family matching & retirement.

module host_admission_platform_leases_interleaving {
  val free_matches_alloc_family = true
  val retire_requires_zero_leases = true
  val compiled_write_reloads_cursor = true

  var gc_epoch: int
  var cursor_epoch: int
  var active_leases: int
  var alloc_family: int
  var free_family: int
  var free_applied: bool
  var retired: bool
  var stale_write_bug: bool

  action init: bool = all {
    gc_epoch' = 1,
    cursor_epoch' = 1,
    active_leases' = 0,
    alloc_family' = 1,
    free_family' = 0,
    free_applied' = false,
    retired' = false,
    stale_write_bug' = false,
  }

  action trigger_gc: bool = all {
    gc_epoch < 3,
    gc_epoch' = gc_epoch + 1,
    cursor_epoch' = cursor_epoch, active_leases' = active_leases,
    alloc_family' = alloc_family, free_family' = free_family,
    free_applied' = free_applied, retired' = retired, stale_write_bug' = stale_write_bug,
  }

  action reload_cursor: bool = all {
    cursor_epoch < gc_epoch,
    cursor_epoch' = gc_epoch,
    gc_epoch' = gc_epoch, active_leases' = active_leases,
    alloc_family' = alloc_family, free_family' = free_family,
    free_applied' = free_applied, retired' = retired, stale_write_bug' = stale_write_bug,
  }

  action compiled_write: bool = all {
    if (compiled_write_reloads_cursor) {
      all { cursor_epoch == gc_epoch, stale_write_bug' = stale_write_bug }
    } else {
      all { stale_write_bug' = (stale_write_bug or (cursor_epoch != gc_epoch)) }
    },
    gc_epoch' = gc_epoch, cursor_epoch' = cursor_epoch, active_leases' = active_leases,
    alloc_family' = alloc_family, free_family' = free_family,
    free_applied' = free_applied, retired' = retired,
  }

  action acquire_lease: bool = all {
    not(retired),
    active_leases < 2,
    active_leases' = active_leases + 1,
    gc_epoch' = gc_epoch, cursor_epoch' = cursor_epoch,
    alloc_family' = alloc_family, free_family' = free_family,
    free_applied' = free_applied, retired' = retired, stale_write_bug' = stale_write_bug,
  }

  action release_lease: bool = all {
    active_leases > 0,
    active_leases' = active_leases - 1,
    gc_epoch' = gc_epoch, cursor_epoch' = cursor_epoch,
    alloc_family' = alloc_family, free_family' = free_family,
    free_applied' = free_applied, retired' = retired, stale_write_bug' = stale_write_bug,
  }

  action apply_free: bool = all {
    not(free_applied),
    free_applied' = true,
    free_family' = if (free_matches_alloc_family) { alloc_family } else { 2 },
    gc_epoch' = gc_epoch, cursor_epoch' = cursor_epoch, active_leases' = active_leases,
    alloc_family' = alloc_family, retired' = retired, stale_write_bug' = stale_write_bug,
  }

  action retire_provider: bool = all {
    not(retired),
    if (retire_requires_zero_leases) { active_leases == 0 } else { true },
    retired' = true,
    gc_epoch' = gc_epoch, cursor_epoch' = cursor_epoch, active_leases' = active_leases,
    alloc_family' = alloc_family, free_family' = free_family,
    free_applied' = free_applied, stale_write_bug' = stale_write_bug,
  }

  action step: bool = any {
    trigger_gc,
    reload_cursor,
    compiled_write,
    acquire_lease,
    release_lease,
    apply_free,
    retire_provider,
  }

  val inv_all: bool = and {
    cursor_epoch <= gc_epoch,
    not(stale_write_bug),
    free_applied implies (free_family == alloc_family),
    retired implies (active_leases == 0),
  }
}
