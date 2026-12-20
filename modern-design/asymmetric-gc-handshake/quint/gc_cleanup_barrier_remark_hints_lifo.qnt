// -*- mode: quint -*-
// Quint specification for STW Cleanup Phase Barrier, Per-Core 512-Entry Local
// Mark LIFO Half-Spill Quiescence, O(post_snapshot)/O(weak) Remark Hint Tables,
// and Tight max_heap Survivor Fallback (`gc_cleanup_barrier_remark_hints_lifo.qnt`).

module gc_cleanup_barrier_remark_hints_lifo {
  // STW Cleanup phase barrier state across 2 processors
  var p0_weak_done: bool
  var p1_weak_done: bool
  var cleanup_barrier_passed: bool
  var p0_still_freeing: bool
  var p1_still_freeing: bool

  // Concurrent SATB mark stack + local LIFO half-spill quiescence state
  var global_stack_len: int
  var active_workers: int
  var quiescence: int
  var local_lifo_len: int

  // Post-snapshot & weak hint tables (cap = 2 for bounded exhaustive state space)
  var post_snap_count: int
  var post_snap_recorded: int
  var post_snap_overflow: bool
  var weak_hinted_sec0: bool
  var weak_hint_count: int
  var weak_dup_detected: bool

  // Tight max_heap Survivor fallback state
  var max_heap_reserve_ok: bool

  action init = all {
    p0_weak_done' = false,
    p1_weak_done' = false,
    cleanup_barrier_passed' = false,
    p0_still_freeing' = false,
    p1_still_freeing' = false,
    global_stack_len' = 4,
    active_workers' = 0,
    quiescence' = 4,
    local_lifo_len' = 0,
    post_snap_count' = 0,
    post_snap_recorded' = 0,
    post_snap_overflow' = false,
    weak_hinted_sec0' = false,
    weak_hint_count' = 0,
    weak_dup_detected' = false,
    max_heap_reserve_ok' = true,
  }

  action finish_weak_p0 = all {
    not(p0_weak_done),
    p0_weak_done' = true,
    p1_weak_done' = p1_weak_done,
    cleanup_barrier_passed' = cleanup_barrier_passed,
    p0_still_freeing' = p0_still_freeing,
    p1_still_freeing' = p1_still_freeing,
    global_stack_len' = global_stack_len,
    active_workers' = active_workers,
    quiescence' = quiescence,
    local_lifo_len' = local_lifo_len,
    post_snap_count' = post_snap_count,
    post_snap_recorded' = post_snap_recorded,
    post_snap_overflow' = post_snap_overflow,
    weak_hinted_sec0' = weak_hinted_sec0,
    weak_hint_count' = weak_hint_count,
    weak_dup_detected' = weak_dup_detected,
    max_heap_reserve_ok' = max_heap_reserve_ok,
  }

  action finish_weak_p1 = all {
    not(p1_weak_done),
    p1_weak_done' = true,
    p0_weak_done' = p0_weak_done,
    cleanup_barrier_passed' = cleanup_barrier_passed,
    p0_still_freeing' = p0_still_freeing,
    p1_still_freeing' = p1_still_freeing,
    global_stack_len' = global_stack_len,
    active_workers' = active_workers,
    quiescence' = quiescence,
    local_lifo_len' = local_lifo_len,
    post_snap_count' = post_snap_count,
    post_snap_recorded' = post_snap_recorded,
    post_snap_overflow' = post_snap_overflow,
    weak_hinted_sec0' = weak_hinted_sec0,
    weak_hint_count' = weak_hint_count,
    weak_dup_detected' = weak_dup_detected,
    max_heap_reserve_ok' = max_heap_reserve_ok,
  }

  action pass_cleanup_barrier = all {
    p0_weak_done,
    p1_weak_done,
    not(cleanup_barrier_passed),
    cleanup_barrier_passed' = true,
    p0_weak_done' = p0_weak_done,
    p1_weak_done' = p1_weak_done,
    p0_still_freeing' = p0_still_freeing,
    p1_still_freeing' = p1_still_freeing,
    global_stack_len' = global_stack_len,
    active_workers' = active_workers,
    quiescence' = quiescence,
    local_lifo_len' = local_lifo_len,
    post_snap_count' = post_snap_count,
    post_snap_recorded' = post_snap_recorded,
    post_snap_overflow' = post_snap_overflow,
    weak_hinted_sec0' = weak_hinted_sec0,
    weak_hint_count' = weak_hint_count,
    weak_dup_detected' = weak_dup_detected,
    max_heap_reserve_ok' = max_heap_reserve_ok,
  }

  action start_still_free_p0 = all {
    cleanup_barrier_passed,
    not(p0_still_freeing),
    p0_still_freeing' = true,
    p0_weak_done' = p0_weak_done,
    p1_weak_done' = p1_weak_done,
    cleanup_barrier_passed' = cleanup_barrier_passed,
    p1_still_freeing' = p1_still_freeing,
    global_stack_len' = global_stack_len,
    active_workers' = active_workers,
    quiescence' = quiescence,
    local_lifo_len' = local_lifo_len,
    post_snap_count' = post_snap_count,
    post_snap_recorded' = post_snap_recorded,
    post_snap_overflow' = post_snap_overflow,
    weak_hinted_sec0' = weak_hinted_sec0,
    weak_hint_count' = weak_hint_count,
    weak_dup_detected' = weak_dup_detected,
    max_heap_reserve_ok' = max_heap_reserve_ok,
  }

  action worker_pop_claim_active = all {
    active_workers == 0,
    global_stack_len >= 2,
    global_stack_len' = global_stack_len - 2,
    active_workers' = 1,
    quiescence' = quiescence + 1 - 2,
    local_lifo_len' = 2,
    p0_weak_done' = p0_weak_done,
    p1_weak_done' = p1_weak_done,
    cleanup_barrier_passed' = cleanup_barrier_passed,
    p0_still_freeing' = p0_still_freeing,
    p1_still_freeing' = p1_still_freeing,
    post_snap_count' = post_snap_count,
    post_snap_recorded' = post_snap_recorded,
    post_snap_overflow' = post_snap_overflow,
    weak_hinted_sec0' = weak_hinted_sec0,
    weak_hint_count' = weak_hint_count,
    weak_dup_detected' = weak_dup_detected,
    max_heap_reserve_ok' = max_heap_reserve_ok,
  }

  action worker_local_push_or_half_spill = all {
    active_workers == 1,
    if (local_lifo_len >= 4) all {
      global_stack_len' = global_stack_len + 2,
      quiescence' = quiescence + 2,
      local_lifo_len' = local_lifo_len - 2 + 1,
    } else all {
      global_stack_len' = global_stack_len,
      quiescence' = quiescence,
      local_lifo_len' = local_lifo_len + 1,
    },
    active_workers' = active_workers,
    p0_weak_done' = p0_weak_done,
    p1_weak_done' = p1_weak_done,
    cleanup_barrier_passed' = cleanup_barrier_passed,
    p0_still_freeing' = p0_still_freeing,
    p1_still_freeing' = p1_still_freeing,
    post_snap_count' = post_snap_count,
    post_snap_recorded' = post_snap_recorded,
    post_snap_overflow' = post_snap_overflow,
    weak_hinted_sec0' = weak_hinted_sec0,
    weak_hint_count' = weak_hint_count,
    weak_dup_detected' = weak_dup_detected,
    max_heap_reserve_ok' = max_heap_reserve_ok,
  }

  action worker_exit_flush = all {
    active_workers == 1,
    global_stack_len' = global_stack_len + local_lifo_len,
    quiescence' = quiescence + local_lifo_len - 1,
    active_workers' = 0,
    local_lifo_len' = 0,
    p0_weak_done' = p0_weak_done,
    p1_weak_done' = p1_weak_done,
    cleanup_barrier_passed' = cleanup_barrier_passed,
    p0_still_freeing' = p0_still_freeing,
    p1_still_freeing' = p1_still_freeing,
    post_snap_count' = post_snap_count,
    post_snap_recorded' = post_snap_recorded,
    post_snap_overflow' = post_snap_overflow,
    weak_hinted_sec0' = weak_hinted_sec0,
    weak_hint_count' = weak_hint_count,
    weak_dup_detected' = weak_dup_detected,
    max_heap_reserve_ok' = max_heap_reserve_ok,
  }

  action promote_post_snap_sec = all {
    post_snap_count < 4,
    post_snap_count' = post_snap_count + 1,
    if (post_snap_recorded < 2) all {
      post_snap_recorded' = post_snap_recorded + 1,
      post_snap_overflow' = post_snap_overflow,
    } else all {
      post_snap_recorded' = post_snap_recorded,
      post_snap_overflow' = true,
    },
    p0_weak_done' = p0_weak_done,
    p1_weak_done' = p1_weak_done,
    cleanup_barrier_passed' = cleanup_barrier_passed,
    p0_still_freeing' = p0_still_freeing,
    p1_still_freeing' = p1_still_freeing,
    global_stack_len' = global_stack_len,
    active_workers' = active_workers,
    quiescence' = quiescence,
    local_lifo_len' = local_lifo_len,
    weak_hinted_sec0' = weak_hinted_sec0,
    weak_hint_count' = weak_hint_count,
    weak_dup_detected' = weak_dup_detected,
    max_heap_reserve_ok' = max_heap_reserve_ok,
  }

  action mark_weak_sec0 = all {
    if (not(weak_hinted_sec0)) all {
      weak_hinted_sec0' = true,
      weak_hint_count' = weak_hint_count + 1,
    } else all {
      weak_hinted_sec0' = weak_hinted_sec0,
      weak_hint_count' = weak_hint_count,
    },
    weak_dup_detected' = weak_dup_detected,
    p0_weak_done' = p0_weak_done,
    p1_weak_done' = p1_weak_done,
    cleanup_barrier_passed' = cleanup_barrier_passed,
    p0_still_freeing' = p0_still_freeing,
    p1_still_freeing' = p1_still_freeing,
    global_stack_len' = global_stack_len,
    active_workers' = active_workers,
    quiescence' = quiescence,
    local_lifo_len' = local_lifo_len,
    post_snap_count' = post_snap_count,
    post_snap_recorded' = post_snap_recorded,
    post_snap_overflow' = post_snap_overflow,
    max_heap_reserve_ok' = max_heap_reserve_ok,
  }

  action step = any {
    finish_weak_p0,
    finish_weak_p1,
    pass_cleanup_barrier,
    start_still_free_p0,
    worker_pop_claim_active,
    worker_local_push_or_half_spill,
    worker_exit_flush,
    promote_post_snap_sec,
    mark_weak_sec0,
  }

  val inv_cleanup_barrier_safety =
    ((p0_still_freeing or p1_still_freeing) implies
      (cleanup_barrier_passed and p0_weak_done and p1_weak_done))

  val inv_quiescence_conserved =
    (quiescence == global_stack_len + active_workers) and
    ((local_lifo_len > 0) implies (active_workers > 0 and quiescence > 0))

  val inv_post_snap_complete =
    (post_snap_recorded == post_snap_count) or post_snap_overflow

  val inv_weak_hint_unique =
    (weak_hint_count <= 1) and not(weak_dup_detected)

  val inv_all =
    inv_cleanup_barrier_safety and
    inv_quiescence_conserved and
    inv_post_snap_complete and
    inv_weak_hint_unique and
    max_heap_reserve_ok

  // --- 6 Adversarial Mutants (all must fail inv_all) ---
  action mut_1_skip_cleanup_barrier = all {
    not(p1_weak_done),
    p0_still_freeing' = true,
    p0_weak_done' = p0_weak_done, p1_weak_done' = p1_weak_done,
    cleanup_barrier_passed' = false, p1_still_freeing' = p1_still_freeing,
    global_stack_len' = global_stack_len, active_workers' = active_workers,
    quiescence' = quiescence, local_lifo_len' = local_lifo_len,
    post_snap_count' = post_snap_count, post_snap_recorded' = post_snap_recorded,
    post_snap_overflow' = post_snap_overflow, weak_hinted_sec0' = weak_hinted_sec0,
    weak_hint_count' = weak_hint_count, weak_dup_detected' = weak_dup_detected,
    max_heap_reserve_ok' = max_heap_reserve_ok,
  }
  action step_mut1 = any { step, mut_1_skip_cleanup_barrier }

  action mut_2_spill_no_quiescence = all {
    active_workers == 1,
    global_stack_len' = global_stack_len + 2,
    quiescence' = quiescence,
    active_workers' = active_workers, local_lifo_len' = local_lifo_len,
    p0_weak_done' = p0_weak_done, p1_weak_done' = p1_weak_done,
    cleanup_barrier_passed' = cleanup_barrier_passed, p0_still_freeing' = p0_still_freeing,
    p1_still_freeing' = p1_still_freeing, post_snap_count' = post_snap_count,
    post_snap_recorded' = post_snap_recorded, post_snap_overflow' = post_snap_overflow,
    weak_hinted_sec0' = weak_hinted_sec0, weak_hint_count' = weak_hint_count,
    weak_dup_detected' = weak_dup_detected, max_heap_reserve_ok' = max_heap_reserve_ok,
  }
  action step_mut2 = any { step, mut_2_spill_no_quiescence }

  action mut_3_exit_without_flush = all {
    active_workers == 1,
    local_lifo_len > 0,
    active_workers' = 0,
    quiescence' = quiescence - 1,
    global_stack_len' = global_stack_len,
    local_lifo_len' = local_lifo_len,
    p0_weak_done' = p0_weak_done, p1_weak_done' = p1_weak_done,
    cleanup_barrier_passed' = cleanup_barrier_passed, p0_still_freeing' = p0_still_freeing,
    p1_still_freeing' = p1_still_freeing, post_snap_count' = post_snap_count,
    post_snap_recorded' = post_snap_recorded, post_snap_overflow' = post_snap_overflow,
    weak_hinted_sec0' = weak_hinted_sec0, weak_hint_count' = weak_hint_count,
    weak_dup_detected' = weak_dup_detected, max_heap_reserve_ok' = max_heap_reserve_ok,
  }
  action step_mut3 = any { step, mut_3_exit_without_flush }

  action mut_4_drop_post_snap_overflow = all {
    post_snap_count' = post_snap_count + 1,
    post_snap_recorded' = post_snap_recorded,
    post_snap_overflow' = false,
    p0_weak_done' = p0_weak_done, p1_weak_done' = p1_weak_done,
    cleanup_barrier_passed' = cleanup_barrier_passed, p0_still_freeing' = p0_still_freeing,
    p1_still_freeing' = p1_still_freeing, global_stack_len' = global_stack_len,
    active_workers' = active_workers, quiescence' = quiescence,
    local_lifo_len' = local_lifo_len, weak_hinted_sec0' = weak_hinted_sec0,
    weak_hint_count' = weak_hint_count, weak_dup_detected' = weak_dup_detected,
    max_heap_reserve_ok' = max_heap_reserve_ok,
  }
  action step_mut4 = any { step, mut_4_drop_post_snap_overflow }

  action mut_5_duplicate_weak_hint = all {
    weak_hinted_sec0,
    weak_hint_count' = weak_hint_count + 1,
    weak_dup_detected' = true,
    weak_hinted_sec0' = weak_hinted_sec0,
    p0_weak_done' = p0_weak_done, p1_weak_done' = p1_weak_done,
    cleanup_barrier_passed' = cleanup_barrier_passed, p0_still_freeing' = p0_still_freeing,
    p1_still_freeing' = p1_still_freeing, global_stack_len' = global_stack_len,
    active_workers' = active_workers, quiescence' = quiescence,
    local_lifo_len' = local_lifo_len, post_snap_count' = post_snap_count,
    post_snap_recorded' = post_snap_recorded, post_snap_overflow' = post_snap_overflow,
    max_heap_reserve_ok' = max_heap_reserve_ok,
  }
  action step_mut5 = any { step, mut_5_duplicate_weak_hint }

  action mut_6_max_heap_under_reserve = all {
    max_heap_reserve_ok' = false,
    p0_weak_done' = p0_weak_done, p1_weak_done' = p1_weak_done,
    cleanup_barrier_passed' = cleanup_barrier_passed, p0_still_freeing' = p0_still_freeing,
    p1_still_freeing' = p1_still_freeing, global_stack_len' = global_stack_len,
    active_workers' = active_workers, quiescence' = quiescence,
    local_lifo_len' = local_lifo_len, post_snap_count' = post_snap_count,
    post_snap_recorded' = post_snap_recorded, post_snap_overflow' = post_snap_overflow,
    weak_hinted_sec0' = weak_hinted_sec0, weak_hint_count' = weak_hint_count,
    weak_dup_detected' = weak_dup_detected,
  }
  action step_mut6 = any { step, mut_6_max_heap_under_reserve }
}
