// Tree Barrier Release-Acquire Publication & Pstate Sync/Interrupt Lifecycle
//
// Models 3 concurrent SMP defects in lib/setup.c:
// 1. Weak-memory message passing in barrier_sync_op (SYNC_SEND_MSG / SYNC_GET_MSG):
//    sender must publish sync_opK BEFORE release-storing sync_idK, and receiver
//    must load-acquire sync_idK and read sync_opK BEFORE resetting sync_idK.
// 2. Shrink-vs-condvar-signal race & repeated shrink->grow pstate lifecycle:
//    in a 4 -> 2 -> 4 resize, parent P1 sends OP_SET_PROCESSOR_COUNT to child P3.
//    If SYNC_SEND_MSG calls CONDVAR_SIGNAL outside sync_mut, P3 can wake via spin,
//    exit barrier_sync_op, destroy sync_cv/sync_mut in cleanup_sync_op_pstate (or
//    be joined by P0 and re-initialized on grow) while P1 is still signaling P3's
//    sync_cv (use-after-destroy / UB). Holding sync_mut across CONDVAR_SIGNAL and
//    locking+unlocking sync_mut in cleanup_sync_op_pstate before DESTROY closes
//    the race completely.
// 3. ___vm_resize_pstate growth failure rollback & ___setup_pstate partial-init
//    cleanup: failing setup_os_and_mem_pstate must destroy procedural_interrupts_mut
//    and restore target_processor_count_ to initial.

module tree_barrier_and_pstate_sync_lifecycle {
  // Red-team mutant toggles (all true in fixed production code)
  val use_release_acquire_sync = true
  val signal_under_sync_mut = true
  val restore_target_and_clean_intr_on_fail = true

  // --- Subsystem 1: Weak-memory barrier message passing (P1 -> P3) ---
  var barrier_epoch: int         // 1..3
  var op_buffered_epoch: int     // epoch written into sync_op0
  var op_visible_epoch: int      // epoch visible to receiver P3 (models ARM64 store buffer)
  var sync_id_published: bool
  var stale_payload_observed: bool

  // --- Subsystem 2: Shrink-vs-signal & repeated shrink->grow lifecycle (P0, P1, P3) ---
  // p3_prim_state: "uninit" | "active" | "destroyed"
  var p3_prim_state: str
  var p3_sync_mut_held_by: str   // "none" | "p1" | "p3"
  var p1_pending_signal: bool    // P1 is about to call CONDVAR_SIGNAL(p3->sync_cv)
  var p3_woken_for_shrink: bool
  var p3_joined_by_p0: bool
  var sync_use_after_destroy: bool
  var sync_double_init: bool

  // --- Subsystem 3: Growth failure rollback & partial-init interrupt mutex ---
  var initial_procs: int         // 2
  var target_procs: int          // 2 or 4
  var resize_in_progress: bool
  var failed_slot_intr_mut_leaked: bool
  var stale_target_after_fail: bool

  action init = all {
    barrier_epoch' = 1,
    op_buffered_epoch' = 0,
    op_visible_epoch' = 0,
    sync_id_published' = false,
    stale_payload_observed' = false,

    p3_prim_state' = "active",
    p3_sync_mut_held_by' = "none",
    p1_pending_signal' = false,
    p3_woken_for_shrink' = false,
    p3_joined_by_p0' = false,
    sync_use_after_destroy' = false,
    sync_double_init' = false,

    initial_procs' = 2,
    target_procs' = 2,
    resize_in_progress' = false,
    failed_slot_intr_mut_leaked' = false,
    stale_target_after_fail' = false,
  }

  // --- Actions for Subsystem 1 & 2 (P1 sending shrink barrier msg to P3) ---

  // P1 starts SYNC_SEND_MSG(p3, sync_op0, sop, sync_id0, sid)
  action p1_lock_write_and_publish = all {
    p3_prim_state == "active",
    p3_sync_mut_held_by == "none",
    not(sync_id_published),
    not(p1_pending_signal),
    not(p3_woken_for_shrink),
    barrier_epoch <= 3,
    op_buffered_epoch' = barrier_epoch,
    // With release-acquire, sync_op0 is flushed before sync_id0 is visible;
    // without it, ARM64 weak memory may still show previous epoch to P3.
    op_visible_epoch' = if (use_release_acquire_sync) barrier_epoch else op_visible_epoch,
    sync_id_published' = true,
    p1_pending_signal' = true,
    // Fixed: keep sync_mut held until after CONDVAR_SIGNAL;
    // Mutant: unlock sync_mut BEFORE CONDVAR_SIGNAL!
    p3_sync_mut_held_by' = if (signal_under_sync_mut) "p1" else "none",
    barrier_epoch' = barrier_epoch,
    stale_payload_observed' = stale_payload_observed,
    p3_prim_state' = p3_prim_state,
    p3_woken_for_shrink' = p3_woken_for_shrink,
    p3_joined_by_p0' = p3_joined_by_p0,
    sync_use_after_destroy' = sync_use_after_destroy,
    sync_double_init' = sync_double_init,
    initial_procs' = initial_procs,
    target_procs' = target_procs,
    resize_in_progress' = resize_in_progress,
    failed_slot_intr_mut_leaked' = failed_slot_intr_mut_leaked,
    stale_target_after_fail' = stale_target_after_fail,
  }

  // P1 executes CONDVAR_SIGNAL(p3->sync_cv) and unlocks sync_mut (if held)
  action p1_signal_and_unlock = all {
    p1_pending_signal,
    p1_pending_signal' = false,
    p3_sync_mut_held_by' = if (p3_sync_mut_held_by == "p1") "none" else p3_sync_mut_held_by,
    sync_use_after_destroy' = (sync_use_after_destroy or (p3_prim_state != "active")),
    op_visible_epoch' = op_buffered_epoch,
    barrier_epoch' = barrier_epoch,
    op_buffered_epoch' = op_buffered_epoch,
    sync_id_published' = sync_id_published,
    stale_payload_observed' = stale_payload_observed,
    p3_prim_state' = p3_prim_state,
    p3_woken_for_shrink' = p3_woken_for_shrink,
    p3_joined_by_p0' = p3_joined_by_p0,
    sync_double_init' = sync_double_init,
    initial_procs' = initial_procs,
    target_procs' = target_procs,
    resize_in_progress' = resize_in_progress,
    failed_slot_intr_mut_leaked' = failed_slot_intr_mut_leaked,
    stale_target_after_fail' = stale_target_after_fail,
  }

  // P3 wakes on spin fast-path in SYNC_GET_MSG, reads sync_op0, resets sync_id0
  action p3_spin_receive_and_read = all {
    sync_id_published,
    not(p3_woken_for_shrink),
    stale_payload_observed' = (stale_payload_observed or (op_visible_epoch != barrier_epoch)),
    sync_id_published' = false,
    p3_woken_for_shrink' = true,
    barrier_epoch' = barrier_epoch,
    op_buffered_epoch' = op_buffered_epoch,
    op_visible_epoch' = op_visible_epoch,
    p3_prim_state' = p3_prim_state,
    p3_sync_mut_held_by' = p3_sync_mut_held_by,
    p1_pending_signal' = p1_pending_signal,
    p3_joined_by_p0' = p3_joined_by_p0,
    sync_use_after_destroy' = sync_use_after_destroy,
    sync_double_init' = sync_double_init,
    initial_procs' = initial_procs,
    target_procs' = target_procs,
    resize_in_progress' = resize_in_progress,
    failed_slot_intr_mut_leaked' = failed_slot_intr_mut_leaked,
    stale_target_after_fail' = stale_target_after_fail,
  }

  // P3 enters cleanup_sync_op_pstate: acquires & releases sync_mut, then destroys sync_cv & sync_mut
  action p3_cleanup_sync_and_exit = all {
    p3_woken_for_shrink,
    p3_prim_state == "active",
    // Acquiring sync_mut blocks while P1 holds it!
    p3_sync_mut_held_by == "none",
    p3_prim_state' = "destroyed",
    p3_joined_by_p0' = true,
    barrier_epoch' = barrier_epoch,
    op_buffered_epoch' = op_buffered_epoch,
    op_visible_epoch' = op_visible_epoch,
    sync_id_published' = sync_id_published,
    stale_payload_observed' = stale_payload_observed,
    p3_sync_mut_held_by' = "none",
    p1_pending_signal' = p1_pending_signal,
    p3_woken_for_shrink' = p3_woken_for_shrink,
    sync_use_after_destroy' = sync_use_after_destroy,
    sync_double_init' = sync_double_init,
    initial_procs' = initial_procs,
    target_procs' = target_procs,
    resize_in_progress' = resize_in_progress,
    failed_slot_intr_mut_leaked' = failed_slot_intr_mut_leaked,
    stale_target_after_fail' = stale_target_after_fail,
  }

  // P0 grows VM back (2 -> 4): re-initializes P3's sync_mut/sync_cv in next epoch
  action p0_grow_reinit_p3 = all {
    p3_joined_by_p0,
    barrier_epoch < 3,
    sync_double_init' = (sync_double_init or (p3_prim_state == "active")),
    p3_prim_state' = "active",
    p3_woken_for_shrink' = false,
    p3_joined_by_p0' = false,
    barrier_epoch' = barrier_epoch + 1,
    op_buffered_epoch' = op_buffered_epoch,
    op_visible_epoch' = op_visible_epoch,
    sync_id_published' = false,
    stale_payload_observed' = stale_payload_observed,
    p3_sync_mut_held_by' = p3_sync_mut_held_by,
    p1_pending_signal' = p1_pending_signal,
    sync_use_after_destroy' = sync_use_after_destroy,
    initial_procs' = initial_procs,
    target_procs' = target_procs,
    resize_in_progress' = resize_in_progress,
    failed_slot_intr_mut_leaked' = failed_slot_intr_mut_leaked,
    stale_target_after_fail' = stale_target_after_fail,
  }

  // --- Actions for Subsystem 3: ___vm_resize_pstate growth failure rollback ---

  action p0_begin_grow_resize = all {
    not(resize_in_progress),
    resize_in_progress' = true,
    target_procs' = 4,
    initial_procs' = initial_procs,
    failed_slot_intr_mut_leaked' = failed_slot_intr_mut_leaked,
    stale_target_after_fail' = stale_target_after_fail,
    barrier_epoch' = barrier_epoch,
    op_buffered_epoch' = op_buffered_epoch,
    op_visible_epoch' = op_visible_epoch,
    sync_id_published' = sync_id_published,
    stale_payload_observed' = stale_payload_observed,
    p3_prim_state' = p3_prim_state,
    p3_sync_mut_held_by' = p3_sync_mut_held_by,
    p1_pending_signal' = p1_pending_signal,
    p3_woken_for_shrink' = p3_woken_for_shrink,
    p3_joined_by_p0' = p3_joined_by_p0,
    sync_use_after_destroy' = sync_use_after_destroy,
    sync_double_init' = sync_double_init,
  }

  // ___setup_pstate fails in setup_os_and_mem_pstate after setup_interrupts_pstate
  action p0_grow_fail_rollback = all {
    resize_in_progress,
    resize_in_progress' = false,
    target_procs' = if (restore_target_and_clean_intr_on_fail) initial_procs else target_procs,
    failed_slot_intr_mut_leaked' = (failed_slot_intr_mut_leaked or not(restore_target_and_clean_intr_on_fail)),
    stale_target_after_fail' = (stale_target_after_fail or (if (restore_target_and_clean_intr_on_fail) false else (target_procs != initial_procs))),
    initial_procs' = initial_procs,
    barrier_epoch' = barrier_epoch,
    op_buffered_epoch' = op_buffered_epoch,
    op_visible_epoch' = op_visible_epoch,
    sync_id_published' = sync_id_published,
    stale_payload_observed' = stale_payload_observed,
    p3_prim_state' = p3_prim_state,
    p3_sync_mut_held_by' = p3_sync_mut_held_by,
    p1_pending_signal' = p1_pending_signal,
    p3_woken_for_shrink' = p3_woken_for_shrink,
    p3_joined_by_p0' = p3_joined_by_p0,
    sync_use_after_destroy' = sync_use_after_destroy,
    sync_double_init' = sync_double_init,
  }

  action stutter = all {
    barrier_epoch' = barrier_epoch,
    op_buffered_epoch' = op_buffered_epoch,
    op_visible_epoch' = op_visible_epoch,
    sync_id_published' = sync_id_published,
    stale_payload_observed' = stale_payload_observed,
    p3_prim_state' = p3_prim_state,
    p3_sync_mut_held_by' = p3_sync_mut_held_by,
    p1_pending_signal' = p1_pending_signal,
    p3_woken_for_shrink' = p3_woken_for_shrink,
    p3_joined_by_p0' = p3_joined_by_p0,
    sync_use_after_destroy' = sync_use_after_destroy,
    sync_double_init' = sync_double_init,
    initial_procs' = initial_procs,
    target_procs' = target_procs,
    resize_in_progress' = resize_in_progress,
    failed_slot_intr_mut_leaked' = failed_slot_intr_mut_leaked,
    stale_target_after_fail' = stale_target_after_fail,
  }

  action step = any {
    p1_lock_write_and_publish,
    p1_signal_and_unlock,
    p3_spin_receive_and_read,
    p3_cleanup_sync_and_exit,
    p0_grow_reinit_p3,
    p0_begin_grow_resize,
    p0_grow_fail_rollback,
    stutter,
  }

  val inv_no_stale_barrier_payload = not(stale_payload_observed)
  val inv_no_sync_use_after_destroy = not(sync_use_after_destroy)
  val inv_no_sync_double_init = not(sync_double_init)
  val inv_no_failed_slot_intr_leak = not(failed_slot_intr_mut_leaked)
  val inv_target_restored_after_fail = not(stale_target_after_fail) and (resize_in_progress or target_procs == initial_procs)

  val inv_all = and {
    inv_no_stale_barrier_payload,
    inv_no_sync_use_after_destroy,
    inv_no_sync_double_init,
    inv_no_failed_slot_intr_leak,
    inv_target_restored_after_fail,
  }
}
