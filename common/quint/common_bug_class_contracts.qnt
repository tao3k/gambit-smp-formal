// Top-level GC-agnostic Quint concurrency contract for all 6 systemic SMP bug
// classes shared by BOTH Official Gambit SMP and Modern Design:
//   1. Single-winner monotonic CAS claim (foreign release / will / one-shot cont)
//   2. Lock-free 3-state once-init with rollback (OpenSSL / exit-cleanup / bootstrap)
//   3. Atomic refcount borrow/drop/grace-drain (rc_header / device / split-refcount)
//   4. Leaf-lock vs GC safepoint disjointness (os_db / environ / asymmetric handshake)
//   5. Async-signal & post-fork lock-free boundary (SIGWINCH / fork child reset)
//   6. Per-owner state isolation (per-device alt_seq / per-VM / per-domain nursery)
module common_bug_class_contracts {
  // --- Mutant control switches (all true in positive model) ---
  val cas_single_winner = true
  val once_init_cas = true
  val refcount_atomic_drain = true
  val leaf_lock_blocks_safepoint = true
  val fork_child_lock_free = true
  val per_owner_isolated = true

  // Class 1: Single-winner CAS claim (2 racing actors)
  var c1_fn_active: bool
  var c1_ptr_live: bool
  var c1_exec_count: int
  var c1_null_call: bool

  // Class 2: 3-state once-init (0=uninit, 1=initing, 2=ready) with rollback
  var c2_phase: int
  var c2_active_init: int
  var c2_ready_ever: bool
  var c2_stale_read: bool

  // Class 3: Atomic refcount borrow / drop / free
  var c3_base_alive: bool
  var c3_borrows: int
  var c3_freed: bool
  var c3_free_count: int
  var c3_uaf: bool

  // Class 4: Leaf C lock vs GC safepoint
  var c4_leaf_holders: int
  var c4_gc_active: bool
  var c4_deadlock: bool

  // Class 5: Async-signal & fork child boundary
  var c5_parent_lock: bool
  var c5_sig_epoch: int
  var c5_drained_epoch: int
  var c5_fork_lock_acq: int

  // Class 6: Per-owner isolation (owners 1 and 2)
  var c6_slot1: int
  var c6_slot2: int
  var c6_exp1: int
  var c6_exp2: int

  action init = all {
    c1_fn_active' = true,
    c1_ptr_live' = true,
    c1_exec_count' = 0,
    c1_null_call' = false,
    c2_phase' = 0,
    c2_active_init' = 0,
    c2_ready_ever' = false,
    c2_stale_read' = false,
    c3_base_alive' = true,
    c3_borrows' = 0,
    c3_freed' = false,
    c3_free_count' = 0,
    c3_uaf' = false,
    c4_leaf_holders' = 0,
    c4_gc_active' = false,
    c4_deadlock' = false,
    c5_parent_lock' = false,
    c5_sig_epoch' = 0,
    c5_drained_epoch' = 0,
    c5_fork_lock_acq' = 0,
    c6_slot1' = 0,
    c6_slot2' = 0,
    c6_exp1' = 0,
    c6_exp2' = 0,
  }

  // Class 1 step: atomic single-winner CAS claim
  action c1_claim_step = all {
    c1_fn_active or not(cas_single_winner),
    c1_fn_active' = false,
    c1_ptr_live' = false,
    c1_exec_count' = c1_exec_count + 1,
    c1_null_call' = (c1_null_call or not(c1_ptr_live)),
    c2_phase' = c2_phase, c2_active_init' = c2_active_init,
    c2_ready_ever' = c2_ready_ever, c2_stale_read' = c2_stale_read,
    c3_base_alive' = c3_base_alive, c3_borrows' = c3_borrows,
    c3_freed' = c3_freed, c3_free_count' = c3_free_count, c3_uaf' = c3_uaf,
    c4_leaf_holders' = c4_leaf_holders, c4_gc_active' = c4_gc_active, c4_deadlock' = c4_deadlock,
    c5_parent_lock' = c5_parent_lock, c5_sig_epoch' = c5_sig_epoch,
    c5_drained_epoch' = c5_drained_epoch, c5_fork_lock_acq' = c5_fork_lock_acq,
    c6_slot1' = c6_slot1, c6_slot2' = c6_slot2, c6_exp1' = c6_exp1, c6_exp2' = c6_exp2,
  }

  // Class 2 steps: 3-state once-init begin / commit / rollback
  action c2_begin_step = all {
    (c2_phase == 0) or (not(once_init_cas) and c2_phase == 1),
    c2_phase' = 1,
    c2_active_init' = c2_active_init + 1,
    c2_ready_ever' = c2_ready_ever,
    c2_stale_read' = c2_stale_read,
    c1_fn_active' = c1_fn_active, c1_ptr_live' = c1_ptr_live,
    c1_exec_count' = c1_exec_count, c1_null_call' = c1_null_call,
    c3_base_alive' = c3_base_alive, c3_borrows' = c3_borrows,
    c3_freed' = c3_freed, c3_free_count' = c3_free_count, c3_uaf' = c3_uaf,
    c4_leaf_holders' = c4_leaf_holders, c4_gc_active' = c4_gc_active, c4_deadlock' = c4_deadlock,
    c5_parent_lock' = c5_parent_lock, c5_sig_epoch' = c5_sig_epoch,
    c5_drained_epoch' = c5_drained_epoch, c5_fork_lock_acq' = c5_fork_lock_acq,
    c6_slot1' = c6_slot1, c6_slot2' = c6_slot2, c6_exp1' = c6_exp1, c6_exp2' = c6_exp2,
  }

  action c2_finish_step = {
    nondet ok = Set(true, false).oneOf()
    all {
      c2_phase == 1,
      c2_phase' = if (ok) 2 else 0,
      c2_active_init' = if (c2_active_init > 0) c2_active_init - 1 else 0,
      c2_ready_ever' = (c2_ready_ever or ok),
      c2_stale_read' = c2_stale_read,
      c1_fn_active' = c1_fn_active, c1_ptr_live' = c1_ptr_live,
      c1_exec_count' = c1_exec_count, c1_null_call' = c1_null_call,
      c3_base_alive' = c3_base_alive, c3_borrows' = c3_borrows,
      c3_freed' = c3_freed, c3_free_count' = c3_free_count, c3_uaf' = c3_uaf,
      c4_leaf_holders' = c4_leaf_holders, c4_gc_active' = c4_gc_active, c4_deadlock' = c4_deadlock,
      c5_parent_lock' = c5_parent_lock, c5_sig_epoch' = c5_sig_epoch,
      c5_drained_epoch' = c5_drained_epoch, c5_fork_lock_acq' = c5_fork_lock_acq,
      c6_slot1' = c6_slot1, c6_slot2' = c6_slot2, c6_exp1' = c6_exp1, c6_exp2' = c6_exp2,
    }
  }

  // Class 3 steps: atomic refcount borrow / drop / free
  action c3_borrow_step = all {
    not(c3_freed),
    c3_borrows < 2,
    c3_borrows' = c3_borrows + 1,
    c3_base_alive' = c3_base_alive, c3_freed' = c3_freed,
    c3_free_count' = c3_free_count, c3_uaf' = c3_uaf,
    c1_fn_active' = c1_fn_active, c1_ptr_live' = c1_ptr_live,
    c1_exec_count' = c1_exec_count, c1_null_call' = c1_null_call,
    c2_phase' = c2_phase, c2_active_init' = c2_active_init,
    c2_ready_ever' = c2_ready_ever, c2_stale_read' = c2_stale_read,
    c4_leaf_holders' = c4_leaf_holders, c4_gc_active' = c4_gc_active, c4_deadlock' = c4_deadlock,
    c5_parent_lock' = c5_parent_lock, c5_sig_epoch' = c5_sig_epoch,
    c5_drained_epoch' = c5_drained_epoch, c5_fork_lock_acq' = c5_fork_lock_acq,
    c6_slot1' = c6_slot1, c6_slot2' = c6_slot2, c6_exp1' = c6_exp1, c6_exp2' = c6_exp2,
  }

  action c3_drop_base_step = all {
    c3_base_alive,
    c3_base_alive' = false,
    c3_borrows' = c3_borrows,
    c3_freed' = if (c3_borrows == 0 or not(refcount_atomic_drain)) true else c3_freed,
    c3_free_count' = if (c3_borrows == 0 or not(refcount_atomic_drain)) c3_free_count + 1 else c3_free_count,
    c3_uaf' = (c3_uaf or (not(refcount_atomic_drain) and c3_borrows > 0)),
    c1_fn_active' = c1_fn_active, c1_ptr_live' = c1_ptr_live,
    c1_exec_count' = c1_exec_count, c1_null_call' = c1_null_call,
    c2_phase' = c2_phase, c2_active_init' = c2_active_init,
    c2_ready_ever' = c2_ready_ever, c2_stale_read' = c2_stale_read,
    c4_leaf_holders' = c4_leaf_holders, c4_gc_active' = c4_gc_active, c4_deadlock' = c4_deadlock,
    c5_parent_lock' = c5_parent_lock, c5_sig_epoch' = c5_sig_epoch,
    c5_drained_epoch' = c5_drained_epoch, c5_fork_lock_acq' = c5_fork_lock_acq,
    c6_slot1' = c6_slot1, c6_slot2' = c6_slot2, c6_exp1' = c6_exp1, c6_exp2' = c6_exp2,
  }

  action c3_drop_borrow_step = all {
    c3_borrows > 0,
    val last = (not(c3_base_alive) and c3_borrows == 1)
    all {
      c3_borrows' = c3_borrows - 1,
      c3_base_alive' = c3_base_alive,
      c3_freed' = if (last) true else c3_freed,
      c3_free_count' = if (last) c3_free_count + 1 else c3_free_count,
      c3_uaf' = (c3_uaf or c3_freed),
      c1_fn_active' = c1_fn_active, c1_ptr_live' = c1_ptr_live,
      c1_exec_count' = c1_exec_count, c1_null_call' = c1_null_call,
      c2_phase' = c2_phase, c2_active_init' = c2_active_init,
      c2_ready_ever' = c2_ready_ever, c2_stale_read' = c2_stale_read,
      c4_leaf_holders' = c4_leaf_holders, c4_gc_active' = c4_gc_active, c4_deadlock' = c4_deadlock,
      c5_parent_lock' = c5_parent_lock, c5_sig_epoch' = c5_sig_epoch,
      c5_drained_epoch' = c5_drained_epoch, c5_fork_lock_acq' = c5_fork_lock_acq,
      c6_slot1' = c6_slot1, c6_slot2' = c6_slot2, c6_exp1' = c6_exp1, c6_exp2' = c6_exp2,
    }
  }

  // Class 4 steps: leaf C lock vs GC safepoint
  action c4_leaf_toggle_step = {
    nondet acq = Set(true, false).oneOf()
    all {
      if (acq) (not(c4_gc_active) and c4_leaf_holders < 2) else (c4_leaf_holders > 0),
      c4_leaf_holders' = if (acq) c4_leaf_holders + 1 else c4_leaf_holders - 1,
      c4_gc_active' = c4_gc_active,
      c4_deadlock' = c4_deadlock,
      c1_fn_active' = c1_fn_active, c1_ptr_live' = c1_ptr_live,
      c1_exec_count' = c1_exec_count, c1_null_call' = c1_null_call,
      c2_phase' = c2_phase, c2_active_init' = c2_active_init,
      c2_ready_ever' = c2_ready_ever, c2_stale_read' = c2_stale_read,
      c3_base_alive' = c3_base_alive, c3_borrows' = c3_borrows,
      c3_freed' = c3_freed, c3_free_count' = c3_free_count, c3_uaf' = c3_uaf,
      c5_parent_lock' = c5_parent_lock, c5_sig_epoch' = c5_sig_epoch,
      c5_drained_epoch' = c5_drained_epoch, c5_fork_lock_acq' = c5_fork_lock_acq,
      c6_slot1' = c6_slot1, c6_slot2' = c6_slot2, c6_exp1' = c6_exp1, c6_exp2' = c6_exp2,
    }
  }

  action c4_gc_step = all {
    if (c4_gc_active) true else ((c4_leaf_holders == 0) or not(leaf_lock_blocks_safepoint)),
    c4_gc_active' = not(c4_gc_active),
    c4_leaf_holders' = c4_leaf_holders,
    c4_deadlock' = (c4_deadlock or (not(c4_gc_active) and c4_leaf_holders > 0)),
    c1_fn_active' = c1_fn_active, c1_ptr_live' = c1_ptr_live,
    c1_exec_count' = c1_exec_count, c1_null_call' = c1_null_call,
    c2_phase' = c2_phase, c2_active_init' = c2_active_init,
    c2_ready_ever' = c2_ready_ever, c2_stale_read' = c2_stale_read,
    c3_base_alive' = c3_base_alive, c3_borrows' = c3_borrows,
    c3_freed' = c3_freed, c3_free_count' = c3_free_count, c3_uaf' = c3_uaf,
    c5_parent_lock' = c5_parent_lock, c5_sig_epoch' = c5_sig_epoch,
    c5_drained_epoch' = c5_drained_epoch, c5_fork_lock_acq' = c5_fork_lock_acq,
    c6_slot1' = c6_slot1, c6_slot2' = c6_slot2, c6_exp1' = c6_exp1, c6_exp2' = c6_exp2,
  }

  // Class 5 step: signal epoch + fork child reset while parent lock toggled
  action c5_boundary_step = {
    nondet kind = Set("lock", "sig", "drain", "fork").oneOf()
    all {
      c5_parent_lock' = if (kind == "lock") not(c5_parent_lock) else c5_parent_lock,
      c5_sig_epoch' = if (kind == "sig" and c5_sig_epoch < 2) c5_sig_epoch + 1 else c5_sig_epoch,
      c5_drained_epoch' = if (kind == "drain" and not(c5_parent_lock)) c5_sig_epoch else c5_drained_epoch,
      c5_fork_lock_acq' = if (kind == "fork" and not(fork_child_lock_free) and c5_parent_lock) c5_fork_lock_acq + 1 else c5_fork_lock_acq,
      c1_fn_active' = c1_fn_active, c1_ptr_live' = c1_ptr_live,
      c1_exec_count' = c1_exec_count, c1_null_call' = c1_null_call,
      c2_phase' = c2_phase, c2_active_init' = c2_active_init,
      c2_ready_ever' = c2_ready_ever, c2_stale_read' = c2_stale_read,
      c3_base_alive' = c3_base_alive, c3_borrows' = c3_borrows,
      c3_freed' = c3_freed, c3_free_count' = c3_free_count, c3_uaf' = c3_uaf,
      c4_leaf_holders' = c4_leaf_holders, c4_gc_active' = c4_gc_active, c4_deadlock' = c4_deadlock,
      c6_slot1' = c6_slot1, c6_slot2' = c6_slot2, c6_exp1' = c6_exp1, c6_exp2' = c6_exp2,
    }
  }

  // Class 6 step: per-owner isolated writes vs shared global clobber
  action c6_owner_write_step = {
    nondet owner = Set(1, 2).oneOf()
    nondet v = Set(1, 2).oneOf()
    all {
      c6_slot1' = if (owner == 1) v else (if (per_owner_isolated) c6_slot1 else v),
      c6_slot2' = if (owner == 2) v else (if (per_owner_isolated) c6_slot2 else v),
      c6_exp1' = if (owner == 1) v else c6_exp1,
      c6_exp2' = if (owner == 2) v else c6_exp2,
      c1_fn_active' = c1_fn_active, c1_ptr_live' = c1_ptr_live,
      c1_exec_count' = c1_exec_count, c1_null_call' = c1_null_call,
      c2_phase' = c2_phase, c2_active_init' = c2_active_init,
      c2_ready_ever' = c2_ready_ever, c2_stale_read' = c2_stale_read,
      c3_base_alive' = c3_base_alive, c3_borrows' = c3_borrows,
      c3_freed' = c3_freed, c3_free_count' = c3_free_count, c3_uaf' = c3_uaf,
      c4_leaf_holders' = c4_leaf_holders, c4_gc_active' = c4_gc_active, c4_deadlock' = c4_deadlock,
      c5_parent_lock' = c5_parent_lock, c5_sig_epoch' = c5_sig_epoch,
      c5_drained_epoch' = c5_drained_epoch, c5_fork_lock_acq' = c5_fork_lock_acq,
    }
  }

  action step = any {
    c1_claim_step,
    c2_begin_step,
    c2_finish_step,
    c3_borrow_step,
    c3_drop_base_step,
    c3_drop_borrow_step,
    c4_leaf_toggle_step,
    c4_gc_step,
    c5_boundary_step,
    c6_owner_write_step,
  }

  val inv_c1 = c1_exec_count <= 1 and not(c1_null_call)
  val inv_c2 = c2_active_init <= 1 and (c2_ready_ever implies c2_phase == 2) and not(c2_stale_read)
  val inv_c3 = not(c3_uaf) and c3_free_count <= 1
  val inv_c4 = not(c4_deadlock) and (c4_gc_active implies c4_leaf_holders == 0)
  val inv_c5 = c5_fork_lock_acq == 0 and c5_drained_epoch <= c5_sig_epoch
  val inv_c6 = c6_slot1 == c6_exp1 and c6_slot2 == c6_exp2
  val inv_all = inv_c1 and inv_c2 and inv_c3 and inv_c4 and inv_c5 and inv_c6
}
