// Multi-actor interleaving contract for Execution-Boundary & Isolation Traits:
//   1. Leaf-lock vs GC-safepoint disjointness
//   2. Typed execution-context capability boundary (mutator / async_signal / post_fork_child)
//   3. Owner-partitioned state isolation
// Imports shared architectural invariants from `./architecture_traits`.
module safepoint_context_boundary_contracts {
  import architecture_traits.* from "./architecture_traits"

  // Mutant switches (all true in positive specification)
  val enforce_safepoint_disjoint = true
  val enforce_context_capability = true
  val enforce_owner_partition = true

  // Leaf-lock vs safepoint state
  var leaf_holders: int
  var gc_active: bool
  var deadlock: bool

  // Execution-context boundary state
  var parent_lock_held: bool
  var signal_epoch: int
  var drained_epoch: int
  var unsafe_ops: int

  // Owner-partitioned state (two distinct owners)
  var slot1: int
  var slot2: int
  var exp1: int
  var exp2: int

  action init = all {
    leaf_holders' = 0,
    gc_active' = false,
    deadlock' = false,
    parent_lock_held' = false,
    signal_epoch' = 0,
    drained_epoch' = 0,
    unsafe_ops' = 0,
    slot1' = 0,
    slot2' = 0,
    exp1' = 0,
    exp2' = 0,
  }

  action leaf_lock_toggle_step = {
    nondet acq = Set(true, false).oneOf()
    all {
      if (acq) (not(gc_active) and leaf_holders < 2) else (leaf_holders > 0),
      leaf_holders' = if (acq) leaf_holders + 1 else leaf_holders - 1,
      gc_active' = gc_active,
      deadlock' = deadlock,
      parent_lock_held' = parent_lock_held, signal_epoch' = signal_epoch,
      drained_epoch' = drained_epoch, unsafe_ops' = unsafe_ops,
      slot1' = slot1, slot2' = slot2, exp1' = exp1, exp2' = exp2,
    }
  }

  action gc_safepoint_step = all {
    if (gc_active) true else ((leaf_holders == 0) or not(enforce_safepoint_disjoint)),
    gc_active' = not(gc_active),
    leaf_holders' = leaf_holders,
    deadlock' = (deadlock or (not(gc_active) and leaf_holders > 0)),
    parent_lock_held' = parent_lock_held, signal_epoch' = signal_epoch,
    drained_epoch' = drained_epoch, unsafe_ops' = unsafe_ops,
    slot1' = slot1, slot2' = slot2, exp1' = exp1, exp2' = exp2,
  }

  action context_boundary_step = {
    nondet ctx = Set("mutator", "async_signal", "post_fork_child").oneOf()
    nondet op = Set("atomic_signal_bump", "acquire_runtime_lock", "lock_free_reset").oneOf()
    val allowed = context_op_permitted(ctx, op)
    all {
      allowed or not(enforce_context_capability),
      parent_lock_held' = if (ctx == "mutator" and op == "acquire_runtime_lock") not(parent_lock_held) else parent_lock_held,
      signal_epoch' = if (op == "atomic_signal_bump" and signal_epoch < 2) signal_epoch + 1 else signal_epoch,
      drained_epoch' = if (ctx == "mutator" and op == "lock_free_reset" and not(parent_lock_held)) signal_epoch else drained_epoch,
      unsafe_ops' = if (not(allowed)) unsafe_ops + 1 else unsafe_ops,
      leaf_holders' = leaf_holders, gc_active' = gc_active, deadlock' = deadlock,
      slot1' = slot1, slot2' = slot2, exp1' = exp1, exp2' = exp2,
    }
  }

  action owner_partition_write_step = {
    nondet owner = Set(1, 2).oneOf()
    nondet v = Set(1, 2).oneOf()
    all {
      slot1' = if (owner == 1) v else (if (enforce_owner_partition) slot1 else v),
      slot2' = if (owner == 2) v else (if (enforce_owner_partition) slot2 else v),
      exp1' = if (owner == 1) v else exp1,
      exp2' = if (owner == 2) v else exp2,
      leaf_holders' = leaf_holders, gc_active' = gc_active, deadlock' = deadlock,
      parent_lock_held' = parent_lock_held, signal_epoch' = signal_epoch,
      drained_epoch' = drained_epoch, unsafe_ops' = unsafe_ops,
    }
  }

  action step = any {
    leaf_lock_toggle_step,
    gc_safepoint_step,
    context_boundary_step,
    owner_partition_write_step,
  }

  val inv_all = all {
    safepoint_lock_inv(leaf_holders, gc_active, deadlock),
    context_boundary_inv(signal_epoch, drained_epoch, unsafe_ops),
    owner_partition_inv(slot1, slot2, exp1, exp2),
  }
}
