// Reusable top-level architectural trait invariants and capability predicates
// imported by both `common/quint/` state-machine contracts and track-specific
// Quint models (Official Gambit SMP & Modern Design).
module architecture_traits {
  // Trait 1: Exclusive ownership transfer (single-winner atomic claim/release)
  pure def ownership_transfer_inv(
    claimable: bool,
    payload_live: bool,
    claim_count: int,
    null_call: bool
  ): bool = all {
    claim_count <= 1,
    claimable == (claim_count == 0),
    claimable implies payload_live,
    not(null_call),
  }

  // Trait 2: Monotonic 3-state publication lattice (0=uninit, 1=initing, 2=ready)
  pure def monotonic_publication_inv(
    phase: int,
    active_init: int,
    ever_published: bool
  ): bool = all {
    active_init <= 1,
    (phase == 1) == (active_init == 1),
    ever_published implies (phase == 2),
    (phase == 2) implies (active_init == 0),
  }

  // Trait 3: Reference-counted reclamation (zero UAF, at-most-once free)
  pure def refcount_reclamation_inv(
    base_alive: bool,
    borrows: int,
    reclaimed: bool,
    reclaim_count: int,
    uaf: bool
  ): bool = all {
    reclaim_count <= 1,
    reclaimed == (reclaim_count == 1),
    reclaimed implies (not(base_alive) and borrows == 0),
    not(uaf),
  }

  // Trait 4: Leaf-lock vs GC-safepoint disjointness
  pure def safepoint_lock_inv(
    leaf_holders: int,
    gc_active: bool,
    deadlock: bool
  ): bool = all {
    gc_active implies (leaf_holders == 0),
    not(deadlock),
  }

  // Trait 5: Execution-context capability predicate (mutator / async_signal / post_fork_child)
  pure def context_op_permitted(ctx: str, op: str): bool =
    if (ctx == "mutator") true
    else if (ctx == "async_signal") (op == "atomic_signal_bump")
    else if (ctx == "post_fork_child") (op == "lock_free_reset")
    else false

  pure def context_boundary_inv(
    signal_epoch: int,
    drained_epoch: int,
    unsafe_ops: int
  ): bool = all {
    drained_epoch <= signal_epoch,
    unsafe_ops == 0,
  }

  // Trait 6: Owner-partitioned state isolation
  pure def owner_partition_inv(
    slot1: int,
    slot2: int,
    exp1: int,
    exp2: int
  ): bool = all {
    slot1 == exp1,
    slot2 == exp2,
  }
}
