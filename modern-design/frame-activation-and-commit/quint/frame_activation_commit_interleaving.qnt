// Zero-Mirror Quint interleaving spec for frame activation, split commit & GC forwarding.
// Complements unbounded Lean 4 proofs in FrameActivationCommitLaws.lean.
//
// Red-team mutants verified to fail (`[NEG-CAUGHT]`):
//   1. `forbid_dual_return_grant = false` -> both local and remote return grants issued
//   2. `enforce_runtime_gc_exclusion = false` -> GC forwards while runtime gate is active
//   3. `forbid_recopy_after_gc = false` -> private copy re-allocated after GC relocation

module frame_activation_commit_interleaving {
  val forbid_dual_return_grant = true
  val enforce_runtime_gc_exclusion = true
  val forbid_recopy_after_gc = true

  var runtime_gate: bool
  var gc_active: bool
  var copy_ops: int
  var copy_rev: int
  var revision: int
  var local_grants: int
  var remote_grants: int
  var decision: str

  action init = all {
    runtime_gate' = false,
    gc_active' = false,
    copy_ops' = 0,
    copy_rev' = 0,
    revision' = 0,
    local_grants' = 0,
    remote_grants' = 0,
    decision' = "undecided",
  }

  action enter_runtime = all {
    not(runtime_gate),
    if (enforce_runtime_gc_exclusion) not(gc_active) else true,
    runtime_gate' = true,
    gc_active' = gc_active, copy_ops' = copy_ops, copy_rev' = copy_rev,
    revision' = revision, local_grants' = local_grants,
    remote_grants' = remote_grants, decision' = decision,
  }

  action leave_runtime = all {
    runtime_gate,
    runtime_gate' = false,
    gc_active' = gc_active, copy_ops' = copy_ops, copy_rev' = copy_rev,
    revision' = revision, local_grants' = local_grants,
    remote_grants' = remote_grants, decision' = decision,
  }

  action allocate_copy = all {
    runtime_gate,
    if (forbid_recopy_after_gc) copy_ops == 0 else copy_ops < 2,
    copy_ops' = copy_ops + 1,
    copy_rev' = revision,
    runtime_gate' = runtime_gate, gc_active' = gc_active,
    revision' = revision, local_grants' = local_grants,
    remote_grants' = remote_grants, decision' = decision,
  }

  action commit_split = all {
    runtime_gate,
    copy_ops == 1,
    local_grants == 0,
    decision == "undecided",
    decision' = "committed",
    runtime_gate' = runtime_gate, gc_active' = gc_active,
    copy_ops' = copy_ops, copy_rev' = copy_rev, revision' = revision,
    local_grants' = local_grants, remote_grants' = remote_grants,
  }

  action grant_local = all {
    runtime_gate,
    if (forbid_dual_return_grant) (decision != "committed" and local_grants + remote_grants == 0) else local_grants < 2,
    local_grants' = local_grants + 1,
    runtime_gate' = runtime_gate, gc_active' = gc_active,
    copy_ops' = copy_ops, copy_rev' = copy_rev, revision' = revision,
    remote_grants' = remote_grants, decision' = decision,
  }

  action grant_remote = all {
    runtime_gate,
    decision == "committed",
    if (forbid_dual_return_grant) (local_grants + remote_grants == 0) else remote_grants < 2,
    remote_grants' = remote_grants + 1,
    runtime_gate' = runtime_gate, gc_active' = gc_active,
    copy_ops' = copy_ops, copy_rev' = copy_rev, revision' = revision,
    local_grants' = local_grants, decision' = decision,
  }

  action enter_gc = all {
    not(gc_active),
    if (enforce_runtime_gc_exclusion) not(runtime_gate) else true,
    gc_active' = true,
    runtime_gate' = runtime_gate, copy_ops' = copy_ops, copy_rev' = copy_rev,
    revision' = revision, local_grants' = local_grants,
    remote_grants' = remote_grants, decision' = decision,
  }

  action forward_gc = all {
    gc_active,
    revision < 3,
    revision' = revision + 1,
    copy_rev' = if (copy_ops == 1) revision + 1 else copy_rev,
    runtime_gate' = runtime_gate, gc_active' = gc_active,
    copy_ops' = copy_ops, local_grants' = local_grants,
    remote_grants' = remote_grants, decision' = decision,
  }

  action leave_gc = all {
    gc_active,
    gc_active' = false,
    runtime_gate' = runtime_gate, copy_ops' = copy_ops, copy_rev' = copy_rev,
    revision' = revision, local_grants' = local_grants,
    remote_grants' = remote_grants, decision' = decision,
  }

  action stutter = all {
    runtime_gate' = runtime_gate, gc_active' = gc_active,
    copy_ops' = copy_ops, copy_rev' = copy_rev, revision' = revision,
    local_grants' = local_grants, remote_grants' = remote_grants, decision' = decision,
  }

  action step = any {
    enter_runtime,
    leave_runtime,
    allocate_copy,
    commit_split,
    grant_local,
    grant_remote,
    enter_gc,
    forward_gc,
    leave_gc,
    stutter,
  }

  val inv_runtime_gc_excl = not(runtime_gate and gc_active)
  val inv_single_grant = local_grants + remote_grants <= 1
  val inv_no_local_after_commit = (decision == "committed") implies (local_grants == 0)
  val inv_single_copy = copy_ops <= 1 and ((copy_ops == 1) implies (copy_rev == revision))

  val inv_all = and {
    inv_runtime_gc_excl,
    inv_single_grant,
    inv_no_local_after_commit,
    inv_single_copy,
  }
}
