// Zero-Mirror Quint interleaving spec for continuation restore & guard admission.
// Complements unbounded Lean 4 proofs in ContinuationRestoreGuardsLaws.lean.
//
// Red-team mutants verified to fail (`[NEG-CAUGHT]`):
//   1. `require_headroom_bounds = false` -> slot admitted without 4 <= r and r + 8 <= cap
//   2. `forbid_accept_on_oversize_or_fail = false` -> oversize/failed restore accepted
//   3. `deny_frozen_mutation = false` -> direct mutation corrupts frozen continuation

module continuation_restore_guards_interleaving {
  val require_headroom_bounds = true
  val forbid_accept_on_oversize_or_fail = true
  val deny_frozen_mutation = true

  var frozen: bool
  var oversize: bool
  var alloc_failed: bool
  var slot0_ready: bool
  var slot1_ready: bool
  var r0: int
  var r1: int
  var cap0: int
  var cap1: int
  var outcome: str
  var mutated_frozen: bool

  action init = all {
    frozen' = false,
    oversize' = false,
    alloc_failed' = false,
    slot0_ready' = false,
    slot1_ready' = false,
    r0' = 0,
    r1' = 0,
    cap0' = 0,
    cap1' = 0,
    outcome' = "pending",
    mutated_frozen' = false,
  }

  action freeze_normal = all {
    not(frozen),
    frozen' = true,
    oversize' = false,
    alloc_failed' = alloc_failed,
    slot0_ready' = slot0_ready,
    slot1_ready' = slot1_ready,
    r0' = r0, r1' = r1, cap0' = cap0, cap1' = cap1,
    outcome' = outcome,
    mutated_frozen' = mutated_frozen,
  }

  action freeze_oversize = all {
    not(frozen),
    frozen' = true,
    oversize' = true,
    alloc_failed' = alloc_failed,
    slot0_ready' = slot0_ready,
    slot1_ready' = slot1_ready,
    r0' = r0, r1' = r1, cap0' = cap0, cap1' = cap1,
    outcome' = outcome,
    mutated_frozen' = mutated_frozen,
  }

  action prepare_slot0 = all {
    frozen,
    outcome == "pending",
    not(slot0_ready),
    if (forbid_accept_on_oversize_or_fail) not(oversize) else true,
    if (require_headroom_bounds) all {
      r0' = 4, cap0' = 16,
    } else all {
      r0' = 2, cap0' = 8,
    },
    slot0_ready' = true,
    frozen' = frozen, oversize' = oversize, alloc_failed' = alloc_failed,
    slot1_ready' = slot1_ready, r1' = r1, cap1' = cap1,
    outcome' = outcome, mutated_frozen' = mutated_frozen,
  }

  action prepare_slot1 = all {
    frozen,
    outcome == "pending",
    not(slot1_ready),
    if (forbid_accept_on_oversize_or_fail) not(oversize) else true,
    if (require_headroom_bounds) all {
      r1' = 6, cap1' = 16,
    } else all {
      r1' = 10, cap1' = 12,
    },
    slot1_ready' = true,
    frozen' = frozen, oversize' = oversize, alloc_failed' = alloc_failed,
    slot0_ready' = slot0_ready, r0' = r0, cap0' = cap0,
    outcome' = outcome, mutated_frozen' = mutated_frozen,
  }

  action seal_accept = all {
    frozen,
    outcome == "pending",
    slot0_ready,
    slot1_ready,
    if (forbid_accept_on_oversize_or_fail) (not(oversize) and not(alloc_failed)) else true,
    outcome' = "accepted",
    frozen' = frozen, oversize' = oversize, alloc_failed' = alloc_failed,
    slot0_ready' = slot0_ready, slot1_ready' = slot1_ready,
    r0' = r0, r1' = r1, cap0' = cap0, cap1' = cap1,
    mutated_frozen' = mutated_frozen,
  }

  action seal_reject = all {
    frozen,
    outcome == "pending",
    outcome' = "rejected",
    frozen' = frozen, oversize' = oversize, alloc_failed' = alloc_failed,
    slot0_ready' = slot0_ready, slot1_ready' = slot1_ready,
    r0' = r0, r1' = r1, cap0' = cap0, cap1' = cap1,
    mutated_frozen' = mutated_frozen,
  }

  action alloc_fail = all {
    outcome == "pending",
    alloc_failed' = true,
    outcome' = if (forbid_accept_on_oversize_or_fail) "rejected" else outcome,
    frozen' = frozen, oversize' = oversize,
    slot0_ready' = slot0_ready, slot1_ready' = slot1_ready,
    r0' = r0, r1' = r1, cap0' = cap0, cap1' = cap1,
    mutated_frozen' = mutated_frozen,
  }

  action try_mutate = all {
    frozen,
    mutated_frozen' = (mutated_frozen or not(deny_frozen_mutation)),
    frozen' = frozen, oversize' = oversize, alloc_failed' = alloc_failed,
    slot0_ready' = slot0_ready, slot1_ready' = slot1_ready,
    r0' = r0, r1' = r1, cap0' = cap0, cap1' = cap1,
    outcome' = outcome,
  }

  action stutter = all {
    frozen' = frozen, oversize' = oversize, alloc_failed' = alloc_failed,
    slot0_ready' = slot0_ready, slot1_ready' = slot1_ready,
    r0' = r0, r1' = r1, cap0' = cap0, cap1' = cap1,
    outcome' = outcome, mutated_frozen' = mutated_frozen,
  }

  action step = any {
    freeze_normal,
    freeze_oversize,
    prepare_slot0,
    prepare_slot1,
    seal_accept,
    seal_reject,
    alloc_fail,
    try_mutate,
    stutter,
  }

  val inv_no_frozen_mutation = not(mutated_frozen)
  val inv_accepted_bounds = (outcome == "accepted") implies (
    frozen and not(oversize) and not(alloc_failed) and
    slot0_ready and slot1_ready and
    4 <= r0 and 4 <= r1 and r0 + 8 <= cap0 and r1 + 8 <= cap1
  )

  val inv_all = and {
    inv_no_frozen_mutation,
    inv_accepted_bounds,
  }
}
