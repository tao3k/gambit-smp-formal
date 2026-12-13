// Multi-actor concurrent interleaving model for Oneshot vs. Multishot CAS
// Promotion Race (2 concurrent threads racing to consume-oneshot OR freeze-promote
// the same continuation) and Modal Capability Region LIFO escape prevention.
// Unbounded list/epoch/nesting laws live in `lean/SnapshotAndCapabilityLaws.lean`.

module multishot_freeze_and_cap_interleaving {
  // Shared continuation state raced by 2 actors (T1 and T2)
  var cont_state: int      // 0=liveOneshot, 1=consumedOneshot, 2=frozenMultishot
  var t1_resumed: bool
  var t2_resumed: bool
  var oneshot_wins: int
  var replay_count: int
  var inplace_writes: int

  // Nested modal capability region state
  var region_depth: int
  var active_cap_max: int

  action init = all {
    cont_state' = 0,
    t1_resumed' = false,
    t2_resumed' = false,
    oneshot_wins' = 0,
    replay_count' = 0,
    inplace_writes' = 0,
    region_depth' = 0,
    active_cap_max' = 0,
  }

  // Thread 1 CAS-claims liveOneshot -> consumedOneshot
  action t1_cas_oneshot = all {
    cont_state == 0,
    not(t1_resumed),
    cont_state' = 1,
    t1_resumed' = true,
    oneshot_wins' = oneshot_wins + 1,
    t2_resumed' = t2_resumed,
    replay_count' = replay_count,
    inplace_writes' = inplace_writes,
    region_depth' = region_depth,
    active_cap_max' = active_cap_max,
  }

  // Thread 2 CAS-claims liveOneshot -> consumedOneshot
  action t2_cas_oneshot = all {
    cont_state == 0,
    not(t2_resumed),
    cont_state' = 1,
    t2_resumed' = true,
    oneshot_wins' = oneshot_wins + 1,
    t1_resumed' = t1_resumed,
    replay_count' = replay_count,
    inplace_writes' = inplace_writes,
    region_depth' = region_depth,
    active_cap_max' = active_cap_max,
  }

  // Thread 1 or 2 CAS-promotes liveOneshot -> frozenMultishot (freezing buffer before any replay)
  action cas_freeze_promote = all {
    cont_state == 0,
    cont_state' = 2,
    inplace_writes' = 0,
    t1_resumed' = t1_resumed,
    t2_resumed' = t2_resumed,
    oneshot_wins' = oneshot_wins,
    replay_count' = replay_count,
    region_depth' = region_depth,
    active_cap_max' = active_cap_max,
  }

  // Concurrent read-only multishot replays by T1/T2 once frozen
  action concurrent_replay = all {
    cont_state == 2,
    replay_count < 3,
    replay_count' = replay_count + 1,
    cont_state' = cont_state,
    t1_resumed' = t1_resumed,
    t2_resumed' = t2_resumed,
    oneshot_wins' = oneshot_wins,
    inplace_writes' = inplace_writes,
    region_depth' = region_depth,
    active_cap_max' = active_cap_max,
  }

  action enter_region = all {
    region_depth < 3,
    region_depth' = region_depth + 1,
    active_cap_max' = active_cap_max,
    cont_state' = cont_state,
    t1_resumed' = t1_resumed,
    t2_resumed' = t2_resumed,
    oneshot_wins' = oneshot_wins,
    replay_count' = replay_count,
    inplace_writes' = inplace_writes,
  }

  action mint_capability = all {
    region_depth > 0,
    active_cap_max' = region_depth,
    region_depth' = region_depth,
    cont_state' = cont_state,
    t1_resumed' = t1_resumed,
    t2_resumed' = t2_resumed,
    oneshot_wins' = oneshot_wins,
    replay_count' = replay_count,
    inplace_writes' = inplace_writes,
  }

  action revoke_top_capability = all {
    active_cap_max > 0,
    active_cap_max' = active_cap_max - 1,
    region_depth' = region_depth,
    cont_state' = cont_state,
    t1_resumed' = t1_resumed,
    t2_resumed' = t2_resumed,
    oneshot_wins' = oneshot_wins,
    replay_count' = replay_count,
    inplace_writes' = inplace_writes,
  }

  action exit_region = all {
    region_depth > 0,
    active_cap_max < region_depth,
    region_depth' = region_depth - 1,
    active_cap_max' = active_cap_max,
    cont_state' = cont_state,
    t1_resumed' = t1_resumed,
    t2_resumed' = t2_resumed,
    oneshot_wins' = oneshot_wins,
    replay_count' = replay_count,
    inplace_writes' = inplace_writes,
  }

  action step = any {
    t1_cas_oneshot,
    t2_cas_oneshot,
    cas_freeze_promote,
    concurrent_replay,
    enter_region,
    mint_capability,
    revoke_top_capability,
    exit_region,
  }

  val inv_oneshot_mutex = oneshot_wins <= 1 and not(t1_resumed and t2_resumed) and (cont_state == 1 implies replay_count == 0)
  val inv_frozen_immutable = cont_state == 2 implies (oneshot_wins == 0 and inplace_writes == 0)
  val inv_capability_scoped = active_cap_max <= region_depth
  val inv_all = inv_oneshot_mutex and inv_frozen_immutable and inv_capability_scoped

  // Red-team mutants
  action mutant_double_oneshot_resume = all {
    cont_state == 1,
    t1_resumed,
    not(t2_resumed),
    t2_resumed' = true,
    oneshot_wins' = oneshot_wins + 1,
    cont_state' = cont_state,
    t1_resumed' = t1_resumed,
    replay_count' = replay_count,
    inplace_writes' = inplace_writes,
    region_depth' = region_depth,
    active_cap_max' = active_cap_max,
  }

  action mutant_inplace_rewind_on_frozen = all {
    cont_state == 2,
    inplace_writes' = inplace_writes + 1,
    cont_state' = cont_state,
    t1_resumed' = t1_resumed,
    t2_resumed' = t2_resumed,
    oneshot_wins' = oneshot_wins,
    replay_count' = replay_count,
    region_depth' = region_depth,
    active_cap_max' = active_cap_max,
  }

  action mutant_capability_escapes_region = all {
    region_depth > 0,
    active_cap_max == region_depth,
    region_depth' = region_depth - 1,
    active_cap_max' = active_cap_max,
    cont_state' = cont_state,
    t1_resumed' = t1_resumed,
    t2_resumed' = t2_resumed,
    oneshot_wins' = oneshot_wins,
    replay_count' = replay_count,
    inplace_writes' = inplace_writes,
  }

  action step_mutant_double_resume = any { step, mutant_double_oneshot_resume }
  action step_mutant_frozen_write  = any { step, mutant_inplace_rewind_on_frozen }
  action step_mutant_cap_escape    = any { step, mutant_capability_escapes_region }
}
