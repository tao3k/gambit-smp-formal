// Auto-generated via LeanPoo.Quint.Loader (common/lean/QuintConcurrencyExtensions.lean)

module fiber_parker_inflight_wake_coalescing_ext {
  import fiber_parker_inflight_wake_coalescing_smp.* from "./fiber_parker_inflight_wake_coalescing"

  action stepNeg_wake_overshoot = any { step, buggy_wake_overshoot }
  action stepNeg_shutdown_leaves_sleeper_stranded = any { step, buggy_shutdown_leaves_sleeper_stranded }

  action buggy_wake_overshoot: bool = all {
    not(last_wake_overshoot),
    last_wake_overshoot' = true,
    c_state' = c_state, saved_seq' = saved_seq, dq_cnt' = dq_cnt, waiters' = waiters, waking' = waking, seq' = seq,
    searching' = searching, global_cnt' = global_cnt, shutdown' = shutdown, shard_owner' = shard_owner, shard_sleeping' = shard_sleeping, shard_ready' = shard_ready,
  }

  action buggy_shutdown_leaves_sleeper_stranded: bool = all {
    (waiters > 0),
    not(shutdown),
    shutdown' = true,
    c_state' = c_state, saved_seq' = saved_seq, dq_cnt' = dq_cnt, waiters' = waiters, waking' = waking, seq' = seq,
    searching' = searching, global_cnt' = global_cnt, shard_owner' = shard_owner, shard_sleeping' = shard_sleeping, shard_ready' = shard_ready, last_wake_overshoot' = last_wake_overshoot,
  }

  run parkSleepWakeAndShutdownTest =
    init
      .then(pushLocalTask(0))
      .then(popTask(0))
      .then(beginParkerWait(0))
      .then(enterParkerSleep(0))
      .then(externalPushGlobal)
      .then(finishParkerWait(0))
      .then(triggerShutdown)
      .expect((invAll and shutdown))

  run redTeamWakeOvershootKilledTest =
    init
      .then(buggy_wake_overshoot)
      .expect(not(invAll))

  run redTeamStrandedSleeperOnShutdownKilledTest =
    init
      .then(beginParkerWait(0))
      .then(enterParkerSleep(0))
      .then(buggy_shutdown_leaves_sleeper_stranded)
      .expect(not(invAll))
}
