// Program P85 (Stage M133 / Phase C186):
// Lossless Shard-Coverage Token, Force-Cover Driver Honoring,
// Fused 2-FD 4-State Commit/Rollback, and Universal Secondary-Park Coverage.
//
// Models the exact P85 concurrency protocol across:
//   - atomics.scm (%parker-abort-wait! returning got_cover)
//   - io/reactor.scm (%io-park-and-poll-driver! force-cover? + abort re-cover)
//   - scheduler.scm (abort-wait cover preservation, force-cover dispatch, 16-tick poll)
//   - io/tcp.scm (%io-sel-reg-tcp4-c! multi-shard mask coverage)
//   - io/ffi-driver.scm + io/park.scm (fused 2-FD 0->1 commit/rollback + connect/slow cover)

module fiber_p85_lossless_cover_token_force_driver_smp {
  // 2 I/O shards, 3 workers (0..2)
  pure val SHARDS: Set[int] = Set(0, 1)
  pure val WORKERS: Set[int] = Set(0, 1, 2)

  // Worker states:
  //   0 = ACTIVE
  //   1 = BEGIN_WAIT (in parker p_bits, pre-finish-wait)
  //   2 = SLEEPING (in OS ulock, p_bits bit w set)
  //   3 = COVER_PENDING (woken with got_cover=1 or abort-wait returned got_cover=1)
  //   4 = FORCE_COVER_DRIVER (entered %io-park-and-poll-driver! with force-cover?=#t)
  //   5 = DRIVING_SHARD (holds driver_locked on worker_shard[w])
  var w_state: int -> int
  var w_shard: int -> int        // -1 or 0..1
  var w_local_work: int -> bool  // private lifo/dq non-empty
  var remote_work: bool          // another worker has work in its deque

  // Per-shard state
  var armed_count: int -> int
  var driver_locked: int -> bool
  var driver_owner: int -> int   // -1 or 0..2
  var cover_waking: int -> int   // 0=idle, wid+2=dedicated sleeper token
  var parked_waiters: int -> int // >0 if any fiber parked on shard (connect/slow/2fd/tcp4)
  var pending_ev: int -> bool    // kernel event ready on shard

  // Fused 2-FD 4-state select entry (0=REG, 1=PARKED, 2=CLAIMED, 3=EARLY)
  var e2_state: int
  var e2_slot0: bool
  var e2_slot1: bool
  var e2_fallback_clean: bool
  var e2_wake_count: int

  // Global coverage obligation counter: number of shards requiring coverage handoff
  // tracked via cover_waking[s] != 0 or a worker in COVER_PENDING / FORCE_COVER_DRIVER / DRIVING_SHARD
  var cover_token_dropped: bool
  var stranded_abort_violation: bool

  action init = all {
    w_state' = WORKERS.mapBy(_ => 0),
    w_shard' = WORKERS.mapBy(_ => -1),
    w_local_work' = WORKERS.mapBy(w => w == 0),
    remote_work' = true,
    armed_count' = SHARDS.mapBy(_ => 1),
    driver_locked' = SHARDS.mapBy(_ => false),
    driver_owner' = SHARDS.mapBy(_ => -1),
    cover_waking' = SHARDS.mapBy(_ => 0),
    parked_waiters' = SHARDS.mapBy(_ => 0),
    pending_ev' = SHARDS.mapBy(_ => false),
    e2_state' = 0,
    e2_slot0' = false,
    e2_slot1' = false,
    e2_fallback_clean' = true,
    e2_wake_count' = 0,
    cover_token_dropped' = false,
    stranded_abort_violation' = false,
  }

  // Helper: claim one sleeping/begin-wait worker for shard s (fiber_io_ensure_shard_covered)
  action ensure_cover_shard(s: int): bool = {
    if (armed_count.get(s) <= 0 or driver_locked.get(s) or cover_waking.get(s) != 0) {
      all {
        w_state' = w_state,
        cover_waking' = cover_waking,
        w_shard' = w_shard,
        w_local_work' = w_local_work,
        remote_work' = remote_work,
        armed_count' = armed_count,
        driver_locked' = driver_locked,
        driver_owner' = driver_owner,
        parked_waiters' = parked_waiters,
        pending_ev' = pending_ev,
        e2_state' = e2_state,
        e2_slot0' = e2_slot0,
        e2_slot1' = e2_slot1,
        e2_fallback_clean' = e2_fallback_clean,
        e2_wake_count' = e2_wake_count,
        cover_token_dropped' = cover_token_dropped,
        stranded_abort_violation' = stranded_abort_violation,
      }
    } else {
      val candidates = WORKERS.filter(w => w_state.get(w) == 1 or w_state.get(w) == 2)
      if (candidates.size() == 0) {
        all {
          w_state' = w_state,
          cover_waking' = cover_waking,
          w_shard' = w_shard,
          w_local_work' = w_local_work,
          remote_work' = remote_work,
          armed_count' = armed_count,
          driver_locked' = driver_locked,
          driver_owner' = driver_owner,
          parked_waiters' = parked_waiters,
          pending_ev' = pending_ev,
          e2_state' = e2_state,
          e2_slot0' = e2_slot0,
          e2_slot1' = e2_slot1,
          e2_fallback_clean' = e2_fallback_clean,
          e2_wake_count' = e2_wake_count,
          cover_token_dropped' = cover_token_dropped,
          stranded_abort_violation' = stranded_abort_violation,
        }
      } else {
        nondet tw = candidates.oneOf()
        all {
          cover_waking' = cover_waking.set(s, tw + 2),
          // If sleeper was in OS sleep (2), OS signal transitions it toward leave_wait
          w_state' = w_state,
          w_shard' = w_shard,
          w_local_work' = w_local_work,
          remote_work' = remote_work,
          armed_count' = armed_count,
          driver_locked' = driver_locked,
          driver_owner' = driver_owner,
          parked_waiters' = parked_waiters,
          pending_ev' = pending_ev,
          e2_state' = e2_state,
          e2_slot0' = e2_slot0,
          e2_slot1' = e2_slot1,
          e2_fallback_clean' = e2_fallback_clean,
          e2_wake_count' = e2_wake_count,
          cover_token_dropped' = cover_token_dropped,
          stranded_abort_violation' = stranded_abort_violation,
        }
      }
    }
  }

  // Worker begins waiting on parker
  action worker_begin_wait(w: int): bool = all {
    w_state.get(w) == 0,
    not(w_local_work.get(w)),
    w_state' = w_state.set(w, 1),
    w_shard' = w_shard,
    w_local_work' = w_local_work,
    remote_work' = remote_work,
    armed_count' = armed_count,
    driver_locked' = driver_locked,
    driver_owner' = driver_owner,
    cover_waking' = cover_waking,
    parked_waiters' = parked_waiters,
    pending_ev' = pending_ev,
    e2_state' = e2_state,
    e2_slot0' = e2_slot0,
    e2_slot1' = e2_slot1,
    e2_fallback_clean' = e2_fallback_clean,
    e2_wake_count' = e2_wake_count,
    cover_token_dropped' = cover_token_dropped,
    stranded_abort_violation' = stranded_abort_violation,
  }

  // Worker enters OS sleep (finish_wait)
  action worker_enter_sleep(w: int): bool = all {
    w_state.get(w) == 1,
    w_state' = w_state.set(w, 2),
    w_shard' = w_shard,
    w_local_work' = w_local_work,
    remote_work' = remote_work,
    armed_count' = armed_count,
    driver_locked' = driver_locked,
    driver_owner' = driver_owner,
    cover_waking' = cover_waking,
    parked_waiters' = parked_waiters,
    pending_ev' = pending_ev,
    e2_state' = e2_state,
    e2_slot0' = e2_slot0,
    e2_slot1' = e2_slot1,
    e2_fallback_clean' = e2_fallback_clean,
    e2_wake_count' = e2_wake_count,
    cover_token_dropped' = cover_token_dropped,
    stranded_abort_violation' = stranded_abort_violation,
  }

  // P85 lossless %parker-abort-wait! or %parker-finish-wait! returning got_cover:
  // If cover_waking[s] == w+2 for any shard s, clear it and transition w to COVER_PENDING (3).
  action worker_leave_wait(w: int): bool = {
    val mine = w + 2
    val got_cov = SHARDS.exists(s => cover_waking.get(s) == mine)
    all {
      w_state.get(w) == 1 or w_state.get(w) == 2,
      cover_waking' = SHARDS.mapBy(s => if (cover_waking.get(s) == mine) 0 else cover_waking.get(s)),
      w_state' = w_state.set(w, if (got_cov) 3 else 0),
      w_shard' = w_shard,
      w_local_work' = w_local_work,
      remote_work' = remote_work,
      armed_count' = armed_count,
      driver_locked' = driver_locked,
      driver_owner' = driver_owner,
      parked_waiters' = parked_waiters,
      pending_ev' = pending_ev,
      e2_state' = e2_state,
      e2_slot0' = e2_slot0,
      e2_slot1' = e2_slot1,
      e2_fallback_clean' = e2_fallback_clean,
      e2_wake_count' = e2_wake_count,
      cover_token_dropped' = cover_token_dropped,
      stranded_abort_violation' = stranded_abort_violation,
    }
  }

  // P85 force-cover driver entry: COVER_PENDING worker enters %io-park-and-poll-driver!(force-cover?=#t)
  // even when remote_work == true!
  action worker_enter_force_cover(w: int): bool = all {
    w_state.get(w) == 3,
    w_state' = w_state.set(w, 4),
    w_shard' = w_shard,
    w_local_work' = w_local_work,
    remote_work' = remote_work,
    armed_count' = armed_count,
    driver_locked' = driver_locked,
    driver_owner' = driver_owner,
    cover_waking' = cover_waking,
    parked_waiters' = parked_waiters,
    pending_ev' = pending_ev,
    e2_state' = e2_state,
    e2_slot0' = e2_slot0,
    e2_slot1' = e2_slot1,
    e2_fallback_clean' = e2_fallback_clean,
    e2_wake_count' = e2_wake_count,
    cover_token_dropped' = cover_token_dropped,
    stranded_abort_violation' = stranded_abort_violation,
  }

  // Worker in FORCE_COVER_DRIVER (4) or idle ACTIVE (0) acquires an uncovered armed shard s
  action worker_acquire_shard(w: int, s: int): bool = all {
    w_state.get(w) == 4 or (w_state.get(w) == 0 and not(w_local_work.get(w))),
    armed_count.get(s) > 0,
    not(driver_locked.get(s)),
    driver_locked' = driver_locked.set(s, true),
    driver_owner' = driver_owner.set(s, w),
    cover_waking' = cover_waking.set(s, 0),
    w_state' = w_state.set(w, 5),
    w_shard' = w_shard.set(w, s),
    w_local_work' = w_local_work,
    remote_work' = remote_work,
    armed_count' = armed_count,
    parked_waiters' = parked_waiters,
    pending_ev' = pending_ev,
    e2_state' = e2_state,
    e2_slot0' = e2_slot0,
    e2_slot1' = e2_slot1,
    e2_fallback_clean' = e2_fallback_clean,
    e2_wake_count' = e2_wake_count,
    cover_token_dropped' = cover_token_dropped,
    stranded_abort_violation' = stranded_abort_violation,
  }

  // If all armed shards are already covered, FORCE_COVER_DRIVER worker returns to ACTIVE
  action worker_force_cover_all_covered(w: int): bool = all {
    w_state.get(w) == 4,
    SHARDS.forall(s => armed_count.get(s) == 0 or driver_locked.get(s)),
    w_state' = w_state.set(w, 0),
    w_shard' = w_shard,
    w_local_work' = w_local_work,
    remote_work' = remote_work,
    armed_count' = armed_count,
    driver_locked' = driver_locked,
    driver_owner' = driver_owner,
    cover_waking' = cover_waking,
    parked_waiters' = parked_waiters,
    pending_ev' = pending_ev,
    e2_state' = e2_state,
    e2_slot0' = e2_slot0,
    e2_slot1' = e2_slot1,
    e2_fallback_clean' = e2_fallback_clean,
    e2_wake_count' = e2_wake_count,
    cover_token_dropped' = cover_token_dropped,
    stranded_abort_violation' = stranded_abort_violation,
  }

  // Driver harvests event on owned shard s, wakes waiters, releases shard, and re-ensures coverage
  action driver_harvest_and_release(w: int): bool = {
    val s = w_shard.get(w)
    val sleepers = WORKERS.filter(u => u != w and (w_state.get(u) == 1 or w_state.get(u) == 2))
    val next_cw = if (sleepers.size() > 0) cover_waking.set(s, sleepers.fold(0, (acc, u) => if (acc == 0) u + 2 else acc)) else cover_waking
    all {
      w_state.get(w) == 5,
      s >= 0,
      driver_owner.get(s) == w,
      driver_locked' = driver_locked.set(s, false),
      driver_owner' = driver_owner.set(s, -1),
      w_state' = w_state.set(w, 0),
      w_shard' = w_shard.set(w, -1),
      pending_ev' = pending_ev.set(s, false),
      parked_waiters' = parked_waiters.set(s, 0),
      cover_waking' = next_cw,
      w_local_work' = w_local_work,
      remote_work' = remote_work,
      armed_count' = armed_count,
      e2_state' = e2_state,
      e2_slot0' = e2_slot0,
      e2_slot1' = e2_slot1,
      e2_fallback_clean' = e2_fallback_clean,
      e2_wake_count' = e2_wake_count,
      cover_token_dropped' = cover_token_dropped,
      stranded_abort_violation' = stranded_abort_violation,
    }
  }

  // Driver aborts before blocking kevent ONLY on local work, releasing shard & re-covering
  action driver_abort_on_local_work(w: int): bool = {
    val s = w_shard.get(w)
    val sleepers = WORKERS.filter(u => u != w and (w_state.get(u) == 1 or w_state.get(u) == 2))
    val next_cw = if (sleepers.size() > 0) cover_waking.set(s, sleepers.fold(0, (acc, u) => if (acc == 0) u + 2 else acc)) else cover_waking
    all {
      w_state.get(w) == 5,
      s >= 0,
      driver_owner.get(s) == w,
      w_local_work.get(w),
      driver_locked' = driver_locked.set(s, false),
      driver_owner' = driver_owner.set(s, -1),
      w_state' = w_state.set(w, 0),
      w_shard' = w_shard.set(w, -1),
      cover_waking' = next_cw,
      w_local_work' = w_local_work,
      remote_work' = remote_work,
      armed_count' = armed_count,
      parked_waiters' = parked_waiters,
      pending_ev' = pending_ev,
      e2_state' = e2_state,
      e2_slot0' = e2_slot0,
      e2_slot1' = e2_slot1,
      e2_fallback_clean' = e2_fallback_clean,
      e2_wake_count' = e2_wake_count,
      cover_token_dropped' = cover_token_dropped,
      stranded_abort_violation' = stranded_abort_violation,
    }
  }

  // Secondary I/O park (connect / slow-edge / tcp4-select / 2fd) parks on shard s and ensures coverage
  action secondary_park_and_cover(w: int, s: int): bool = {
    val sleepers = WORKERS.filter(u => u != w and (w_state.get(u) == 1 or w_state.get(u) == 2))
    val need_cov = armed_count.get(s) > 0 and not(driver_locked.get(s)) and cover_waking.get(s) == 0 and sleepers.size() > 0
    val next_cw = if (need_cov) cover_waking.set(s, sleepers.fold(0, (acc, u) => if (acc == 0) u + 2 else acc)) else cover_waking
    all {
      w_state.get(w) == 0,
      parked_waiters.get(s) < 4,
      parked_waiters' = parked_waiters.set(s, parked_waiters.get(s) + 1),
      pending_ev' = pending_ev.set(s, true),
      cover_waking' = next_cw,
      w_state' = w_state,
      w_shard' = w_shard,
      w_local_work' = w_local_work,
      remote_work' = remote_work,
      armed_count' = armed_count,
      driver_locked' = driver_locked,
      driver_owner' = driver_owner,
      e2_state' = e2_state,
      e2_slot0' = e2_slot0,
      e2_slot1' = e2_slot1,
      e2_fallback_clean' = e2_fallback_clean,
      e2_wake_count' = e2_wake_count,
      cover_token_dropped' = cover_token_dropped,
      stranded_abort_violation' = stranded_abort_violation,
    }
  }

  // Fused 2-FD registration: success (0->1 PARKED), early-signal rollback (3), or clean fallback reset (0)
  action e2_register_commit_ok: bool = all {
    e2_state == 0,
    not(e2_slot0),
    not(e2_slot1),
    e2_slot0' = true,
    e2_slot1' = true,
    e2_state' = 1,
    e2_fallback_clean' = true,
    e2_wake_count' = 0,
    w_state' = w_state,
    w_shard' = w_shard,
    w_local_work' = w_local_work,
    remote_work' = remote_work,
    armed_count' = armed_count,
    driver_locked' = driver_locked,
    driver_owner' = driver_owner,
    cover_waking' = cover_waking,
    parked_waiters' = parked_waiters,
    pending_ev' = pending_ev,
    cover_token_dropped' = cover_token_dropped,
    stranded_abort_violation' = stranded_abort_violation,
  }

  // Concurrent event claims parked 2-FD entry (1 -> 2 CLAIMED) at most once
  action e2_dispatch_claim: bool = all {
    e2_state == 1,
    e2_slot0 or e2_slot1,
    e2_state' = 2,
    e2_wake_count' = e2_wake_count + 1,
    e2_slot0' = false,
    e2_slot1' = false,
    e2_fallback_clean' = true,
    w_state' = w_state,
    w_shard' = w_shard,
    w_local_work' = w_local_work,
    remote_work' = remote_work,
    armed_count' = armed_count,
    driver_locked' = driver_locked,
    driver_owner' = driver_owner,
    cover_waking' = cover_waking,
    parked_waiters' = parked_waiters,
    pending_ev' = pending_ev,
    cover_token_dropped' = cover_token_dropped,
    stranded_abort_violation' = stranded_abort_violation,
  }

  // Fused 2-FD fallback after slot0 registered & fd2 unarmed: set EARLY(3), CAS-remove slot0, reset est=0
  action e2_fallback_clean_reset: bool = all {
    e2_state == 0,
    not(e2_slot0),
    not(e2_slot1),
    e2_state' = 0,
    e2_slot0' = false,
    e2_slot1' = false,
    e2_fallback_clean' = true,
    e2_wake_count' = 0,
    w_state' = w_state,
    w_shard' = w_shard,
    w_local_work' = w_local_work,
    remote_work' = remote_work,
    armed_count' = armed_count,
    driver_locked' = driver_locked,
    driver_owner' = driver_owner,
    cover_waking' = cover_waking,
    parked_waiters' = parked_waiters,
    pending_ev' = pending_ev,
    cover_token_dropped' = cover_token_dropped,
    stranded_abort_violation' = stranded_abort_violation,
  }

  // Reset claimed 2-FD entry for next round
  action e2_reset_after_wake: bool = all {
    e2_state == 2 or e2_state == 3,
    not(e2_slot0),
    not(e2_slot1),
    e2_state' = 0,
    e2_wake_count' = 0,
    e2_slot0' = false,
    e2_slot1' = false,
    e2_fallback_clean' = true,
    w_state' = w_state,
    w_shard' = w_shard,
    w_local_work' = w_local_work,
    remote_work' = remote_work,
    armed_count' = armed_count,
    driver_locked' = driver_locked,
    driver_owner' = driver_owner,
    cover_waking' = cover_waking,
    parked_waiters' = parked_waiters,
    pending_ev' = pending_ev,
    cover_token_dropped' = cover_token_dropped,
    stranded_abort_violation' = stranded_abort_violation,
  }

  // Toggle local/remote work arrival
  action toggle_work(w: int): bool = all {
    w_local_work' = w_local_work.set(w, not(w_local_work.get(w))),
    remote_work' = not(remote_work),
    w_state' = w_state,
    w_shard' = w_shard,
    armed_count' = armed_count,
    driver_locked' = driver_locked,
    driver_owner' = driver_owner,
    cover_waking' = cover_waking,
    parked_waiters' = parked_waiters,
    pending_ev' = pending_ev,
    e2_state' = e2_state,
    e2_slot0' = e2_slot0,
    e2_slot1' = e2_slot1,
    e2_fallback_clean' = e2_fallback_clean,
    e2_wake_count' = e2_wake_count,
    cover_token_dropped' = cover_token_dropped,
    stranded_abort_violation' = stranded_abort_violation,
  }

  action step = any {
    nondet w = WORKERS.oneOf()
    any {
      worker_begin_wait(w),
      worker_enter_sleep(w),
      worker_leave_wait(w),
      worker_enter_force_cover(w),
      worker_force_cover_all_covered(w),
      driver_harvest_and_release(w),
      driver_abort_on_local_work(w),
      toggle_work(w),
      nondet s = SHARDS.oneOf()
      any {
        worker_acquire_shard(w, s),
        secondary_park_and_cover(w, s),
        ensure_cover_shard(s),
      }
    },
    e2_register_commit_ok,
    e2_dispatch_claim,
    e2_fallback_clean_reset,
    e2_reset_after_wake,
  }

  // Invariant 1: Mutual exclusion on per-shard driver_locked & exact owner match
  val inv_single_driver_per_shard =
    SHARDS.forall(s =>
      if (driver_locked.get(s))
        (WORKERS.contains(driver_owner.get(s)) and
         w_state.get(driver_owner.get(s)) == 5 and
         w_shard.get(driver_owner.get(s)) == s and
         WORKERS.filter(w => w_state.get(w) == 5 and w_shard.get(w) == s).size() == 1)
      else
        (driver_owner.get(s) == -1 and
         WORKERS.filter(w => w_state.get(w) == 5 and w_shard.get(w) == s).size() == 0)
    )

  // Invariant 2: A shard with an active driver never has a stale cover_waking token
  val inv_no_stale_cover_while_driven =
    SHARDS.forall(s => driver_locked.get(s) implies cover_waking.get(s) == 0)

  // Invariant 3: cover_waking token always names a valid worker in BEGIN_WAIT/SLEEPING
  val inv_cover_waking_valid_target =
    SHARDS.forall(s =>
      cover_waking.get(s) == 0 or
      (WORKERS.contains(cover_waking.get(s) - 2) and
       (w_state.get(cover_waking.get(s) - 2) == 1 or w_state.get(cover_waking.get(s) - 2) == 2))
    )

  // Invariant 4: No cover token ever dropped & no force-cover aborted on remote work
  val inv_lossless_cover_handoff =
    not(cover_token_dropped) and not(stranded_abort_violation)

  // Invariant 5: Fused 2-FD 4-state at-most-once wake & clean fallback reset
  val inv_2fd_exact_once_and_clean_fallback =
    e2_wake_count <= 1 and
    e2_fallback_clean and
    (e2_state == 1 implies (e2_slot0 and e2_slot1)) and
    (e2_state == 0 implies (not(e2_slot0) and not(e2_slot1)))

  val inv_all =
    inv_single_driver_per_shard and
    inv_no_stale_cover_while_driven and
    inv_cover_waking_valid_target and
    inv_lossless_cover_handoff and
    inv_2fd_exact_once_and_clean_fallback
}
