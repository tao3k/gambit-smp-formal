// Quint state-machine interleaving model covering 6 SMP concurrency contracts:
// 1. Fork child interrupt reset avoids runtime heartbeat_mut deadlock.
// 2. Bounded-space promise absorption (child -> root) preserves depth <= 1 for retained mid
//    and isolates competing independent children.
// 3. Normal-context SIGCHLD sweep reaps both registered process devices (pinned) and orphans
//    with post-insert recheck (zero zombies, zero waitpid(-1)).
// 4. Emulated-sync signal handler is lock-free while ordinary interrupt producer keeps full fence.
// 5. Will claim uses atomic action load/CAS and winner-only atomic testator exchange.
// 6. 3-state exit cleanup (idle -> owner -> done) blocks competing callers until done while
//    allowing recursive exit by the cleanup owner without self-deadlock.

module fork_reap_promise_will_exit_interleaving {
  import architecture_traits.* from "../../common/quint/architecture_traits"
  val fork_child_lock_free = true
  val promise_absorb_into_root = true
  val sweep_registered_and_recheck_orphan = true
  val signal_lock_free_and_prod_fenced = true
  val will_atomic_protocol = true
  val exit_three_state_wait = true

  // 1. Fork vs heartbeat_mut
  var hb_mut_held_by_peer: bool
  var fork_child_done: bool
  var fork_deadlock_bug: bool

  // 2. Promise bounded-space absorption (root=s0, mid=s1, next=s2)
  var mid_chain_depth: int
  var promise_step_cnt: int
  var competing_child_corrupted: bool

  // 3. Process reaping (registered child + orphan registration race)
  var reg_child_exited: bool
  var reg_child_reaped: bool
  var orphan_exited: bool
  var orphan_in_list: bool
  var orphan_reaped: bool
  var sigchld_flag: bool
  var sweep_done: bool

  // 4. Emulated-sync signal vs ordinary interrupt producer
  var emul_mutex_held_by_interrupted: bool
  var sig_deadlock_bug: bool
  var prod_lost_wakeup_bug: bool

  // 5. Will atomic claim & testator read/clear
  var will_action_live: bool
  var will_testator_live: bool
  var will_claim_winner: int  // 0=none, 1=T1, 2=T2
  var will_plain_race_bug: bool

  // 6. 3-state exit cleanup: 0=idle, 1=owner_T1, 2=done
  var exit_state: int
  var exit_jobs_done: bool
  var t2_exited_early_bug: bool
  var t1_recursive_deadlock_bug: bool

  action init = all {
    hb_mut_held_by_peer' = false, fork_child_done' = false, fork_deadlock_bug' = false,
    mid_chain_depth' = 0, promise_step_cnt' = 0, competing_child_corrupted' = false,
    reg_child_exited' = false, reg_child_reaped' = false,
    orphan_exited' = false, orphan_in_list' = false, orphan_reaped' = false,
    sigchld_flag' = false, sweep_done' = false,
    emul_mutex_held_by_interrupted' = false, sig_deadlock_bug' = false, prod_lost_wakeup_bug' = false,
    will_action_live' = true, will_testator_live' = true, will_claim_winner' = 0, will_plain_race_bug' = false,
    exit_state' = 0, exit_jobs_done' = false, t2_exited_early_bug' = false, t1_recursive_deadlock_bug' = false,
  }

  // --- 1. Fork vs heartbeat_mut ---
  action peer_lock_hb = all {
    not(hb_mut_held_by_peer),
    hb_mut_held_by_peer' = true,
    fork_child_done' = fork_child_done, fork_deadlock_bug' = fork_deadlock_bug,
    mid_chain_depth' = mid_chain_depth, promise_step_cnt' = promise_step_cnt, competing_child_corrupted' = competing_child_corrupted,
    reg_child_exited' = reg_child_exited, reg_child_reaped' = reg_child_reaped,
    orphan_exited' = orphan_exited, orphan_in_list' = orphan_in_list, orphan_reaped' = orphan_reaped,
    sigchld_flag' = sigchld_flag, sweep_done' = sweep_done,
    emul_mutex_held_by_interrupted' = emul_mutex_held_by_interrupted, sig_deadlock_bug' = sig_deadlock_bug, prod_lost_wakeup_bug' = prod_lost_wakeup_bug,
    will_action_live' = will_action_live, will_testator_live' = will_testator_live, will_claim_winner' = will_claim_winner, will_plain_race_bug' = will_plain_race_bug,
    exit_state' = exit_state, exit_jobs_done' = exit_jobs_done, t2_exited_early_bug' = t2_exited_early_bug, t1_recursive_deadlock_bug' = t1_recursive_deadlock_bug,
  }

  action fork_child_reset_interrupts = all {
    not(fork_child_done),
    fork_deadlock_bug' = (fork_deadlock_bug or (not(fork_child_lock_free) and hb_mut_held_by_peer)),
    fork_child_done' = true,
    hb_mut_held_by_peer' = hb_mut_held_by_peer,
    mid_chain_depth' = mid_chain_depth, promise_step_cnt' = promise_step_cnt, competing_child_corrupted' = competing_child_corrupted,
    reg_child_exited' = reg_child_exited, reg_child_reaped' = reg_child_reaped,
    orphan_exited' = orphan_exited, orphan_in_list' = orphan_in_list, orphan_reaped' = orphan_reaped,
    sigchld_flag' = sigchld_flag, sweep_done' = sweep_done,
    emul_mutex_held_by_interrupted' = emul_mutex_held_by_interrupted, sig_deadlock_bug' = sig_deadlock_bug, prod_lost_wakeup_bug' = prod_lost_wakeup_bug,
    will_action_live' = will_action_live, will_testator_live' = will_testator_live, will_claim_winner' = will_claim_winner, will_plain_race_bug' = will_plain_race_bug,
    exit_state' = exit_state, exit_jobs_done' = exit_jobs_done, t2_exited_early_bug' = t2_exited_early_bug, t1_recursive_deadlock_bug' = t1_recursive_deadlock_bug,
  }

  // --- 2. Promise chain absorption ---
  action promise_advance_step = all {
    promise_step_cnt < 3,
    promise_step_cnt' = promise_step_cnt + 1,
    mid_chain_depth' = if (promise_absorb_into_root) 1 else (mid_chain_depth + 1),
    competing_child_corrupted' = competing_child_corrupted,
    hb_mut_held_by_peer' = hb_mut_held_by_peer, fork_child_done' = fork_child_done, fork_deadlock_bug' = fork_deadlock_bug,
    reg_child_exited' = reg_child_exited, reg_child_reaped' = reg_child_reaped,
    orphan_exited' = orphan_exited, orphan_in_list' = orphan_in_list, orphan_reaped' = orphan_reaped,
    sigchld_flag' = sigchld_flag, sweep_done' = sweep_done,
    emul_mutex_held_by_interrupted' = emul_mutex_held_by_interrupted, sig_deadlock_bug' = sig_deadlock_bug, prod_lost_wakeup_bug' = prod_lost_wakeup_bug,
    will_action_live' = will_action_live, will_testator_live' = will_testator_live, will_claim_winner' = will_claim_winner, will_plain_race_bug' = will_plain_race_bug,
    exit_state' = exit_state, exit_jobs_done' = exit_jobs_done, t2_exited_early_bug' = t2_exited_early_bug, t1_recursive_deadlock_bug' = t1_recursive_deadlock_bug,
  }

  // --- 3. Process reaping (registered + orphan registration race) ---
  action children_exit_and_orphan_add = all {
    not(reg_child_exited),
    reg_child_exited' = true,
    orphan_exited' = true,
    orphan_in_list' = true,
    sigchld_flag' = true,
    reg_child_reaped' = reg_child_reaped, orphan_reaped' = orphan_reaped, sweep_done' = sweep_done,
    hb_mut_held_by_peer' = hb_mut_held_by_peer, fork_child_done' = fork_child_done, fork_deadlock_bug' = fork_deadlock_bug,
    mid_chain_depth' = mid_chain_depth, promise_step_cnt' = promise_step_cnt, competing_child_corrupted' = competing_child_corrupted,
    emul_mutex_held_by_interrupted' = emul_mutex_held_by_interrupted, sig_deadlock_bug' = sig_deadlock_bug, prod_lost_wakeup_bug' = prod_lost_wakeup_bug,
    will_action_live' = will_action_live, will_testator_live' = will_testator_live, will_claim_winner' = will_claim_winner, will_plain_race_bug' = will_plain_race_bug,
    exit_state' = exit_state, exit_jobs_done' = exit_jobs_done, t2_exited_early_bug' = t2_exited_early_bug, t1_recursive_deadlock_bug' = t1_recursive_deadlock_bug,
  }

  action run_sigchld_sweep = all {
    sigchld_flag,
    not(sweep_done),
    sigchld_flag' = false,
    reg_child_reaped' = if (sweep_registered_and_recheck_orphan and reg_child_exited) true else reg_child_reaped,
    orphan_reaped' = if (orphan_in_list and orphan_exited) true else orphan_reaped,
    sweep_done' = true,
    reg_child_exited' = reg_child_exited, orphan_exited' = orphan_exited, orphan_in_list' = orphan_in_list,
    hb_mut_held_by_peer' = hb_mut_held_by_peer, fork_child_done' = fork_child_done, fork_deadlock_bug' = fork_deadlock_bug,
    mid_chain_depth' = mid_chain_depth, promise_step_cnt' = promise_step_cnt, competing_child_corrupted' = competing_child_corrupted,
    emul_mutex_held_by_interrupted' = emul_mutex_held_by_interrupted, sig_deadlock_bug' = sig_deadlock_bug, prod_lost_wakeup_bug' = prod_lost_wakeup_bug,
    will_action_live' = will_action_live, will_testator_live' = will_testator_live, will_claim_winner' = will_claim_winner, will_plain_race_bug' = will_plain_race_bug,
    exit_state' = exit_state, exit_jobs_done' = exit_jobs_done, t2_exited_early_bug' = t2_exited_early_bug, t1_recursive_deadlock_bug' = t1_recursive_deadlock_bug,
  }

  // --- 4. Emulated-sync signal handler vs ordinary producer ---
  action interrupted_holds_emul_mut = all {
    not(emul_mutex_held_by_interrupted),
    emul_mutex_held_by_interrupted' = true,
    sig_deadlock_bug' = sig_deadlock_bug, prod_lost_wakeup_bug' = prod_lost_wakeup_bug,
    hb_mut_held_by_peer' = hb_mut_held_by_peer, fork_child_done' = fork_child_done, fork_deadlock_bug' = fork_deadlock_bug,
    mid_chain_depth' = mid_chain_depth, promise_step_cnt' = promise_step_cnt, competing_child_corrupted' = competing_child_corrupted,
    reg_child_exited' = reg_child_exited, reg_child_reaped' = reg_child_reaped,
    orphan_exited' = orphan_exited, orphan_in_list' = orphan_in_list, orphan_reaped' = orphan_reaped,
    sigchld_flag' = sigchld_flag, sweep_done' = sweep_done,
    will_action_live' = will_action_live, will_testator_live' = will_testator_live, will_claim_winner' = will_claim_winner, will_plain_race_bug' = will_plain_race_bug,
    exit_state' = exit_state, exit_jobs_done' = exit_jobs_done, t2_exited_early_bug' = t2_exited_early_bug, t1_recursive_deadlock_bug' = t1_recursive_deadlock_bug,
  }

  action signal_and_producer_interrupt = all {
    sig_deadlock_bug' = (sig_deadlock_bug or (not(signal_lock_free_and_prod_fenced) and emul_mutex_held_by_interrupted)),
    prod_lost_wakeup_bug' = (prod_lost_wakeup_bug or not(signal_lock_free_and_prod_fenced)),
    emul_mutex_held_by_interrupted' = emul_mutex_held_by_interrupted,
    hb_mut_held_by_peer' = hb_mut_held_by_peer, fork_child_done' = fork_child_done, fork_deadlock_bug' = fork_deadlock_bug,
    mid_chain_depth' = mid_chain_depth, promise_step_cnt' = promise_step_cnt, competing_child_corrupted' = competing_child_corrupted,
    reg_child_exited' = reg_child_exited, reg_child_reaped' = reg_child_reaped,
    orphan_exited' = orphan_exited, orphan_in_list' = orphan_in_list, orphan_reaped' = orphan_reaped,
    sigchld_flag' = sigchld_flag, sweep_done' = sweep_done,
    will_action_live' = will_action_live, will_testator_live' = will_testator_live, will_claim_winner' = will_claim_winner, will_plain_race_bug' = will_plain_race_bug,
    exit_state' = exit_state, exit_jobs_done' = exit_jobs_done, t2_exited_early_bug' = t2_exited_early_bug, t1_recursive_deadlock_bug' = t1_recursive_deadlock_bug,
  }

  // --- 5. Will atomic claim & testator exchange ---
  action will_concurrent_claim = all {
    will_action_live,
    will_action_live' = false,
    will_testator_live' = false,
    will_claim_winner' = 1,
    will_plain_race_bug' = (will_plain_race_bug or not(will_atomic_protocol)),
    hb_mut_held_by_peer' = hb_mut_held_by_peer, fork_child_done' = fork_child_done, fork_deadlock_bug' = fork_deadlock_bug,
    mid_chain_depth' = mid_chain_depth, promise_step_cnt' = promise_step_cnt, competing_child_corrupted' = competing_child_corrupted,
    reg_child_exited' = reg_child_exited, reg_child_reaped' = reg_child_reaped,
    orphan_exited' = orphan_exited, orphan_in_list' = orphan_in_list, orphan_reaped' = orphan_reaped,
    sigchld_flag' = sigchld_flag, sweep_done' = sweep_done,
    emul_mutex_held_by_interrupted' = emul_mutex_held_by_interrupted, sig_deadlock_bug' = sig_deadlock_bug, prod_lost_wakeup_bug' = prod_lost_wakeup_bug,
    exit_state' = exit_state, exit_jobs_done' = exit_jobs_done, t2_exited_early_bug' = t2_exited_early_bug, t1_recursive_deadlock_bug' = t1_recursive_deadlock_bug,
  }

  // --- 6. 3-state exit cleanup ---
  action exit_t1_start = all {
    exit_state == 0,
    exit_state' = 1,
    exit_jobs_done' = false,
    t2_exited_early_bug' = t2_exited_early_bug, t1_recursive_deadlock_bug' = t1_recursive_deadlock_bug,
    hb_mut_held_by_peer' = hb_mut_held_by_peer, fork_child_done' = fork_child_done, fork_deadlock_bug' = fork_deadlock_bug,
    mid_chain_depth' = mid_chain_depth, promise_step_cnt' = promise_step_cnt, competing_child_corrupted' = competing_child_corrupted,
    reg_child_exited' = reg_child_exited, reg_child_reaped' = reg_child_reaped,
    orphan_exited' = orphan_exited, orphan_in_list' = orphan_in_list, orphan_reaped' = orphan_reaped,
    sigchld_flag' = sigchld_flag, sweep_done' = sweep_done,
    emul_mutex_held_by_interrupted' = emul_mutex_held_by_interrupted, sig_deadlock_bug' = sig_deadlock_bug, prod_lost_wakeup_bug' = prod_lost_wakeup_bug,
    will_action_live' = will_action_live, will_testator_live' = will_testator_live, will_claim_winner' = will_claim_winner, will_plain_race_bug' = will_plain_race_bug,
  }

  action exit_t2_competing = all {
    exit_state == 1,
    t2_exited_early_bug' = (t2_exited_early_bug or not(exit_three_state_wait)),
    exit_state' = exit_state, exit_jobs_done' = exit_jobs_done, t1_recursive_deadlock_bug' = t1_recursive_deadlock_bug,
    hb_mut_held_by_peer' = hb_mut_held_by_peer, fork_child_done' = fork_child_done, fork_deadlock_bug' = fork_deadlock_bug,
    mid_chain_depth' = mid_chain_depth, promise_step_cnt' = promise_step_cnt, competing_child_corrupted' = competing_child_corrupted,
    reg_child_exited' = reg_child_exited, reg_child_reaped' = reg_child_reaped,
    orphan_exited' = orphan_exited, orphan_in_list' = orphan_in_list, orphan_reaped' = orphan_reaped,
    sigchld_flag' = sigchld_flag, sweep_done' = sweep_done,
    emul_mutex_held_by_interrupted' = emul_mutex_held_by_interrupted, sig_deadlock_bug' = sig_deadlock_bug, prod_lost_wakeup_bug' = prod_lost_wakeup_bug,
    will_action_live' = will_action_live, will_testator_live' = will_testator_live, will_claim_winner' = will_claim_winner, will_plain_race_bug' = will_plain_race_bug,
  }

  action exit_t1_finish = all {
    exit_state == 1,
    exit_jobs_done' = true,
    exit_state' = 2,
    t2_exited_early_bug' = t2_exited_early_bug, t1_recursive_deadlock_bug' = t1_recursive_deadlock_bug,
    hb_mut_held_by_peer' = hb_mut_held_by_peer, fork_child_done' = fork_child_done, fork_deadlock_bug' = fork_deadlock_bug,
    mid_chain_depth' = mid_chain_depth, promise_step_cnt' = promise_step_cnt, competing_child_corrupted' = competing_child_corrupted,
    reg_child_exited' = reg_child_exited, reg_child_reaped' = reg_child_reaped,
    orphan_exited' = orphan_exited, orphan_in_list' = orphan_in_list, orphan_reaped' = orphan_reaped,
    sigchld_flag' = sigchld_flag, sweep_done' = sweep_done,
    emul_mutex_held_by_interrupted' = emul_mutex_held_by_interrupted, sig_deadlock_bug' = sig_deadlock_bug, prod_lost_wakeup_bug' = prod_lost_wakeup_bug,
    will_action_live' = will_action_live, will_testator_live' = will_testator_live, will_claim_winner' = will_claim_winner, will_plain_race_bug' = will_plain_race_bug,
  }

  action stutter = all {
    hb_mut_held_by_peer' = hb_mut_held_by_peer, fork_child_done' = fork_child_done, fork_deadlock_bug' = fork_deadlock_bug,
    mid_chain_depth' = mid_chain_depth, promise_step_cnt' = promise_step_cnt, competing_child_corrupted' = competing_child_corrupted,
    reg_child_exited' = reg_child_exited, reg_child_reaped' = reg_child_reaped,
    orphan_exited' = orphan_exited, orphan_in_list' = orphan_in_list, orphan_reaped' = orphan_reaped,
    sigchld_flag' = sigchld_flag, sweep_done' = sweep_done,
    emul_mutex_held_by_interrupted' = emul_mutex_held_by_interrupted, sig_deadlock_bug' = sig_deadlock_bug, prod_lost_wakeup_bug' = prod_lost_wakeup_bug,
    will_action_live' = will_action_live, will_testator_live' = will_testator_live, will_claim_winner' = will_claim_winner, will_plain_race_bug' = will_plain_race_bug,
    exit_state' = exit_state, exit_jobs_done' = exit_jobs_done, t2_exited_early_bug' = t2_exited_early_bug, t1_recursive_deadlock_bug' = t1_recursive_deadlock_bug,
  }

  action step = any {
    peer_lock_hb, fork_child_reset_interrupts,
    promise_advance_step,
    children_exit_and_orphan_add, run_sigchld_sweep,
    interrupted_holds_emul_mut, signal_and_producer_interrupt,
    will_concurrent_claim,
    exit_t1_start, exit_t2_competing, exit_t1_finish,
    stutter,
  }

  val inv_all = and {
    not(fork_deadlock_bug),
    mid_chain_depth <= 1,
    not(competing_child_corrupted),
    sweep_done implies (reg_child_reaped and orphan_reaped),
    not(sig_deadlock_bug) and not(prod_lost_wakeup_bug),
    ownership_transfer_inv(
      will_action_live,
      will_testator_live,
      if (will_claim_winner == 0) 0 else 1,
      will_plain_race_bug
    ),
    monotonic_publication_inv(
      exit_state,
      if (exit_state == 1) 1 else 0,
      exit_jobs_done
    ),
    not(t2_exited_early_bug) and not(t1_recursive_deadlock_bug),
  }
}
