// Multi-actor concurrent interleaving model for:
// 1. Atomic single-winner ___release_foreign + acquire ##foreign-released?
// 2. Lock-free 3-state OpenSSL one-time initialization with failure rollback
// 3. Synchronized ___os_device_process_fork PID publication + post-publish WNOHANG reap
//    + NULL-guarded ___os_device_process_signal

module foreign_tls_fork_safety_interleaving {
  import architecture_traits.* from "../../common/quint/architecture_traits"
  // Feature flags toggled by red-team mutants in official-gambit/justfile
  val foreign_release_uses_atomic_cas = true
  val foreign_ptr_cleared_after_cas = true
  val openssl_init_uses_3state_cas = true
  val openssl_init_rolls_back_on_fail = true
  val fork_runs_post_publish_poll = true
  val process_signal_guards_null_dev = true

  // Sub-protocol 1: ___release_foreign (2 concurrent callers + observer)
  var f_fn: int        // 1=live release_fn, 0=cleared
  var f_ptr: int       // 1=live C ptr, 0=cleared
  var rel_pc1: int     // 0=idle, 1=loaded_ptr, 2=non_atomic_checked, 3=claimed, 4=done
  var rel_pc2: int
  var rel_obs_ptr1: int
  var rel_obs_ptr2: int
  var rel_calls: int
  var rel_torn_null: int
  var obs_released_saw_live_fn: bool

  // Sub-protocol 2: OpenSSL 3-state atomic once-init (2 concurrent callers)
  var ssl_state: int   // 0=uninit, 1=initializing, 2=ready
  var ssl_pc1: int     // 0=idle, 1=initing, 2=ready
  var ssl_pc2: int
  var ssl_active: int
  var ssl_inits_done: int
  var ssl_max_concurrent: int
  var ssl_fail_budget: int
  var ssl_stuck: bool

  // Sub-protocol 3: Process fork PID publish + cross-core SIGCHLD + signal guard
  var fork_pc: int     // 0=pre_fork, 1=forked_pid0, 2=pid_published, 3=polled
  var fork_d_pid: int
  var fork_child_exited: bool
  var fork_sigchld_pending: bool
  var fork_reaped: bool
  var sig_null_deref: bool

  action init: bool = all {
    f_fn' = 1, f_ptr' = 1,
    rel_pc1' = 0, rel_pc2' = 0, rel_obs_ptr1' = 0, rel_obs_ptr2' = 0,
    rel_calls' = 0, rel_torn_null' = 0, obs_released_saw_live_fn' = false,
    ssl_state' = 0, ssl_pc1' = 0, ssl_pc2' = 0,
    ssl_active' = 0, ssl_inits_done' = 0, ssl_max_concurrent' = 0,
    ssl_fail_budget' = 1, ssl_stuck' = false,
    fork_pc' = 0, fork_d_pid' = 0, fork_child_exited' = false,
    fork_sigchld_pending' = false, fork_reaped' = false, sig_null_deref' = false,
  }

  // ---- Sub-protocol 1: ___release_foreign ----

  action rel_step_actor1: bool = all {
    rel_pc1 < 4,
    if (rel_pc1 == 0) {
      all {
        rel_obs_ptr1' = f_ptr,
        f_ptr' = if (foreign_ptr_cleared_after_cas) { f_ptr } else { 0 },
        f_fn' = f_fn, rel_pc1' = 1, rel_calls' = rel_calls, rel_torn_null' = rel_torn_null,
      }
    } else if (rel_pc1 == 1) {
      if (not(foreign_release_uses_atomic_cas)) {
        all {
          rel_obs_ptr1' = rel_obs_ptr1, f_ptr' = f_ptr, f_fn' = f_fn,
          rel_pc1' = if (f_fn == 1) { 2 } else { 4 },
          rel_calls' = rel_calls, rel_torn_null' = rel_torn_null,
        }
      } else if (f_fn == 1) {
        all {
          rel_obs_ptr1' = rel_obs_ptr1, f_fn' = 0, f_ptr' = 0, rel_pc1' = 3,
          rel_calls' = rel_calls, rel_torn_null' = rel_torn_null,
        }
      } else {
        all {
          rel_obs_ptr1' = rel_obs_ptr1, f_fn' = f_fn, f_ptr' = f_ptr, rel_pc1' = 4,
          rel_calls' = rel_calls, rel_torn_null' = rel_torn_null,
        }
      }
    } else if (rel_pc1 == 2) {
      all {
        rel_obs_ptr1' = rel_obs_ptr1, f_fn' = 0, f_ptr' = 0, rel_pc1' = 3,
        rel_calls' = rel_calls, rel_torn_null' = rel_torn_null,
      }
    } else {
      all {
        rel_obs_ptr1' = rel_obs_ptr1, f_fn' = f_fn, f_ptr' = f_ptr, rel_pc1' = 4,
        rel_calls' = rel_calls + 1,
        rel_torn_null' = if (rel_obs_ptr1 == 0) { rel_torn_null + 1 } else { rel_torn_null },
      }
    },
    rel_pc2' = rel_pc2, rel_obs_ptr2' = rel_obs_ptr2, obs_released_saw_live_fn' = obs_released_saw_live_fn,
    ssl_state' = ssl_state, ssl_pc1' = ssl_pc1, ssl_pc2' = ssl_pc2,
    ssl_active' = ssl_active, ssl_inits_done' = ssl_inits_done,
    ssl_max_concurrent' = ssl_max_concurrent, ssl_fail_budget' = ssl_fail_budget, ssl_stuck' = ssl_stuck,
    fork_pc' = fork_pc, fork_d_pid' = fork_d_pid, fork_child_exited' = fork_child_exited,
    fork_sigchld_pending' = fork_sigchld_pending, fork_reaped' = fork_reaped, sig_null_deref' = sig_null_deref,
  }

  action rel_step_actor2: bool = all {
    rel_pc2 < 4,
    if (rel_pc2 == 0) {
      all {
        rel_obs_ptr2' = f_ptr,
        f_ptr' = if (foreign_ptr_cleared_after_cas) { f_ptr } else { 0 },
        f_fn' = f_fn, rel_pc2' = 1, rel_calls' = rel_calls, rel_torn_null' = rel_torn_null,
      }
    } else if (rel_pc2 == 1) {
      if (not(foreign_release_uses_atomic_cas)) {
        all {
          rel_obs_ptr2' = rel_obs_ptr2, f_ptr' = f_ptr, f_fn' = f_fn,
          rel_pc2' = if (f_fn == 1) { 2 } else { 4 },
          rel_calls' = rel_calls, rel_torn_null' = rel_torn_null,
        }
      } else if (f_fn == 1) {
        all {
          rel_obs_ptr2' = rel_obs_ptr2, f_fn' = 0, f_ptr' = 0, rel_pc2' = 3,
          rel_calls' = rel_calls, rel_torn_null' = rel_torn_null,
        }
      } else {
        all {
          rel_obs_ptr2' = rel_obs_ptr2, f_fn' = f_fn, f_ptr' = f_ptr, rel_pc2' = 4,
          rel_calls' = rel_calls, rel_torn_null' = rel_torn_null,
        }
      }
    } else if (rel_pc2 == 2) {
      all {
        rel_obs_ptr2' = rel_obs_ptr2, f_fn' = 0, f_ptr' = 0, rel_pc2' = 3,
        rel_calls' = rel_calls, rel_torn_null' = rel_torn_null,
      }
    } else {
      all {
        rel_obs_ptr2' = rel_obs_ptr2, f_fn' = f_fn, f_ptr' = f_ptr, rel_pc2' = 4,
        rel_calls' = rel_calls + 1,
        rel_torn_null' = if (rel_obs_ptr2 == 0) { rel_torn_null + 1 } else { rel_torn_null },
      }
    },
    rel_pc1' = rel_pc1, rel_obs_ptr1' = rel_obs_ptr1, obs_released_saw_live_fn' = obs_released_saw_live_fn,
    ssl_state' = ssl_state, ssl_pc1' = ssl_pc1, ssl_pc2' = ssl_pc2,
    ssl_active' = ssl_active, ssl_inits_done' = ssl_inits_done,
    ssl_max_concurrent' = ssl_max_concurrent, ssl_fail_budget' = ssl_fail_budget, ssl_stuck' = ssl_stuck,
    fork_pc' = fork_pc, fork_d_pid' = fork_d_pid, fork_child_exited' = fork_child_exited,
    fork_sigchld_pending' = fork_sigchld_pending, fork_reaped' = fork_reaped, sig_null_deref' = sig_null_deref,
  }

  action foreign_observer_and_signal: bool = all {
    obs_released_saw_live_fn' = (obs_released_saw_live_fn or (f_ptr == 0 and f_fn != 0)),
    sig_null_deref' = (sig_null_deref or (not(process_signal_guards_null_dev) and f_ptr == 0)),
    f_fn' = f_fn, f_ptr' = f_ptr, rel_pc1' = rel_pc1, rel_pc2' = rel_pc2,
    rel_obs_ptr1' = rel_obs_ptr1, rel_obs_ptr2' = rel_obs_ptr2,
    rel_calls' = rel_calls, rel_torn_null' = rel_torn_null,
    ssl_state' = ssl_state, ssl_pc1' = ssl_pc1, ssl_pc2' = ssl_pc2,
    ssl_active' = ssl_active, ssl_inits_done' = ssl_inits_done,
    ssl_max_concurrent' = ssl_max_concurrent, ssl_fail_budget' = ssl_fail_budget, ssl_stuck' = ssl_stuck,
    fork_pc' = fork_pc, fork_d_pid' = fork_d_pid, fork_child_exited' = fork_child_exited,
    fork_sigchld_pending' = fork_sigchld_pending, fork_reaped' = fork_reaped,
  }

  // ---- Sub-protocol 2: 3-State OpenSSL Once-Init ----

  action ssl_enter_actor1: bool = all {
    ssl_pc1 == 0,
    if (ssl_state == 2) {
      all { ssl_pc1' = 2, ssl_state' = ssl_state, ssl_active' = ssl_active, ssl_max_concurrent' = ssl_max_concurrent }
    } else if (ssl_state == 0) {
      val nextAct = ssl_active + 1
      all {
        ssl_pc1' = 1,
        ssl_state' = if (openssl_init_uses_3state_cas) { 1 } else { ssl_state },
        ssl_active' = nextAct,
        ssl_max_concurrent' = if (nextAct > ssl_max_concurrent) { nextAct } else { ssl_max_concurrent },
      }
    } else {
      all { ssl_pc1' = 0, ssl_state' = ssl_state, ssl_active' = ssl_active, ssl_max_concurrent' = ssl_max_concurrent }
    },
    ssl_pc2' = ssl_pc2, ssl_inits_done' = ssl_inits_done, ssl_fail_budget' = ssl_fail_budget, ssl_stuck' = ssl_stuck,
    f_fn' = f_fn, f_ptr' = f_ptr, rel_pc1' = rel_pc1, rel_pc2' = rel_pc2,
    rel_obs_ptr1' = rel_obs_ptr1, rel_obs_ptr2' = rel_obs_ptr2,
    rel_calls' = rel_calls, rel_torn_null' = rel_torn_null, obs_released_saw_live_fn' = obs_released_saw_live_fn,
    fork_pc' = fork_pc, fork_d_pid' = fork_d_pid, fork_child_exited' = fork_child_exited,
    fork_sigchld_pending' = fork_sigchld_pending, fork_reaped' = fork_reaped, sig_null_deref' = sig_null_deref,
  }

  action ssl_enter_actor2: bool = all {
    ssl_pc2 == 0,
    if (ssl_state == 2) {
      all { ssl_pc2' = 2, ssl_state' = ssl_state, ssl_active' = ssl_active, ssl_max_concurrent' = ssl_max_concurrent }
    } else if (ssl_state == 0) {
      val nextAct = ssl_active + 1
      all {
        ssl_pc2' = 1,
        ssl_state' = if (openssl_init_uses_3state_cas) { 1 } else { ssl_state },
        ssl_active' = nextAct,
        ssl_max_concurrent' = if (nextAct > ssl_max_concurrent) { nextAct } else { ssl_max_concurrent },
      }
    } else {
      all { ssl_pc2' = 0, ssl_state' = ssl_state, ssl_active' = ssl_active, ssl_max_concurrent' = ssl_max_concurrent }
    },
    ssl_pc1' = ssl_pc1, ssl_inits_done' = ssl_inits_done, ssl_fail_budget' = ssl_fail_budget, ssl_stuck' = ssl_stuck,
    f_fn' = f_fn, f_ptr' = f_ptr, rel_pc1' = rel_pc1, rel_pc2' = rel_pc2,
    rel_obs_ptr1' = rel_obs_ptr1, rel_obs_ptr2' = rel_obs_ptr2,
    rel_calls' = rel_calls, rel_torn_null' = rel_torn_null, obs_released_saw_live_fn' = obs_released_saw_live_fn,
    fork_pc' = fork_pc, fork_d_pid' = fork_d_pid, fork_child_exited' = fork_child_exited,
    fork_sigchld_pending' = fork_sigchld_pending, fork_reaped' = fork_reaped, sig_null_deref' = sig_null_deref,
  }

  action ssl_finish_ok_actor1: bool = all {
    ssl_pc1 == 1,
    ssl_state' = 2, ssl_pc1' = 2, ssl_active' = ssl_active - 1, ssl_inits_done' = ssl_inits_done + 1,
    ssl_pc2' = ssl_pc2, ssl_max_concurrent' = ssl_max_concurrent, ssl_fail_budget' = ssl_fail_budget, ssl_stuck' = ssl_stuck,
    f_fn' = f_fn, f_ptr' = f_ptr, rel_pc1' = rel_pc1, rel_pc2' = rel_pc2,
    rel_obs_ptr1' = rel_obs_ptr1, rel_obs_ptr2' = rel_obs_ptr2,
    rel_calls' = rel_calls, rel_torn_null' = rel_torn_null, obs_released_saw_live_fn' = obs_released_saw_live_fn,
    fork_pc' = fork_pc, fork_d_pid' = fork_d_pid, fork_child_exited' = fork_child_exited,
    fork_sigchld_pending' = fork_sigchld_pending, fork_reaped' = fork_reaped, sig_null_deref' = sig_null_deref,
  }

  action ssl_finish_fail_actor1: bool = all {
    ssl_pc1 == 1, ssl_fail_budget > 0,
    ssl_fail_budget' = ssl_fail_budget - 1,
    ssl_active' = ssl_active - 1, ssl_pc1' = 0,
    ssl_state' = if (openssl_init_rolls_back_on_fail) { 0 } else { ssl_state },
    ssl_stuck' = (ssl_stuck or not(openssl_init_rolls_back_on_fail)),
    ssl_pc2' = ssl_pc2, ssl_inits_done' = ssl_inits_done, ssl_max_concurrent' = ssl_max_concurrent,
    f_fn' = f_fn, f_ptr' = f_ptr, rel_pc1' = rel_pc1, rel_pc2' = rel_pc2,
    rel_obs_ptr1' = rel_obs_ptr1, rel_obs_ptr2' = rel_obs_ptr2,
    rel_calls' = rel_calls, rel_torn_null' = rel_torn_null, obs_released_saw_live_fn' = obs_released_saw_live_fn,
    fork_pc' = fork_pc, fork_d_pid' = fork_d_pid, fork_child_exited' = fork_child_exited,
    fork_sigchld_pending' = fork_sigchld_pending, fork_reaped' = fork_reaped, sig_null_deref' = sig_null_deref,
  }

  action ssl_finish_ok_actor2: bool = all {
    ssl_pc2 == 1,
    ssl_state' = 2, ssl_pc2' = 2, ssl_active' = ssl_active - 1, ssl_inits_done' = ssl_inits_done + 1,
    ssl_pc1' = ssl_pc1, ssl_max_concurrent' = ssl_max_concurrent, ssl_fail_budget' = ssl_fail_budget, ssl_stuck' = ssl_stuck,
    f_fn' = f_fn, f_ptr' = f_ptr, rel_pc1' = rel_pc1, rel_pc2' = rel_pc2,
    rel_obs_ptr1' = rel_obs_ptr1, rel_obs_ptr2' = rel_obs_ptr2,
    rel_calls' = rel_calls, rel_torn_null' = rel_torn_null, obs_released_saw_live_fn' = obs_released_saw_live_fn,
    fork_pc' = fork_pc, fork_d_pid' = fork_d_pid, fork_child_exited' = fork_child_exited,
    fork_sigchld_pending' = fork_sigchld_pending, fork_reaped' = fork_reaped, sig_null_deref' = sig_null_deref,
  }

  // ---- Sub-protocol 3: ___os_device_process_fork ----

  action fork_advance: bool = all {
    fork_pc < 3,
    if (fork_pc == 0) {
      all { fork_pc' = 1, fork_d_pid' = 0, fork_reaped' = fork_reaped }
    } else if (fork_pc == 1) {
      all { fork_pc' = 2, fork_d_pid' = 42, fork_reaped' = fork_reaped }
    } else {
      all {
        fork_pc' = 3, fork_d_pid' = fork_d_pid,
        fork_reaped' = if (fork_runs_post_publish_poll) {
          (fork_reaped or (fork_child_exited and fork_d_pid > 0))
        } else {
          fork_reaped
        },
      }
    },
    fork_child_exited' = fork_child_exited, fork_sigchld_pending' = fork_sigchld_pending,
    sig_null_deref' = sig_null_deref,
    f_fn' = f_fn, f_ptr' = f_ptr, rel_pc1' = rel_pc1, rel_pc2' = rel_pc2,
    rel_obs_ptr1' = rel_obs_ptr1, rel_obs_ptr2' = rel_obs_ptr2,
    rel_calls' = rel_calls, rel_torn_null' = rel_torn_null, obs_released_saw_live_fn' = obs_released_saw_live_fn,
    ssl_state' = ssl_state, ssl_pc1' = ssl_pc1, ssl_pc2' = ssl_pc2,
    ssl_active' = ssl_active, ssl_inits_done' = ssl_inits_done,
    ssl_max_concurrent' = ssl_max_concurrent, ssl_fail_budget' = ssl_fail_budget, ssl_stuck' = ssl_stuck,
  }

  action fork_child_exit_or_sweep: bool = all {
    fork_pc >= 1,
    if (not(fork_child_exited)) {
      all { fork_child_exited' = true, fork_sigchld_pending' = true, fork_reaped' = fork_reaped }
    } else {
      all {
        fork_sigchld_pending,
        fork_child_exited' = fork_child_exited,
        fork_sigchld_pending' = false,
        fork_reaped' = (fork_reaped or (fork_child_exited and fork_d_pid > 0)),
      }
    },
    fork_pc' = fork_pc, fork_d_pid' = fork_d_pid, sig_null_deref' = sig_null_deref,
    f_fn' = f_fn, f_ptr' = f_ptr, rel_pc1' = rel_pc1, rel_pc2' = rel_pc2,
    rel_obs_ptr1' = rel_obs_ptr1, rel_obs_ptr2' = rel_obs_ptr2,
    rel_calls' = rel_calls, rel_torn_null' = rel_torn_null, obs_released_saw_live_fn' = obs_released_saw_live_fn,
    ssl_state' = ssl_state, ssl_pc1' = ssl_pc1, ssl_pc2' = ssl_pc2,
    ssl_active' = ssl_active, ssl_inits_done' = ssl_inits_done,
    ssl_max_concurrent' = ssl_max_concurrent, ssl_fail_budget' = ssl_fail_budget, ssl_stuck' = ssl_stuck,
  }

  action step: bool = any {
    rel_step_actor1,
    rel_step_actor2,
    foreign_observer_and_signal,
    ssl_enter_actor1,
    ssl_enter_actor2,
    ssl_finish_ok_actor1,
    ssl_finish_fail_actor1,
    ssl_finish_ok_actor2,
    fork_advance,
    fork_child_exit_or_sweep,
  }

  val inv_all: bool = and {
    rel_calls <= 1,
    rel_torn_null == 0,
    not(obs_released_saw_live_fn),
    monotonic_publication_inv(ssl_state, ssl_active, ssl_inits_done > 0),
    ssl_max_concurrent <= 1,
    ssl_inits_done <= 1,
    (ssl_state == 2) implies (ssl_inits_done == 1),
    not(ssl_stuck),
    not(sig_null_deref),
    (fork_pc == 3 and fork_child_exited and not(fork_sigchld_pending)) implies fork_reaped,
  }
}
