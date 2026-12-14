// Bounded formal model for:
// 1. POSIX per-PID child reaping across fork()/open-process registration gap + async-signal-safe SIGCHLD
// 2. Multi-VM GC synchronized global-root count snapshot vs concurrent peer-VM global allocation
// 3. Shell `___os_environ` C-heap snapshot released before STW-GC safepoint (no lock/GC deadlock)
module process_reap_and_multivm_gc_contracts {
  import architecture_traits.* from "../../common/quint/architecture_traits"
  // --- 1. Per-PID child reaping & async-signal-safe SIGCHLD ---
  // proc_stage: 0=init, 1=forked_unregistered, 2=registered, 3=status_collected
  var proc_stage: int
  var child_exited: bool
  var status_lost: bool
  var handler_took_mutex: bool

  // --- 2. Multi-VM GC synchronized global count snapshot ---
  // live_glo_count starts at 5; peer VM B may grow it to 6 while VM A marks with 2 workers
  var live_glo_count: int
  var gc_glo_snapshot: int     // 0=not taken, >0=snapshot taken before barrier
  var w0_hi: int               // -1=not run
  var w1_lo: int               // -1=not run

  // --- 3. Shell ___os_environ snapshot released before STW GC ---
  // env_stage: 0=idle, 1=holding_environ_lock, 2=released_copying_to_scm, 3=done
  var env_stage: int
  var gc_requested: bool
  var env_stw_deadlock: bool

  action init = all {
    proc_stage' = 0,
    child_exited' = false,
    status_lost' = false,
    handler_took_mutex' = false,
    live_glo_count' = 5,
    gc_glo_snapshot' = 0,
    w0_hi' = -1,
    w1_lo' = -1,
    env_stage' = 0,
    gc_requested' = false,
    env_stw_deadlock' = false,
  }

  // --- 1. Process spawn / exit / SIGCHLD / per-PID poll ---
  action proc_fork = all {
    proc_stage == 0,
    proc_stage' = 1,
    child_exited' = child_exited, status_lost' = status_lost,
    handler_took_mutex' = handler_took_mutex,
    live_glo_count' = live_glo_count, gc_glo_snapshot' = gc_glo_snapshot,
    w0_hi' = w0_hi, w1_lo' = w1_lo,
    env_stage' = env_stage, gc_requested' = gc_requested, env_stw_deadlock' = env_stw_deadlock,
  }

  action proc_child_exits = all {
    proc_stage >= 1,
    not(child_exited),
    child_exited' = true,
    proc_stage' = proc_stage, status_lost' = status_lost,
    handler_took_mutex' = handler_took_mutex,
    live_glo_count' = live_glo_count, gc_glo_snapshot' = gc_glo_snapshot,
    w0_hi' = w0_hi, w1_lo' = w1_lo,
    env_stage' = env_stage, gc_requested' = gc_requested, env_stw_deadlock' = env_stw_deadlock,
  }

  // SIGCHLD arrives on a peer processor while spawner has not yet registered the PID
  action proc_sigchld_fires = {
    val defer_reap_to_per_pid = true
    val handler_signal_safe = true
    all {
      child_exited,
      proc_stage < 3,
      // Buggy waitpid(-1) in SIGCHLD steals unregistered child and discards exit status
      status_lost' = (status_lost or (not(defer_reap_to_per_pid) and proc_stage == 1)),
      handler_took_mutex' = (handler_took_mutex or not(handler_signal_safe)),
      proc_stage' = proc_stage, child_exited' = child_exited,
      live_glo_count' = live_glo_count, gc_glo_snapshot' = gc_glo_snapshot,
      w0_hi' = w0_hi, w1_lo' = w1_lo,
      env_stage' = env_stage, gc_requested' = gc_requested, env_stw_deadlock' = env_stw_deadlock,
    }
  }

  action proc_register_device = all {
    proc_stage == 1,
    proc_stage' = 2,
    child_exited' = child_exited, status_lost' = status_lost,
    handler_took_mutex' = handler_took_mutex,
    live_glo_count' = live_glo_count, gc_glo_snapshot' = gc_glo_snapshot,
    w0_hi' = w0_hi, w1_lo' = w1_lo,
    env_stage' = env_stage, gc_requested' = gc_requested, env_stw_deadlock' = env_stw_deadlock,
  }

  action proc_poll_reap = all {
    proc_stage == 2,
    child_exited,
    not(status_lost),
    proc_stage' = 3,
    child_exited' = child_exited, status_lost' = status_lost,
    handler_took_mutex' = handler_took_mutex,
    live_glo_count' = live_glo_count, gc_glo_snapshot' = gc_glo_snapshot,
    w0_hi' = w0_hi, w1_lo' = w1_lo,
    env_stage' = env_stage, gc_requested' = gc_requested, env_stw_deadlock' = env_stw_deadlock,
  }

  // --- 2. Multi-VM GC global root snapshot ---
  action gc_take_glo_snapshot = all {
    gc_glo_snapshot == 0,
    gc_glo_snapshot' = live_glo_count,
    live_glo_count' = live_glo_count, w0_hi' = w0_hi, w1_lo' = w1_lo,
    proc_stage' = proc_stage, child_exited' = child_exited, status_lost' = status_lost,
    handler_took_mutex' = handler_took_mutex,
    env_stage' = env_stage, gc_requested' = gc_requested, env_stw_deadlock' = env_stw_deadlock,
  }

  // Peer VM B allocates a global concurrently
  action peer_vm_alloc_glo = all {
    live_glo_count == 5,
    live_glo_count' = 6,
    gc_glo_snapshot' = gc_glo_snapshot, w0_hi' = w0_hi, w1_lo' = w1_lo,
    proc_stage' = proc_stage, child_exited' = child_exited, status_lost' = status_lost,
    handler_took_mutex' = handler_took_mutex,
    env_stage' = env_stage, gc_requested' = gc_requested, env_stw_deadlock' = env_stw_deadlock,
  }

  action gc_worker0_mark = {
    val use_snapshot = true
    val n = if (use_snapshot) gc_glo_snapshot else live_glo_count
    all {
      gc_glo_snapshot > 0,
      w0_hi == -1,
      w0_hi' = (1 * n) / 2,
      live_glo_count' = live_glo_count, gc_glo_snapshot' = gc_glo_snapshot, w1_lo' = w1_lo,
      proc_stage' = proc_stage, child_exited' = child_exited, status_lost' = status_lost,
      handler_took_mutex' = handler_took_mutex,
      env_stage' = env_stage, gc_requested' = gc_requested, env_stw_deadlock' = env_stw_deadlock,
    }
  }

  action gc_worker1_mark = {
    val use_snapshot = true
    val n = if (use_snapshot) gc_glo_snapshot else live_glo_count
    all {
      gc_glo_snapshot > 0,
      w1_lo == -1,
      w1_lo' = (1 * n) / 2,
      live_glo_count' = live_glo_count, gc_glo_snapshot' = gc_glo_snapshot, w0_hi' = w0_hi,
      proc_stage' = proc_stage, child_exited' = child_exited, status_lost' = status_lost,
      handler_took_mutex' = handler_took_mutex,
      env_stage' = env_stage, gc_requested' = gc_requested, env_stw_deadlock' = env_stw_deadlock,
    }
  }

  // --- 3. Shell ___os_environ snapshot released before GC safepoint ---
  action env_lock_and_copy = all {
    env_stage == 0,
    env_stage' = 1,
    gc_requested' = gc_requested, env_stw_deadlock' = env_stw_deadlock,
    proc_stage' = proc_stage, child_exited' = child_exited, status_lost' = status_lost,
    handler_took_mutex' = handler_took_mutex,
    live_glo_count' = live_glo_count, gc_glo_snapshot' = gc_glo_snapshot,
    w0_hi' = w0_hi, w1_lo' = w1_lo,
  }

  action env_enter_scm_alloc = {
    val unlock_before_scm_alloc = true
    all {
      env_stage == 1,
      env_stage' = 2,
      // If still holding environ_lock when entering alloc_scmobj_still -> STW GC, deadlocks!
      env_stw_deadlock' = (env_stw_deadlock or not(unlock_before_scm_alloc)),
      gc_requested' = true,
      proc_stage' = proc_stage, child_exited' = child_exited, status_lost' = status_lost,
      handler_took_mutex' = handler_took_mutex,
      live_glo_count' = live_glo_count, gc_glo_snapshot' = gc_glo_snapshot,
      w0_hi' = w0_hi, w1_lo' = w1_lo,
    }
  }

  action env_done = all {
    env_stage == 2,
    env_stage' = 3,
    gc_requested' = gc_requested, env_stw_deadlock' = env_stw_deadlock,
    proc_stage' = proc_stage, child_exited' = child_exited, status_lost' = status_lost,
    handler_took_mutex' = handler_took_mutex,
    live_glo_count' = live_glo_count, gc_glo_snapshot' = gc_glo_snapshot,
    w0_hi' = w0_hi, w1_lo' = w1_lo,
  }

  action done_stutter = all {
    proc_stage == 3,
    w0_hi != -1,
    w1_lo != -1,
    env_stage == 3,
    proc_stage' = proc_stage, child_exited' = child_exited, status_lost' = status_lost,
    handler_took_mutex' = handler_took_mutex,
    live_glo_count' = live_glo_count, gc_glo_snapshot' = gc_glo_snapshot,
    w0_hi' = w0_hi, w1_lo' = w1_lo,
    env_stage' = env_stage, gc_requested' = gc_requested, env_stw_deadlock' = env_stw_deadlock,
  }

  action step = any {
    proc_fork, proc_child_exits, proc_sigchld_fires, proc_register_device, proc_poll_reap,
    gc_take_glo_snapshot, peer_vm_alloc_glo, gc_worker0_mark, gc_worker1_mark,
    env_lock_and_copy, env_enter_scm_alloc, env_done,
    done_stutter,
  }

  val inv_no_lost_child_status = not(status_lost)
  val inv_signal_handler_async_safe = context_boundary_inv(
    if (child_exited) 1 else 0,
    if (proc_stage == 3) 1 else 0,
    if (handler_took_mutex) 1 else 0
  )
  val inv_multivm_gc_contiguous_partition = (w0_hi != -1 and w1_lo != -1) implies (w0_hi == w1_lo)
  val inv_shell_env_no_stw_deadlock = safepoint_lock_inv(
    if (env_stage == 1) 1 else 0,
    gc_requested,
    env_stw_deadlock
  )

  val inv_all = and {
    inv_no_lost_child_status,
    inv_signal_handler_async_safe,
    inv_multivm_gc_contiguous_partition,
    inv_shell_env_no_stw_deadlock,
  }
}
