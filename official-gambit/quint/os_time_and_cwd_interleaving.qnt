// Multi-actor concurrent interleaving model for:
//   1. Win32/POSIX heartbeat masking & interval configuration (`lib/os_time.c`):
//      2 SMP cores + 1 heartbeat timer thread racing on mask begin/end,
//      set_heartbeat_interval, and timer delivery.
//   2. Process CWD serialization (`lib/os_files.c`):
//      2 SMP cores racing on `___os_path_normalize_directory` (save -> chdir -> getcwd -> restore)
//      and `___os_set_current_directory` (chdir) under `___files_mod.cwd_mut`.
// Unbounded counter & transaction laws live in `lean/SharedStructuresAndLifecycle.lean`.

module os_time_and_cwd_interleaving {
  val use_atomic_mask_counter = true
  val use_heartbeat_mutex = true
  val use_cwd_mutex_on_set = true

  // --- Subsystem 1: Heartbeat mask & interval ---
  var p1_masked: bool
  var p2_masked: bool
  var mask_count: int
  var bool_enabled: bool       // only used by mutant
  var p1_saved_bool: bool
  var p2_saved_bool: bool
  var hb_mut_owner: int        // 0=free, 1=p1, 2=p2
  var kernel_interval: int     // 0=off, 1=1ms, 2=10ms
  var cached_interval: int
  var p1_hb_pc: int            // 0=idle, 1=set_kernel_only
  var p2_hb_pc: int
  var p1_hb_val: int
  var p2_hb_val: int
  var fired_while_masked: bool
  var permanently_disabled: bool

  // --- Subsystem 2: Process CWD (path-normalize vs set-current-directory) ---
  var cwd_mut_owner: int       // 0=free, 1=norm, 2=setcwd
  var proc_cwd: int            // 0=orig, 1=tmpA, 2=dirB
  var norm_pc: int             // 0=idle, 1=saved_old, 2=chdired_tmpA, 3=read_getcwd
  var norm_saved_cwd: int
  var norm_wrong_result: bool
  var setcwd_clobbered: bool
  var setcwd_committed: bool

  action init = all {
    p1_masked' = false,
    p2_masked' = false,
    mask_count' = 0,
    bool_enabled' = true,
    p1_saved_bool' = true,
    p2_saved_bool' = true,
    hb_mut_owner' = 0,
    kernel_interval' = 1,
    cached_interval' = 1,
    p1_hb_pc' = 0,
    p2_hb_pc' = 0,
    p1_hb_val' = 1,
    p2_hb_val' = 2,
    fired_while_masked' = false,
    permanently_disabled' = false,
    cwd_mut_owner' = 0,
    proc_cwd' = 0,
    norm_pc' = 0,
    norm_saved_cwd' = 0,
    norm_wrong_result' = false,
    setcwd_clobbered' = false,
    setcwd_committed' = false,
  }

  // Heartbeat mask begin/end for P1 and P2
  action p1_mask_begin = all {
    not(p1_masked),
    p1_masked' = true,
    mask_count' = if (use_atomic_mask_counter) mask_count + 1 else mask_count,
    p1_saved_bool' = bool_enabled,
    bool_enabled' = false,
    p2_masked' = p2_masked, p2_saved_bool' = p2_saved_bool,
    hb_mut_owner' = hb_mut_owner, kernel_interval' = kernel_interval,
    cached_interval' = cached_interval, p1_hb_pc' = p1_hb_pc, p2_hb_pc' = p2_hb_pc,
    p1_hb_val' = p1_hb_val, p2_hb_val' = p2_hb_val,
    fired_while_masked' = fired_while_masked, permanently_disabled' = permanently_disabled,
    cwd_mut_owner' = cwd_mut_owner, proc_cwd' = proc_cwd, norm_pc' = norm_pc,
    norm_saved_cwd' = norm_saved_cwd, norm_wrong_result' = norm_wrong_result,
    setcwd_clobbered' = setcwd_clobbered, setcwd_committed' = setcwd_committed,
  }

  action p2_mask_begin = all {
    not(p2_masked),
    p2_masked' = true,
    mask_count' = if (use_atomic_mask_counter) mask_count + 1 else mask_count,
    p2_saved_bool' = bool_enabled,
    bool_enabled' = false,
    p1_masked' = p1_masked, p1_saved_bool' = p1_saved_bool,
    hb_mut_owner' = hb_mut_owner, kernel_interval' = kernel_interval,
    cached_interval' = cached_interval, p1_hb_pc' = p1_hb_pc, p2_hb_pc' = p2_hb_pc,
    p1_hb_val' = p1_hb_val, p2_hb_val' = p2_hb_val,
    fired_while_masked' = fired_while_masked, permanently_disabled' = permanently_disabled,
    cwd_mut_owner' = cwd_mut_owner, proc_cwd' = proc_cwd, norm_pc' = norm_pc,
    norm_saved_cwd' = norm_saved_cwd, norm_wrong_result' = norm_wrong_result,
    setcwd_clobbered' = setcwd_clobbered, setcwd_committed' = setcwd_committed,
  }

  action p1_mask_end = all {
    p1_masked,
    p1_masked' = false,
    mask_count' = if (use_atomic_mask_counter) mask_count - 1 else mask_count,
    bool_enabled' = p1_saved_bool,
    permanently_disabled' =
      if (not(use_atomic_mask_counter) and not(p2_masked) and not(p1_saved_bool)) true
      else permanently_disabled,
    p2_masked' = p2_masked, p1_saved_bool' = p1_saved_bool, p2_saved_bool' = p2_saved_bool,
    hb_mut_owner' = hb_mut_owner, kernel_interval' = kernel_interval,
    cached_interval' = cached_interval, p1_hb_pc' = p1_hb_pc, p2_hb_pc' = p2_hb_pc,
    p1_hb_val' = p1_hb_val, p2_hb_val' = p2_hb_val,
    fired_while_masked' = fired_while_masked,
    cwd_mut_owner' = cwd_mut_owner, proc_cwd' = proc_cwd, norm_pc' = norm_pc,
    norm_saved_cwd' = norm_saved_cwd, norm_wrong_result' = norm_wrong_result,
    setcwd_clobbered' = setcwd_clobbered, setcwd_committed' = setcwd_committed,
  }

  action p2_mask_end = all {
    p2_masked,
    p2_masked' = false,
    mask_count' = if (use_atomic_mask_counter) mask_count - 1 else mask_count,
    bool_enabled' = p2_saved_bool,
    permanently_disabled' =
      if (not(use_atomic_mask_counter) and not(p1_masked) and not(p2_saved_bool)) true
      else permanently_disabled,
    p1_masked' = p1_masked, p1_saved_bool' = p1_saved_bool, p2_saved_bool' = p2_saved_bool,
    hb_mut_owner' = hb_mut_owner, kernel_interval' = kernel_interval,
    cached_interval' = cached_interval, p1_hb_pc' = p1_hb_pc, p2_hb_pc' = p2_hb_pc,
    p1_hb_val' = p1_hb_val, p2_hb_val' = p2_hb_val,
    fired_while_masked' = fired_while_masked,
    cwd_mut_owner' = cwd_mut_owner, proc_cwd' = proc_cwd, norm_pc' = norm_pc,
    norm_saved_cwd' = norm_saved_cwd, norm_wrong_result' = norm_wrong_result,
    setcwd_clobbered' = setcwd_clobbered, setcwd_committed' = setcwd_committed,
  }

  action heartbeat_thread_tick = all {
    val can_fire = if (use_atomic_mask_counter) (mask_count == 0) else bool_enabled
    all {
      can_fire,
      fired_while_masked' = if (p1_masked or p2_masked) true else fired_while_masked,
      p1_masked' = p1_masked, p2_masked' = p2_masked, mask_count' = mask_count,
      bool_enabled' = bool_enabled, p1_saved_bool' = p1_saved_bool, p2_saved_bool' = p2_saved_bool,
      hb_mut_owner' = hb_mut_owner, kernel_interval' = kernel_interval,
      cached_interval' = cached_interval, p1_hb_pc' = p1_hb_pc, p2_hb_pc' = p2_hb_pc,
      p1_hb_val' = p1_hb_val, p2_hb_val' = p2_hb_val,
      permanently_disabled' = permanently_disabled,
      cwd_mut_owner' = cwd_mut_owner, proc_cwd' = proc_cwd, norm_pc' = norm_pc,
      norm_saved_cwd' = norm_saved_cwd, norm_wrong_result' = norm_wrong_result,
      setcwd_clobbered' = setcwd_clobbered, setcwd_committed' = setcwd_committed,
    }
  }

  // Heartbeat set_interval (2 steps: update kernel timer, then update cached_interval)
  action p1_set_hb_step1 = all {
    p1_hb_pc == 0,
    (not(use_heartbeat_mutex)) or (hb_mut_owner == 0),
    hb_mut_owner' = if (use_heartbeat_mutex) 1 else hb_mut_owner,
    kernel_interval' = p1_hb_val,
    p1_hb_pc' = 1,
    cached_interval' = cached_interval, p2_hb_pc' = p2_hb_pc,
    p1_hb_val' = p1_hb_val, p2_hb_val' = p2_hb_val,
    p1_masked' = p1_masked, p2_masked' = p2_masked, mask_count' = mask_count,
    bool_enabled' = bool_enabled, p1_saved_bool' = p1_saved_bool, p2_saved_bool' = p2_saved_bool,
    fired_while_masked' = fired_while_masked, permanently_disabled' = permanently_disabled,
    cwd_mut_owner' = cwd_mut_owner, proc_cwd' = proc_cwd, norm_pc' = norm_pc,
    norm_saved_cwd' = norm_saved_cwd, norm_wrong_result' = norm_wrong_result,
    setcwd_clobbered' = setcwd_clobbered, setcwd_committed' = setcwd_committed,
  }

  action p1_set_hb_step2 = all {
    p1_hb_pc == 1,
    cached_interval' = p1_hb_val,
    p1_hb_pc' = 0,
    hb_mut_owner' = if (use_heartbeat_mutex) 0 else hb_mut_owner,
    kernel_interval' = kernel_interval, p2_hb_pc' = p2_hb_pc,
    p1_hb_val' = p1_hb_val, p2_hb_val' = p2_hb_val,
    p1_masked' = p1_masked, p2_masked' = p2_masked, mask_count' = mask_count,
    bool_enabled' = bool_enabled, p1_saved_bool' = p1_saved_bool, p2_saved_bool' = p2_saved_bool,
    fired_while_masked' = fired_while_masked, permanently_disabled' = permanently_disabled,
    cwd_mut_owner' = cwd_mut_owner, proc_cwd' = proc_cwd, norm_pc' = norm_pc,
    norm_saved_cwd' = norm_saved_cwd, norm_wrong_result' = norm_wrong_result,
    setcwd_clobbered' = setcwd_clobbered, setcwd_committed' = setcwd_committed,
  }

  action p2_set_hb_step1 = all {
    p2_hb_pc == 0,
    (not(use_heartbeat_mutex)) or (hb_mut_owner == 0),
    hb_mut_owner' = if (use_heartbeat_mutex) 2 else hb_mut_owner,
    kernel_interval' = p2_hb_val,
    p2_hb_pc' = 1,
    cached_interval' = cached_interval, p1_hb_pc' = p1_hb_pc,
    p1_hb_val' = p1_hb_val, p2_hb_val' = p2_hb_val,
    p1_masked' = p1_masked, p2_masked' = p2_masked, mask_count' = mask_count,
    bool_enabled' = bool_enabled, p1_saved_bool' = p1_saved_bool, p2_saved_bool' = p2_saved_bool,
    fired_while_masked' = fired_while_masked, permanently_disabled' = permanently_disabled,
    cwd_mut_owner' = cwd_mut_owner, proc_cwd' = proc_cwd, norm_pc' = norm_pc,
    norm_saved_cwd' = norm_saved_cwd, norm_wrong_result' = norm_wrong_result,
    setcwd_clobbered' = setcwd_clobbered, setcwd_committed' = setcwd_committed,
  }

  action p2_set_hb_step2 = all {
    p2_hb_pc == 1,
    cached_interval' = p2_hb_val,
    p2_hb_pc' = 0,
    hb_mut_owner' = if (use_heartbeat_mutex) 0 else hb_mut_owner,
    kernel_interval' = kernel_interval, p1_hb_pc' = p1_hb_pc,
    p1_hb_val' = p1_hb_val, p2_hb_val' = p2_hb_val,
    p1_masked' = p1_masked, p2_masked' = p2_masked, mask_count' = mask_count,
    bool_enabled' = bool_enabled, p1_saved_bool' = p1_saved_bool, p2_saved_bool' = p2_saved_bool,
    fired_while_masked' = fired_while_masked, permanently_disabled' = permanently_disabled,
    cwd_mut_owner' = cwd_mut_owner, proc_cwd' = proc_cwd, norm_pc' = norm_pc,
    norm_saved_cwd' = norm_saved_cwd, norm_wrong_result' = norm_wrong_result,
    setcwd_clobbered' = setcwd_clobbered, setcwd_committed' = setcwd_committed,
  }

  // --- Subsystem 2: path_normalize(tmpA=1) vs set_current_directory(dirB=2) ---
  action norm_acquire_and_save = all {
    norm_pc == 0,
    cwd_mut_owner == 0,
    cwd_mut_owner' = 1,
    norm_saved_cwd' = proc_cwd,
    norm_pc' = 1,
    proc_cwd' = proc_cwd, norm_wrong_result' = norm_wrong_result,
    setcwd_clobbered' = setcwd_clobbered, setcwd_committed' = setcwd_committed,
    p1_masked' = p1_masked, p2_masked' = p2_masked, mask_count' = mask_count,
    bool_enabled' = bool_enabled, p1_saved_bool' = p1_saved_bool, p2_saved_bool' = p2_saved_bool,
    hb_mut_owner' = hb_mut_owner, kernel_interval' = kernel_interval,
    cached_interval' = cached_interval, p1_hb_pc' = p1_hb_pc, p2_hb_pc' = p2_hb_pc,
    p1_hb_val' = p1_hb_val, p2_hb_val' = p2_hb_val,
    fired_while_masked' = fired_while_masked, permanently_disabled' = permanently_disabled,
  }

  action norm_chdir_target = all {
    norm_pc == 1,
    proc_cwd' = 1,
    norm_pc' = 2,
    cwd_mut_owner' = cwd_mut_owner, norm_saved_cwd' = norm_saved_cwd,
    norm_wrong_result' = norm_wrong_result, setcwd_clobbered' = setcwd_clobbered,
    setcwd_committed' = setcwd_committed,
    p1_masked' = p1_masked, p2_masked' = p2_masked, mask_count' = mask_count,
    bool_enabled' = bool_enabled, p1_saved_bool' = p1_saved_bool, p2_saved_bool' = p2_saved_bool,
    hb_mut_owner' = hb_mut_owner, kernel_interval' = kernel_interval,
    cached_interval' = cached_interval, p1_hb_pc' = p1_hb_pc, p2_hb_pc' = p2_hb_pc,
    p1_hb_val' = p1_hb_val, p2_hb_val' = p2_hb_val,
    fired_while_masked' = fired_while_masked, permanently_disabled' = permanently_disabled,
  }

  action norm_getcwd_and_restore = all {
    norm_pc == 2,
    norm_wrong_result' = if (proc_cwd != 1) true else norm_wrong_result,
    setcwd_clobbered' = if (setcwd_committed and norm_saved_cwd != 2) true else setcwd_clobbered,
    proc_cwd' = norm_saved_cwd,
    cwd_mut_owner' = 0,
    norm_pc' = 0,
    norm_saved_cwd' = norm_saved_cwd, setcwd_committed' = setcwd_committed,
    p1_masked' = p1_masked, p2_masked' = p2_masked, mask_count' = mask_count,
    bool_enabled' = bool_enabled, p1_saved_bool' = p1_saved_bool, p2_saved_bool' = p2_saved_bool,
    hb_mut_owner' = hb_mut_owner, kernel_interval' = kernel_interval,
    cached_interval' = cached_interval, p1_hb_pc' = p1_hb_pc, p2_hb_pc' = p2_hb_pc,
    p1_hb_val' = p1_hb_val, p2_hb_val' = p2_hb_val,
    fired_while_masked' = fired_while_masked, permanently_disabled' = permanently_disabled,
  }

  action set_cwd_to_dirB = all {
    not(setcwd_committed),
    (not(use_cwd_mutex_on_set)) or (cwd_mut_owner == 0),
    proc_cwd' = 2,
    setcwd_committed' = true,
    cwd_mut_owner' = cwd_mut_owner,
    norm_pc' = norm_pc, norm_saved_cwd' = norm_saved_cwd,
    norm_wrong_result' = norm_wrong_result, setcwd_clobbered' = setcwd_clobbered,
    p1_masked' = p1_masked, p2_masked' = p2_masked, mask_count' = mask_count,
    bool_enabled' = bool_enabled, p1_saved_bool' = p1_saved_bool, p2_saved_bool' = p2_saved_bool,
    hb_mut_owner' = hb_mut_owner, kernel_interval' = kernel_interval,
    cached_interval' = cached_interval, p1_hb_pc' = p1_hb_pc, p2_hb_pc' = p2_hb_pc,
    p1_hb_val' = p1_hb_val, p2_hb_val' = p2_hb_val,
    fired_while_masked' = fired_while_masked, permanently_disabled' = permanently_disabled,
  }

  action step = any {
    p1_mask_begin, p2_mask_begin, p1_mask_end, p2_mask_end, heartbeat_thread_tick,
    p1_set_hb_step1, p1_set_hb_step2, p2_set_hb_step1, p2_set_hb_step2,
    norm_acquire_and_save, norm_chdir_target, norm_getcwd_and_restore, set_cwd_to_dirB,
  }

  val inv_mask_safe =
    not(fired_while_masked) and
    not(permanently_disabled) and
    (use_atomic_mask_counter implies
      mask_count == (if (p1_masked) 1 else 0) + (if (p2_masked) 1 else 0))

  val inv_hb_interval_consistent =
    (p1_hb_pc == 0 and p2_hb_pc == 0) implies (kernel_interval == cached_interval)

  val inv_cwd_consistent =
    not(norm_wrong_result) and not(setcwd_clobbered)

  val inv_all = inv_mask_safe and inv_hb_interval_consistent and inv_cwd_consistent
}
