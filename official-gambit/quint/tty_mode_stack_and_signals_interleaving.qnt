// -*- mode: Bluespec; -*-
// Multi-actor concurrent interleaving model for Gambit `lib/os_tty.c`:
// 1. Two SMP cores concurrently running `___device_tty_mode_save` /
//    `___device_tty_mode_restore` (in-place pointer reversal of `mode_save_stack`)
//    and `___device_tty_mode_set`.
// 2. Asynchronous `SIGWINCH` and `SIGCONT` signal preemption at ANY step:
//    - Fixed design: `tty_signal_handler` ONLY increments monotonic lock-free
//      `sigwinch_epoch` / `sigcont_epoch` (O(1), async-signal-safe, zero locks,
//      zero pointer dereferences). `mode_save_stack_mut` serializes stack mutation
//      and `mode_set`, and `___device_tty_force_open` drains pending epochs.
//    - Red-team mutants:
//      * `use_mode_stack_mutex = false`: unlocked in-place reversal corrupts list.
//      * `sigwinch_uses_epoch = false`: `SIGWINCH` walks `mode_save_stack` while
//        a core is mid-reversal or freeing a device (corrupted list / UAF).
//      * `sigcont_uses_deferred_epoch = false`: `SIGCONT` calls
//        `___device_tty_mode_restore` directly inside signal context (self-deadlock
//        or re-entrant list corruption).

module tty_mode_stack_and_signals_interleaving {
  import architecture_traits.* from "../../common/quint/architecture_traits"
  val use_mode_stack_mutex = true
  val sigwinch_uses_epoch = true
  val sigcont_uses_deferred_epoch = true

  // 0 = unlocked, 1 = core 1, 2 = core 2
  var stack_mut_owner: int
  // Number of cores actively executing in-place reversal on `mode_save_stack`
  var active_reversers: int
  // Whether `mode_save_stack` links are currently reversed mid-operation
  var list_mid_reversal: bool

  // Core 1 & Core 2 phases:
  // 0 = idle, 1 = acquired lock / starting reversal, 2 = mid-reversal, 3 = done
  var c1_phase: int
  var c2_phase: int

  // Signal epoch protocol for SIGWINCH (per-device) and SIGCONT (module-wide)
  var sigwinch_epoch: int
  var dev_last_winch_epoch: int
  var dev_winch_snap: int
  var dev_updating_size: bool

  var sigcont_epoch: int
  var last_sigcont_epoch: int
  var cont_snap: int
  var flushing_cont: bool

  // Fault latches
  var stack_corrupted: bool
  var signal_handler_uaf_or_cycle: bool
  var signal_self_deadlock: bool
  var lost_winch_after_idle: bool
  var lost_cont_after_idle: bool

  action init = all {
    stack_mut_owner' = 0,
    active_reversers' = 0,
    list_mid_reversal' = false,
    c1_phase' = 0,
    c2_phase' = 0,
    sigwinch_epoch' = 0,
    dev_last_winch_epoch' = 0,
    dev_winch_snap' = 0,
    dev_updating_size' = false,
    sigcont_epoch' = 0,
    last_sigcont_epoch' = 0,
    cont_snap' = 0,
    flushing_cont' = false,
    stack_corrupted' = false,
    signal_handler_uaf_or_cycle' = false,
    signal_self_deadlock' = false,
    lost_winch_after_idle' = false,
    lost_cont_after_idle' = false,
  }

  // Core 1 begins mode_restore / mode_set
  action c1_begin = all {
    c1_phase == 0,
    not(use_mode_stack_mutex) or (stack_mut_owner == 0),
    stack_mut_owner' = if (use_mode_stack_mutex) 1 else stack_mut_owner,
    active_reversers' = active_reversers + 1,
    list_mid_reversal' = true,
    c1_phase' = 1,
    stack_corrupted' = (stack_corrupted or (active_reversers > 0)),
    c2_phase' = c2_phase,
    sigwinch_epoch' = sigwinch_epoch,
    dev_last_winch_epoch' = dev_last_winch_epoch,
    dev_winch_snap' = dev_winch_snap,
    dev_updating_size' = dev_updating_size,
    sigcont_epoch' = sigcont_epoch,
    last_sigcont_epoch' = last_sigcont_epoch,
    cont_snap' = cont_snap,
    flushing_cont' = flushing_cont,
    signal_handler_uaf_or_cycle' = signal_handler_uaf_or_cycle,
    signal_self_deadlock' = signal_self_deadlock,
    lost_winch_after_idle' = lost_winch_after_idle,
    lost_cont_after_idle' = lost_cont_after_idle,
  }

  action c1_finish = all {
    c1_phase == 1,
    stack_mut_owner' = if (use_mode_stack_mutex and stack_mut_owner == 1) 0 else stack_mut_owner,
    active_reversers' = active_reversers - 1,
    list_mid_reversal' = (active_reversers - 1) > 0,
    c1_phase' = 0,
    c2_phase' = c2_phase,
    sigwinch_epoch' = sigwinch_epoch,
    dev_last_winch_epoch' = dev_last_winch_epoch,
    dev_winch_snap' = dev_winch_snap,
    dev_updating_size' = dev_updating_size,
    sigcont_epoch' = sigcont_epoch,
    last_sigcont_epoch' = last_sigcont_epoch,
    cont_snap' = cont_snap,
    flushing_cont' = flushing_cont,
    stack_corrupted' = stack_corrupted,
    signal_handler_uaf_or_cycle' = signal_handler_uaf_or_cycle,
    signal_self_deadlock' = signal_self_deadlock,
    lost_winch_after_idle' = lost_winch_after_idle,
    lost_cont_after_idle' = lost_cont_after_idle,
  }

  // Core 2 begins mode_restore / mode_save / mode_reset
  action c2_begin = all {
    c2_phase == 0,
    not(use_mode_stack_mutex) or (stack_mut_owner == 0),
    stack_mut_owner' = if (use_mode_stack_mutex) 2 else stack_mut_owner,
    active_reversers' = active_reversers + 1,
    list_mid_reversal' = true,
    c2_phase' = 1,
    stack_corrupted' = (stack_corrupted or (active_reversers > 0)),
    c1_phase' = c1_phase,
    sigwinch_epoch' = sigwinch_epoch,
    dev_last_winch_epoch' = dev_last_winch_epoch,
    dev_winch_snap' = dev_winch_snap,
    dev_updating_size' = dev_updating_size,
    sigcont_epoch' = sigcont_epoch,
    last_sigcont_epoch' = last_sigcont_epoch,
    cont_snap' = cont_snap,
    flushing_cont' = flushing_cont,
    signal_handler_uaf_or_cycle' = signal_handler_uaf_or_cycle,
    signal_self_deadlock' = signal_self_deadlock,
    lost_winch_after_idle' = lost_winch_after_idle,
    lost_cont_after_idle' = lost_cont_after_idle,
  }

  action c2_finish = all {
    c2_phase == 1,
    stack_mut_owner' = if (use_mode_stack_mutex and stack_mut_owner == 2) 0 else stack_mut_owner,
    active_reversers' = active_reversers - 1,
    list_mid_reversal' = (active_reversers - 1) > 0,
    c2_phase' = 0,
    c1_phase' = c1_phase,
    sigwinch_epoch' = sigwinch_epoch,
    dev_last_winch_epoch' = dev_last_winch_epoch,
    dev_winch_snap' = dev_winch_snap,
    dev_updating_size' = dev_updating_size,
    sigcont_epoch' = sigcont_epoch,
    last_sigcont_epoch' = last_sigcont_epoch,
    cont_snap' = cont_snap,
    flushing_cont' = flushing_cont,
    stack_corrupted' = stack_corrupted,
    signal_handler_uaf_or_cycle' = signal_handler_uaf_or_cycle,
    signal_self_deadlock' = signal_self_deadlock,
    lost_winch_after_idle' = lost_winch_after_idle,
    lost_cont_after_idle' = lost_cont_after_idle,
  }

  // Asynchronous SIGWINCH arrival at ANY point (bounded epoch <= 3 for TLC)
  action sigwinch_arrive = all {
    sigwinch_epoch < 3,
    sigwinch_epoch' = sigwinch_epoch + 1,
    // Legacy mutant walks mode_save_stack directly inside SIGWINCH handler!
    signal_handler_uaf_or_cycle' =
      (signal_handler_uaf_or_cycle or (not(sigwinch_uses_epoch) and list_mid_reversal)),
    stack_mut_owner' = stack_mut_owner,
    active_reversers' = active_reversers,
    list_mid_reversal' = list_mid_reversal,
    c1_phase' = c1_phase,
    c2_phase' = c2_phase,
    dev_last_winch_epoch' = dev_last_winch_epoch,
    dev_winch_snap' = dev_winch_snap,
    dev_updating_size' = dev_updating_size,
    sigcont_epoch' = sigcont_epoch,
    last_sigcont_epoch' = last_sigcont_epoch,
    cont_snap' = cont_snap,
    flushing_cont' = flushing_cont,
    stack_corrupted' = stack_corrupted,
    signal_self_deadlock' = signal_self_deadlock,
    lost_winch_after_idle' = lost_winch_after_idle,
    lost_cont_after_idle' = lost_cont_after_idle,
  }

  // Consumer snapshots sigwinch_epoch BEFORE ioctl(TIOCGWINSZ)
  action winch_update_begin = all {
    not(dev_updating_size),
    sigwinch_epoch != dev_last_winch_epoch,
    dev_winch_snap' = sigwinch_epoch,
    dev_updating_size' = true,
    stack_mut_owner' = stack_mut_owner,
    active_reversers' = active_reversers,
    list_mid_reversal' = list_mid_reversal,
    c1_phase' = c1_phase,
    c2_phase' = c2_phase,
    sigwinch_epoch' = sigwinch_epoch,
    dev_last_winch_epoch' = dev_last_winch_epoch,
    sigcont_epoch' = sigcont_epoch,
    last_sigcont_epoch' = last_sigcont_epoch,
    cont_snap' = cont_snap,
    flushing_cont' = flushing_cont,
    stack_corrupted' = stack_corrupted,
    signal_handler_uaf_or_cycle' = signal_handler_uaf_or_cycle,
    signal_self_deadlock' = signal_self_deadlock,
    lost_winch_after_idle' = lost_winch_after_idle,
    lost_cont_after_idle' = lost_cont_after_idle,
  }

  // Consumer commits snapshot AFTER ioctl; if another SIGWINCH arrived mid-ioctl,
  // sigwinch_epoch > dev_winch_snap so dev_last_winch_epoch' != sigwinch_epoch!
  action winch_update_commit = all {
    dev_updating_size,
    dev_last_winch_epoch' = dev_winch_snap,
    dev_updating_size' = false,
    lost_winch_after_idle' =
      (lost_winch_after_idle or (sigwinch_epoch > dev_winch_snap and dev_winch_snap == sigwinch_epoch)),
    stack_mut_owner' = stack_mut_owner,
    active_reversers' = active_reversers,
    list_mid_reversal' = list_mid_reversal,
    c1_phase' = c1_phase,
    c2_phase' = c2_phase,
    sigwinch_epoch' = sigwinch_epoch,
    dev_winch_snap' = dev_winch_snap,
    sigcont_epoch' = sigcont_epoch,
    last_sigcont_epoch' = last_sigcont_epoch,
    cont_snap' = cont_snap,
    flushing_cont' = flushing_cont,
    stack_corrupted' = stack_corrupted,
    signal_handler_uaf_or_cycle' = signal_handler_uaf_or_cycle,
    signal_self_deadlock' = signal_self_deadlock,
    lost_cont_after_idle' = lost_cont_after_idle,
  }

  // Asynchronous SIGCONT arrival at ANY point (bounded epoch <= 3 for TLC)
  action sigcont_arrive = all {
    sigcont_epoch < 3,
    sigcont_epoch' = sigcont_epoch + 1,
    // Legacy mutant calls ___device_tty_mode_restore directly inside SIGCONT!
    // If any core holds mode_save_stack_mut (or is mid-reversal), signal re-entry
    // either self-deadlocks or corrupts the in-place reversed linked list.
    signal_self_deadlock' =
      (signal_self_deadlock or (not(sigcont_uses_deferred_epoch) and (stack_mut_owner != 0 or list_mid_reversal))),
    stack_mut_owner' = stack_mut_owner,
    active_reversers' = active_reversers,
    list_mid_reversal' = list_mid_reversal,
    c1_phase' = c1_phase,
    c2_phase' = c2_phase,
    sigwinch_epoch' = sigwinch_epoch,
    dev_last_winch_epoch' = dev_last_winch_epoch,
    dev_winch_snap' = dev_winch_snap,
    dev_updating_size' = dev_updating_size,
    last_sigcont_epoch' = last_sigcont_epoch,
    cont_snap' = cont_snap,
    flushing_cont' = flushing_cont,
    stack_corrupted' = stack_corrupted,
    signal_handler_uaf_or_cycle' = signal_handler_uaf_or_cycle,
    lost_winch_after_idle' = lost_winch_after_idle,
    lost_cont_after_idle' = lost_cont_after_idle,
  }

  // Deferred SIGCONT flush under mode_save_stack_mut (outside signal context)
  action sigcont_flush_begin = all {
    not(flushing_cont),
    sigcont_epoch != last_sigcont_epoch,
    stack_mut_owner == 0,
    stack_mut_owner' = 3,
    cont_snap' = sigcont_epoch,
    last_sigcont_epoch' = sigcont_epoch,
    flushing_cont' = true,
    active_reversers' = active_reversers + 1,
    list_mid_reversal' = true,
    stack_corrupted' = (stack_corrupted or (active_reversers > 0)),
    c1_phase' = c1_phase,
    c2_phase' = c2_phase,
    sigwinch_epoch' = sigwinch_epoch,
    dev_last_winch_epoch' = dev_last_winch_epoch,
    dev_winch_snap' = dev_winch_snap,
    dev_updating_size' = dev_updating_size,
    sigcont_epoch' = sigcont_epoch,
    signal_handler_uaf_or_cycle' = signal_handler_uaf_or_cycle,
    signal_self_deadlock' = signal_self_deadlock,
    lost_winch_after_idle' = lost_winch_after_idle,
    lost_cont_after_idle' = lost_cont_after_idle,
  }

  action sigcont_flush_finish = all {
    flushing_cont,
    stack_mut_owner' = 0,
    flushing_cont' = false,
    active_reversers' = active_reversers - 1,
    list_mid_reversal' = (active_reversers - 1) > 0,
    lost_cont_after_idle' =
      (lost_cont_after_idle or (sigcont_epoch > cont_snap and last_sigcont_epoch == sigcont_epoch)),
    c1_phase' = c1_phase,
    c2_phase' = c2_phase,
    sigwinch_epoch' = sigwinch_epoch,
    dev_last_winch_epoch' = dev_last_winch_epoch,
    dev_winch_snap' = dev_winch_snap,
    dev_updating_size' = dev_updating_size,
    sigcont_epoch' = sigcont_epoch,
    last_sigcont_epoch' = last_sigcont_epoch,
    cont_snap' = cont_snap,
    stack_corrupted' = stack_corrupted,
    signal_handler_uaf_or_cycle' = signal_handler_uaf_or_cycle,
    signal_self_deadlock' = signal_self_deadlock,
    lost_winch_after_idle' = lost_winch_after_idle,
  }

  action step = any {
    c1_begin,
    c1_finish,
    c2_begin,
    c2_finish,
    sigwinch_arrive,
    winch_update_begin,
    winch_update_commit,
    sigcont_arrive,
    sigcont_flush_begin,
    sigcont_flush_finish,
  }

  val inv_no_stack_corruption = not(stack_corrupted) and (active_reversers <= 1)
  val inv_signal_safety = not(signal_handler_uaf_or_cycle) and not(signal_self_deadlock)
  val inv_epoch_monotonic =
    context_op_permitted("async_signal", "atomic_signal_bump") and
    context_boundary_inv(sigwinch_epoch, dev_last_winch_epoch, if (signal_handler_uaf_or_cycle) 1 else 0) and
    context_boundary_inv(sigcont_epoch, last_sigcont_epoch, if (signal_self_deadlock) 1 else 0) and
    not(lost_winch_after_idle) and
    not(lost_cont_after_idle)
  val inv_all = inv_no_stack_corruption and inv_signal_safety and inv_epoch_monotonic
}
