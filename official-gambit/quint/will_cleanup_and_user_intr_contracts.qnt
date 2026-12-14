// Quint model for official Gambit SMP will execution, final-will registry
// compaction vs exit drain, exit cleanup single-execution, and deferred
// user-interrupt CAS handoff.
//
// Proves:
//   1. Atomic CAS on will action prevents double-execution and ensures the
//      unique winner always observes an intact testator.
//   2. CAS compaction of ##final-will-registry keeps live final wills visible
//      at every instant so concurrent ##execute-final-wills! never drops them,
//      and a stale compaction CAS fails after drain without resurrection.
//   3. Atomic CAS on ##cleaning-up-box ensures ##exit-cleanup runs at most once.
//   4. Atomic CAS on ##user-interrupt-pending-box prevents both lost deferred
//      interrupts and duplicate delivery.

module will_cleanup_and_user_intr_contracts {
  import architecture_traits.* from "../../common/quint/architecture_traits"
  // 1. Concurrent ##will-execute! (2 processors racing on the same will)
  var will_action_live: bool
  var will_testator_live: bool
  var w1_pc: int // 0=idle, 1=read_live, 2=done
  var w2_pc: int
  var w1_saw_testator: bool
  var w2_saw_testator: bool
  var will_exec_count: int
  var will_corrupt_testator: bool

  // 2. ##gc-final-will-registry! compaction vs ##execute-final-wills! drain
  var reg_live: int      // live wills currently visible in registry (0..1)
  var reg_dead: int      // dead wills currently in registry (0..1)
  var reg_version: int   // CAS version token (0..3)
  var gc_compacting: bool
  var gc_snap_ver: int
  var gc_snap_live: int
  var exit_drained: bool
  var exit_executed_live: int
  var reg_resurrected: bool

  // 3. ##exit-cleanup concurrent (exit) calls
  var cleaning_up: bool
  var e1_pc: int // 0=idle, 1=read_false, 2=done
  var e2_pc: int
  var cleanup_runs: int

  // 4. ##user-interrupt-pending-box defer vs handler swap
  var user_intr_pending: bool
  var u_swap_pc: int // 0=idle, 1=read_false, 2=done
  var user_intr_deferred: bool
  var user_intr_delivered: int
  var user_intr_lost: bool

  action init = all {
    will_action_live' = true,
    will_testator_live' = true,
    w1_pc' = 0,
    w2_pc' = 0,
    w1_saw_testator' = false,
    w2_saw_testator' = false,
    will_exec_count' = 0,
    will_corrupt_testator' = false,
    reg_live' = 1,
    reg_dead' = 1,
    reg_version' = 0,
    gc_compacting' = false,
    gc_snap_ver' = 0,
    gc_snap_live' = 0,
    exit_drained' = false,
    exit_executed_live' = 0,
    reg_resurrected' = false,
    cleaning_up' = false,
    e1_pc' = 0,
    e2_pc' = 0,
    cleanup_runs' = 0,
    user_intr_pending' = false,
    u_swap_pc' = 0,
    user_intr_deferred' = false,
    user_intr_delivered' = 0,
    user_intr_lost' = false,
  }

  // --- Submodel 1: ##will-execute! ---
  action w1_read = all {
    w1_pc == 0,
    if (will_action_live) all {
      w1_pc' = 1,
      w1_saw_testator' = will_testator_live,
    } else all {
      w1_pc' = 2,
      w1_saw_testator' = w1_saw_testator,
    },
    will_action_live' = will_action_live,
    will_testator_live' = will_testator_live,
    w2_pc' = w2_pc,
    w2_saw_testator' = w2_saw_testator,
    will_exec_count' = will_exec_count,
    will_corrupt_testator' = will_corrupt_testator,
    reg_live' = reg_live, reg_dead' = reg_dead, reg_version' = reg_version,
    gc_compacting' = gc_compacting, gc_snap_ver' = gc_snap_ver, gc_snap_live' = gc_snap_live,
    exit_drained' = exit_drained, exit_executed_live' = exit_executed_live, reg_resurrected' = reg_resurrected,
    cleaning_up' = cleaning_up, e1_pc' = e1_pc, e2_pc' = e2_pc, cleanup_runs' = cleanup_runs,
    user_intr_pending' = user_intr_pending, u_swap_pc' = u_swap_pc,
    user_intr_deferred' = user_intr_deferred, user_intr_delivered' = user_intr_delivered,
    user_intr_lost' = user_intr_lost,
  }

  action w1_claim_and_run = all {
    w1_pc == 1,
    val use_cas_claim = true
    val won = if (use_cas_claim) will_action_live else true
    all {
      w1_pc' = 2,
      will_action_live' = if (won) false else will_action_live,
      will_testator_live' = if (won) false else will_testator_live,
      will_exec_count' = if (won) will_exec_count + 1 else will_exec_count,
      will_corrupt_testator' = (will_corrupt_testator or (won and not(w1_saw_testator))),
      w1_saw_testator' = w1_saw_testator,
      w2_pc' = w2_pc,
      w2_saw_testator' = w2_saw_testator,
      reg_live' = reg_live, reg_dead' = reg_dead, reg_version' = reg_version,
      gc_compacting' = gc_compacting, gc_snap_ver' = gc_snap_ver, gc_snap_live' = gc_snap_live,
      exit_drained' = exit_drained, exit_executed_live' = exit_executed_live, reg_resurrected' = reg_resurrected,
      cleaning_up' = cleaning_up, e1_pc' = e1_pc, e2_pc' = e2_pc, cleanup_runs' = cleanup_runs,
      user_intr_pending' = user_intr_pending, u_swap_pc' = u_swap_pc,
      user_intr_deferred' = user_intr_deferred, user_intr_delivered' = user_intr_delivered,
      user_intr_lost' = user_intr_lost,
    }
  }

  action w2_read = all {
    w2_pc == 0,
    if (will_action_live) all {
      w2_pc' = 1,
      w2_saw_testator' = will_testator_live,
    } else all {
      w2_pc' = 2,
      w2_saw_testator' = w2_saw_testator,
    },
    will_action_live' = will_action_live,
    will_testator_live' = will_testator_live,
    w1_pc' = w1_pc,
    w1_saw_testator' = w1_saw_testator,
    will_exec_count' = will_exec_count,
    will_corrupt_testator' = will_corrupt_testator,
    reg_live' = reg_live, reg_dead' = reg_dead, reg_version' = reg_version,
    gc_compacting' = gc_compacting, gc_snap_ver' = gc_snap_ver, gc_snap_live' = gc_snap_live,
    exit_drained' = exit_drained, exit_executed_live' = exit_executed_live, reg_resurrected' = reg_resurrected,
    cleaning_up' = cleaning_up, e1_pc' = e1_pc, e2_pc' = e2_pc, cleanup_runs' = cleanup_runs,
    user_intr_pending' = user_intr_pending, u_swap_pc' = u_swap_pc,
    user_intr_deferred' = user_intr_deferred, user_intr_delivered' = user_intr_delivered,
    user_intr_lost' = user_intr_lost,
  }

  action w2_claim_and_run = all {
    w2_pc == 1,
    val use_cas_claim = true
    val won = if (use_cas_claim) will_action_live else true
    all {
      w2_pc' = 2,
      will_action_live' = if (won) false else will_action_live,
      will_testator_live' = if (won) false else will_testator_live,
      will_exec_count' = if (won) will_exec_count + 1 else will_exec_count,
      will_corrupt_testator' = (will_corrupt_testator or (won and not(w2_saw_testator))),
      w2_saw_testator' = w2_saw_testator,
      w1_pc' = w1_pc,
      w1_saw_testator' = w1_saw_testator,
      reg_live' = reg_live, reg_dead' = reg_dead, reg_version' = reg_version,
      gc_compacting' = gc_compacting, gc_snap_ver' = gc_snap_ver, gc_snap_live' = gc_snap_live,
      exit_drained' = exit_drained, exit_executed_live' = exit_executed_live, reg_resurrected' = reg_resurrected,
      cleaning_up' = cleaning_up, e1_pc' = e1_pc, e2_pc' = e2_pc, cleanup_runs' = cleanup_runs,
      user_intr_pending' = user_intr_pending, u_swap_pc' = u_swap_pc,
      user_intr_deferred' = user_intr_deferred, user_intr_delivered' = user_intr_delivered,
      user_intr_lost' = user_intr_lost,
    }
  }

  // --- Submodel 2: ##gc-final-will-registry! compaction vs ##execute-final-wills! ---
  action gc_compact_start = all {
    not(gc_compacting),
    reg_dead > 0,
    val use_cas_compaction = true
    all {
      gc_compacting' = true,
      gc_snap_ver' = reg_version,
      gc_snap_live' = reg_live,
      // Under CAS compaction, registry stays intact during filtering;
      // under buggy take-all+repush, registry is emptied prematurely!
      reg_live' = if (use_cas_compaction) reg_live else 0,
      reg_dead' = if (use_cas_compaction) reg_dead else 0,
      reg_version' = if (use_cas_compaction) reg_version else if (reg_version < 3) reg_version + 1 else 3,
      exit_drained' = exit_drained,
      exit_executed_live' = exit_executed_live,
      reg_resurrected' = reg_resurrected,
      will_action_live' = will_action_live, will_testator_live' = will_testator_live,
      w1_pc' = w1_pc, w2_pc' = w2_pc, w1_saw_testator' = w1_saw_testator, w2_saw_testator' = w2_saw_testator,
      will_exec_count' = will_exec_count, will_corrupt_testator' = will_corrupt_testator,
      cleaning_up' = cleaning_up, e1_pc' = e1_pc, e2_pc' = e2_pc, cleanup_runs' = cleanup_runs,
      user_intr_pending' = user_intr_pending, u_swap_pc' = u_swap_pc,
      user_intr_deferred' = user_intr_deferred, user_intr_delivered' = user_intr_delivered,
      user_intr_lost' = user_intr_lost,
    }
  }

  action gc_compact_finish = all {
    gc_compacting,
    val use_cas_compaction = true
    val cas_ok = (reg_version == gc_snap_ver) and not(exit_drained)
    all {
      gc_compacting' = false,
      reg_live' = if (use_cas_compaction) (if (cas_ok) gc_snap_live else reg_live)
                  else gc_snap_live,
      reg_dead' = if (use_cas_compaction) (if (cas_ok) 0 else reg_dead)
                  else 0,
      reg_version' = if (use_cas_compaction and cas_ok and reg_version < 3) reg_version + 1 else reg_version,
      reg_resurrected' = (reg_resurrected or (not(use_cas_compaction) and exit_drained and gc_snap_live > 0)),
      gc_snap_ver' = gc_snap_ver,
      gc_snap_live' = gc_snap_live,
      exit_drained' = exit_drained,
      exit_executed_live' = exit_executed_live,
      will_action_live' = will_action_live, will_testator_live' = will_testator_live,
      w1_pc' = w1_pc, w2_pc' = w2_pc, w1_saw_testator' = w1_saw_testator, w2_saw_testator' = w2_saw_testator,
      will_exec_count' = will_exec_count, will_corrupt_testator' = will_corrupt_testator,
      cleaning_up' = cleaning_up, e1_pc' = e1_pc, e2_pc' = e2_pc, cleanup_runs' = cleanup_runs,
      user_intr_pending' = user_intr_pending, u_swap_pc' = u_swap_pc,
      user_intr_deferred' = user_intr_deferred, user_intr_delivered' = user_intr_delivered,
      user_intr_lost' = user_intr_lost,
    }
  }

  action exit_drain_final_wills = all {
    not(exit_drained),
    exit_drained' = true,
    exit_executed_live' = reg_live,
    reg_live' = 0,
    reg_dead' = 0,
    reg_version' = if (reg_version < 3) reg_version + 1 else 3,
    gc_compacting' = gc_compacting,
    gc_snap_ver' = gc_snap_ver,
    gc_snap_live' = gc_snap_live,
    reg_resurrected' = reg_resurrected,
    will_action_live' = will_action_live, will_testator_live' = will_testator_live,
    w1_pc' = w1_pc, w2_pc' = w2_pc, w1_saw_testator' = w1_saw_testator, w2_saw_testator' = w2_saw_testator,
    will_exec_count' = will_exec_count, will_corrupt_testator' = will_corrupt_testator,
    cleaning_up' = cleaning_up, e1_pc' = e1_pc, e2_pc' = e2_pc, cleanup_runs' = cleanup_runs,
    user_intr_pending' = user_intr_pending, u_swap_pc' = u_swap_pc,
    user_intr_deferred' = user_intr_deferred, user_intr_delivered' = user_intr_delivered,
    user_intr_lost' = user_intr_lost,
  }

  // --- Submodel 3: ##exit-cleanup single-execution ---
  action e1_read = all {
    e1_pc == 0,
    e1_pc' = if (not(cleaning_up)) 1 else 2,
    cleaning_up' = cleaning_up, e2_pc' = e2_pc, cleanup_runs' = cleanup_runs,
    will_action_live' = will_action_live, will_testator_live' = will_testator_live,
    w1_pc' = w1_pc, w2_pc' = w2_pc, w1_saw_testator' = w1_saw_testator, w2_saw_testator' = w2_saw_testator,
    will_exec_count' = will_exec_count, will_corrupt_testator' = will_corrupt_testator,
    reg_live' = reg_live, reg_dead' = reg_dead, reg_version' = reg_version,
    gc_compacting' = gc_compacting, gc_snap_ver' = gc_snap_ver, gc_snap_live' = gc_snap_live,
    exit_drained' = exit_drained, exit_executed_live' = exit_executed_live, reg_resurrected' = reg_resurrected,
    user_intr_pending' = user_intr_pending, u_swap_pc' = u_swap_pc,
    user_intr_deferred' = user_intr_deferred, user_intr_delivered' = user_intr_delivered,
    user_intr_lost' = user_intr_lost,
  }

  action e1_claim = all {
    e1_pc == 1,
    val use_cas_cleanup = true
    val won = if (use_cas_cleanup) not(cleaning_up) else true
    all {
      e1_pc' = 2,
      cleaning_up' = true,
      cleanup_runs' = if (won) cleanup_runs + 1 else cleanup_runs,
      e2_pc' = e2_pc,
      will_action_live' = will_action_live, will_testator_live' = will_testator_live,
      w1_pc' = w1_pc, w2_pc' = w2_pc, w1_saw_testator' = w1_saw_testator, w2_saw_testator' = w2_saw_testator,
      will_exec_count' = will_exec_count, will_corrupt_testator' = will_corrupt_testator,
      reg_live' = reg_live, reg_dead' = reg_dead, reg_version' = reg_version,
      gc_compacting' = gc_compacting, gc_snap_ver' = gc_snap_ver, gc_snap_live' = gc_snap_live,
      exit_drained' = exit_drained, exit_executed_live' = exit_executed_live, reg_resurrected' = reg_resurrected,
      user_intr_pending' = user_intr_pending, u_swap_pc' = u_swap_pc,
      user_intr_deferred' = user_intr_deferred, user_intr_delivered' = user_intr_delivered,
      user_intr_lost' = user_intr_lost,
    }
  }

  action e2_read = all {
    e2_pc == 0,
    e2_pc' = if (not(cleaning_up)) 1 else 2,
    cleaning_up' = cleaning_up, e1_pc' = e1_pc, cleanup_runs' = cleanup_runs,
    will_action_live' = will_action_live, will_testator_live' = will_testator_live,
    w1_pc' = w1_pc, w2_pc' = w2_pc, w1_saw_testator' = w1_saw_testator, w2_saw_testator' = w2_saw_testator,
    will_exec_count' = will_exec_count, will_corrupt_testator' = will_corrupt_testator,
    reg_live' = reg_live, reg_dead' = reg_dead, reg_version' = reg_version,
    gc_compacting' = gc_compacting, gc_snap_ver' = gc_snap_ver, gc_snap_live' = gc_snap_live,
    exit_drained' = exit_drained, exit_executed_live' = exit_executed_live, reg_resurrected' = reg_resurrected,
    user_intr_pending' = user_intr_pending, u_swap_pc' = u_swap_pc,
    user_intr_deferred' = user_intr_deferred, user_intr_delivered' = user_intr_delivered,
    user_intr_lost' = user_intr_lost,
  }

  action e2_claim = all {
    e2_pc == 1,
    val use_cas_cleanup = true
    val won = if (use_cas_cleanup) not(cleaning_up) else true
    all {
      e2_pc' = 2,
      cleaning_up' = true,
      cleanup_runs' = if (won) cleanup_runs + 1 else cleanup_runs,
      e1_pc' = e1_pc,
      will_action_live' = will_action_live, will_testator_live' = will_testator_live,
      w1_pc' = w1_pc, w2_pc' = w2_pc, w1_saw_testator' = w1_saw_testator, w2_saw_testator' = w2_saw_testator,
      will_exec_count' = will_exec_count, will_corrupt_testator' = will_corrupt_testator,
      reg_live' = reg_live, reg_dead' = reg_dead, reg_version' = reg_version,
      gc_compacting' = gc_compacting, gc_snap_ver' = gc_snap_ver, gc_snap_live' = gc_snap_live,
      exit_drained' = exit_drained, exit_executed_live' = exit_executed_live, reg_resurrected' = reg_resurrected,
      user_intr_pending' = user_intr_pending, u_swap_pc' = u_swap_pc,
      user_intr_deferred' = user_intr_deferred, user_intr_delivered' = user_intr_delivered,
      user_intr_lost' = user_intr_lost,
    }
  }

  // --- Submodel 4: ##user-interrupt-pending-box ---
  action user_intr_defer = all {
    not(user_intr_deferred),
    user_intr_deferred' = true,
    user_intr_pending' = true,
    u_swap_pc' = u_swap_pc,
    user_intr_delivered' = user_intr_delivered,
    user_intr_lost' = user_intr_lost,
    will_action_live' = will_action_live, will_testator_live' = will_testator_live,
    w1_pc' = w1_pc, w2_pc' = w2_pc, w1_saw_testator' = w1_saw_testator, w2_saw_testator' = w2_saw_testator,
    will_exec_count' = will_exec_count, will_corrupt_testator' = will_corrupt_testator,
    reg_live' = reg_live, reg_dead' = reg_dead, reg_version' = reg_version,
    gc_compacting' = gc_compacting, gc_snap_ver' = gc_snap_ver, gc_snap_live' = gc_snap_live,
    exit_drained' = exit_drained, exit_executed_live' = exit_executed_live, reg_resurrected' = reg_resurrected,
    cleaning_up' = cleaning_up, e1_pc' = e1_pc, e2_pc' = e2_pc, cleanup_runs' = cleanup_runs,
  }

  action user_intr_swap_begin = all {
    u_swap_pc == 0,
    if (user_intr_pending) all {
      u_swap_pc' = 2,
      user_intr_pending' = false,
      user_intr_delivered' = user_intr_delivered + 1,
      user_intr_lost' = user_intr_lost,
    } else all {
      u_swap_pc' = 1,
      user_intr_pending' = user_intr_pending,
      user_intr_delivered' = user_intr_delivered,
      user_intr_lost' = user_intr_lost,
    },
    user_intr_deferred' = user_intr_deferred,
    will_action_live' = will_action_live, will_testator_live' = will_testator_live,
    w1_pc' = w1_pc, w2_pc' = w2_pc, w1_saw_testator' = w1_saw_testator, w2_saw_testator' = w2_saw_testator,
    will_exec_count' = will_exec_count, will_corrupt_testator' = will_corrupt_testator,
    reg_live' = reg_live, reg_dead' = reg_dead, reg_version' = reg_version,
    gc_compacting' = gc_compacting, gc_snap_ver' = gc_snap_ver, gc_snap_live' = gc_snap_live,
    exit_drained' = exit_drained, exit_executed_live' = exit_executed_live, reg_resurrected' = reg_resurrected,
    cleaning_up' = cleaning_up, e1_pc' = e1_pc, e2_pc' = e2_pc, cleanup_runs' = cleanup_runs,
  }

  action user_intr_swap_finish_after_false = all {
    u_swap_pc == 1,
    val use_cas_user_intr = true
    all {
      u_swap_pc' = 2,
      // Under CAS(#t -> #f), observing #f leaves a concurrent deferral intact.
      // Under blind (set! pending #f), a concurrent deferral is wiped and lost!
      user_intr_pending' = if (use_cas_user_intr) user_intr_pending else false,
      user_intr_lost' = (user_intr_lost or (not(use_cas_user_intr) and user_intr_pending)),
      user_intr_deferred' = user_intr_deferred,
      user_intr_delivered' = user_intr_delivered,
      will_action_live' = will_action_live, will_testator_live' = will_testator_live,
      w1_pc' = w1_pc, w2_pc' = w2_pc, w1_saw_testator' = w1_saw_testator, w2_saw_testator' = w2_saw_testator,
      will_exec_count' = will_exec_count, will_corrupt_testator' = will_corrupt_testator,
      reg_live' = reg_live, reg_dead' = reg_dead, reg_version' = reg_version,
      gc_compacting' = gc_compacting, gc_snap_ver' = gc_snap_ver, gc_snap_live' = gc_snap_live,
      exit_drained' = exit_drained, exit_executed_live' = exit_executed_live, reg_resurrected' = reg_resurrected,
      cleaning_up' = cleaning_up, e1_pc' = e1_pc, e2_pc' = e2_pc, cleanup_runs' = cleanup_runs,
    }
  }

  action stutter = all {
    will_action_live' = will_action_live, will_testator_live' = will_testator_live,
    w1_pc' = w1_pc, w2_pc' = w2_pc, w1_saw_testator' = w1_saw_testator, w2_saw_testator' = w2_saw_testator,
    will_exec_count' = will_exec_count, will_corrupt_testator' = will_corrupt_testator,
    reg_live' = reg_live, reg_dead' = reg_dead, reg_version' = reg_version,
    gc_compacting' = gc_compacting, gc_snap_ver' = gc_snap_ver, gc_snap_live' = gc_snap_live,
    exit_drained' = exit_drained, exit_executed_live' = exit_executed_live, reg_resurrected' = reg_resurrected,
    cleaning_up' = cleaning_up, e1_pc' = e1_pc, e2_pc' = e2_pc, cleanup_runs' = cleanup_runs,
    user_intr_pending' = user_intr_pending, u_swap_pc' = u_swap_pc,
    user_intr_deferred' = user_intr_deferred, user_intr_delivered' = user_intr_delivered,
    user_intr_lost' = user_intr_lost,
  }

  action step = any {
    w1_read,
    w1_claim_and_run,
    w2_read,
    w2_claim_and_run,
    gc_compact_start,
    gc_compact_finish,
    exit_drain_final_wills,
    e1_read,
    e1_claim,
    e2_read,
    e2_claim,
    user_intr_defer,
    user_intr_swap_begin,
    user_intr_swap_finish_after_false,
    stutter,
  }

  val inv_will_once =
    ownership_transfer_inv(will_action_live, will_testator_live, will_exec_count, will_corrupt_testator)
  val inv_final_will_no_loss =
    (exit_drained implies exit_executed_live == 1) and not(reg_resurrected)
  val inv_cleanup_once =
    ownership_transfer_inv(not(cleaning_up), true, cleanup_runs, false)
  val inv_user_intr_no_loss = not(user_intr_lost) and user_intr_delivered <= 1

  val inv_all =
    inv_will_once and
    inv_final_will_no_loss and
    inv_cleanup_once and
    inv_user_intr_no_loss
}
