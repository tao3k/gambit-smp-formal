// Quint state-machine interleaving model for:
// 1. Lock-free ##vector-cas! CTE mutations (##cte-mutate-top-cte!, ##top-cte-add-macro!,
//    ##top-cte-add-macro-no-dups!) with concurrent immutable chain readers.
// 2. Serialized ##trace / ##untrace / ##break / ##unbreak entry-hook & list bijection.
// 3. Serialized module-whitelist / module-search-order RMW + release/acquire setup_params.

module cte_cas_trace_and_module_config_interleaving {
  val use_cte_cas = true
  val use_trace_break_mutex = true
  val use_module_config_mutex = true

  // 1. CTE lock-free CAS chain (bitmask over {m1=1, m2=2})
  var cte_head: int
  var w1_pc: int
  var w1_snap: int
  var w2_pc: int
  var w2_snap: int

  // 2. Trace/Break hook & lists
  var tb_lock: int
  var hook_installed: bool
  var hook_trace_bit: bool
  var hook_break_bit: bool
  var in_trace_list: bool
  var in_break_list: bool
  var tb_t1_pc: int
  var tb_t1_saw_hook: bool
  var tb_t2_pc: int
  var tb_t2_saw_hook: bool

  // 3. Module-config serialized RMW + release/acquire publication
  var mc_lock: int
  var mc_list: int
  var mc_t1_pc: int
  var mc_t1_snap: int
  var mc_t2_pc: int
  var mc_t2_snap: int

  action init = all {
    cte_head' = 0, w1_pc' = 0, w1_snap' = 0, w2_pc' = 0, w2_snap' = 0,
    tb_lock' = 0, hook_installed' = false, hook_trace_bit' = false, hook_break_bit' = false,
    in_trace_list' = false, in_break_list' = false,
    tb_t1_pc' = 0, tb_t1_saw_hook' = false, tb_t2_pc' = 0, tb_t2_saw_hook' = false,
    mc_lock' = 0, mc_list' = 0, mc_t1_pc' = 0, mc_t1_snap' = 0, mc_t2_pc' = 0, mc_t2_snap' = 0,
  }

  action cte_w1_load = all {
    w1_pc == 0,
    w1_snap' = cte_head,
    w1_pc' = 1,
    cte_head' = cte_head, w2_pc' = w2_pc, w2_snap' = w2_snap,
    tb_lock' = tb_lock, hook_installed' = hook_installed, hook_trace_bit' = hook_trace_bit,
    hook_break_bit' = hook_break_bit, in_trace_list' = in_trace_list, in_break_list' = in_break_list,
    tb_t1_pc' = tb_t1_pc, tb_t1_saw_hook' = tb_t1_saw_hook, tb_t2_pc' = tb_t2_pc, tb_t2_saw_hook' = tb_t2_saw_hook,
    mc_lock' = mc_lock, mc_list' = mc_list, mc_t1_pc' = mc_t1_pc, mc_t1_snap' = mc_t1_snap,
    mc_t2_pc' = mc_t2_pc, mc_t2_snap' = mc_t2_snap,
  }

  action cte_w1_commit = all {
    w1_pc == 1,
    if (not(use_cte_cas) or cte_head == w1_snap) all {
      cte_head' = if (w1_snap == 0 or w1_snap == 2) w1_snap + 1 else w1_snap,
      w1_pc' = 2,
    } else all {
      cte_head' = cte_head,
      w1_pc' = 0,
    },
    w1_snap' = w1_snap, w2_pc' = w2_pc, w2_snap' = w2_snap,
    tb_lock' = tb_lock, hook_installed' = hook_installed, hook_trace_bit' = hook_trace_bit,
    hook_break_bit' = hook_break_bit, in_trace_list' = in_trace_list, in_break_list' = in_break_list,
    tb_t1_pc' = tb_t1_pc, tb_t1_saw_hook' = tb_t1_saw_hook, tb_t2_pc' = tb_t2_pc, tb_t2_saw_hook' = tb_t2_saw_hook,
    mc_lock' = mc_lock, mc_list' = mc_list, mc_t1_pc' = mc_t1_pc, mc_t1_snap' = mc_t1_snap,
    mc_t2_pc' = mc_t2_pc, mc_t2_snap' = mc_t2_snap,
  }

  action cte_w2_load = all {
    w2_pc == 0,
    w2_snap' = cte_head,
    w2_pc' = 1,
    cte_head' = cte_head, w1_pc' = w1_pc, w1_snap' = w1_snap,
    tb_lock' = tb_lock, hook_installed' = hook_installed, hook_trace_bit' = hook_trace_bit,
    hook_break_bit' = hook_break_bit, in_trace_list' = in_trace_list, in_break_list' = in_break_list,
    tb_t1_pc' = tb_t1_pc, tb_t1_saw_hook' = tb_t1_saw_hook, tb_t2_pc' = tb_t2_pc, tb_t2_saw_hook' = tb_t2_saw_hook,
    mc_lock' = mc_lock, mc_list' = mc_list, mc_t1_pc' = mc_t1_pc, mc_t1_snap' = mc_t1_snap,
    mc_t2_pc' = mc_t2_pc, mc_t2_snap' = mc_t2_snap,
  }

  action cte_w2_commit = all {
    w2_pc == 1,
    if (not(use_cte_cas) or cte_head == w2_snap) all {
      cte_head' = if (w2_snap == 0 or w2_snap == 1) w2_snap + 2 else w2_snap,
      w2_pc' = 2,
    } else all {
      cte_head' = cte_head,
      w2_pc' = 0,
    },
    w2_snap' = w2_snap, w1_pc' = w1_pc, w1_snap' = w1_snap,
    tb_lock' = tb_lock, hook_installed' = hook_installed, hook_trace_bit' = hook_trace_bit,
    hook_break_bit' = hook_break_bit, in_trace_list' = in_trace_list, in_break_list' = in_break_list,
    tb_t1_pc' = tb_t1_pc, tb_t1_saw_hook' = tb_t1_saw_hook, tb_t2_pc' = tb_t2_pc, tb_t2_saw_hook' = tb_t2_saw_hook,
    mc_lock' = mc_lock, mc_list' = mc_list, mc_t1_pc' = mc_t1_pc, mc_t1_snap' = mc_t1_snap,
    mc_t2_pc' = mc_t2_pc, mc_t2_snap' = mc_t2_snap,
  }

  action tb_t1_trace_begin = all {
    tb_t1_pc == 0,
    not(use_trace_break_mutex) or tb_lock == 0,
    tb_lock' = if (use_trace_break_mutex) 1 else tb_lock,
    tb_t1_saw_hook' = hook_installed,
    tb_t1_pc' = 1,
    hook_installed' = hook_installed, hook_trace_bit' = hook_trace_bit, hook_break_bit' = hook_break_bit,
    in_trace_list' = in_trace_list, in_break_list' = in_break_list,
    tb_t2_pc' = tb_t2_pc, tb_t2_saw_hook' = tb_t2_saw_hook,
    cte_head' = cte_head, w1_pc' = w1_pc, w1_snap' = w1_snap, w2_pc' = w2_pc, w2_snap' = w2_snap,
    mc_lock' = mc_lock, mc_list' = mc_list, mc_t1_pc' = mc_t1_pc, mc_t1_snap' = mc_t1_snap,
    mc_t2_pc' = mc_t2_pc, mc_t2_snap' = mc_t2_snap,
  }

  action tb_t1_trace_commit = all {
    tb_t1_pc == 1,
    not(use_trace_break_mutex) or tb_lock == 1,
    hook_installed' = true,
    hook_trace_bit' = true,
    hook_break_bit' = if (tb_t1_saw_hook) hook_break_bit else false,
    in_trace_list' = true,
    in_break_list' = in_break_list,
    tb_lock' = if (use_trace_break_mutex) 0 else tb_lock,
    tb_t1_pc' = 2,
    tb_t1_saw_hook' = tb_t1_saw_hook, tb_t2_pc' = tb_t2_pc, tb_t2_saw_hook' = tb_t2_saw_hook,
    cte_head' = cte_head, w1_pc' = w1_pc, w1_snap' = w1_snap, w2_pc' = w2_pc, w2_snap' = w2_snap,
    mc_lock' = mc_lock, mc_list' = mc_list, mc_t1_pc' = mc_t1_pc, mc_t1_snap' = mc_t1_snap,
    mc_t2_pc' = mc_t2_pc, mc_t2_snap' = mc_t2_snap,
  }

  action tb_t2_break_begin = all {
    tb_t2_pc == 0,
    not(use_trace_break_mutex) or tb_lock == 0,
    tb_lock' = if (use_trace_break_mutex) 2 else tb_lock,
    tb_t2_saw_hook' = hook_installed,
    tb_t2_pc' = 1,
    hook_installed' = hook_installed, hook_trace_bit' = hook_trace_bit, hook_break_bit' = hook_break_bit,
    in_trace_list' = in_trace_list, in_break_list' = in_break_list,
    tb_t1_pc' = tb_t1_pc, tb_t1_saw_hook' = tb_t1_saw_hook,
    cte_head' = cte_head, w1_pc' = w1_pc, w1_snap' = w1_snap, w2_pc' = w2_pc, w2_snap' = w2_snap,
    mc_lock' = mc_lock, mc_list' = mc_list, mc_t1_pc' = mc_t1_pc, mc_t1_snap' = mc_t1_snap,
    mc_t2_pc' = mc_t2_pc, mc_t2_snap' = mc_t2_snap,
  }

  action tb_t2_break_commit = all {
    tb_t2_pc == 1,
    not(use_trace_break_mutex) or tb_lock == 2,
    hook_installed' = true,
    hook_break_bit' = true,
    hook_trace_bit' = if (tb_t2_saw_hook) hook_trace_bit else false,
    in_break_list' = true,
    in_trace_list' = in_trace_list,
    tb_lock' = if (use_trace_break_mutex) 0 else tb_lock,
    tb_t2_pc' = 2,
    tb_t2_saw_hook' = tb_t2_saw_hook, tb_t1_pc' = tb_t1_pc, tb_t1_saw_hook' = tb_t1_saw_hook,
    cte_head' = cte_head, w1_pc' = w1_pc, w1_snap' = w1_snap, w2_pc' = w2_pc, w2_snap' = w2_snap,
    mc_lock' = mc_lock, mc_list' = mc_list, mc_t1_pc' = mc_t1_pc, mc_t1_snap' = mc_t1_snap,
    mc_t2_pc' = mc_t2_pc, mc_t2_snap' = mc_t2_snap,
  }

  action mc_t1_begin = all {
    mc_t1_pc == 0,
    not(use_module_config_mutex) or mc_lock == 0,
    mc_lock' = if (use_module_config_mutex) 1 else mc_lock,
    mc_t1_snap' = mc_list,
    mc_t1_pc' = 1,
    mc_list' = mc_list, mc_t2_pc' = mc_t2_pc, mc_t2_snap' = mc_t2_snap,
    cte_head' = cte_head, w1_pc' = w1_pc, w1_snap' = w1_snap, w2_pc' = w2_pc, w2_snap' = w2_snap,
    tb_lock' = tb_lock, hook_installed' = hook_installed, hook_trace_bit' = hook_trace_bit,
    hook_break_bit' = hook_break_bit, in_trace_list' = in_trace_list, in_break_list' = in_break_list,
    tb_t1_pc' = tb_t1_pc, tb_t1_saw_hook' = tb_t1_saw_hook, tb_t2_pc' = tb_t2_pc, tb_t2_saw_hook' = tb_t2_saw_hook,
  }

  action mc_t1_commit = all {
    mc_t1_pc == 1,
    not(use_module_config_mutex) or mc_lock == 1,
    mc_list' = if (mc_t1_snap == 0 or mc_t1_snap == 2) mc_t1_snap + 1 else mc_t1_snap,
    mc_lock' = if (use_module_config_mutex) 0 else mc_lock,
    mc_t1_pc' = 2,
    mc_t1_snap' = mc_t1_snap, mc_t2_pc' = mc_t2_pc, mc_t2_snap' = mc_t2_snap,
    cte_head' = cte_head, w1_pc' = w1_pc, w1_snap' = w1_snap, w2_pc' = w2_pc, w2_snap' = w2_snap,
    tb_lock' = tb_lock, hook_installed' = hook_installed, hook_trace_bit' = hook_trace_bit,
    hook_break_bit' = hook_break_bit, in_trace_list' = in_trace_list, in_break_list' = in_break_list,
    tb_t1_pc' = tb_t1_pc, tb_t1_saw_hook' = tb_t1_saw_hook, tb_t2_pc' = tb_t2_pc, tb_t2_saw_hook' = tb_t2_saw_hook,
  }

  action mc_t2_begin = all {
    mc_t2_pc == 0,
    not(use_module_config_mutex) or mc_lock == 0,
    mc_lock' = if (use_module_config_mutex) 2 else mc_lock,
    mc_t2_snap' = mc_list,
    mc_t2_pc' = 1,
    mc_list' = mc_list, mc_t1_pc' = mc_t1_pc, mc_t1_snap' = mc_t1_snap,
    cte_head' = cte_head, w1_pc' = w1_pc, w1_snap' = w1_snap, w2_pc' = w2_pc, w2_snap' = w2_snap,
    tb_lock' = tb_lock, hook_installed' = hook_installed, hook_trace_bit' = hook_trace_bit,
    hook_break_bit' = hook_break_bit, in_trace_list' = in_trace_list, in_break_list' = in_break_list,
    tb_t1_pc' = tb_t1_pc, tb_t1_saw_hook' = tb_t1_saw_hook, tb_t2_pc' = tb_t2_pc, tb_t2_saw_hook' = tb_t2_saw_hook,
  }

  action mc_t2_commit = all {
    mc_t2_pc == 1,
    not(use_module_config_mutex) or mc_lock == 2,
    mc_list' = if (mc_t2_snap == 0 or mc_t2_snap == 1) mc_t2_snap + 2 else mc_t2_snap,
    mc_lock' = if (use_module_config_mutex) 0 else mc_lock,
    mc_t2_pc' = 2,
    mc_t2_snap' = mc_t2_snap, mc_t1_pc' = mc_t1_pc, mc_t1_snap' = mc_t1_snap,
    cte_head' = cte_head, w1_pc' = w1_pc, w1_snap' = w1_snap, w2_pc' = w2_pc, w2_snap' = w2_snap,
    tb_lock' = tb_lock, hook_installed' = hook_installed, hook_trace_bit' = hook_trace_bit,
    hook_break_bit' = hook_break_bit, in_trace_list' = in_trace_list, in_break_list' = in_break_list,
    tb_t1_pc' = tb_t1_pc, tb_t1_saw_hook' = tb_t1_saw_hook, tb_t2_pc' = tb_t2_pc, tb_t2_saw_hook' = tb_t2_saw_hook,
  }

  action stutter = all {
    cte_head' = cte_head, w1_pc' = w1_pc, w1_snap' = w1_snap, w2_pc' = w2_pc, w2_snap' = w2_snap,
    tb_lock' = tb_lock, hook_installed' = hook_installed, hook_trace_bit' = hook_trace_bit,
    hook_break_bit' = hook_break_bit, in_trace_list' = in_trace_list, in_break_list' = in_break_list,
    tb_t1_pc' = tb_t1_pc, tb_t1_saw_hook' = tb_t1_saw_hook, tb_t2_pc' = tb_t2_pc, tb_t2_saw_hook' = tb_t2_saw_hook,
    mc_lock' = mc_lock, mc_list' = mc_list, mc_t1_pc' = mc_t1_pc, mc_t1_snap' = mc_t1_snap,
    mc_t2_pc' = mc_t2_pc, mc_t2_snap' = mc_t2_snap,
  }

  action step = any {
    cte_w1_load, cte_w1_commit, cte_w2_load, cte_w2_commit,
    tb_t1_trace_begin, tb_t1_trace_commit, tb_t2_break_begin, tb_t2_break_commit,
    mc_t1_begin, mc_t1_commit, mc_t2_begin, mc_t2_commit,
    stutter,
  }

  val cte_no_lost_macro_inv =
    ((w1_pc == 2) implies (cte_head == 1 or cte_head == 3)) and
    ((w2_pc == 2) implies (cte_head == 2 or cte_head == 3))

  val trace_break_hook_consistency_inv =
    (tb_lock == 0) implies (
      (hook_trace_bit == in_trace_list) and
      (hook_break_bit == in_break_list) and
      (hook_installed == (in_trace_list or in_break_list))
    )

  val module_config_no_lost_entry_inv =
    ((mc_t1_pc == 2) implies (mc_list == 1 or mc_list == 3)) and
    ((mc_t2_pc == 2) implies (mc_list == 2 or mc_list == 3))

  val inv_all =
    cte_no_lost_macro_inv and
    trace_break_hook_consistency_inv and
    module_config_no_lost_entry_inv
}
