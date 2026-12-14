// Finite-state interleaving model for module-handle refcount vs global unload drain.
module global_unload_module_handle_interleaving {
  import architecture_traits.* from "../../../common/quint/architecture_traits"
  val block_new_handles_on_unload = true
  val wait_zero_handles_before_unload = true
  val atomic_handle_refcount = true

  var active_handles: int
  var unload_requested: bool
  var unloaded: bool
  var h1_pc: int             // 0=idle, 1=loaded_rc(h1_snap), 2=holding, 3=released
  var h1_snap: int
  var h2_pc: int             // 0=idle, 1=loaded_rc(h2_snap), 2=holding, 3=released
  var h2_snap: int
  var uaf_handle_bug: bool

  action init = all {
    active_handles' = 0,
    unload_requested' = false,
    unloaded' = false,
    h1_pc' = 0,
    h1_snap' = 0,
    h2_pc' = 0,
    h2_snap' = 0,
    uaf_handle_bug' = false,
  }

  action h1_begin = all {
    h1_pc == 0,
    not(unloaded),
    not(block_new_handles_on_unload) or not(unload_requested),
    h1_snap' = active_handles,
    h1_pc' = 1,
    active_handles' = active_handles, unload_requested' = unload_requested, unloaded' = unloaded,
    h2_pc' = h2_pc, h2_snap' = h2_snap, uaf_handle_bug' = uaf_handle_bug,
  }

  action h1_acquire = all {
    h1_pc == 1,
    not(block_new_handles_on_unload) or not(unload_requested),
    active_handles' = if (atomic_handle_refcount) active_handles + 1 else h1_snap + 1,
    h1_pc' = 2,
    uaf_handle_bug' = (uaf_handle_bug or unloaded),
    h1_snap' = h1_snap, unload_requested' = unload_requested, unloaded' = unloaded,
    h2_pc' = h2_pc, h2_snap' = h2_snap,
  }

  action h1_release = all {
    h1_pc == 2,
    uaf_handle_bug' = (uaf_handle_bug or unloaded),
    active_handles' = active_handles - 1,
    h1_pc' = 3,
    h1_snap' = h1_snap, unload_requested' = unload_requested, unloaded' = unloaded,
    h2_pc' = h2_pc, h2_snap' = h2_snap,
  }

  action h2_begin = all {
    h2_pc == 0,
    not(unloaded),
    not(block_new_handles_on_unload) or not(unload_requested),
    h2_snap' = active_handles,
    h2_pc' = 1,
    active_handles' = active_handles, unload_requested' = unload_requested, unloaded' = unloaded,
    h1_pc' = h1_pc, h1_snap' = h1_snap, uaf_handle_bug' = uaf_handle_bug,
  }

  action h2_acquire = all {
    h2_pc == 1,
    not(block_new_handles_on_unload) or not(unload_requested),
    active_handles' = if (atomic_handle_refcount) active_handles + 1 else h2_snap + 1,
    h2_pc' = 2,
    uaf_handle_bug' = (uaf_handle_bug or unloaded),
    h2_snap' = h2_snap, unload_requested' = unload_requested, unloaded' = unloaded,
    h1_pc' = h1_pc, h1_snap' = h1_snap,
  }

  action h2_release = all {
    h2_pc == 2,
    uaf_handle_bug' = (uaf_handle_bug or unloaded),
    active_handles' = active_handles - 1,
    h2_pc' = 3,
    h2_snap' = h2_snap, unload_requested' = unload_requested, unloaded' = unloaded,
    h1_pc' = h1_pc, h1_snap' = h1_snap,
  }

  action request_unload = all {
    not(unload_requested),
    unload_requested' = true,
    active_handles' = active_handles, unloaded' = unloaded,
    h1_pc' = h1_pc, h1_snap' = h1_snap, h2_pc' = h2_pc, h2_snap' = h2_snap,
    uaf_handle_bug' = uaf_handle_bug,
  }

  action finish_unload = all {
    unload_requested,
    not(unloaded),
    not(wait_zero_handles_before_unload) or active_handles == 0,
    unloaded' = true,
    uaf_handle_bug' = (uaf_handle_bug or h1_pc == 2 or h2_pc == 2),
    active_handles' = active_handles, unload_requested' = unload_requested,
    h1_pc' = h1_pc, h1_snap' = h1_snap, h2_pc' = h2_pc, h2_snap' = h2_snap,
  }

  action stutter = all {
    active_handles' = active_handles, unload_requested' = unload_requested, unloaded' = unloaded,
    h1_pc' = h1_pc, h1_snap' = h1_snap, h2_pc' = h2_pc, h2_snap' = h2_snap,
    uaf_handle_bug' = uaf_handle_bug,
  }

  action step = any {
    h1_begin, h1_acquire, h1_release,
    h2_begin, h2_acquire, h2_release,
    request_unload, finish_unload, stutter,
  }

  val inv_all = and {
    active_handles >= 0,
    refcount_reclamation_inv(
      not(unload_requested),
      active_handles,
      unloaded,
      if (unloaded) 1 else 0,
      uaf_handle_bug
    ),
    unloaded implies (h1_pc != 2 and h2_pc != 2),
    (h1_pc == 2 and h2_pc == 2) implies active_handles == 2,
  }
}
