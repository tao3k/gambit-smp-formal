// ============================================================================
// File: "fiber_p39_fast_cleanup_dekker_sem_smp.qnt"
// Formal SMP Model for Program P39 (gambit/fiber + srfi/226):
//   1. Fast Escaping-EH & Inline Guard-Frame with-finally / with-nursery
//      (direct R1 multi-value return, zero call-with-values, LIFO unwind,
//       run-once idempotence, zero leaked guard frames).
//   2. Nursery Monotonic Write-Once cancel-ch Dekker Protocol.
//   3. Zero-Closure %with-finally-1 Lock-Wrapper Unlock-Once Conservation
//      (with-fiber-mutex / with-fiber-semaphore / with-fiber-*-lock).
//   4. Single-Atomic 3-Way fiber-semaphore Acquire vs release! / close!.
// ============================================================================

module fiber_p39_fast_cleanup_dekker_sem_smp {

  // --------------------------------------------------------------------------
  // Part 1: with-finally / with-nursery Cleanup & LIFO Unwind State
  // --------------------------------------------------------------------------
  // eh_kind: 0=escaping_catcher, 1=fiber_detached, 2=nursery_child,
  //          3=fiber_finally, 4=tramp_escaping, 5=non_escaping
  var wf_active: bool
  var wf_tc_present: bool
  var wf_eh_kind: int
  var wf_guard_pushed: bool
  var wf_mc_depth: int
  var wf_inner_dw_depth: int
  var wf_done: bool
  var wf_fin_count: int
  var wf_dw_after_count: int
  var wf_lifo_ok: bool
  var wf_r1_arity: int
  var wf_r1_returned_arity: int
  var wf_continuable_premature_fin: bool

  // --------------------------------------------------------------------------
  // Part 2: Nursery Write-Once cancel-ch Dekker Protocol
  // --------------------------------------------------------------------------
  var nur_cancelled: int
  var nur_cancel_ch_installed: bool
  var nur_cancel_ch_closed: bool
  var nur_td_pc: int
  var nur_cc_pc: int

  // --------------------------------------------------------------------------
  // Part 3: Zero-Closure %with-finally-1 Lock-Wrapper Conservation
  // --------------------------------------------------------------------------
  var mtx_held: bool
  var mtx_done: bool
  var mtx_unlock_count: int
  var mtx_double_unlock_err: bool

  // --------------------------------------------------------------------------
  // Part 4: Single-Atomic 3-Way fiber-semaphore Acquire vs release! / close!
  // --------------------------------------------------------------------------
  var sem_permits: int
  var sem_waiters: bool
  var sem_closed: bool
  var sem_granted: int
  var sem_released: int
  var sem_initial: int
  var sem_closed_zero_bug: bool
  var sem_closed_reopened: bool

  action init = all {
    wf_active' = false,
    wf_tc_present' = false,
    wf_eh_kind' = 0,
    wf_guard_pushed' = false,
    wf_mc_depth' = 0,
    wf_inner_dw_depth' = 0,
    wf_done' = false,
    wf_fin_count' = 0,
    wf_dw_after_count' = 0,
    wf_lifo_ok' = true,
    wf_r1_arity' = 1,
    wf_r1_returned_arity' = 1,
    wf_continuable_premature_fin' = false,

    nur_cancelled' = 0,
    nur_cancel_ch_installed' = false,
    nur_cancel_ch_closed' = false,
    nur_td_pc' = 0,
    nur_cc_pc' = 0,

    mtx_held' = false,
    mtx_done' = false,
    mtx_unlock_count' = 0,
    mtx_double_unlock_err' = false,

    sem_permits' = 3,
    sem_waiters' = false,
    sem_closed' = false,
    sem_granted' = 0,
    sem_released' = 0,
    sem_initial' = 3,
    sem_closed_zero_bug' = false,
    sem_closed_reopened' = false,
  }

  // --------------------------------------------------------------------------
  // Actions: Part 1 (with-finally / with-nursery)
  // --------------------------------------------------------------------------
  action wf_enter(tc_on: bool, eh_k: int, dw_d: int, arity: int): bool = all {
    not(wf_active),
    wf_active' = true,
    wf_tc_present' = tc_on,
    wf_eh_kind' = eh_k,
    wf_guard_pushed' = tc_on,
    wf_mc_depth' = if (tc_on) wf_mc_depth + 1 else wf_mc_depth,
    wf_inner_dw_depth' = dw_d,
    wf_done' = false,
    wf_fin_count' = 0,
    wf_dw_after_count' = 0,
    wf_lifo_ok' = true,
    wf_r1_arity' = arity,
    wf_r1_returned_arity' = -1,
    wf_continuable_premature_fin' = false,
    nur_cancelled' = nur_cancelled,
    nur_cancel_ch_installed' = nur_cancel_ch_installed,
    nur_cancel_ch_closed' = nur_cancel_ch_closed,
    nur_td_pc' = nur_td_pc,
    nur_cc_pc' = nur_cc_pc,
    mtx_held' = mtx_held,
    mtx_done' = mtx_done,
    mtx_unlock_count' = mtx_unlock_count,
    mtx_double_unlock_err' = mtx_double_unlock_err,
    sem_permits' = sem_permits,
    sem_waiters' = sem_waiters,
    sem_closed' = sem_closed,
    sem_granted' = sem_granted,
    sem_released' = sem_released,
    sem_initial' = sem_initial,
    sem_closed_zero_bug' = sem_closed_zero_bug,
    sem_closed_reopened' = sem_closed_reopened,
  }

  action wf_normal_return = all {
    wf_active,
    wf_active' = false,
    wf_tc_present' = wf_tc_present,
    wf_eh_kind' = wf_eh_kind,
    wf_guard_pushed' = false,
    wf_mc_depth' = if (wf_guard_pushed) wf_mc_depth - 1 else wf_mc_depth,
    wf_inner_dw_depth' = 0,
    wf_done' = true,
    wf_fin_count' = if (not(wf_done)) wf_fin_count + 1 else wf_fin_count,
    wf_dw_after_count' = wf_dw_after_count + wf_inner_dw_depth,
    wf_lifo_ok' = wf_lifo_ok,
    wf_r1_arity' = wf_r1_arity,
    wf_r1_returned_arity' = wf_r1_arity,
    wf_continuable_premature_fin' = wf_continuable_premature_fin,
    nur_cancelled' = nur_cancelled,
    nur_cancel_ch_installed' = nur_cancel_ch_installed,
    nur_cancel_ch_closed' = nur_cancel_ch_closed,
    nur_td_pc' = nur_td_pc,
    nur_cc_pc' = nur_cc_pc,
    mtx_held' = mtx_held,
    mtx_done' = mtx_done,
    mtx_unlock_count' = mtx_unlock_count,
    mtx_double_unlock_err' = mtx_double_unlock_err,
    sem_permits' = sem_permits,
    sem_waiters' = sem_waiters,
    sem_closed' = sem_closed,
    sem_granted' = sem_granted,
    sem_released' = sem_released,
    sem_initial' = sem_initial,
    sem_closed_zero_bug' = sem_closed_zero_bug,
    sem_closed_reopened' = sem_closed_reopened,
  }

  action wf_escape_exception = all {
    wf_active,
    wf_active' = false,
    wf_tc_present' = wf_tc_present,
    wf_eh_kind' = wf_eh_kind,
    wf_guard_pushed' = false,
    wf_mc_depth' = if (wf_guard_pushed) wf_mc_depth - 1 else wf_mc_depth,
    wf_inner_dw_depth' = 0,
    wf_done' = true,
    wf_fin_count' = if (not(wf_done)) wf_fin_count + 1 else wf_fin_count,
    wf_dw_after_count' = wf_dw_after_count + wf_inner_dw_depth,
    wf_lifo_ok' = (wf_lifo_ok and (wf_fin_count == 0)),
    wf_r1_arity' = wf_r1_arity,
    wf_r1_returned_arity' = wf_r1_arity,
    wf_continuable_premature_fin' = wf_continuable_premature_fin,
    nur_cancelled' = nur_cancelled,
    nur_cancel_ch_installed' = nur_cancel_ch_installed,
    nur_cancel_ch_closed' = nur_cancel_ch_closed,
    nur_td_pc' = nur_td_pc,
    nur_cc_pc' = nur_cc_pc,
    mtx_held' = mtx_held,
    mtx_done' = mtx_done,
    mtx_unlock_count' = mtx_unlock_count,
    mtx_double_unlock_err' = mtx_double_unlock_err,
    sem_permits' = sem_permits,
    sem_waiters' = sem_waiters,
    sem_closed' = sem_closed,
    sem_granted' = sem_granted,
    sem_released' = sem_released,
    sem_initial' = sem_initial,
    sem_closed_zero_bug' = sem_closed_zero_bug,
    sem_closed_reopened' = sem_closed_reopened,
  }

  action wf_continuable_exception = all {
    wf_active,
    wf_eh_kind == 5,
    wf_active' = true,
    wf_tc_present' = wf_tc_present,
    wf_eh_kind' = wf_eh_kind,
    wf_guard_pushed' = wf_guard_pushed,
    wf_mc_depth' = wf_mc_depth,
    wf_inner_dw_depth' = wf_inner_dw_depth,
    wf_done' = wf_done,
    wf_fin_count' = wf_fin_count,
    wf_dw_after_count' = wf_dw_after_count,
    wf_lifo_ok' = wf_lifo_ok,
    wf_r1_arity' = wf_r1_arity,
    wf_r1_returned_arity' = wf_r1_returned_arity,
    wf_continuable_premature_fin' = (wf_fin_count > 0),
    nur_cancelled' = nur_cancelled,
    nur_cancel_ch_installed' = nur_cancel_ch_installed,
    nur_cancel_ch_closed' = nur_cancel_ch_closed,
    nur_td_pc' = nur_td_pc,
    nur_cc_pc' = nur_cc_pc,
    mtx_held' = mtx_held,
    mtx_done' = mtx_done,
    mtx_unlock_count' = mtx_unlock_count,
    mtx_double_unlock_err' = mtx_double_unlock_err,
    sem_permits' = sem_permits,
    sem_waiters' = sem_waiters,
    sem_closed' = sem_closed,
    sem_granted' = sem_granted,
    sem_released' = sem_released,
    sem_initial' = sem_initial,
    sem_closed_zero_bug' = sem_closed_zero_bug,
    sem_closed_reopened' = sem_closed_reopened,
  }

  action wf_multishot_replay_exit = all {
    not(wf_active),
    wf_done,
    wf_active' = false,
    wf_tc_present' = wf_tc_present,
    wf_eh_kind' = wf_eh_kind,
    wf_guard_pushed' = false,
    wf_mc_depth' = wf_mc_depth,
    wf_inner_dw_depth' = 0,
    wf_done' = true,
    wf_fin_count' = if (not(wf_done)) wf_fin_count + 1 else wf_fin_count,
    wf_dw_after_count' = wf_dw_after_count,
    wf_lifo_ok' = wf_lifo_ok,
    wf_r1_arity' = wf_r1_arity,
    wf_r1_returned_arity' = wf_r1_returned_arity,
    wf_continuable_premature_fin' = wf_continuable_premature_fin,
    nur_cancelled' = nur_cancelled,
    nur_cancel_ch_installed' = nur_cancel_ch_installed,
    nur_cancel_ch_closed' = nur_cancel_ch_closed,
    nur_td_pc' = nur_td_pc,
    nur_cc_pc' = nur_cc_pc,
    mtx_held' = mtx_held,
    mtx_done' = mtx_done,
    mtx_unlock_count' = mtx_unlock_count,
    mtx_double_unlock_err' = mtx_double_unlock_err,
    sem_permits' = sem_permits,
    sem_waiters' = sem_waiters,
    sem_closed' = sem_closed,
    sem_granted' = sem_granted,
    sem_released' = sem_released,
    sem_initial' = sem_initial,
    sem_closed_zero_bug' = sem_closed_zero_bug,
    sem_closed_reopened' = sem_closed_reopened,
  }

  // --------------------------------------------------------------------------
  // Actions: Part 2 (Nursery Write-Once cancel-ch Dekker)
  // --------------------------------------------------------------------------
  action nur_td_store_cancelled = all {
    nur_td_pc == 0,
    nur_cancelled' = 2,
    nur_cancel_ch_installed' = nur_cancel_ch_installed,
    nur_cancel_ch_closed' = nur_cancel_ch_closed,
    nur_td_pc' = 1,
    nur_cc_pc' = nur_cc_pc,
    wf_active' = wf_active,
    wf_tc_present' = wf_tc_present,
    wf_eh_kind' = wf_eh_kind,
    wf_guard_pushed' = wf_guard_pushed,
    wf_mc_depth' = wf_mc_depth,
    wf_inner_dw_depth' = wf_inner_dw_depth,
    wf_done' = wf_done,
    wf_fin_count' = wf_fin_count,
    wf_dw_after_count' = wf_dw_after_count,
    wf_lifo_ok' = wf_lifo_ok,
    wf_r1_arity' = wf_r1_arity,
    wf_r1_returned_arity' = wf_r1_returned_arity,
    wf_continuable_premature_fin' = wf_continuable_premature_fin,
    mtx_held' = mtx_held,
    mtx_done' = mtx_done,
    mtx_unlock_count' = mtx_unlock_count,
    mtx_double_unlock_err' = mtx_double_unlock_err,
    sem_permits' = sem_permits,
    sem_waiters' = sem_waiters,
    sem_closed' = sem_closed,
    sem_granted' = sem_granted,
    sem_released' = sem_released,
    sem_initial' = sem_initial,
    sem_closed_zero_bug' = sem_closed_zero_bug,
    sem_closed_reopened' = sem_closed_reopened,
  }

  action nur_td_check_ch = all {
    nur_td_pc == 1,
    nur_cancelled' = nur_cancelled,
    nur_cancel_ch_installed' = nur_cancel_ch_installed,
    nur_cancel_ch_closed' = if (nur_cancel_ch_installed) true else nur_cancel_ch_closed,
    nur_td_pc' = 2,
    nur_cc_pc' = nur_cc_pc,
    wf_active' = wf_active,
    wf_tc_present' = wf_tc_present,
    wf_eh_kind' = wf_eh_kind,
    wf_guard_pushed' = wf_guard_pushed,
    wf_mc_depth' = wf_mc_depth,
    wf_inner_dw_depth' = wf_inner_dw_depth,
    wf_done' = wf_done,
    wf_fin_count' = wf_fin_count,
    wf_dw_after_count' = wf_dw_after_count,
    wf_lifo_ok' = wf_lifo_ok,
    wf_r1_arity' = wf_r1_arity,
    wf_r1_returned_arity' = wf_r1_returned_arity,
    wf_continuable_premature_fin' = wf_continuable_premature_fin,
    mtx_held' = mtx_held,
    mtx_done' = mtx_done,
    mtx_unlock_count' = mtx_unlock_count,
    mtx_double_unlock_err' = mtx_double_unlock_err,
    sem_permits' = sem_permits,
    sem_waiters' = sem_waiters,
    sem_closed' = sem_closed,
    sem_granted' = sem_granted,
    sem_released' = sem_released,
    sem_initial' = sem_initial,
    sem_closed_zero_bug' = sem_closed_zero_bug,
    sem_closed_reopened' = sem_closed_reopened,
  }

  action nur_cc_install = all {
    nur_cc_pc == 0,
    nur_cancelled' = nur_cancelled,
    nur_cancel_ch_installed' = true,
    nur_cancel_ch_closed' = nur_cancel_ch_closed,
    nur_td_pc' = nur_td_pc,
    nur_cc_pc' = 1,
    wf_active' = wf_active,
    wf_tc_present' = wf_tc_present,
    wf_eh_kind' = wf_eh_kind,
    wf_guard_pushed' = wf_guard_pushed,
    wf_mc_depth' = wf_mc_depth,
    wf_inner_dw_depth' = wf_inner_dw_depth,
    wf_done' = wf_done,
    wf_fin_count' = wf_fin_count,
    wf_dw_after_count' = wf_dw_after_count,
    wf_lifo_ok' = wf_lifo_ok,
    wf_r1_arity' = wf_r1_arity,
    wf_r1_returned_arity' = wf_r1_returned_arity,
    wf_continuable_premature_fin' = wf_continuable_premature_fin,
    mtx_held' = mtx_held,
    mtx_done' = mtx_done,
    mtx_unlock_count' = mtx_unlock_count,
    mtx_double_unlock_err' = mtx_double_unlock_err,
    sem_permits' = sem_permits,
    sem_waiters' = sem_waiters,
    sem_closed' = sem_closed,
    sem_granted' = sem_granted,
    sem_released' = sem_released,
    sem_initial' = sem_initial,
    sem_closed_zero_bug' = sem_closed_zero_bug,
    sem_closed_reopened' = sem_closed_reopened,
  }

  action nur_cc_check_cancelled = all {
    nur_cc_pc == 1,
    nur_cancelled' = nur_cancelled,
    nur_cancel_ch_installed' = nur_cancel_ch_installed,
    nur_cancel_ch_closed' = if (nur_cancelled != 0) true else nur_cancel_ch_closed,
    nur_td_pc' = nur_td_pc,
    nur_cc_pc' = 2,
    wf_active' = wf_active,
    wf_tc_present' = wf_tc_present,
    wf_eh_kind' = wf_eh_kind,
    wf_guard_pushed' = wf_guard_pushed,
    wf_mc_depth' = wf_mc_depth,
    wf_inner_dw_depth' = wf_inner_dw_depth,
    wf_done' = wf_done,
    wf_fin_count' = wf_fin_count,
    wf_dw_after_count' = wf_dw_after_count,
    wf_lifo_ok' = wf_lifo_ok,
    wf_r1_arity' = wf_r1_arity,
    wf_r1_returned_arity' = wf_r1_returned_arity,
    wf_continuable_premature_fin' = wf_continuable_premature_fin,
    mtx_held' = mtx_held,
    mtx_done' = mtx_done,
    mtx_unlock_count' = mtx_unlock_count,
    mtx_double_unlock_err' = mtx_double_unlock_err,
    sem_permits' = sem_permits,
    sem_waiters' = sem_waiters,
    sem_closed' = sem_closed,
    sem_granted' = sem_granted,
    sem_released' = sem_released,
    sem_initial' = sem_initial,
    sem_closed_zero_bug' = sem_closed_zero_bug,
    sem_closed_reopened' = sem_closed_reopened,
  }

  // --------------------------------------------------------------------------
  // Actions: Part 3 (Zero-Closure %with-finally-1 Lock Wrapper)
  // --------------------------------------------------------------------------
  action mtx_enter = all {
    not(mtx_held),
    mtx_held' = true,
    mtx_done' = false,
    mtx_unlock_count' = 0,
    mtx_double_unlock_err' = mtx_double_unlock_err,
    wf_active' = wf_active,
    wf_tc_present' = wf_tc_present,
    wf_eh_kind' = wf_eh_kind,
    wf_guard_pushed' = wf_guard_pushed,
    wf_mc_depth' = wf_mc_depth,
    wf_inner_dw_depth' = wf_inner_dw_depth,
    wf_done' = wf_done,
    wf_fin_count' = wf_fin_count,
    wf_dw_after_count' = wf_dw_after_count,
    wf_lifo_ok' = wf_lifo_ok,
    wf_r1_arity' = wf_r1_arity,
    wf_r1_returned_arity' = wf_r1_returned_arity,
    wf_continuable_premature_fin' = wf_continuable_premature_fin,
    nur_cancelled' = nur_cancelled,
    nur_cancel_ch_installed' = nur_cancel_ch_installed,
    nur_cancel_ch_closed' = nur_cancel_ch_closed,
    nur_td_pc' = nur_td_pc,
    nur_cc_pc' = nur_cc_pc,
    sem_permits' = sem_permits,
    sem_waiters' = sem_waiters,
    sem_closed' = sem_closed,
    sem_granted' = sem_granted,
    sem_released' = sem_released,
    sem_initial' = sem_initial,
    sem_closed_zero_bug' = sem_closed_zero_bug,
    sem_closed_reopened' = sem_closed_reopened,
  }

  action mtx_exit_or_unwind = all {
    mtx_held,
    mtx_held' = false,
    mtx_done' = true,
    mtx_unlock_count' = if (not(mtx_done)) mtx_unlock_count + 1 else mtx_unlock_count,
    mtx_double_unlock_err' = mtx_double_unlock_err,
    wf_active' = wf_active,
    wf_tc_present' = wf_tc_present,
    wf_eh_kind' = wf_eh_kind,
    wf_guard_pushed' = wf_guard_pushed,
    wf_mc_depth' = wf_mc_depth,
    wf_inner_dw_depth' = wf_inner_dw_depth,
    wf_done' = wf_done,
    wf_fin_count' = wf_fin_count,
    wf_dw_after_count' = wf_dw_after_count,
    wf_lifo_ok' = wf_lifo_ok,
    wf_r1_arity' = wf_r1_arity,
    wf_r1_returned_arity' = wf_r1_returned_arity,
    wf_continuable_premature_fin' = wf_continuable_premature_fin,
    nur_cancelled' = nur_cancelled,
    nur_cancel_ch_installed' = nur_cancel_ch_installed,
    nur_cancel_ch_closed' = nur_cancel_ch_closed,
    nur_td_pc' = nur_td_pc,
    nur_cc_pc' = nur_cc_pc,
    sem_permits' = sem_permits,
    sem_waiters' = sem_waiters,
    sem_closed' = sem_closed,
    sem_granted' = sem_granted,
    sem_released' = sem_released,
    sem_initial' = sem_initial,
    sem_closed_zero_bug' = sem_closed_zero_bug,
    sem_closed_reopened' = sem_closed_reopened,
  }

  action mtx_replay_after_done = all {
    not(mtx_held),
    mtx_done,
    mtx_held' = false,
    mtx_done' = true,
    mtx_unlock_count' = if (not(mtx_done)) mtx_unlock_count + 1 else mtx_unlock_count,
    mtx_double_unlock_err' = (mtx_double_unlock_err or not(mtx_done)),
    wf_active' = wf_active,
    wf_tc_present' = wf_tc_present,
    wf_eh_kind' = wf_eh_kind,
    wf_guard_pushed' = wf_guard_pushed,
    wf_mc_depth' = wf_mc_depth,
    wf_inner_dw_depth' = wf_inner_dw_depth,
    wf_done' = wf_done,
    wf_fin_count' = wf_fin_count,
    wf_dw_after_count' = wf_dw_after_count,
    wf_lifo_ok' = wf_lifo_ok,
    wf_r1_arity' = wf_r1_arity,
    wf_r1_returned_arity' = wf_r1_returned_arity,
    wf_continuable_premature_fin' = wf_continuable_premature_fin,
    nur_cancelled' = nur_cancelled,
    nur_cancel_ch_installed' = nur_cancel_ch_installed,
    nur_cancel_ch_closed' = nur_cancel_ch_closed,
    nur_td_pc' = nur_td_pc,
    nur_cc_pc' = nur_cc_pc,
    sem_permits' = sem_permits,
    sem_waiters' = sem_waiters,
    sem_closed' = sem_closed,
    sem_granted' = sem_granted,
    sem_released' = sem_released,
    sem_initial' = sem_initial,
    sem_closed_zero_bug' = sem_closed_zero_bug,
    sem_closed_reopened' = sem_closed_reopened,
  }

  // --------------------------------------------------------------------------
  // Actions: Part 4 (Single-Atomic 3-Way fiber-semaphore Acquire/Release/Close)
  // --------------------------------------------------------------------------
  action sem_try_acquire(cnt: int): bool = all {
    cnt >= 0,
    cnt <= 2,
    val status =
      if (sem_closed) 2
      else if (cnt == 0) 1
      else if (sem_waiters or sem_permits < cnt) 0
      else 1
    all {
      sem_permits' = if (status == 1 and cnt > 0) sem_permits - cnt else sem_permits,
      sem_waiters' = sem_waiters,
      sem_closed' = sem_closed,
      sem_granted' = if (status == 1) sem_granted + cnt else sem_granted,
      sem_released' = sem_released,
      sem_initial' = sem_initial,
      sem_closed_zero_bug' = (sem_closed_zero_bug or (sem_closed and status != 2)),
      sem_closed_reopened' = sem_closed_reopened,
    },
    wf_active' = wf_active,
    wf_tc_present' = wf_tc_present,
    wf_eh_kind' = wf_eh_kind,
    wf_guard_pushed' = wf_guard_pushed,
    wf_mc_depth' = wf_mc_depth,
    wf_inner_dw_depth' = wf_inner_dw_depth,
    wf_done' = wf_done,
    wf_fin_count' = wf_fin_count,
    wf_dw_after_count' = wf_dw_after_count,
    wf_lifo_ok' = wf_lifo_ok,
    wf_r1_arity' = wf_r1_arity,
    wf_r1_returned_arity' = wf_r1_returned_arity,
    wf_continuable_premature_fin' = wf_continuable_premature_fin,
    nur_cancelled' = nur_cancelled,
    nur_cancel_ch_installed' = nur_cancel_ch_installed,
    nur_cancel_ch_closed' = nur_cancel_ch_closed,
    nur_td_pc' = nur_td_pc,
    nur_cc_pc' = nur_cc_pc,
    mtx_held' = mtx_held,
    mtx_done' = mtx_done,
    mtx_unlock_count' = mtx_unlock_count,
    mtx_double_unlock_err' = mtx_double_unlock_err,
  }

  action sem_release(cnt: int): bool = all {
    cnt >= 1,
    cnt <= 2,
    not(sem_closed),
    not(sem_waiters),
    sem_permits < 8,
    sem_permits' = sem_permits + cnt,
    sem_waiters' = sem_waiters,
    sem_closed' = sem_closed,
    sem_granted' = sem_granted,
    sem_released' = sem_released + cnt,
    sem_initial' = sem_initial,
    sem_closed_zero_bug' = sem_closed_zero_bug,
    sem_closed_reopened' = sem_closed_reopened,
    wf_active' = wf_active,
    wf_tc_present' = wf_tc_present,
    wf_eh_kind' = wf_eh_kind,
    wf_guard_pushed' = wf_guard_pushed,
    wf_mc_depth' = wf_mc_depth,
    wf_inner_dw_depth' = wf_inner_dw_depth,
    wf_done' = wf_done,
    wf_fin_count' = wf_fin_count,
    wf_dw_after_count' = wf_dw_after_count,
    wf_lifo_ok' = wf_lifo_ok,
    wf_r1_arity' = wf_r1_arity,
    wf_r1_returned_arity' = wf_r1_returned_arity,
    wf_continuable_premature_fin' = wf_continuable_premature_fin,
    nur_cancelled' = nur_cancelled,
    nur_cancel_ch_installed' = nur_cancel_ch_installed,
    nur_cancel_ch_closed' = nur_cancel_ch_closed,
    nur_td_pc' = nur_td_pc,
    nur_cc_pc' = nur_cc_pc,
    mtx_held' = mtx_held,
    mtx_done' = mtx_done,
    mtx_unlock_count' = mtx_unlock_count,
    mtx_double_unlock_err' = mtx_double_unlock_err,
  }

  action sem_close = all {
    not(sem_closed),
    sem_permits' = 0,
    sem_waiters' = false,
    sem_closed' = true,
    sem_granted' = sem_granted,
    sem_released' = sem_released,
    sem_initial' = sem_initial,
    sem_closed_zero_bug' = sem_closed_zero_bug,
    sem_closed_reopened' = sem_closed_reopened,
    wf_active' = wf_active,
    wf_tc_present' = wf_tc_present,
    wf_eh_kind' = wf_eh_kind,
    wf_guard_pushed' = wf_guard_pushed,
    wf_mc_depth' = wf_mc_depth,
    wf_inner_dw_depth' = wf_inner_dw_depth,
    wf_done' = wf_done,
    wf_fin_count' = wf_fin_count,
    wf_dw_after_count' = wf_dw_after_count,
    wf_lifo_ok' = wf_lifo_ok,
    wf_r1_arity' = wf_r1_arity,
    wf_r1_returned_arity' = wf_r1_returned_arity,
    wf_continuable_premature_fin' = wf_continuable_premature_fin,
    nur_cancelled' = nur_cancelled,
    nur_cancel_ch_installed' = nur_cancel_ch_installed,
    nur_cancel_ch_closed' = nur_cancel_ch_closed,
    nur_td_pc' = nur_td_pc,
    nur_cc_pc' = nur_cc_pc,
    mtx_held' = mtx_held,
    mtx_done' = mtx_done,
    mtx_unlock_count' = mtx_unlock_count,
    mtx_double_unlock_err' = mtx_double_unlock_err,
  }

  action step = any {
    nondet tc_on = oneOf(Set(false, true))
    nondet eh_k = oneOf(Set(0, 1, 2, 3, 4, 5))
    nondet dw_d = oneOf(Set(0, 1, 2))
    nondet arity = oneOf(Set(0, 1, 2, 3))
    wf_enter(tc_on, eh_k, dw_d, arity),
    wf_normal_return,
    wf_escape_exception,
    wf_continuable_exception,
    wf_multishot_replay_exit,
    nur_td_store_cancelled,
    nur_td_check_ch,
    nur_cc_install,
    nur_cc_check_cancelled,
    mtx_enter,
    mtx_exit_or_unwind,
    mtx_replay_after_done,
    nondet cnt = oneOf(Set(0, 1, 2))
    sem_try_acquire(cnt),
    nondet rcnt = oneOf(Set(1, 2))
    sem_release(rcnt),
    sem_close,
  }

  val inv_finally_runs_once =
    wf_fin_count <= 1 and (not(wf_active) and wf_done implies wf_fin_count == 1)

  val inv_lifo_and_continuable =
    wf_lifo_ok and not(wf_continuable_premature_fin)

  val inv_no_leaked_guard_frames =
    not(wf_active) implies (wf_mc_depth == 0 and not(wf_guard_pushed))

  val inv_r1_multival_preserved =
    not(wf_active) implies (wf_r1_returned_arity == wf_r1_arity)

  val inv_cancel_ch_dekker_no_lost_close =
    (nur_td_pc == 2 and nur_cc_pc == 2) implies nur_cancel_ch_closed

  val inv_lock_wrapper_unlock_once =
    mtx_unlock_count <= 1 and
    not(mtx_double_unlock_err) and
    (not(mtx_held) and mtx_done implies mtx_unlock_count == 1)

  val inv_sem_closed_and_conservation =
    not(sem_closed_zero_bug) and
    not(sem_closed_reopened) and
    sem_permits >= 0 and
    (not(sem_closed) implies (sem_permits + sem_granted == sem_initial + sem_released)) and
    (sem_closed implies sem_permits == 0)

  val inv_all =
    inv_finally_runs_once and
    inv_lifo_and_continuable and
    inv_no_leaked_guard_frames and
    inv_r1_multival_preserved and
    inv_cancel_ch_dekker_no_lost_close and
    inv_lock_wrapper_unlock_once and
    inv_sem_closed_and_conservation
}
