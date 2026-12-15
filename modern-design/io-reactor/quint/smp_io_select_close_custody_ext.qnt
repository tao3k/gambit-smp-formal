// Auto-generated via LeanPoo.Quint.Loader (common/lean/QuintSystemsExtensions.lean)

module smp_io_select_close_custody_ext {
  import smp_io_select_close_custody.* from "./smp_io_select_close_custody"

  action stepNeg_unsync_close = any { step, p0_legacy_unsync_close_mutant }
  action stepNeg_ungated_reborrow = any { step, p2_ungated_reborrow_mutant }

  run redTeamUnsyncCloseWhileSelectedKilledTest =
    init
      .then(p1_borrow_fixed)
      .then(p1_enter_select)
      .then(p0_legacy_unsync_close_mutant)
      .expect(not(inv))

  run safeBorrowSelectExitCloseRecycleTest =
    init
      .then(p1_borrow_fixed)
      .then(p1_enter_select)
      .then(p0_close_enter_fixed(3))
      .then(p1_exit_select)
      .then(p0_close_exec_fixed)
      .then(p0_close_exit)
      .then(kernel_recycle_closed_fd)
      .expect(inv)
}
