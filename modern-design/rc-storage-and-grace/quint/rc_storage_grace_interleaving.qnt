// Zero-Mirror Quint interleaving spec for RC storage reader-grace & cohort retirement.
// Complements unbounded Lean 4 proofs in RcStorageGraceLaws.lean.
//
// Red-team mutants verified to fail (`[NEG-CAUGHT]`):
//   1. `require_zero_lookups_for_unlink = false` -> node unlinked while reader lookup active
//   2. `require_zero_scans_for_unlink = false` -> node unlinked during active GC scan window
//   3. `block_late_admit_after_close = false` -> late descendant/lookup admitted after close

module rc_storage_grace_interleaving {
  import architecture_traits.* from "../../../common/quint/architecture_traits"
  val require_zero_lookups_for_unlink = true
  val require_zero_scans_for_unlink = true
  val block_late_admit_after_close = true

  val MAX_CNT = 2

  var admission_closed: bool
  var active_descendants: int
  var cohort_drained: bool
  var active_lookups: int
  var active_scans: int
  var diag_borrowed: int
  var node_unlinked: bool
  var domain_retired: bool

  action init = all {
    admission_closed' = false,
    active_descendants' = 0,
    cohort_drained' = false,
    active_lookups' = 0,
    active_scans' = 0,
    diag_borrowed' = 0,
    node_unlinked' = false,
    domain_retired' = false,
  }

  action spawn_desc = all {
    if (block_late_admit_after_close) not(admission_closed) else true,
    active_descendants < MAX_CNT,
    active_descendants' = active_descendants + 1,
    admission_closed' = admission_closed, cohort_drained' = cohort_drained,
    active_lookups' = active_lookups, active_scans' = active_scans,
    diag_borrowed' = diag_borrowed, node_unlinked' = node_unlinked,
    domain_retired' = domain_retired,
  }

  action finish_desc = all {
    active_descendants > 0,
    active_descendants' = active_descendants - 1,
    admission_closed' = admission_closed, cohort_drained' = cohort_drained,
    active_lookups' = active_lookups, active_scans' = active_scans,
    diag_borrowed' = diag_borrowed, node_unlinked' = node_unlinked,
    domain_retired' = domain_retired,
  }

  action close_admission = all {
    not(admission_closed),
    admission_closed' = true,
    active_descendants' = active_descendants, cohort_drained' = cohort_drained,
    active_lookups' = active_lookups, active_scans' = active_scans,
    diag_borrowed' = diag_borrowed, node_unlinked' = node_unlinked,
    domain_retired' = domain_retired,
  }

  action confirm_drain = all {
    admission_closed,
    active_descendants == 0,
    not(cohort_drained),
    cohort_drained' = true,
    admission_closed' = admission_closed, active_descendants' = active_descendants,
    active_lookups' = active_lookups, active_scans' = active_scans,
    diag_borrowed' = diag_borrowed, node_unlinked' = node_unlinked,
    domain_retired' = domain_retired,
  }

  action enter_lookup = all {
    if (block_late_admit_after_close) not(admission_closed) else true,
    active_lookups < MAX_CNT,
    active_lookups' = active_lookups + 1,
    admission_closed' = admission_closed, active_descendants' = active_descendants,
    cohort_drained' = cohort_drained, active_scans' = active_scans,
    diag_borrowed' = diag_borrowed, node_unlinked' = node_unlinked,
    domain_retired' = domain_retired,
  }

  action complete_lookup = all {
    active_lookups > 0,
    active_lookups' = active_lookups - 1,
    admission_closed' = admission_closed, active_descendants' = active_descendants,
    cohort_drained' = cohort_drained, active_scans' = active_scans,
    diag_borrowed' = diag_borrowed, node_unlinked' = node_unlinked,
    domain_retired' = domain_retired,
  }

  action begin_scan = all {
    not(node_unlinked),
    active_scans < MAX_CNT,
    active_scans' = active_scans + 1,
    admission_closed' = admission_closed, active_descendants' = active_descendants,
    cohort_drained' = cohort_drained, active_lookups' = active_lookups,
    diag_borrowed' = diag_borrowed, node_unlinked' = node_unlinked,
    domain_retired' = domain_retired,
  }

  action end_scan = all {
    active_scans > 0,
    active_scans' = active_scans - 1,
    admission_closed' = admission_closed, active_descendants' = active_descendants,
    cohort_drained' = cohort_drained, active_lookups' = active_lookups,
    diag_borrowed' = diag_borrowed, node_unlinked' = node_unlinked,
    domain_retired' = domain_retired,
  }

  action borrow_diag = all {
    not(domain_retired),
    diag_borrowed < MAX_CNT,
    diag_borrowed' = diag_borrowed + 1,
    admission_closed' = admission_closed, active_descendants' = active_descendants,
    cohort_drained' = cohort_drained, active_lookups' = active_lookups,
    active_scans' = active_scans, node_unlinked' = node_unlinked,
    domain_retired' = domain_retired,
  }

  action return_diag = all {
    diag_borrowed > 0,
    diag_borrowed' = diag_borrowed - 1,
    admission_closed' = admission_closed, active_descendants' = active_descendants,
    cohort_drained' = cohort_drained, active_lookups' = active_lookups,
    active_scans' = active_scans, node_unlinked' = node_unlinked,
    domain_retired' = domain_retired,
  }

  action unlink_node = all {
    admission_closed,
    cohort_drained,
    if (require_zero_lookups_for_unlink) active_lookups == 0 else true,
    if (require_zero_scans_for_unlink) active_scans == 0 else true,
    not(node_unlinked),
    node_unlinked' = true,
    admission_closed' = admission_closed, active_descendants' = active_descendants,
    cohort_drained' = cohort_drained, active_lookups' = active_lookups,
    active_scans' = active_scans, diag_borrowed' = diag_borrowed,
    domain_retired' = domain_retired,
  }

  action retire_domain = all {
    node_unlinked,
    diag_borrowed == 0,
    not(domain_retired),
    domain_retired' = true,
    admission_closed' = admission_closed, active_descendants' = active_descendants,
    cohort_drained' = cohort_drained, active_lookups' = active_lookups,
    active_scans' = active_scans, diag_borrowed' = diag_borrowed,
    node_unlinked' = node_unlinked,
  }

  action stutter = all {
    admission_closed' = admission_closed, active_descendants' = active_descendants,
    cohort_drained' = cohort_drained, active_lookups' = active_lookups,
    active_scans' = active_scans, diag_borrowed' = diag_borrowed,
    node_unlinked' = node_unlinked, domain_retired' = domain_retired,
  }

  action step = any {
    spawn_desc,
    finish_desc,
    close_admission,
    confirm_drain,
    enter_lookup,
    complete_lookup,
    begin_scan,
    end_scan,
    borrow_diag,
    return_diag,
    unlink_node,
    retire_domain,
    stutter,
  }

  val inv_drain_exact = cohort_drained implies (admission_closed and active_descendants == 0)
  val inv_unlink_quiescent = node_unlinked implies (
    admission_closed and cohort_drained and active_descendants == 0 and
    active_lookups == 0 and active_scans == 0
  )
  val inv_retire_clean =
    refcount_reclamation_inv(
      not(node_unlinked),
      diag_borrowed,
      domain_retired,
      if (domain_retired) 1 else 0,
      false
    )

  val inv_all = and {
    inv_drain_exact,
    inv_unlink_quiescent,
    inv_retire_clean,
  }
}
