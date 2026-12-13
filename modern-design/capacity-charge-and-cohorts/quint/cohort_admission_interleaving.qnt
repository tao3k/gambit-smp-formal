// -*- mode: Bluespec; -*-
// Multi-actor concurrent interleaving model for node-pool capacity charges,
// cohort admission, close gate, and active-drain-gated cohort retirement.
// Unbounded conservation & completeness laws live in `CapacityChargeAndCohortLaws.lean`.

module cohort_admission_interleaving {
  val enforce_budget_cap = true
  val block_admit_when_closed = true
  val require_zero_active_before_reclaim = true

  val BUDGET = 2

  var issued: int
  var active: int
  var p1_in_cohort: bool
  var p2_in_cohort: bool
  var cohort_closed: bool
  var cohort_reclaimed: bool

  // Fault latches
  var budget_overflow: bool
  var admitted_after_close: bool
  var reclaimed_while_active: bool

  action init = all {
    issued' = 0,
    active' = 0,
    p1_in_cohort' = false,
    p2_in_cohort' = false,
    cohort_closed' = false,
    cohort_reclaimed' = false,
    budget_overflow' = false,
    admitted_after_close' = false,
    reclaimed_while_active' = false,
  }

  // Producer 1 reserves capacity charge and joins cohort
  action p1_admit = all {
    not(p1_in_cohort),
    not(cohort_reclaimed),
    not(block_admit_when_closed) or not(cohort_closed),
    not(enforce_budget_cap) or (issued < BUDGET),
    p1_in_cohort' = true,
    issued' = issued + 1,
    active' = active + 1,
    budget_overflow' = (budget_overflow or (issued + 1 > BUDGET)),
    admitted_after_close' = (admitted_after_close or cohort_closed),
    p2_in_cohort' = p2_in_cohort,
    cohort_closed' = cohort_closed,
    cohort_reclaimed' = cohort_reclaimed,
    reclaimed_while_active' = reclaimed_while_active,
  }

  action p1_leave = all {
    p1_in_cohort,
    p1_in_cohort' = false,
    issued' = issued - 1,
    active' = active - 1,
    p2_in_cohort' = p2_in_cohort,
    cohort_closed' = cohort_closed,
    cohort_reclaimed' = cohort_reclaimed,
    budget_overflow' = budget_overflow,
    admitted_after_close' = admitted_after_close,
    reclaimed_while_active' = reclaimed_while_active,
  }

  // Producer 2 reserves 2-unit batch charge (can trigger budget overflow if uncapped)
  action p2_admit_batch = all {
    not(p2_in_cohort),
    not(cohort_reclaimed),
    not(block_admit_when_closed) or not(cohort_closed),
    not(enforce_budget_cap) or (issued + 2 <= BUDGET),
    p2_in_cohort' = true,
    issued' = issued + 2,
    active' = active + 1,
    budget_overflow' = (budget_overflow or (issued + 2 > BUDGET)),
    admitted_after_close' = (admitted_after_close or cohort_closed),
    p1_in_cohort' = p1_in_cohort,
    cohort_closed' = cohort_closed,
    cohort_reclaimed' = cohort_reclaimed,
    reclaimed_while_active' = reclaimed_while_active,
  }

  action p2_leave = all {
    p2_in_cohort,
    p2_in_cohort' = false,
    issued' = issued - 2,
    active' = active - 1,
    p1_in_cohort' = p1_in_cohort,
    cohort_closed' = cohort_closed,
    cohort_reclaimed' = cohort_reclaimed,
    budget_overflow' = budget_overflow,
    admitted_after_close' = admitted_after_close,
    reclaimed_while_active' = reclaimed_while_active,
  }

  // Retiree closes cohort to new admissions
  action close_cohort = all {
    not(cohort_closed),
    cohort_closed' = true,
    issued' = issued,
    active' = active,
    p1_in_cohort' = p1_in_cohort,
    p2_in_cohort' = p2_in_cohort,
    cohort_reclaimed' = cohort_reclaimed,
    budget_overflow' = budget_overflow,
    admitted_after_close' = admitted_after_close,
    reclaimed_while_active' = reclaimed_while_active,
  }

  // Retiree reclaims cohort storage
  action reclaim_cohort = all {
    cohort_closed,
    not(cohort_reclaimed),
    not(require_zero_active_before_reclaim) or (active == 0),
    cohort_reclaimed' = true,
    reclaimed_while_active' = (reclaimed_while_active or (active > 0)),
    issued' = issued,
    active' = active,
    p1_in_cohort' = p1_in_cohort,
    p2_in_cohort' = p2_in_cohort,
    cohort_closed' = cohort_closed,
    budget_overflow' = budget_overflow,
    admitted_after_close' = admitted_after_close,
  }

  action step = any {
    p1_admit,
    p1_leave,
    p2_admit_batch,
    p2_leave,
    close_cohort,
    reclaim_cohort,
  }

  val inv_budget = not(budget_overflow) and (issued <= BUDGET) and (issued >= 0)
  val inv_close_gate = not(admitted_after_close)
  val inv_reclaim = not(reclaimed_while_active) and (not(cohort_reclaimed) or active == 0)
  val inv_all = inv_budget and inv_close_gate and inv_reclaim
}
