// Auto-generated via LeanPoo.Business.TieredDispatch (Scheme-MOP TieredDispatchPolicy -> Quint AST)

module gc_tiered_dispatch_contracts {
  var checkedCount: int
  var shadowedDetected: bool
  var costViolationDetected: bool

  action init = all {
    checkedCount' = 0,
    shadowedDetected' = false,
    costViolationDetected' = false,
  }

  action dispatch_dyn_native_prod: bool = all {
    checkedCount' = (checkedCount + 1),
    shadowedDetected' = (shadowedDetected or false),
    costViolationDetected' = costViolationDetected,
  }

  action dispatch_dyn_native_dev: bool = all {
    checkedCount' = (checkedCount + 1),
    shadowedDetected' = (shadowedDetected or false),
    costViolationDetected' = costViolationDetected,
  }

  action dispatch_obj_native_prod: bool = all {
    checkedCount' = (checkedCount + 1),
    shadowedDetected' = (shadowedDetected or false),
    costViolationDetected' = costViolationDetected,
  }

  action dispatch_dyn_ci_same_cc_prod: bool = all {
    checkedCount' = (checkedCount + 1),
    shadowedDetected' = (shadowedDetected or false),
    costViolationDetected' = costViolationDetected,
  }

  action dispatch_dyn_custom_cc_override: bool = all {
    checkedCount' = (checkedCount + 1),
    shadowedDetected' = (shadowedDetected or false),
    costViolationDetected' = costViolationDetected,
  }

  action dispatch_dyn_ffi_module: bool = all {
    checkedCount' = (checkedCount + 1),
    shadowedDetected' = (shadowedDetected or false),
    costViolationDetected' = costViolationDetected,
  }

  action compare_dyn_native_dev_vs_dyn_native_prod: bool = all {
    checkedCount' = (checkedCount + 1),
    shadowedDetected' = shadowedDetected,
    costViolationDetected' = (costViolationDetected or false),
  }

  action step = any {
    dispatch_dyn_native_prod,
    dispatch_dyn_native_dev,
    dispatch_obj_native_prod,
    dispatch_dyn_ci_same_cc_prod,
    dispatch_dyn_custom_cc_override,
    dispatch_dyn_ffi_module,
    compare_dyn_native_dev_vs_dyn_native_prod,
  }

  val no_tier_shadowing = not(shadowedDetected)
  val no_cost_monotonicity_violation = not(costViolationDetected)
  val checked_count_nonneg = (checkedCount >= 0)

  val invAll = all {
    no_tier_shadowing,
    no_cost_monotonicity_violation,
    checked_count_nonneg,
  }
}

module gc_tiered_dispatch_contracts_mutant_drop_direct_native_dyn {
  var checkedCount: int
  var shadowedDetected: bool
  var costViolationDetected: bool

  action init = all {
    checkedCount' = 0,
    shadowedDetected' = false,
    costViolationDetected' = false,
  }

  action dispatch_dyn_native_prod: bool = all {
    checkedCount' = (checkedCount + 1),
    shadowedDetected' = (shadowedDetected or false),
    costViolationDetected' = costViolationDetected,
  }

  action dispatch_dyn_native_dev: bool = all {
    checkedCount' = (checkedCount + 1),
    shadowedDetected' = (shadowedDetected or true),
    costViolationDetected' = costViolationDetected,
  }

  action dispatch_obj_native_prod: bool = all {
    checkedCount' = (checkedCount + 1),
    shadowedDetected' = (shadowedDetected or false),
    costViolationDetected' = costViolationDetected,
  }

  action dispatch_dyn_ci_same_cc_prod: bool = all {
    checkedCount' = (checkedCount + 1),
    shadowedDetected' = (shadowedDetected or false),
    costViolationDetected' = costViolationDetected,
  }

  action dispatch_dyn_custom_cc_override: bool = all {
    checkedCount' = (checkedCount + 1),
    shadowedDetected' = (shadowedDetected or false),
    costViolationDetected' = costViolationDetected,
  }

  action dispatch_dyn_ffi_module: bool = all {
    checkedCount' = (checkedCount + 1),
    shadowedDetected' = (shadowedDetected or false),
    costViolationDetected' = costViolationDetected,
  }

  action compare_dyn_native_dev_vs_dyn_native_prod: bool = all {
    checkedCount' = (checkedCount + 1),
    shadowedDetected' = shadowedDetected,
    costViolationDetected' = (costViolationDetected or true),
  }

  action step = any {
    dispatch_dyn_native_prod,
    dispatch_dyn_native_dev,
    dispatch_obj_native_prod,
    dispatch_dyn_ci_same_cc_prod,
    dispatch_dyn_custom_cc_override,
    dispatch_dyn_ffi_module,
    compare_dyn_native_dev_vs_dyn_native_prod,
  }

  val no_tier_shadowing = not(shadowedDetected)
  val no_cost_monotonicity_violation = not(costViolationDetected)
  val checked_count_nonneg = (checkedCount >= 0)

  val invAll = all {
    no_tier_shadowing,
    no_cost_monotonicity_violation,
    checked_count_nonneg,
  }
}

module gc_tiered_dispatch_contracts_mutant_drop_direct_native_obj {
  var checkedCount: int
  var shadowedDetected: bool
  var costViolationDetected: bool

  action init = all {
    checkedCount' = 0,
    shadowedDetected' = false,
    costViolationDetected' = false,
  }

  action dispatch_dyn_native_prod: bool = all {
    checkedCount' = (checkedCount + 1),
    shadowedDetected' = (shadowedDetected or false),
    costViolationDetected' = costViolationDetected,
  }

  action dispatch_dyn_native_dev: bool = all {
    checkedCount' = (checkedCount + 1),
    shadowedDetected' = (shadowedDetected or false),
    costViolationDetected' = costViolationDetected,
  }

  action dispatch_obj_native_prod: bool = all {
    checkedCount' = (checkedCount + 1),
    shadowedDetected' = (shadowedDetected or true),
    costViolationDetected' = costViolationDetected,
  }

  action dispatch_dyn_ci_same_cc_prod: bool = all {
    checkedCount' = (checkedCount + 1),
    shadowedDetected' = (shadowedDetected or false),
    costViolationDetected' = costViolationDetected,
  }

  action dispatch_dyn_custom_cc_override: bool = all {
    checkedCount' = (checkedCount + 1),
    shadowedDetected' = (shadowedDetected or false),
    costViolationDetected' = costViolationDetected,
  }

  action dispatch_dyn_ffi_module: bool = all {
    checkedCount' = (checkedCount + 1),
    shadowedDetected' = (shadowedDetected or false),
    costViolationDetected' = costViolationDetected,
  }

  action compare_dyn_native_dev_vs_dyn_native_prod: bool = all {
    checkedCount' = (checkedCount + 1),
    shadowedDetected' = shadowedDetected,
    costViolationDetected' = (costViolationDetected or false),
  }

  action step = any {
    dispatch_dyn_native_prod,
    dispatch_dyn_native_dev,
    dispatch_obj_native_prod,
    dispatch_dyn_ci_same_cc_prod,
    dispatch_dyn_custom_cc_override,
    dispatch_dyn_ffi_module,
    compare_dyn_native_dev_vs_dyn_native_prod,
  }

  val no_tier_shadowing = not(shadowedDetected)
  val no_cost_monotonicity_violation = not(costViolationDetected)
  val checked_count_nonneg = (checkedCount >= 0)

  val invAll = all {
    no_tier_shadowing,
    no_cost_monotonicity_violation,
    checked_count_nonneg,
  }
}

module gc_tiered_dispatch_contracts_mutant_drop_pch_cached_dyn {
  var checkedCount: int
  var shadowedDetected: bool
  var costViolationDetected: bool

  action init = all {
    checkedCount' = 0,
    shadowedDetected' = false,
    costViolationDetected' = false,
  }

  action dispatch_dyn_native_prod: bool = all {
    checkedCount' = (checkedCount + 1),
    shadowedDetected' = (shadowedDetected or false),
    costViolationDetected' = costViolationDetected,
  }

  action dispatch_dyn_native_dev: bool = all {
    checkedCount' = (checkedCount + 1),
    shadowedDetected' = (shadowedDetected or false),
    costViolationDetected' = costViolationDetected,
  }

  action dispatch_obj_native_prod: bool = all {
    checkedCount' = (checkedCount + 1),
    shadowedDetected' = (shadowedDetected or false),
    costViolationDetected' = costViolationDetected,
  }

  action dispatch_dyn_ci_same_cc_prod: bool = all {
    checkedCount' = (checkedCount + 1),
    shadowedDetected' = (shadowedDetected or true),
    costViolationDetected' = costViolationDetected,
  }

  action dispatch_dyn_custom_cc_override: bool = all {
    checkedCount' = (checkedCount + 1),
    shadowedDetected' = (shadowedDetected or false),
    costViolationDetected' = costViolationDetected,
  }

  action dispatch_dyn_ffi_module: bool = all {
    checkedCount' = (checkedCount + 1),
    shadowedDetected' = (shadowedDetected or false),
    costViolationDetected' = costViolationDetected,
  }

  action compare_dyn_native_dev_vs_dyn_native_prod: bool = all {
    checkedCount' = (checkedCount + 1),
    shadowedDetected' = shadowedDetected,
    costViolationDetected' = (costViolationDetected or false),
  }

  action step = any {
    dispatch_dyn_native_prod,
    dispatch_dyn_native_dev,
    dispatch_obj_native_prod,
    dispatch_dyn_ci_same_cc_prod,
    dispatch_dyn_custom_cc_override,
    dispatch_dyn_ffi_module,
    compare_dyn_native_dev_vs_dyn_native_prod,
  }

  val no_tier_shadowing = not(shadowedDetected)
  val no_cost_monotonicity_violation = not(costViolationDetected)
  val checked_count_nonneg = (checkedCount >= 0)

  val invAll = all {
    no_tier_shadowing,
    no_cost_monotonicity_violation,
    checked_count_nonneg,
  }
}
