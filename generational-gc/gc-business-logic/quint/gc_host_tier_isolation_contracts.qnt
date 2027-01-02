// Auto-generated via LeanPoo.Business.TieredDispatch (Compiler-Host vs Target Tier Isolation)

module gc_host_tier_isolation_contracts {
  var checkedCount: int
  var shadowedDetected: bool
  var costViolationDetected: bool

  action init = all {
    checkedCount' = 0,
    shadowedDetected' = false,
    costViolationDetected' = false,
  }

  action dispatch_stage1_core_ambient_native: bool = all {
    checkedCount' = (checkedCount + 1),
    shadowedDetected' = (shadowedDetected or false),
    costViolationDetected' = costViolationDetected,
  }

  action dispatch_stdlib_target_native: bool = all {
    checkedCount' = (checkedCount + 1),
    shadowedDetected' = (shadowedDetected or false),
    costViolationDetected' = costViolationDetected,
  }

  action dispatch_downstream_target_native: bool = all {
    checkedCount' = (checkedCount + 1),
    shadowedDetected' = (shadowedDetected or false),
    costViolationDetected' = costViolationDetected,
  }

  action dispatch_stdlib_target_c_pch: bool = all {
    checkedCount' = (checkedCount + 1),
    shadowedDetected' = (shadowedDetected or false),
    costViolationDetected' = costViolationDetected,
  }

  action dispatch_stdlib_ffi_target: bool = all {
    checkedCount' = (checkedCount + 1),
    shadowedDetected' = (shadowedDetected or false),
    costViolationDetected' = costViolationDetected,
  }

  action compare_stage1_core_ambient_native_vs_stdlib_target_native: bool = all {
    checkedCount' = (checkedCount + 1),
    shadowedDetected' = shadowedDetected,
    costViolationDetected' = (costViolationDetected or false),
  }

  action step = any {
    dispatch_stage1_core_ambient_native,
    dispatch_stdlib_target_native,
    dispatch_downstream_target_native,
    dispatch_stdlib_target_c_pch,
    dispatch_stdlib_ffi_target,
    compare_stage1_core_ambient_native_vs_stdlib_target_native,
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

module gc_host_tier_isolation_contracts_mutant_drop_host_optimizing_c {
  var checkedCount: int
  var shadowedDetected: bool
  var costViolationDetected: bool

  action init = all {
    checkedCount' = 0,
    shadowedDetected' = false,
    costViolationDetected' = false,
  }

  action dispatch_stage1_core_ambient_native: bool = all {
    checkedCount' = (checkedCount + 1),
    shadowedDetected' = (shadowedDetected or true),
    costViolationDetected' = costViolationDetected,
  }

  action dispatch_stdlib_target_native: bool = all {
    checkedCount' = (checkedCount + 1),
    shadowedDetected' = (shadowedDetected or false),
    costViolationDetected' = costViolationDetected,
  }

  action dispatch_downstream_target_native: bool = all {
    checkedCount' = (checkedCount + 1),
    shadowedDetected' = (shadowedDetected or false),
    costViolationDetected' = costViolationDetected,
  }

  action dispatch_stdlib_target_c_pch: bool = all {
    checkedCount' = (checkedCount + 1),
    shadowedDetected' = (shadowedDetected or false),
    costViolationDetected' = costViolationDetected,
  }

  action dispatch_stdlib_ffi_target: bool = all {
    checkedCount' = (checkedCount + 1),
    shadowedDetected' = (shadowedDetected or false),
    costViolationDetected' = costViolationDetected,
  }

  action compare_stage1_core_ambient_native_vs_stdlib_target_native: bool = all {
    checkedCount' = (checkedCount + 1),
    shadowedDetected' = shadowedDetected,
    costViolationDetected' = (costViolationDetected or true),
  }

  action step = any {
    dispatch_stage1_core_ambient_native,
    dispatch_stdlib_target_native,
    dispatch_downstream_target_native,
    dispatch_stdlib_target_c_pch,
    dispatch_stdlib_ffi_target,
    compare_stage1_core_ambient_native_vs_stdlib_target_native,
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

module gc_host_tier_isolation_contracts_mutant_drop_target_c_pch {
  var checkedCount: int
  var shadowedDetected: bool
  var costViolationDetected: bool

  action init = all {
    checkedCount' = 0,
    shadowedDetected' = false,
    costViolationDetected' = false,
  }

  action dispatch_stage1_core_ambient_native: bool = all {
    checkedCount' = (checkedCount + 1),
    shadowedDetected' = (shadowedDetected or false),
    costViolationDetected' = costViolationDetected,
  }

  action dispatch_stdlib_target_native: bool = all {
    checkedCount' = (checkedCount + 1),
    shadowedDetected' = (shadowedDetected or false),
    costViolationDetected' = costViolationDetected,
  }

  action dispatch_downstream_target_native: bool = all {
    checkedCount' = (checkedCount + 1),
    shadowedDetected' = (shadowedDetected or false),
    costViolationDetected' = costViolationDetected,
  }

  action dispatch_stdlib_target_c_pch: bool = all {
    checkedCount' = (checkedCount + 1),
    shadowedDetected' = (shadowedDetected or true),
    costViolationDetected' = costViolationDetected,
  }

  action dispatch_stdlib_ffi_target: bool = all {
    checkedCount' = (checkedCount + 1),
    shadowedDetected' = (shadowedDetected or false),
    costViolationDetected' = costViolationDetected,
  }

  action compare_stage1_core_ambient_native_vs_stdlib_target_native: bool = all {
    checkedCount' = (checkedCount + 1),
    shadowedDetected' = shadowedDetected,
    costViolationDetected' = (costViolationDetected or false),
  }

  action step = any {
    dispatch_stage1_core_ambient_native,
    dispatch_stdlib_target_native,
    dispatch_downstream_target_native,
    dispatch_stdlib_target_c_pch,
    dispatch_stdlib_ffi_target,
    compare_stage1_core_ambient_native_vs_stdlib_target_native,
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

module gc_host_tier_isolation_contracts_mutant_cost_stage1_core_ambient_native {
  var checkedCount: int
  var shadowedDetected: bool
  var costViolationDetected: bool

  action init = all {
    checkedCount' = 0,
    shadowedDetected' = false,
    costViolationDetected' = false,
  }

  action dispatch_stage1_core_ambient_native: bool = all {
    checkedCount' = (checkedCount + 1),
    shadowedDetected' = (shadowedDetected or false),
    costViolationDetected' = costViolationDetected,
  }

  action dispatch_stdlib_target_native: bool = all {
    checkedCount' = (checkedCount + 1),
    shadowedDetected' = (shadowedDetected or false),
    costViolationDetected' = costViolationDetected,
  }

  action dispatch_downstream_target_native: bool = all {
    checkedCount' = (checkedCount + 1),
    shadowedDetected' = (shadowedDetected or false),
    costViolationDetected' = costViolationDetected,
  }

  action dispatch_stdlib_target_c_pch: bool = all {
    checkedCount' = (checkedCount + 1),
    shadowedDetected' = (shadowedDetected or false),
    costViolationDetected' = costViolationDetected,
  }

  action dispatch_stdlib_ffi_target: bool = all {
    checkedCount' = (checkedCount + 1),
    shadowedDetected' = (shadowedDetected or false),
    costViolationDetected' = costViolationDetected,
  }

  action compare_stage1_core_ambient_native_vs_stdlib_target_native: bool = all {
    checkedCount' = (checkedCount + 1),
    shadowedDetected' = shadowedDetected,
    costViolationDetected' = (costViolationDetected or true),
  }

  action step = any {
    dispatch_stage1_core_ambient_native,
    dispatch_stdlib_target_native,
    dispatch_downstream_target_native,
    dispatch_stdlib_target_c_pch,
    dispatch_stdlib_ffi_target,
    compare_stage1_core_ambient_native_vs_stdlib_target_native,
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
