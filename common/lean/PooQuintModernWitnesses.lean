import PooQuintEvalBridge
import PooQuintModernGeneratorsFutures
import PooQuintModernEffectHandlers

/-!
  Pure-`rfl` Lean-Kernel Red-Team Counterexample Witnesses (`GambitQuintAudit`)
  for the final pure-scalar `modern-design` POO Quint specifications
  (`generators_and_unwind_contracts` and `effect_handlers_contracts`), split
  from `PooQuintKernelWitnesses.lean` to keep every audit module compact.
-/

namespace Gambit.Common.PooQuintModernWitnesses

open Gambit.Common.PooQuintEvalBridge
open Gambit.Common.PooQuintModernGeneratorsFutures
open Gambit.Common.PooQuintModernEffectHandlers

/-- Both pure-scalar modern-design generator/effect POO Quint specs satisfy
    `invAll` at `init`. -/
theorem modern_gen_effect_specs_init_inv_ok :
    runTraceInv generatorsAndUnwindSpec [] = some true ∧
    runTraceInv effectHandlersSpec [] = some true :=
  ⟨rfl, rfl⟩

/-- Red-team witness: `negEcDoubleResume` resumes a one-shot continuation twice in 2 steps. -/
theorem neg_ec_double_resume_refuted_in_lean :
    runTraceInv negEcDoubleResume ["ec_linear_resume", "ec_linear_resume"] = some false :=
  rfl

/-- Red-team witness: `negGenMutateFrozenPframe` mutates a frozen pframe in place on yield. -/
theorem neg_gen_mutate_frozen_pframe_refuted_in_lean :
    runTraceInv negGenMutateFrozenPframe
      ["ec_promote_multishot", "gen_start", "gen_yield"] = some false :=
  rfl

/-- Red-team witness: `negGenWindingLeak` leaks a winding guard frame on caller unwind fault. -/
theorem neg_gen_winding_leak_refuted_in_lean :
    runTraceInv negGenWindingLeak ["gen_start", "gen_unwind_fault"] = some false :=
  rfl

/-- Red-team witness: `negEhExitTailWithoutDenvRestore` exits tail handler without restoring denv. -/
theorem neg_eh_exit_tail_without_denv_restore_refuted_in_lean :
    runTraceInv negEhExitTailWithoutDenvRestore
      ["enter_tail_handler_direct", "exit_tail_handler_direct"] = some false :=
  rfl

/-- Red-team witness: `negEhDestructiveReclaimOnReturn` triggers single-span memset thrash. -/
theorem neg_eh_destructive_reclaim_on_return_refuted_in_lean :
    runTraceInv negEhDestructiveReclaimOnReturn
      ["enter_scoped_deep_handler", "normal_return_deep_handler"] = some false :=
  rfl

/-- Red-team witness: `negEhUnsafeTailResumeMismatch` direct-tail-resumes after param rebind. -/
theorem neg_eh_unsafe_tail_resume_mismatch_refuted_in_lean :
    runTraceInv negEhUnsafeTailResumeMismatch
      ["enter_scoped_deep_handler", "perform_suspend_param_rebound", "resume_effect"] = some false :=
  rfl

end Gambit.Common.PooQuintModernWitnesses
