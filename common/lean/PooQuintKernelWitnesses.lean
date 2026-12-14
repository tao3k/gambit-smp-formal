import PooQuintEvalBridge
import PooQuintCommonInterruptAndAbandon
import PooQuintOfficialTimeTtySched
import PooQuintOfficialIoAndCte
import PooQuintModernDomainSpecs

/-!
  Lean 4 Kernel-Checked Initial-State & Red-Team Refutation Witnesses for POO Quint Specs.

  Evaluates the shared Quint Core AST (`PooQuintEvalBridge.runTraceInv`) directly inside
  the Lean 4 kernel (`rfl`, zero `native_decide`, zero `sorryAx`) across all three tiers
  (`common`, `official-gambit`, `modern-design`), demonstrating end-to-end executable
  semantic agreement between the Lean AST and Quint TLC/Apalache.
-/

namespace Gambit.Common.PooQuintKernelWitnesses

open Gambit.Common.PooQuintEvalBridge
open Gambit.Common.PooQuintCommonInterruptAndAbandon
open Gambit.Common.PooQuintOfficialTimeTtySched
open Gambit.Common.PooQuintOfficialIoAndCte
open Gambit.Common.PooQuintModernDomainSpecs

/-- All 12 newly migrated positive POO Quint specs satisfy `invAll` at `init`. -/
theorem migrated_positive_specs_init_inv_ok :
    runTraceInv threadAbandonmentSpec [] = some true ∧
    runTraceInv interruptDeliverySpec [] = some true ∧
    runTraceInv osTimeAndCwdSpec [] = some true ∧
    runTraceInv ttyModeStackAndSignalsSpec [] = some true ∧
    runTraceInv schedulerStackPollSpec [] = some true ∧
    runTraceInv deviceCondvarBtqDeqSpec [] = some true ∧
    runTraceInv tlsWantOpAndErrBufSpec [] = some true ∧
    runTraceInv cteCasTraceModuleConfigSpec [] = some true ∧
    runTraceInv asymmetricHandshakeSpec [] = some true ∧
    runTraceInv bindingActivationSpec [] = some true ∧
    runTraceInv callbackProducerCarrySpec [] = some true ∧
    runTraceInv controlWordLifecycleSpec [] = some true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Common red-team witness: `negAbandonLockOrderInversion` breaks `inv_lock_hierarchy`
    in 4 steps (holding T2 while locking `btq`). -/
theorem neg_abandon_lock_order_inversion_refuted_in_lean :
    runTraceInv negAbandonLockOrderInversion
      ["choose_waiter_1", "choose_new_owner_0", "ender_begin_end", "ender_lock_btq"] = some false :=
  rfl

/-- Common red-team witness: `negIntrStrandedOtherRearm` breaks
    `inv_no_stranded_high_level_interrupt` in 2 steps. -/
theorem neg_intr_stranded_other_rearm_refuted_in_lean :
    runTraceInv negIntrStrandedOtherRearm
      ["p1_enter_other_and_pop", "p1_thunk_exits_loop"] = some false :=
  rfl

/-- Official red-team witness: `negCwdUnlockedSet` breaks `inv_cwd_consistent`
    in 4 steps when `set_cwd_to_dirB` interleaves mid-normalization. -/
theorem neg_cwd_unlocked_set_refuted_in_lean :
    runTraceInv negCwdUnlockedSet
      ["norm_acquire_and_save", "norm_chdir_target", "set_cwd_to_dirB", "norm_getcwd_and_restore"] = some false :=
  rfl

/-- Official red-team witness: `negSchedNoStackPollOnResume` smashes the msection header
    in 9 steps (5 consecutive break-frame pushes without refill). -/
theorem neg_sched_no_stack_poll_on_resume_refuted_in_lean :
    runTraceInv negSchedNoStackPollOnResume
      [ "thread_save_and_lock", "thread_restore_unlock_and_resume",
        "thread_save_and_lock", "thread_restore_unlock_and_resume",
        "thread_save_and_lock", "thread_restore_unlock_and_resume",
        "thread_save_and_lock", "thread_restore_unlock_and_resume",
        "thread_save_and_lock" ] = some false :=
  rfl

/-- Modern-design red-team witness: `negCallbackSealWithLiveChild` breaks
    `inv_seal_requires_quiescent_children` in 3 steps. -/
theorem neg_callback_seal_with_live_child_refuted_in_lean :
    runTraceInv negCallbackSealWithLiveChild
      ["dispatch_child", "close_roots", "seal_producer"] = some false :=
  rfl

/-- Modern-design red-team witness: `negCwActivateBeforeCommit` breaks
    `inv_no_precommit_activation` in 1 step. -/
theorem neg_cw_activate_before_commit_refuted_in_lean :
    runTraceInv negCwActivateBeforeCommit ["w2_activate"] = some false :=
  rfl

end Gambit.Common.PooQuintKernelWitnesses
