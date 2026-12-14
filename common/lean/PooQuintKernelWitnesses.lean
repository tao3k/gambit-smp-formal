import PooQuintEvalBridge
import PooQuintCommonInterruptAndAbandon
import PooQuintOfficialTimeTtySched
import PooQuintOfficialIoAndCte
import PooQuintOfficialSyncPortFork
import PooQuintOfficialWillCacheReap
import PooQuintOfficialMemSymkeyDeq
import PooQuintOfficialLifecycleShared
import PooQuintModernDomainSpecs
import PooQuintModernObserverCapacity
import PooQuintModernCatcherCursor
import PooQuintModernCustodyEmission
import PooQuintModernHostSplitAnchor
import PooQuintModernTablesLedgerEscrow
import PooQuintModernDrainFfiWill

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
open Gambit.Common.PooQuintOfficialSyncPortFork
open Gambit.Common.PooQuintOfficialWillCacheReap
open Gambit.Common.PooQuintOfficialMemSymkeyDeq
open Gambit.Common.PooQuintOfficialLifecycleShared
open Gambit.Common.PooQuintModernDomainSpecs
open Gambit.Common.PooQuintModernObserverCapacity
open Gambit.Common.PooQuintModernCatcherCursor
open Gambit.Common.PooQuintModernCustodyEmission
open Gambit.Common.PooQuintModernHostSplitAnchor
open Gambit.Common.PooQuintModernTablesLedgerEscrow
open Gambit.Common.PooQuintModernDrainFfiWill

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

/-- All 11 remaining official Gambit POO Quint specs satisfy `invAll` at `init`. -/
theorem official_complete_specs_init_inv_ok :
    runTraceInv treeBarrierSyncPositiveSpec [] = some true ∧
    runTraceInv devicePortSeekClosePositiveSpec [] = some true ∧
    runTraceInv forkReapPromiseWillExitPositiveSpec [] = some true ∧
    runTraceInv willCleanupUserIntrPositiveSpec [] = some true ∧
    runTraceInv cacheHandlerOsDbPositiveSpec [] = some true ∧
    runTraceInv processReapMultiVmGcPositiveSpec [] = some true ∧
    runTraceInv permAllocStillRcPositiveSpec [] = some true ∧
    runTraceInv symkeyInternSnapshotPositiveSpec [] = some true ∧
    runTraceInv processorDeqStartOnPositiveSpec [] = some true ∧
    runTraceInv lifecycleMemoryIoPositiveSpec [] = some true ∧
    runTraceInv sharedRuntimeStructuresPositiveSpec [] = some true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Official red-team witness: `negSyncSignalOutsideMutex` hits use-after-destroy
    in 4 steps when P3 shrinks & destroys `sync_cv` before P1 signals. -/
theorem neg_sync_signal_outside_mutex_refuted_in_lean :
    runTraceInv negSyncSignalOutsideMutex
      [ "p1_lock_write_and_publish", "p3_spin_receive_and_read",
        "p3_cleanup_sync_and_exit", "p1_signal_and_unlock" ] = some false :=
  rfl

set_option maxRecDepth 4096 in
/-- Official red-team witness: `negDeqStaleLinks` corrupts the concrete 4-node
    `vm.processor-deq` ring in 4 steps via stale `prev`/`next` links on re-removal. -/
theorem neg_deq_stale_links_refuted_in_lean :
    runTraceInv negDeqStaleLinks
      ["wait_enter_p1", "wait_enter_p2", "claim_idle_head", "wait_exit_p1"] = some false :=
  rfl

set_option maxRecDepth 4096 in
/-- Official red-team witness: `negWakeupOneToctou` double-wakes the same idle
    processor during one sleep cycle in 3 steps. -/
theorem neg_wakeup_one_toctou_refuted_in_lean :
    runTraceInv negWakeupOneToctou
      ["wait_enter_p1", "wakeup_one", "wakeup_one"] = some false :=
  rfl

/-- Official red-team witness: `negSelectConcurrentCloseUaf` triggers UAF in 2 steps
    when `concurrent_close_release` frees a device borrowed without refcount inc. -/
theorem neg_select_concurrent_close_uaf_refuted_in_lean :
    runTraceInv negSelectConcurrentCloseUaf
      ["select1_borrow_and_enter", "concurrent_close_release"] = some false :=
  rfl

/-- Official red-team witness: `negGchtRehashVsCursor` violates GCHT RW-lock
    exclusion in 2 steps when rehash starts while a cursor is pinned. -/
theorem neg_gcht_rehash_vs_cursor_refuted_in_lean :
    runTraceInv negGchtRehashVsCursor
      ["gcht_cursor_pin", "gcht_start_rehash"] = some false :=
  rfl

/-- Official red-team witness: `negModulesUnlockedLoss` loses a concurrent module
    registration in 4 steps when CAS check is dropped. -/
theorem neg_modules_unlocked_loss_refuted_in_lean :
    runTraceInv negModulesUnlockedLoss
      ["mod_reg1_load", "mod_reg2_load", "mod_reg1_cas", "mod_reg2_cas"] = some false :=
  rfl

/-- All 12 pure-scalar modern-design observer/capacity/custody/emission POO Quint specs
    satisfy `invAll` at `init`. -/
theorem modern_observer_custody_specs_init_inv_ok :
    runTraceInv bindingObserverReentrySpec [] = some true ∧
    runTraceInv bootstrapStartupCapacitySpec [] = some true ∧
    runTraceInv cohortAdmissionSpec [] = some true ∧
    runTraceInv catcherSettlementSpec [] = some true ∧
    runTraceInv collectorTicketIngressSpec [] = some true ∧
    runTraceInv frameCursorRootsSpec [] = some true ∧
    runTraceInv dedicatedCopyLeasesSpec [] = some true ∧
    runTraceInv dispatchJointCustodySpec [] = some true ∧
    runTraceInv emissionViewStorageSpec [] = some true ∧
    runTraceInv hostAdmissionPlatformLeasesSpec [] = some true ∧
    runTraceInv lazySplitNodePoolSpec [] = some true ∧
    runTraceInv nrInflightAnchorSpec [] = some true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Modern-design red-team witness: `negBorStaleEpochReentry` latches stale reentry in 2 steps. -/
theorem neg_bor_stale_epoch_reentry_refuted_in_lean :
    runTraceInv negBorStaleEpochReentry ["advance_epoch", "observer_reenter"] = some false :=
  rfl

/-- Modern-design red-team witness: `negCohortBudgetOverflow` overflows budget in 2 steps. -/
theorem neg_cohort_budget_overflow_refuted_in_lean :
    runTraceInv negCohortBudgetOverflow ["p1_admit", "p2_admit_batch"] = some false :=
  rfl

/-- Modern-design red-team witness: `negCatcherPrematureRetire` retires before grace in 1 step. -/
theorem neg_catcher_premature_retire_refuted_in_lean :
    runTraceInv negCatcherPrematureRetire ["retire_descriptor"] = some false :=
  rfl

/-- Modern-design red-team witness: `negDclSkipLeaseCas` allows dual lease ownership in 4 steps. -/
theorem neg_dcl_skip_lease_cas_refuted_in_lean :
    runTraceInv negDclSkipLeaseCas ["w1_check", "w2_check", "w1_claim", "w2_claim"] = some false :=
  rfl

/-- Modern-design red-team witness: `negHaplStaleCompiledWrite` writes with stale GC cursor in 2 steps. -/
theorem neg_hapl_stale_compiled_write_refuted_in_lean :
    runTraceInv negHaplStaleCompiledWrite ["trigger_gc", "compiled_write"] = some false :=
  rfl

/-- Modern-design red-team witness: `negNriaPopAfterRetire` pops a node after anchor retirement in 4 steps. -/
theorem neg_nria_pop_after_retire_refuted_in_lean :
    runTraceInv negNriaPopAfterRetire
      ["prepare_escrow", "seal_escrow", "retire_anchor", "pop_node"] = some false :=
  rfl

/-- All 7 pure-scalar modern-design drain/escrow/will-cut POO Quint specs satisfy `invAll` at `init`. -/
theorem modern_drain_escrow_specs_init_inv_ok :
    runTraceInv concurrentTablesQueuesSpec [] = some true ∧
    runTraceInv delayedLedgerSpec [] = some true ∧
    runTraceInv escrowCriticalTailSpec [] = some true ∧
    runTraceInv exitDomainDrainSpec [] = some true ∧
    runTraceInv ffiDrainScrubSpec [] = some true ∧
    runTraceInv weakAdmissionCoverageSpec [] = some true ∧
    runTraceInv willCutDrainSpec [] = some true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Modern-design red-team witness: `negDlAcceptBeforeWeak` accepts before weak phase in 1 step. -/
theorem neg_dl_accept_before_weak_refuted_in_lean :
    runTraceInv negDlAcceptBeforeWeak ["accept_delayed"] = some false :=
  rfl

/-- Modern-design red-team witness: `negFfiUnscrubbedF64AtGc` enters GC safepoint with live raw F64 in 2 steps. -/
theorem neg_ffi_unscrubbed_f64_at_gc_refuted_in_lean :
    runTraceInv negFfiUnscrubbedF64AtGc ["w1_enter_ffi", "gc_enter_safepoint"] = some false :=
  rfl

/-- Modern-design red-team witness: `negWcdDecideBeforeCut` splits worker A/B cut unanimity in 4 steps. -/
theorem neg_wcd_decide_before_cut_refuted_in_lean :
    runTraceInv negWcdDecideBeforeCut
      ["worker_a_decide", "mark_strong", "classify_cut", "worker_b_decide"] = some false :=
  rfl

/-- Modern-design red-team witness: `negEddDrainWhileUnknown` finishes callback drain while unknown active in 1 step. -/
theorem neg_edd_drain_while_unknown_refuted_in_lean :
    runTraceInv negEddDrainWhileUnknown ["finish_callback_drain"] = some false :=
  rfl

end Gambit.Common.PooQuintKernelWitnesses
