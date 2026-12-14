import PooQuintEvalBridge
import PooQuintCommonAbandonLockOrder
import PooQuintCommonInterruptDelivery
import PooQuintOfficialTimeTtySched
import PooQuintOfficialIoAndCte
import PooQuintOfficialSyncAndPort
import PooQuintOfficialForkLifecycle
import PooQuintOfficialWillCleanup
import PooQuintOfficialCacheAndReap
import PooQuintOfficialMemAndSymkey
import PooQuintOfficialProcessorDeq
import PooQuintOfficialLifecycleShared
import PooQuintModernDomainSpecs
import PooQuintModernObserverCapacity
import PooQuintModernCatcherCursor
import PooQuintModernCustodyEmission
import PooQuintModernHostSplitAnchor
import PooQuintModernTablesLedgerEscrow
import PooQuintModernDrainFfiWill
import PooQuintModernParkerPacing
import PooQuintModernIoReactor
import PooQuintModernBridgeUnload
import PooQuintModernTlsSfunAlloc
import PooQuintModernFrameResize
import PooQuintModernContMultishot
import PooQuintModernSealGraceNursery

/-!
  Lean 4 Kernel-Checked Initial-State & Red-Team Refutation Witnesses for POO Quint Specs.

  Evaluates the shared Quint Core AST (`PooQuintEvalBridge.runTraceInv`) directly inside
  the Lean 4 kernel (`rfl`, zero `native_decide`, zero `sorryAx`) across all three tiers
  (`common`, `official-gambit`, `modern-design`), demonstrating end-to-end executable
  semantic agreement between the Lean AST and Quint TLC/Apalache.
-/

namespace Gambit.Common.PooQuintKernelWitnesses

open Gambit.Common.PooQuintEvalBridge
open Gambit.Common.PooQuintCommonAbandonLockOrder
open Gambit.Common.PooQuintCommonInterruptDelivery
open Gambit.Common.PooQuintOfficialTimeTtySched
open Gambit.Common.PooQuintOfficialIoAndCte
open Gambit.Common.PooQuintOfficialSyncAndPort
open Gambit.Common.PooQuintOfficialForkLifecycle
open Gambit.Common.PooQuintOfficialWillCleanup
open Gambit.Common.PooQuintOfficialCacheAndReap
open Gambit.Common.PooQuintOfficialMemAndSymkey
open Gambit.Common.PooQuintOfficialProcessorDeq
open Gambit.Common.PooQuintOfficialLifecycleShared
open Gambit.Common.PooQuintModernDomainSpecs
open Gambit.Common.PooQuintModernObserverCapacity
open Gambit.Common.PooQuintModernCatcherCursor
open Gambit.Common.PooQuintModernCustodyEmission
open Gambit.Common.PooQuintModernHostSplitAnchor
open Gambit.Common.PooQuintModernTablesLedgerEscrow
open Gambit.Common.PooQuintModernDrainFfiWill
open Gambit.Common.PooQuintModernParkerPacing
open Gambit.Common.PooQuintModernIoReactor
open Gambit.Common.PooQuintModernBridgeUnload
open Gambit.Common.PooQuintModernTlsSfunAlloc
open Gambit.Common.PooQuintModernFrameResize
open Gambit.Common.PooQuintModernContMultishot
open Gambit.Common.PooQuintModernSealGraceNursery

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

/-- All 8 modern-design parker/pacing/reactor/bridge/unload/tls/sfun/ticket POO Quint specs
    satisfy `invAll` at `init`. -/
theorem modern_parker_reactor_bridge_specs_init_inv_ok :
    runTraceInv dekkerParkerSpec [] = some true ∧
    runTraceInv gcPacingRefcSpec [] = some true ∧
    runTraceInv eventedIoReactorSpec [] = some true ∧
    runTraceInv converterOwnerBridgeSpec [] = some true ∧
    runTraceInv globalUnloadModuleHandleSpec [] = some true ∧
    runTraceInv runtimeTlsImageSpec [] = some true ∧
    runTraceInv sfunAdmissionLeasesSpec [] = some true ∧
    runTraceInv allocationTicketCaptureSpec [] = some true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Modern-design red-team witness: `negDpMissingDekkerFence` hits lost wakeup in 4 steps. -/
theorem neg_dp_missing_dekker_fence_refuted_in_lean :
    runTraceInv negDpMissingDekkerFence
      ["prod_store_work", "prod_check_and_wake", "parker_set_intent", "parker_recheck_sleep"] = some false :=
  rfl

/-- Modern-design red-team witness: `negGprFreeWhileReaderAlive` triggers RefC UAF in 4 steps. -/
theorem neg_gpr_free_while_reader_alive_refuted_in_lean :
    runTraceInv negGprFreeWhileReaderAlive
      ["safe_share_immutable_binary", "safe_reader_begin", "safe_owner_drop_ref", "safe_owner_drop_ref"] = some false :=
  rfl

/-- Modern-design red-team witness: `negIorUnparkWithoutEpochReload` returns active with stale epoch in 3 steps. -/
theorem neg_ior_unpark_without_epoch_reload_refuted_in_lean :
    runTraceInv negIorUnparkWithoutEpochReload
      ["safe_acquire_fd_and_park", "safe_peer_run_stw_gc_while_parked", "safe_reactor_wake_and_unpark"] = some false :=
  rfl

/-- Modern-design red-team witness: `negIorAtomicBoxMissingBarrier` trips missed card barrier at STW GC in 3 steps. -/
theorem neg_ior_atomic_box_missing_barrier_refuted_in_lean :
    runTraceInv negIorAtomicBoxMissingBarrier
      ["safe_srfi230_atomic_box_set_young", "safe_acquire_fd_and_park", "safe_peer_run_stw_gc_while_parked"] = some false :=
  rfl

/-- Modern-design red-team witness: `negCbSignWithLiveBorrower` signs final use while borrower alive in 2 steps. -/
theorem neg_cb_sign_with_live_borrower_refuted_in_lean :
    runTraceInv negCbSignWithLiveBorrower ["add_borrower", "sign_final_use"] = some false :=
  rfl

/-- Modern-design red-team witness: `negGuHandleAfterUnloadReq` acquires handle after unload completes in 4 steps. -/
theorem neg_gu_handle_after_unload_req_refuted_in_lean :
    runTraceInv negGuHandleAfterUnloadReq
      ["request_unload", "h1_begin", "finish_unload", "h1_acquire"] = some false :=
  rfl

/-- Modern-design red-team witness: `negRtFinalizeUndrained` finalizes while late TSD pending in 3 steps. -/
theorem neg_rt_finalize_undrained_refuted_in_lean :
    runTraceInv negRtFinalizeUndrained
      ["publish_runtime", "begin_global_close", "derive_late_tsd", "finish_finalizer"] = some false :=
  rfl

/-- Modern-design red-team witness: `negAtPrivateFreeWhileUnknown` frees an already-committed ticket in 4 steps. -/
theorem neg_at_private_free_while_unknown_refuted_in_lean :
    runTraceInv negAtPrivateFreeWhileUnknown
      ["issue_ticket", "capture_return", "outcome_becomes_unknown_committed", "private_free_attempt"] = some false :=
  rfl

/-- All 7 modern-design frame/resize/cont/multishot/seal/grace/nursery POO Quint specs
    satisfy `invAll` at `init`. -/
theorem modern_frame_seal_nursery_specs_init_inv_ok :
    runTraceInv frameActivationCommitSpec [] = some true ∧
    runTraceInv vmRegistryResizeSpec [] = some true ∧
    runTraceInv continuationRestoreGuardsSpec [] = some true ∧
    runTraceInv multishotFreezeCapSpec [] = some true ∧
    runTraceInv chainSealDerivationSpec [] = some true ∧
    runTraceInv rcStorageGraceSpec [] = some true ∧
    runTraceInv generationalNurserySpec [] = some true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Modern-design red-team witness: `negFcGcRace` enters GC while runtime gate active in 2 steps. -/
theorem neg_fc_gc_race_refuted_in_lean :
    runTraceInv negFcGcRace ["enter_runtime", "enter_gc"] = some false :=
  rfl

/-- Modern-design red-team witness: `negVmrRefundBeforeJoinQuiescence` refunds before worker join in 4 steps. -/
theorem neg_vmr_refund_before_join_quiescence_refuted_in_lean :
    runTraceInv negVmrRefundBeforeJoinQuiescence
      ["reserve_grow", "create_one_worker", "creation_failed_rollback", "refund_capacity"] = some false :=
  rfl

/-- Modern-design red-team witness: `negCrRestoreMutateFrozen` mutates frozen continuation in 2 steps. -/
theorem neg_cr_restore_mutate_frozen_refuted_in_lean :
    runTraceInv negCrRestoreMutateFrozen ["freeze_normal", "try_mutate"] = some false :=
  rfl

/-- Modern-design red-team witness: `negMfCapabilityEscapesRegion` exits region with live cap in 3 steps. -/
theorem neg_mf_capability_escapes_region_refuted_in_lean :
    runTraceInv negMfCapabilityEscapesRegion
      ["enter_region", "mint_capability", "exit_region"] = some false :=
  rfl

/-- Modern-design red-team witness: `negCsRetagBeforeTerminal` retags root before seal in 3 steps. -/
theorem neg_cs_retag_before_terminal_refuted_in_lean :
    runTraceInv negCsRetagBeforeTerminal ["do_reserve", "do_init_copy", "do_retag_root"] = some false :=
  rfl

/-- Modern-design red-team witness: `negRcUnlinkActiveLookup` unlinks node with active lookup in 4 steps. -/
theorem neg_rc_unlink_active_lookup_refuted_in_lean :
    runTraceInv negRcUnlinkActiveLookup
      ["enter_lookup", "close_admission", "confirm_drain", "unlink_node"] = some false :=
  rfl

/-- Modern-design red-team witness: `negGnSweepAfterAbort` sweeps transitive child after abort in 3 steps. -/
theorem neg_gn_sweep_after_abort_refuted_in_lean :
    runTraceInv negGnSweepAfterAbort
      ["local_gc_begin", "local_gc_drain_overflow_abort", "local_gc_sweep"] = some false :=
  rfl

end Gambit.Common.PooQuintKernelWitnesses
