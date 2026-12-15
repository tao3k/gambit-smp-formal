import LeanPoo.Quint.Emit
import LeanPoo.Quint.Loader
import LeanPoo.Quint.Runner
import PooQuintTraits
import PooQuintTrackSpecs
import PooQuintCommonSmpAndSched
import PooQuintCommonPromiseMultiChild
import PooQuintCommonAbandonLockOrder
import PooQuintCommonInterruptDelivery
import PooQuintOfficialDomainSpecs
import PooQuintOfficialTimeTtySched
import PooQuintOfficialIoAndCte
import PooQuintOfficialSyncAndPort
import PooQuintOfficialForkLifecycle
import PooQuintOfficialWillCleanup
import PooQuintOfficialCacheAndReap
import PooQuintOfficialMemAndSymkey
import PooQuintOfficialProcessorDeq
import PooQuintOfficialLifecycleShared
import PooQuintModernCacheOwnerSpecs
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
import PooQuintModernGeneratorsFutures
import PooQuintModernFiberNursery
import PooQuintModernLxrImmix
import PooQuintModernSrfi230
import PooQuintModernDynamicDomains
import PooQuintModernEffectHandlers
import PooQuintModernConcurrentMajor
import PooQuintLoadedExtensions
import PooQuintLoadedExtensionsRuntime
import PooQuintLoadedExtensionsCore
import QuintLoadedMixins
import QuintMemoryExtensions
import QuintSystemsExtensions

/-!
  Deterministic Lazy LeanPoo POO Quint Emitter, Zero-Drift Verifier, and
  Bounded Cached Model-Checking Driver (`gambit-quint-emit`).

  Delegates directly to `LeanPoo.Quint.runLazyCli` (`Thunk`-lazy emission and
  mtime-preserving writes) and `LeanPoo.Quint.runVerifyCli` (content-addressed
  `LeanPoo.Functional.ConstructionCache` + host-bounded multi-port Apalache
  server pool + `IO.asTask` parallel sharding):

    lake exe gambit-quint-emit --write . [--only <substr>]
    lake exe gambit-quint-emit --check . [--only <substr>]
    lake exe gambit-quint-emit --list [--only <substr>]
    lake exe gambit-quint-emit --verify [--tlc|--apalache|--mutants|--all] [--only <substr>] [--workers N] [--no-cache] [--root .]
-/

open LeanPoo.Quint
open Gambit.Common.PooQuintTraits
open Gambit.Common.PooQuintTrackSpecs
open Gambit.Common.PooQuintCommonSmpAndSched
open Gambit.Common.PooQuintCommonPromiseMultiChild
open Gambit.Common.PooQuintCommonAbandonLockOrder
open Gambit.Common.PooQuintCommonInterruptDelivery
open Gambit.Common.PooQuintOfficialDomainSpecs
open Gambit.Common.PooQuintOfficialTimeTtySched
open Gambit.Common.PooQuintOfficialIoAndCte
open Gambit.Common.PooQuintOfficialSyncAndPort
open Gambit.Common.PooQuintOfficialForkLifecycle
open Gambit.Common.PooQuintOfficialWillCleanup
open Gambit.Common.PooQuintOfficialCacheAndReap
open Gambit.Common.PooQuintOfficialMemAndSymkey
open Gambit.Common.PooQuintOfficialProcessorDeq
open Gambit.Common.PooQuintOfficialLifecycleShared
open Gambit.Common.PooQuintModernCacheOwnerSpecs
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
open Gambit.Common.PooQuintModernGeneratorsFutures
open Gambit.Common.PooQuintModernFiberNursery
open Gambit.Common.PooQuintModernLxrImmix
open Gambit.Common.PooQuintModernSrfi230
open Gambit.Common.PooQuintModernDynamicDomains
open Gambit.Common.PooQuintModernEffectHandlers
open Gambit.Common.PooQuintModernConcurrentMajor
open Gambit.Common.PooQuintLoadedExtensions
open Gambit.Common.PooQuintLoadedExtensionsRuntime
open Gambit.Common.PooQuintLoadedExtensionsCore
open Gambit.Common.QuintLoadedMixins
open Gambit.Common.QuintMemoryExtensions
open Gambit.Common.QuintSystemsExtensions

private def mkTarget {State Effect : Type} (relPath moduleName : String)
    (maxSteps : Nat) (mkProj : Unit → BoundedQuintProjection State Effect)
    (deltaBase : Option String := none) :
    LazyVerifyTarget :=
  { relPath := relPath
    moduleName := moduleName
    maxSteps := maxSteps
    artifact := Thunk.mk fun _ => (mkProj ()).toArtifact relPath deltaBase }

private def verifyTargets : List LazyVerifyTarget :=
  [ -- Common track (7/7 = 100% POO-QNT)
    mkTarget "common/quint/ownership_publication_contracts.qnt"
      "ownership_publication_contracts" 10 (fun _ => lifecycleProjection),
    mkTarget "common/quint/safepoint_context_boundary_contracts.qnt"
      "safepoint_context_boundary_contracts" 10 (fun _ => boundaryProjection),
    mkTarget "common/quint/smp_foundation_contract.qnt"
      "smp_foundation_contract" 10 (fun _ => smpFoundationProjection),
    mkTarget "common/quint/scheduler_publication_contracts.qnt"
      "scheduler_publication_contracts" 12 (fun _ => schedulerPublicationProjection),
    mkTarget "common/quint/promise_multi_child_contracts.qnt"
      "promise_multi_child_contracts" 10 (fun _ => promiseMultiChildProjection),
    mkTarget "common/quint/thread_abandonment_lock_order.qnt"
      "thread_abandonment_lock_order" 10 (fun _ => threadAbandonmentProjection),
    mkTarget "common/quint/interrupt_delivery_contracts.qnt"
      "interrupt_delivery_contracts" 12 (fun _ => interruptDeliveryProjection),
    -- Official Gambit track (20/20 = 100% POO-QNT)
    mkTarget "official-gambit/quint/official_runtime_trait_contracts.qnt"
      "official_runtime_trait_contracts" 10 (fun _ => officialTrackProjection),
    mkTarget "official-gambit/quint/os_db_leaf_mutex_and_device_cleanup.qnt"
      "os_db_leaf_mutex_and_device_cleanup" 10 (fun _ => osDbDeviceCleanupProjection),
    mkTarget "official-gambit/quint/foreign_tls_fork_safety_interleaving.qnt"
      "foreign_tls_fork_safety_interleaving" 10 (fun _ => foreignTlsForkSafetyProjection),
    mkTarget "official-gambit/quint/os_time_and_cwd_interleaving.qnt"
      "os_time_and_cwd_interleaving" 10 (fun _ => osTimeAndCwdProjection),
    mkTarget "official-gambit/quint/tty_mode_stack_and_signals_interleaving.qnt"
      "tty_mode_stack_and_signals_interleaving" 10 (fun _ => ttyModeStackAndSignalsProjection),
    mkTarget "official-gambit/quint/scheduler_stack_poll_interleaving.qnt"
      "scheduler_stack_poll_interleaving" 12 (fun _ => schedulerStackPollProjection),
    mkTarget "official-gambit/quint/device_condvar_btq_deq_interleaving.qnt"
      "device_condvar_btq_deq_interleaving" 10 (fun _ => deviceCondvarBtqDeqProjection),
    mkTarget "official-gambit/quint/tls_want_op_and_err_buf_interleaving.qnt"
      "tls_want_op_and_err_buf_interleaving" 10 (fun _ => tlsWantOpAndErrBufProjection),
    mkTarget "official-gambit/quint/cte_cas_trace_and_module_config_interleaving.qnt"
      "cte_cas_trace_and_module_config_interleaving" 10 (fun _ => cteCasTraceModuleConfigProjection),
    mkTarget "official-gambit/quint/tree_barrier_and_pstate_sync_lifecycle.qnt"
      "tree_barrier_and_pstate_sync_lifecycle" 10 (fun _ => treeBarrierSyncProjection),
    mkTarget "official-gambit/quint/device_port_seek_and_close_interleaving.qnt"
      "device_port_seek_and_close_interleaving" 10 (fun _ => devicePortSeekCloseProjection),
    mkTarget "official-gambit/quint/fork_reap_promise_will_exit_interleaving.qnt"
      "fork_reap_promise_will_exit_interleaving" 10 (fun _ => forkReapPromiseWillExitProjection),
    mkTarget "official-gambit/quint/will_cleanup_and_user_intr_contracts.qnt"
      "will_cleanup_and_user_intr_contracts" 10 (fun _ => willCleanupUserIntrProjection),
    mkTarget "official-gambit/quint/cache_handler_and_os_db_contracts.qnt"
      "cache_handler_and_os_db_contracts" 10 (fun _ => cacheHandlerOsDbProjection),
    mkTarget "official-gambit/quint/process_reap_and_multivm_gc_contracts.qnt"
      "process_reap_and_multivm_gc_contracts" 10 (fun _ => processReapMultiVmGcProjection),
    mkTarget "official-gambit/quint/perm_alloc_and_still_rc_contracts.qnt"
      "perm_alloc_and_still_rc_contracts" 10 (fun _ => permAllocStillRcProjection),
    mkTarget "official-gambit/quint/symkey_intern_and_snapshot_contracts.qnt"
      "symkey_intern_and_snapshot_contracts" 10 (fun _ => symkeyInternSnapshotProjection),
    mkTarget "official-gambit/quint/processor_deq_and_start_on_interleaving.qnt"
      "processor_deq_and_start_on_interleaving" 5 (fun _ => processorDeqStartOnProjection),
    mkTarget "official-gambit/quint/lifecycle_memory_io_contracts.qnt"
      "lifecycle_memory_io_contracts" 10 (fun _ => lifecycleMemoryIoProjection),
    mkTarget "official-gambit/quint/shared_runtime_structures.qnt"
      "shared_runtime_structures" 12 (fun _ => sharedRuntimeStructuresProjection),
    -- Modern Design track (49/49 = 100% POO-QNT)
    mkTarget "modern-design/quint/modern_runtime_trait_contracts.qnt"
      "modern_runtime_trait_contracts" 10 (fun _ => modernTrackProjection),
    mkTarget "modern-design/cache-ready-publication/quint/cache_ready_publication_interleaving.qnt"
      "cache_ready_publication_interleaving" 10 (fun _ => cacheReadyPublicationProjection),
    mkTarget "modern-design/atomic-owner-outcomes/quint/atomic_owner_claim_interleaving.qnt"
      "atomic_owner_claim_interleaving" 10 (fun _ => atomicOwnerClaimProjection),
    mkTarget "modern-design/asymmetric-gc-handshake/quint/asymmetric_handshake_interleaving.qnt"
      "asymmetric_handshake_interleaving" 8 (fun _ => asymmetricHandshakeProjection),
    mkTarget "modern-design/binding-read-activation/quint/binding_activation_interleaving.qnt"
      "binding_activation_interleaving" 8 (fun _ => bindingActivationProjection),
    mkTarget "modern-design/callback-producer-and-carry/quint/callback_producer_carry_interleaving.qnt"
      "callback_producer_carry_interleaving" 10 (fun _ => callbackProducerCarryProjection),
    mkTarget "modern-design/control-word-lifecycle/quint/control_word_lifecycle_interleaving.qnt"
      "control_word_lifecycle_interleaving" 10 (fun _ => controlWordLifecycleProjection),
    mkTarget "modern-design/binding-observer-and-reentry/quint/binding_observer_reentry_interleaving.qnt"
      "binding_observer_reentry_interleaving" 10 (fun _ => bindingObserverReentryProjection),
    mkTarget "modern-design/bootstrap-and-startup-capacity/quint/bootstrap_startup_capacity_interleaving.qnt"
      "bootstrap_startup_capacity_interleaving" 10 (fun _ => bootstrapStartupCapacityProjection),
    mkTarget "modern-design/capacity-charge-and-cohorts/quint/cohort_admission_interleaving.qnt"
      "cohort_admission_interleaving" 10 (fun _ => cohortAdmissionProjection),
    mkTarget "modern-design/catcher-settlement-and-escrow/quint/catcher_settlement_escrow_interleaving.qnt"
      "catcher_settlement_escrow_interleaving" 10 (fun _ => catcherSettlementProjection),
    mkTarget "modern-design/collector-ticket-and-cleanup-ingress/quint/collector_ticket_cleanup_ingress_interleaving.qnt"
      "collector_ticket_cleanup_ingress_interleaving" 10 (fun _ => collectorTicketIngressProjection),
    mkTarget "modern-design/frame-cursor-and-roots/quint/frame_cursor_roots_interleaving.qnt"
      "frame_cursor_roots_interleaving" 10 (fun _ => frameCursorRootsProjection),
    mkTarget "modern-design/dedicated-copy-and-default-leases/quint/dedicated_copy_leases_interleaving.qnt"
      "dedicated_copy_leases_interleaving" 10 (fun _ => dedicatedCopyLeasesProjection),
    mkTarget "modern-design/dispatch-joint-and-custody/quint/dispatch_joint_custody_interleaving.qnt"
      "dispatch_joint_custody_interleaving" 10 (fun _ => dispatchJointCustodyProjection),
    mkTarget "modern-design/emission-view-and-node-storage/quint/emission_view_storage_interleaving.qnt"
      "emission_view_storage_interleaving" 10 (fun _ => emissionViewStorageProjection),
    mkTarget "modern-design/host-admission-and-platform-leases/quint/host_admission_platform_leases_interleaving.qnt"
      "host_admission_platform_leases_interleaving" 10 (fun _ => hostAdmissionPlatformLeasesProjection),
    mkTarget "modern-design/lazy-split-and-node-pool/quint/lazy_split_node_pool_interleaving.qnt"
      "lazy_split_node_pool_interleaving" 10 (fun _ => lazySplitNodePoolProjection),
    mkTarget "modern-design/nr-inflight-and-anchor-retirement/quint/nr_inflight_anchor_interleaving.qnt"
      "nr_inflight_anchor_interleaving" 10 (fun _ => nrInflightAnchorProjection),
    mkTarget "modern-design/concurrent-tables-and-queues/quint/concurrent_tables_and_queues_contracts.qnt"
      "concurrent_tables_and_queues_contracts" 10 (fun _ => concurrentTablesQueuesProjection),
    mkTarget "modern-design/delayed-ledger-and-accounting/quint/delayed_ledger_interleaving.qnt"
      "delayed_ledger_interleaving" 10 (fun _ => delayedLedgerProjection),
    mkTarget "modern-design/escrow-critical-tail-and-copy-custody/quint/escrow_critical_tail_interleaving.qnt"
      "escrow_critical_tail_interleaving" 10 (fun _ => escrowCriticalTailProjection),
    mkTarget "modern-design/exit-domain-drain-and-emission/quint/exit_domain_drain_interleaving.qnt"
      "exit_domain_drain_interleaving" 10 (fun _ => exitDomainDrainProjection),
    mkTarget "modern-design/ffi-roots-and-oldgen-reclaim/quint/ffi_drain_and_scrub_interleaving.qnt"
      "ffi_drain_and_scrub_interleaving" 8 (fun _ => ffiDrainScrubProjection),
    mkTarget "modern-design/weak-admission-and-coverage/quint/weak_admission_coverage_interleaving.qnt"
      "weak_admission_coverage_interleaving" 10 (fun _ => weakAdmissionCoverageProjection),
    mkTarget "modern-design/will-cut-and-drain/quint/will_cut_drain_interleaving.qnt"
      "will_cut_drain_interleaving" 10 (fun _ => willCutDrainProjection),
    mkTarget "modern-design/heterogeneous-parker-and-affinity/quint/dekker_parker_interleaving.qnt"
      "dekker_parker_interleaving" 8 (fun _ => dekkerParkerProjection),
    mkTarget "modern-design/gc-pacing-and-refc/quint/gc_pacing_and_refc_contracts.qnt"
      "gc_pacing_and_refc_contracts" 8 (fun _ => gcPacingRefcProjection),
    mkTarget "modern-design/io-reactor/quint/evented_io_reactor_park_contracts.qnt"
      "evented_io_reactor_park_contracts" 8 (fun _ => eventedIoReactorProjection),
    mkTarget "modern-design/converter-owner-bridge-and-escape/quint/converter_owner_bridge_interleaving.qnt"
      "converter_owner_bridge_interleaving" 10 (fun _ => converterOwnerBridgeProjection),
    mkTarget "modern-design/global-unload-and-module-handles/quint/global_unload_module_handle_interleaving.qnt"
      "global_unload_module_handle_interleaving" 10 (fun _ => globalUnloadModuleHandleProjection),
    mkTarget "modern-design/runtime-tls-and-image-enrollment/quint/runtime_tls_image_interleaving.qnt"
      "runtime_tls_image_interleaving" 10 (fun _ => runtimeTlsImageProjection),
    mkTarget "modern-design/sfun-admission-and-section-leases/quint/sfun_admission_leases_interleaving.qnt"
      "sfun_admission_leases_interleaving" 10 (fun _ => sfunAdmissionLeasesProjection),
    mkTarget "modern-design/allocation-ticket-and-capture/quint/allocation_ticket_capture_interleaving.qnt"
      "allocation_ticket_capture_interleaving" 10 (fun _ => allocationTicketCaptureProjection),
    mkTarget "modern-design/frame-activation-and-commit/quint/frame_activation_commit_interleaving.qnt"
      "frame_activation_commit_interleaving" 10 (fun _ => frameActivationCommitProjection),
    mkTarget "modern-design/vm-registry-and-resize-transaction/quint/vm_registry_resize_interleaving.qnt"
      "vm_registry_resize_interleaving" 10 (fun _ => vmRegistryResizeProjection),
    mkTarget "modern-design/continuation-restore-and-guards/quint/continuation_restore_guards_interleaving.qnt"
      "continuation_restore_guards_interleaving" 10 (fun _ => continuationRestoreGuardsProjection),
    mkTarget "modern-design/multishot-replay-and-capabilities/quint/multishot_freeze_and_cap_interleaving.qnt"
      "multishot_freeze_and_cap_interleaving" 8 (fun _ => multishotFreezeCapProjection),
    mkTarget "modern-design/chain-seal-and-derivation/quint/chain_seal_derivation_interleaving.qnt"
      "chain_seal_derivation_interleaving" 10 (fun _ => chainSealDerivationProjection),
    mkTarget "modern-design/rc-storage-and-grace/quint/rc_storage_grace_interleaving.qnt"
      "rc_storage_grace_interleaving" 10 (fun _ => rcStorageGraceProjection),
    mkTarget "modern-design/generational-nursery/quint/generational_nursery_contracts.qnt"
      "generational_nursery_contracts" 10 (fun _ => generationalNurseryProjection),
    mkTarget "modern-design/generators-and-unwind/quint/generators_and_unwind_contracts.qnt"
      "generators_and_unwind_contracts" 10 (fun _ => generatorsAndUnwindProjection),
    mkTarget "modern-design/parallel-futures/quint/parallel_futures_contracts.qnt"
      "parallel_futures_contracts" 10 (fun _ => parallelFuturesProjection),
    mkTarget "modern-design/fiber-nurseries/quint/fiber_nursery_contracts.qnt"
      "fiber_nursery_contracts" 8 (fun _ => fiberNurseryProjection),
    mkTarget "modern-design/lxr-immix/quint/immix_evac_and_slab_contracts.qnt"
      "immix_evac_and_slab_contracts" 4 (fun _ => immixEvacAndSlabProjection)
      (some "immix_evac_and_slab_base"),
    mkTarget "modern-design/srfi-230/quint/srfi230_and_chase_lev_contracts.qnt"
      "srfi230_and_chase_lev_contracts" 6 (fun _ => srfi230AndChaseLevProjection)
      (some "srfi230_and_chase_lev_base"),
    mkTarget "modern-design/dynamic-domains/quint/dynamic_vm_domains_contracts.qnt"
      "dynamic_vm_domains_contracts" 6 (fun _ => dynamicVmDomainsProjection)
      (some "dynamic_vm_domains_base"),
    mkTarget "modern-design/effect-handlers/quint/effect_handlers_contracts.qnt"
      "effect_handlers_contracts" 8 (fun _ => effectHandlersProjection),
    mkTarget "modern-design/concurrent-major/quint/concurrent_major_satb_contracts.qnt"
      "concurrent_major_satb_contracts" 6 (fun _ => concurrentMajorSatbProjection)
      (some "concurrent_major_satb_base"),
    -- Zero-rewrite POO extensions inheriting existing on-disk .qnt via QntSpec.inheritFromFile
    { relPath := fiberChannelWaiterBitPooExtArtifact.relPath
      moduleName := "fiber_channel_waiter_bit_poo_ext"
      maxSteps := 10
      supportsTlc := false
      artifact := Thunk.mk fun _ => fiberChannelWaiterBitPooExtArtifact },
    { relPath := workStealingForkJoinPooExtArtifact.relPath
      moduleName := "parallel_workstealing_forkjoin_poo_ext"
      maxSteps := 10
      supportsTlc := false
      artifact := Thunk.mk fun _ => workStealingForkJoinPooExtArtifact },
    { relPath := vyukovMpmcChannelPooExtArtifact.relPath
      moduleName := "vyukov_mpmc_channel_poo_ext"
      maxSteps := 10
      supportsTlc := false
      artifact := Thunk.mk fun _ => vyukovMpmcChannelPooExtArtifact },
    { relPath := effectDirectScopedHandlerPooExtArtifact.relPath
      moduleName := "effect_direct_scoped_handler_poo_ext"
      maxSteps := 10
      supportsTlc := false
      artifact := Thunk.mk fun _ => effectDirectScopedHandlerPooExtArtifact },
    { relPath := fiberParkerCoalescingPooExtArtifact.relPath
      moduleName := "fiber_parker_inflight_wake_coalescing_poo_ext"
      maxSteps := 10
      supportsTlc := false
      artifact := Thunk.mk fun _ => fiberParkerCoalescingPooExtArtifact },
    { relPath := srfi226ScopedPromptPooExtArtifact.relPath
      moduleName := "srfi226_scoped_prompt_poo_ext"
      maxSteps := 10
      supportsTlc := false
      artifact := Thunk.mk fun _ => srfi226ScopedPromptPooExtArtifact },
    { relPath := srfi226OneshotInspectPooExtArtifact.relPath
      moduleName := "srfi226_oneshot_inspect_poo_ext"
      maxSteps := 10
      supportsTlc := false
      artifact := Thunk.mk fun _ => srfi226OneshotInspectPooExtArtifact },
    { relPath := effectZeroClosureGeneratorPooExtArtifact.relPath
      moduleName := "effect_zeroclosure_generator_poo_ext"
      maxSteps := 10
      supportsTlc := false
      artifact := Thunk.mk fun _ => effectZeroClosureGeneratorPooExtArtifact },
    { relPath := srfi226DirectPromptReturnPooExtArtifact.relPath
      moduleName := "srfi226_direct_prompt_return_poo_ext"
      maxSteps := 10
      supportsTlc := false
      artifact := Thunk.mk fun _ => srfi226DirectPromptReturnPooExtArtifact },
    { relPath := srfi226DirectScopedMarksPooExtArtifact.relPath
      moduleName := "srfi226_direct_scoped_marks_poo_ext"
      maxSteps := 10
      supportsTlc := false
      artifact := Thunk.mk fun _ => srfi226DirectScopedMarksPooExtArtifact },
    { relPath := srfi226ZeroCloneRebindPooExtArtifact.relPath
      moduleName := "srfi226_zero_clone_rebind_poo_ext"
      maxSteps := 10
      supportsTlc := false
      artifact := Thunk.mk fun _ => srfi226ZeroCloneRebindPooExtArtifact },
    { relPath := weakTableOverflowAndSerialPooExtArtifact.relPath
      moduleName := "weak_table_overflow_and_serial_poo_ext"
      maxSteps := 10
      supportsTlc := false
      artifact := Thunk.mk fun _ => weakTableOverflowAndSerialPooExtArtifact } ] ++
  (memoryLoadedExtensions ++ systemsLoadedExtensions).map fun ext =>
    { relPath := ext.relPath
      moduleName := ext.moduleName
      maxSteps := ext.maxSteps
      supportsTlc := false
      artifact := Thunk.mk fun _ => ext.artifact }

private def diskVerifiedExtensions : List LoadedExtensionEntry :=
  memoryLoadedExtensions ++ systemsLoadedExtensions

private def emitTargets : List LazyQntArtifact :=
  verifyTargets.map fun t =>
    { relPath := t.relPath, moduleName := t.moduleName, artifact := t.artifact }

private def directScanRoots : List String :=
  ["common/quint", "official-gambit/quint", "modern-design"]

private def findFlagVal (args : List String) (flag : String) : Option String :=
  match args with
  | k :: v :: rest => if k == flag then some v else findFlagVal (v :: rest) flag
  | _ => none

private def verifyLoadedExtensionDiskParity (rootDir : String)
    (exts : List LoadedExtensionEntry) : IO UInt32 := do
  let mut failures : Nat := 0
  let mut totalVars : Nat := 0
  let mut totalNegSteps : Nat := 0
  for ext in exts do
    let analysis ← LeanPoo.Quint.loadQuintFile rootDir ext.baseRelPath
    match analysis.modules.find? (fun m => m.name == ext.baseModuleName) with
    | none =>
        IO.eprintln s!"[EXT-PARITY-FAIL] {ext.relPath}: base module '{ext.baseModuleName}' not found in {ext.baseRelPath}"
        failures := failures + 1
    | some bm =>
        let missingVars := bm.vars.filter (fun v => !ext.baseVars.contains v)
        if !missingVars.isEmpty then
          IO.eprintln s!"[EXT-PARITY-FAIL] {ext.relPath}: unframed base vars in {ext.baseRelPath}::{ext.baseModuleName}: {missingVars}"
          failures := failures + 1
        if !bm.invariants.contains ext.baseInvName then
          IO.eprintln s!"[EXT-PARITY-FAIL] {ext.relPath}: base invariant '{ext.baseInvName}' not found in {ext.baseRelPath}::{ext.baseModuleName} (found: {bm.invariants})"
          failures := failures + 1
        totalVars := totalVars + bm.vars.length
        totalNegSteps := totalNegSteps + ext.stepNegActions.length
  if failures == 0 then
    IO.println s!"LOADED_EXTENSION_DISK_PARITY_OK extensions={exts.length} verified_base_vars={totalVars} live_step_neg_mutants={totalNegSteps}"
    pure 0
  else
    IO.eprintln s!"LOADED_EXTENSION_DISK_PARITY_FAIL failures={failures}"
    pure 1

private def runLoadedExtensionMutants (args : List String) : IO UInt32 := do
  let rootDir := (findFlagVal args "--root").getD "."
  let scanFilter? := findFlagVal args "--scan"
  let onlyFilter? := findFlagVal args "--only"
  let workers := (findFlagVal args "--workers").bind String.toNat? |>.getD 4
  let quiet := args.contains "--quiet"
  let noCache := args.contains "--no-cache"
  let matchingExts := diskVerifiedExtensions.filter fun ext =>
    let scanOk := match scanFilter? with
      | some sc => ext.relPath.startsWith sc || (ext.relPath.splitOn sc).length > 1
      | none => true
    let onlyOk := match onlyFilter? with
      | some o => (ext.relPath.splitOn o).length > 1 || (ext.moduleName.splitOn o).length > 1
      | none => true
    scanOk && onlyOk
  let mut jobs : Array QuintCheckJob := #[]
  for ext in matchingExts do
    for sn in ext.stepNegActions do
      jobs := jobs.push
        { label := s!"[EXT-NEG-SIM] {ext.relPath}::{ext.moduleName}::{sn}"
          specPath := ext.relPath
          backend := .sim 500
          mainModule? := some ext.moduleName
          stepAction? := some sn
          invariant := ext.baseInvName
          maxSteps? := some ext.maxSteps
          expect := .fail }
  if jobs.isEmpty then
    return 0
  let cfg : RunnerConfig := { rootDir := rootDir, workers := max 1 workers, useCache := !noCache }
  let t0 ← IO.monoMsNow
  let summary ← LeanPoo.Quint.runQuintJobs cfg jobs.toList
  let elapsed := (← IO.monoMsNow) - t0
  for o in summary.outcomes do
    if o.passed then
      if !quiet then
        let tag := if o.cached then "CACHE-HIT" else "PASS"
        IO.println s!"[{tag}] {o.label}"
    else
      IO.eprintln s!"[FAIL] {o.label}"
      if !o.detail.isEmpty then
        IO.eprintln o.detail
  IO.println s!"LOADED_EXTENSION_MUTANTS_SUMMARY total={summary.total} cached={summary.cached} executed={summary.executed} failed={summary.failed} timed_out={summary.timedOut} oom_killed={summary.oomKilled} peak_rss_mb={summary.peakRssMb} elapsed_ms={elapsed}"
  pure (if summary.failed == 0 then 0 else 1)

private def runLoadedCli (args : List String) : IO UInt32 := do
  let hasExplicit := args.any (fun a => a == "--scan" || a == "--file")
  let rcMain ←
    if hasExplicit then
      LeanPoo.Quint.runVerifyWithDirsCli [] [] args
    else
      let rootDir := (findFlagVal args "--root").getD "."
      let projected : Std.HashSet String :=
        (verifyTargets.filter (fun t => t.supportsTlc)).foldl (fun s t => s.insert t.relPath) {}
      let mut directFiles : Array String := #[]
      let mut seen : Std.HashSet String := {}
      for dir in directScanRoots do
        let found ← LeanPoo.Quint.discoverQuintPaths rootDir dir
        for p in found do
          if !projected.contains p && !seen.contains p then
            seen := seen.insert p
            directFiles := directFiles.push p
      let fileArgs := directFiles.toList.foldl (fun acc p => acc ++ ["--file", p]) []
      LeanPoo.Quint.runVerifyWithDirsCli [] [] (fileArgs ++ args)
  if rcMain != 0 then
    return rcMain
  if args.any (fun a => a == "--file") then
    return 0
  runLoadedExtensionMutants args

def main (args : List String) : IO UInt32 := do
  match args with
  | "--verify" :: rest =>
      LeanPoo.Quint.runVerifyCli verifyTargets rest
  | "--load" :: rest =>
      runLoadedCli rest
  | "--check" :: rootDir :: rest =>
      let rc ← LeanPoo.Quint.runLazyCli emitTargets ("--check" :: rootDir :: rest)
      if rc != 0 then return rc
      verifyLoadedExtensionDiskParity rootDir diskVerifiedExtensions
  | _ =>
      LeanPoo.Quint.runLazyCli emitTargets args
