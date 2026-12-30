import QuintLoadedMixins

/-!
  Zero-Rewrite Loaded-Quint Extensions Over Section 30 (Control/Continuations) &
  Section 40 (Concurrency/I/O/Nurseries/VM-Registry/Tables/Futures) On-Disk `.qnt` Specs.

  Inherits real on-disk `.qnt` domain contracts directly via `LeanPoo.Quint.Loader`
  (`QntSpec.inheritFromFile`) and composes reusable `QuintLoadedMixins` with
  disk-verified `baseVars` and live `[NEG-SIM]` `stepNeg_*` mutant execution.
-/

namespace Gambit.Common.QuintSystemsExtensions

open LeanPoo.Quint
open Gambit.Common.QuintLoadedMixins

@[inline] private def v (name : String) : QntExpr := .var name

/-! ## 1. Frontier Continuation & SATB Watermark (`frontier_continuation_smp.qnt`, 10 vars) -/

private def frontierContBaseVars : List String :=
  [ "contState", "oneShotClaims", "cowResumes", "frameShaded", "watermarkArmed",
    "gcPhase", "promptActive", "barrierBetween", "abortViolations", "satbMissedRoots" ]

def frontierContExtSpec : QntSpec :=
  buildLoadedExtension
    "frontier_continuation_smp_ext"
    "./frontier_continuation_smp"
    "frontier_continuation_smp"
    frontierContBaseVars
    [ addFaultAndRefutationMixin
        { name := "buggy_double_oneshot_claim",
          guards :=
            [ ((v "contState").get (.int 0)).eq (.int 1) ],
          updates :=
            [ ("oneShotClaims",
                (v "oneShotClaims").set (.int 0)
                  (((v "oneShotClaims").get (.int 0)).add (.int 1))) ] }
        "allInvariants"
        [ .call "claimOneShot" [.int 0, .int 0] ]
        "redTeamDoubleOneShotClaimKilledTest"
        (some "stepNeg_double_oneshot_claim"),
      addFaultAndRefutationMixin
        { name := "buggy_disarm_watermark_without_shading",
          guards :=
            [ (v "gcPhase").eq (.int 1),
              (v "watermarkArmed").get (.int 0),
              ((v "frameShaded").get (.int 0)).not ],
          updates :=
            [ ("watermarkArmed", (v "watermarkArmed").set (.int 0) (.bool false)) ] }
        "allInvariants"
        [ .call "startSatbMajor" [] ]
        "redTeamUnshadedWatermarkDisarmKilledTest"
        (some "stepNeg_disarm_watermark_without_shading"),
      addLifecycleRunMixin
        "safeSatbShadeAndOneShotClaimTest"
        [ .call "startSatbMajor" [],
          .call "gcShadeContinuation" [.int 0],
          .call "gcShadeContinuation" [.int 1],
          .call "claimOneShot" [.int 0, .int 0],
          .call "finishSatbMajor" [] ]
        "allInvariants"
        (some (((v "oneShotClaims").get (.int 0)).eq (.int 1))) ]

def frontierContExtEntry : LoadedExtensionEntry :=
  mkLoadedExtensionEntry
    "srfi-226/continuation-restore-and-guards/quint/frontier_continuation_smp_ext.qnt"
    "frontier_continuation_smp_ext"
    "srfi-226/continuation-restore-and-guards/quint/frontier_continuation_smp.qnt"
    "frontier_continuation_smp"
    "allInvariants"
    frontierContBaseVars
    ["stepNeg_double_oneshot_claim", "stepNeg_disarm_watermark_without_shading"]
    "common/lean/QuintSystemsExtensions.lean"
    frontierContExtSpec

/-! ## 2. SMP I/O Select & Close Custody (`smp_io_select_close_custody.qnt`, 26 vars) -/

private def smpIoSelectCloseBaseVars : List String :=
  [ "close_pending_mask", "close_in_progress", "select_active", "fd_state", "fd_epoch",
    "sel1_state", "sel1_dir", "sel1_fd_epoch", "sel1_aborted", "sel1_woke_closed",
    "sel2_state", "sel2_dir", "sel2_fd_epoch", "sel2_aborted", "sel2_woke_closed",
    "cls_state", "cls_dir", "drain_reborrows",
    "idle_proc_has_thread", "sched_error_pending", "primordial_notified",
    "ebadf_fault", "fd_reuse_aba_fault", "double_close_fault",
    "idle_sync_wait_crash", "livelock_reborrow_fault" ]

def smpIoSelectCloseExtSpec : QntSpec :=
  buildLoadedExtension
    "smp_io_select_close_custody_ext"
    "./smp_io_select_close_custody"
    "smp_io_select_close_custody"
    smpIoSelectCloseBaseVars
    [ addExtensionHelpers
        [ "action stepNeg_unsync_close = any { step, p0_legacy_unsync_close_mutant }",
          "action stepNeg_ungated_reborrow = any { step, p2_ungated_reborrow_mutant }" ],
      addLifecycleRunMixin
        "safeBorrowSelectExitCloseRecycleTest"
        [ .call "p1_borrow_fixed" [],
          .call "p1_enter_select" [],
          .call "p0_close_enter_fixed" [.int 3],
          .call "p1_exit_select" [],
          .call "p0_close_exec_fixed" [],
          .call "p0_close_exit" [],
          .call "kernel_recycle_closed_fd" [] ]
        "inv",
      QntSpec.addRuns
        [ { name := "redTeamUnsyncCloseWhileSelectedKilledTest",
            steps :=
              [ .call "p1_borrow_fixed" [],
                .call "p1_enter_select" [],
                .call "p0_legacy_unsync_close_mutant" [],
                .expect (QntExpr.not (v "inv")) ] } ] ]

def smpIoSelectCloseExtEntry : LoadedExtensionEntry :=
  mkLoadedExtensionEntry
    "smp-runtime/io-reactor/quint/smp_io_select_close_custody_ext.qnt"
    "smp_io_select_close_custody_ext"
    "smp-runtime/io-reactor/quint/smp_io_select_close_custody.qnt"
    "smp_io_select_close_custody"
    "inv"
    smpIoSelectCloseBaseVars
    ["stepNeg_unsync_close", "stepNeg_ungated_reborrow"]
    "common/lean/QuintSystemsExtensions.lean"
    smpIoSelectCloseExtSpec

/-! ## 3. Fiber I/O Split Refcount (`fiber_io_split_refcount.qnt`, 10 vars) -/

private def fiberIoSplitRefcountBaseVars : List String :=
  [ "refs", "rdClosed", "wrClosed", "rdPhase", "wrPhase",
    "fdClosed", "osFdOwner", "osCloseCount", "osShutMask", "staleOpHit" ]

def fiberIoSplitRefcountExtSpec : QntSpec :=
  buildLoadedExtension
    "fiber_io_split_refcount_ext"
    "./fiber_io_split_refcount"
    "fiber_io_split_refcount"
    fiberIoSplitRefcountBaseVars
    [ addFaultAndRefutationMixin
        { name := "buggy_premature_os_close_on_half_drop",
          guards :=
            [ (v "rdClosed").eq (.int 1),
              (v "wrClosed").eq (.int 0) ],
          updates :=
            [ ("fdClosed", .int 1),
              ("osCloseCount", (v "osCloseCount").add (.int 1)) ] }
        "allInv"
        [ .call "rdCloseCas" [] ]
        "redTeamPrematureOsCloseKilledTest"
        (some "stepNeg_premature_os_close"),
      addFaultAndRefutationMixin
        { name := "buggy_double_os_close",
          guards :=
            [ (v "osCloseCount").eq (.int 1) ],
          updates :=
            [ ("osCloseCount", (v "osCloseCount").add (.int 1)) ] }
        "allInv"
        [ .call "rdCloseCas" [],
          .call "rdShutdown" [],
          .call "rdDropRef" [],
          .call "wrCloseCas" [],
          .call "wrShutdown" [],
          .call "wrDropRef" [] ]
        "redTeamDoubleOsCloseKilledTest"
        (some "stepNeg_double_os_close"),
      addLifecycleRunMixin
        "safeSplitHalfCloseThenOsCloseTest"
        [ .call "rdCloseCas" [],
          .call "rdShutdown" [],
          .call "rdDropRef" [],
          .call "wrCloseCas" [],
          .call "wrShutdown" [],
          .call "wrDropRef" [] ]
        "allInv"
        (some ((v "osCloseCount").eq (.int 1))) ]

def fiberIoSplitRefcountExtEntry : LoadedExtensionEntry :=
  mkLoadedExtensionEntry
    "smp-runtime/io-reactor/quint/fiber_io_split_refcount_ext.qnt"
    "fiber_io_split_refcount_ext"
    "smp-runtime/io-reactor/quint/fiber_io_split_refcount.qnt"
    "fiber_io_split_refcount"
    "allInv"
    fiberIoSplitRefcountBaseVars
    ["stepNeg_premature_os_close", "stepNeg_double_os_close"]
    "common/lean/QuintSystemsExtensions.lean"
    fiberIoSplitRefcountExtSpec

/-! ## 4. Fiber Runtime Admit/Spawn/Shutdown (`fiber_rt_admit_spawn_shutdown_smp.qnt`, 12 vars) -/

private def fiberRtShutdownBaseVars : List String :=
  [ "rtClosed", "inFlightAdmits", "extSpawned", "completed", "shutdownPhase",
    "taskA", "taskB", "callerAReturned",
    "chunk0Installed", "chunk5Installed", "chunk0SlotCount", "chunk5SlotCount" ]

def fiberRtShutdownExtSpec : QntSpec :=
  buildLoadedExtension
    "fiber_rt_admit_spawn_shutdown_ext"
    "./fiber_rt_admit_spawn_shutdown_smp"
    "fiber_rt_admit_spawn_shutdown_smp"
    fiberRtShutdownBaseVars
    [ addFaultAndRefutationMixin
        { name := "buggy_admit_after_shutdown_drain",
          guards :=
            [ (v "shutdownPhase").ge (.int 2) ],
          updates :=
            [ ("inFlightAdmits", (v "inFlightAdmits").add (.int 1)) ] }
        "allInv"
        [ .call "shutdownCloseAdmission" [],
          .call "shutdownWaitAdmitsDrained" [] ]
        "redTeamAdmitAfterDrainKilledTest"
        (some "stepNeg_admit_after_shutdown_drain"),
      addFaultAndRefutationMixin
        { name := "buggy_stop_with_orphan_task",
          guards :=
            [ (v "extSpawned").gt (v "completed") ],
          updates :=
            [ ("shutdownPhase", .int 3) ] }
        "allInv"
        [ .call "taskAAdmit" [],
          .call "taskAEnqueueAndReleaseAdmit" [] ]
        "redTeamStopWithOrphanTaskKilledTest"
        (some "stepNeg_stop_with_orphan_task"),
      addLifecycleRunMixin
        "safeSpawnCompleteDrainShutdownTest"
        [ .call "taskAAdmit" [],
          .call "taskAEnqueueAndReleaseAdmit" [],
          .call "shutdownCloseAdmission" [],
          .call "shutdownWaitAdmitsDrained" [],
          .call "taskAComplete" [],
          .call "shutdownDrainTasksAndStop" [] ]
        "allInv"
        (some ((v "shutdownPhase").eq (.int 3))) ]

def fiberRtShutdownExtEntry : LoadedExtensionEntry :=
  mkLoadedExtensionEntry
    "srfi-226/fiber-nurseries/quint/fiber_rt_admit_spawn_shutdown_ext.qnt"
    "fiber_rt_admit_spawn_shutdown_ext"
    "srfi-226/fiber-nurseries/quint/fiber_rt_admit_spawn_shutdown_smp.qnt"
    "fiber_rt_admit_spawn_shutdown_smp"
    "allInv"
    fiberRtShutdownBaseVars
    ["stepNeg_admit_after_shutdown_drain", "stepNeg_stop_with_orphan_task"]
    "common/lean/QuintSystemsExtensions.lean"
    fiberRtShutdownExtSpec

/-! ## 5. VM Registry Resize Transaction (`vm_resize_transaction.qnt`) -/

private def vmResizeTxBaseVars : List String := ["s"]

def vmResizeTxExtSpec : QntSpec :=
  buildLoadedExtension
    "vm_resize_transaction_ext"
    "./vm_resize_transaction"
    "vm_resize_transaction"
    vmResizeTxBaseVars
    [ addExtensionHelpers
        [ "action stepNeg_early_publish = any { step, earlyPublish }",
          "action stepNeg_drop_request_root = any { step, dropRequestRoot }" ],
      addLifecycleRunMixin
        "safeResizeRequestAllocationFailureTest"
        [ .call "request" [],
          .call "allocationFailure" [] ]
        "invSafe",
      QntSpec.addRuns
        [ { name := "redTeamEarlyPublishKilledTest",
            steps :=
              [ .call "earlyPublish" [],
                .expect (QntExpr.not (v "invSafe")) ] },
          { name := "redTeamDropRequestRootKilledTest",
            steps :=
              [ .call "dropRequestRoot" [],
                .expect (QntExpr.not (v "invSafe")) ] } ] ]

def vmResizeTxExtEntry : LoadedExtensionEntry :=
  mkLoadedExtensionEntry
    "smp-runtime/vm-registry-and-resize-transaction/quint/vm_resize_transaction_ext.qnt"
    "vm_resize_transaction_ext"
    "smp-runtime/vm-registry-and-resize-transaction/quint/vm_resize_transaction.qnt"
    "vm_resize_transaction"
    "invSafe"
    vmResizeTxBaseVars
    ["stepNeg_early_publish", "stepNeg_drop_request_root"]
    "common/lean/QuintSystemsExtensions.lean"
    vmResizeTxExtSpec

/-! ## 6. Concurrency Substrate Architecture (`advantage_architecture.qnt`) -/

private def advantageArchBaseVars : List String := ["s"]

def advantageArchExtSpec : QntSpec :=
  buildLoadedExtension
    "advantage_architecture_ext"
    "./advantage_architecture"
    "advantage_architecture"
    advantageArchBaseVars
    [ addFaultAndRefutationMixin
        { name := "buggy_unremembered_mature_to_young_store",
          guards :=
            [ QntExpr.field (v "s") "mature",
              (QntExpr.field (v "s") "remembered").not,
              (QntExpr.field (v "s") "reserved").not ],
          updates :=
            [ ("s", QntExpr.recordWith (v "s") [("edge", .bool true)]) ] }
        "invSafe"
        [ .call "materializeRoots" [],
          .call "capture" [],
          .call "matureFrame" [] ]
        "redTeamUnrememberedStoreKilledTest"
        (some "stepNeg_unremembered_mature_to_young_store"),
      addFaultAndRefutationMixin
        { name := "buggy_resume_before_gc_epoch_reload",
          guards :=
            [ QntExpr.field (v "s") "roots",
              (QntExpr.field (v "s") "gc").not ],
          updates :=
            [ ("s", QntExpr.recordWith (v "s")
                [("epoch", (QntExpr.field (v "s") "epoch").add (.int 1)),
                 ("running", .bool true)]) ] }
        "invSafe"
        [ .call "materializeRoots" [],
          .call "capture" [] ]
        "redTeamResumeBeforeReloadKilledTest"
        (some "stepNeg_resume_before_gc_epoch_reload"),
      addLifecycleRunMixin
        "safeRememberedWriteCollectReloadResumeTest"
        [ .call "materializeRoots" [],
          .call "capture" [],
          .call "matureFrame" [],
          .call "reserveBarrier" [],
          .call "storeYoung" [],
          .call "closeMembership" [],
          .call "freeze" [.int 0],
          .call "freeze" [.int 1],
          .call "beginMinor" [],
          .call "scan" [],
          .call "scan" [],
          .call "finishMinor" [],
          .call "reload" [],
          .call "resume" [] ]
        "invSafe"
        (some (QntExpr.field (v "s") "running")) ]

def advantageArchExtEntry : LoadedExtensionEntry :=
  mkLoadedExtensionEntry
    "smp-runtime/concurrency-substrate/quint/advantage_architecture_ext.qnt"
    "advantage_architecture_ext"
    "smp-runtime/concurrency-substrate/quint/advantage_architecture.qnt"
    "advantage_architecture"
    "invSafe"
    advantageArchBaseVars
    ["stepNeg_unremembered_mature_to_young_store", "stepNeg_resume_before_gc_epoch_reload"]
    "common/lean/QuintSystemsExtensions.lean"
    advantageArchExtSpec

/-! ## 7. Concurrent LFQ, Work-Stealing Deque & Table (`concurrent_lfq_wsdeque_table_smp.qnt`, 24 vars) -/

private def concurrentLfqWsTableBaseVars : List String :=
  [ "seg0_h", "seg0_t", "seg0_next_linked", "seg1_items", "lfq_livelocked",
    "ws_top", "ws_bot", "ws_slot0", "ws_slot1", "thief_saw_cleared",
    "table_keys", "raw_count", "pending_inc", "pending_dec",
    "observed_neg_size", "invalid_accepted",
    "lfq_slot_val", "lfq_slot_claimed", "lfq_deq_val",
    "ct_old_frozen", "ct_fwd_lo", "ct_new_lo", "ct_post_writes", "ct_state_swung" ]

def concurrentLfqWsTableExtSpec : QntSpec :=
  buildLoadedExtension
    "concurrent_lfq_wsdeque_table_ext"
    "./concurrent_lfq_wsdeque_table_smp"
    "concurrent_lfq_wsdeque_table_smp"
    concurrentLfqWsTableBaseVars
    [ addExtensionHelpers
        [ "action stepNeg_lfq_livelock = any { step, buggyLfqLivelock }" ],
      addFaultAndRefutationMixin
        { name := "buggy_table_count_drift",
          guards := [ (v "table_keys").gt (.int 0) ],
          updates :=
            [ ("raw_count", (v "raw_count").sub (.int 2)) ] }
        "safety"
        [ .call "ctInsertCas" [],
          .call "ctFlushInc" [] ]
        "redTeamTableCountDriftKilledTest"
        (some "stepNeg_table_count_drift"),
      addFaultAndRefutationMixin
        { name := "buggy_lfq_clear_before_claim",
          guards := [ (v "lfq_slot_val").eq (.int 1), QntExpr.not (v "lfq_slot_claimed") ],
          updates :=
            [ ("lfq_slot_val", .int 0),
              ("lfq_slot_claimed", .bool true),
              ("lfq_deq_val", .int 0) ] }
        "safety"
        [ .call "lfqPublishFlatSlot" [] ]
        "redTeamLfqClearBeforeClaimKilledTest"
        (some "stepNeg_lfq_clear_before_claim"),
      addFaultAndRefutationMixin
        { name := "buggy_ct_stale_helper_overwrite",
          guards := [ (v "ct_old_frozen"), (v "ct_post_writes").gt (.int 0) ],
          updates :=
            [ ("ct_new_lo", v "ct_fwd_lo") ] }
        "safety"
        [ .call "ctInsertCas" [],
          .call "ctFreezeBucket" [],
          .call "ctHelperPublishLo" [],
          .call "ctPostResizeWriteLo" [] ]
        "redTeamCtStaleHelperOverwriteKilledTest"
        (some "stepNeg_ct_stale_helper_overwrite"),
      addFaultAndRefutationMixin
        { name := "buggy_ct_early_state_swing",
          guards := [ (v "ct_old_frozen"), (v "ct_new_lo").eq (.int (-1)) ],
          updates :=
            [ ("ct_state_swung", .bool true) ] }
        "safety"
        [ .call "ctFreezeBucket" [] ]
        "redTeamCtEarlyStateSwingKilledTest"
        (some "stepNeg_ct_early_state_swing"),
      addLifecycleRunMixin
        "safeLfqWsDequeTableInterleavingTest"
        [ .call "lfqProducerClaimsOverflow" [],
          .call "lfqProducerLinksAndEnq" [],
          .call "lfqPublishFlatSlot" [],
          .call "lfqConsumeFlatSlot" [],
          .call "wsThiefSteal" [],
          .call "ctInsertCas" [],
          .call "ctFlushInc" [],
          .call "ctReadSize" [],
          .call "ctFreezeBucket" [],
          .call "ctHelperPublishLo" [],
          .call "ctPostResizeWriteLo" [],
          .call "ctHelperPublishLo" [],
          .call "ctSwingState" [] ]
        "safety",
      QntSpec.addRuns
        [ { name := "redTeamLfqLivelockKilledTest",
            steps :=
              [ .call "lfqProducerClaimsOverflow" [],
                .call "buggyLfqLivelock" [],
                .expect (QntExpr.not (v "safety")) ] } ] ]

def concurrentLfqWsTableExtEntry : LoadedExtensionEntry :=
  mkLoadedExtensionEntry
    "smp-runtime/concurrent-tables-and-queues/quint/concurrent_lfq_wsdeque_table_ext.qnt"
    "concurrent_lfq_wsdeque_table_ext"
    "smp-runtime/concurrent-tables-and-queues/quint/concurrent_lfq_wsdeque_table_smp.qnt"
    "concurrent_lfq_wsdeque_table_smp"
    "safety"
    concurrentLfqWsTableBaseVars
    [ "stepNeg_lfq_livelock",
      "stepNeg_table_count_drift",
      "stepNeg_lfq_clear_before_claim",
      "stepNeg_ct_stale_helper_overwrite",
      "stepNeg_ct_early_state_swing" ]
    "common/lean/QuintSystemsExtensions.lean"
    concurrentLfqWsTableExtSpec

/-! ## 8. Parallel Futures SATB & Pool Shutdown (`parallel_future_satb_and_pool_shutdown.qnt`, 13 vars) -/

private def parallelFutureSatbBaseVars : List String :=
  [ "fState", "fThunkAlive", "fSatbActive", "fSatbShadedThunk", "fRuns",
    "fWinner", "fClearedThunk", "fObservedVal",
    "pShutState", "pJoinCalls", "pWorkersAlive", "pCallerReturned", "pCallerSawAliveOnReturn" ]

def parallelFutureSatbExtSpec : QntSpec :=
  buildLoadedExtension
    "parallel_future_satb_pool_ext"
    "./parallel_future_satb_and_pool_shutdown"
    "parallel_future_satb_and_pool_shutdown_smp"
    parallelFutureSatbBaseVars
    [ addFaultAndRefutationMixin
        { name := "buggy_double_future_run",
          guards :=
            [ (v "fRuns").eq (.int 1) ],
          updates :=
            [ ("fRuns", (v "fRuns").add (.int 1)) ] }
        "safety"
        [ .call "claimFuture" [.int 0] ]
        "redTeamDoubleFutureRunKilledTest"
        (some "stepNeg_double_future_run"),
      addFaultAndRefutationMixin
        { name := "buggy_publish_without_satb_shade",
          guards :=
            [ (v "fState").eq (.var "F_RUNNING") ],
          updates :=
            [ ("fState", .var "F_DONE_OK"),
              ("fThunkAlive", .bool false),
              ("fSatbShadedThunk", .bool false) ] }
        "safety"
        [ .call "claimFuture" [.int 0] ]
        "redTeamPublishWithoutSatbShadeKilledTest"
        (some "stepNeg_publish_without_satb_shade"),
      addLifecycleRunMixin
        "safeFutureClaimShadePublishAndShutdownTest"
        [ .call "claimFuture" [.int 0],
          .call "clearThunkWithSatb" [.int 0],
          .call "publishFutureResult" [.int 0, .bool false],
          .call "shutdownClaimAndJoin" [.int 0],
          .call "shutdownComplete" [.int 0] ]
        "safety" ]

def parallelFutureSatbExtEntry : LoadedExtensionEntry :=
  mkLoadedExtensionEntry
    "smp-runtime/parallel-futures/quint/parallel_future_satb_pool_ext.qnt"
    "parallel_future_satb_pool_ext"
    "smp-runtime/parallel-futures/quint/parallel_future_satb_and_pool_shutdown.qnt"
    "parallel_future_satb_and_pool_shutdown_smp"
    "safety"
    parallelFutureSatbBaseVars
    ["stepNeg_double_future_run", "stepNeg_publish_without_satb_shade"]
    "common/lean/QuintSystemsExtensions.lean"
    parallelFutureSatbExtSpec

/-- All Section 30 & Section 40 loaded-Quint extensions. -/
def systemsLoadedExtensions : List LoadedExtensionEntry :=
  [ frontierContExtEntry,
    smpIoSelectCloseExtEntry,
    fiberIoSplitRefcountExtEntry,
    fiberRtShutdownExtEntry,
    vmResizeTxExtEntry,
    advantageArchExtEntry,
    concurrentLfqWsTableExtEntry,
    parallelFutureSatbExtEntry ]

theorem systemsLoadedExtensions_all_are_extensions :
    frontierContExtSpec.moduleKind = .extension frontierContBaseVars ∧
    smpIoSelectCloseExtSpec.moduleKind = .extension smpIoSelectCloseBaseVars ∧
    fiberIoSplitRefcountExtSpec.moduleKind = .extension fiberIoSplitRefcountBaseVars ∧
    fiberRtShutdownExtSpec.moduleKind = .extension fiberRtShutdownBaseVars ∧
    vmResizeTxExtSpec.moduleKind = .extension vmResizeTxBaseVars ∧
    advantageArchExtSpec.moduleKind = .extension advantageArchBaseVars ∧
    concurrentLfqWsTableExtSpec.moduleKind = .extension concurrentLfqWsTableBaseVars ∧
    parallelFutureSatbExtSpec.moduleKind = .extension parallelFutureSatbBaseVars :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Gambit.Common.QuintSystemsExtensions
