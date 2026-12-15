import LeanPoo.Quint.Loader
import LeanPoo.Quint.Emit
import QuintLoadedMixins

/-!
  Zero-Rewrite Disk-Loaded Quint Extensions for Channels, Work-Stealing,
  Heterogeneous Parker, Direct Effect Handlers, and Zero-Closure Generators
  (`Gambit.Common.QuintConcurrencyExtensions`).

  Replaces the legacy `PooQuintLoadedExtensions*.lean` modules with clean
  domain-native `*_ext.qnt` artifacts built via `QuintLoadedMixins`, bringing
  every extension under fail-closed disk `baseVars` parity and live `[EXT-NEG-SIM]`
  `stepNeg_*` randomized refutation.
-/

namespace Gambit.Common.QuintConcurrencyExtensions

open LeanPoo.Quint
open Gambit.Common.QuintLoadedMixins

/-! ## 1. Fiber Channel Waiter Bit (`fiber_channel_waiter_bit.qnt`) -/

private def fiberChannelWaiterBitBaseVars : List String :=
  [ "tail_pos", "rx_wait", "closed",
    "head_pos", "tx_wait",
    "committed_items", "in_flight_push", "in_flight_pop",
    "rxf_parked", "rxf_woken", "txf_parked", "txf_woken",
    "pending_rx_wakes", "pending_tx_wakes", "produced", "consumed",
    "rx_pc", "clear_pc" ]

def fiberChannelWaiterBitExtSpec : QntSpec :=
  buildLoadedExtension
    "fiber_channel_waiter_bit_ext"
    "./fiber_channel_waiter_bit"
    "fiber_channel_waiter_bit_smp"
    fiberChannelWaiterBitBaseVars
    [ addFaultAndRefutationMixin
        { name := "buggy_clear_rx_wait_without_recheck",
          guards :=
            [ QntExpr.var "rxf_parked",
              QntExpr.var "rx_wait" ],
          updates :=
            [ ("rx_wait", .bool false) ] }
        "inv_all"
        [ .call "receiver_park_install" [],
          .call "receiver_park_check_tail" [] ]
        "redTeamSkipDekkerRecheckKilledTest"
        (some "stepNeg_clear_rx_wait_without_recheck"),
      addLifecycleRunMixin
        "batchFillParkDrainCloseTest"
        [ .call "producer_claim_batch" [.int 2],
          .call "producer_commit" [],
          .call "sender_park" [],
          .call "consumer_pop_batch" [.int 2],
          .call "wake_tx" [],
          .call "channel_close" [] ]
        "inv_all"
        (some (QntExpr.and (QntExpr.var "closed") (QntExpr.eq (QntExpr.var "consumed") (.int 2)))) ]

def fiberChannelWaiterBitExtEntry : LoadedExtensionEntry :=
  mkLoadedExtensionEntry
    "modern-design/fiber-channels/quint/fiber_channel_waiter_bit_ext.qnt"
    "fiber_channel_waiter_bit_ext"
    "modern-design/fiber-channels/quint/fiber_channel_waiter_bit.qnt"
    "fiber_channel_waiter_bit_smp"
    "inv_all"
    fiberChannelWaiterBitBaseVars
    ["stepNeg_clear_rx_wait_without_recheck"]
    "common/lean/QuintConcurrencyExtensions.lean"
    fiberChannelWaiterBitExtSpec

/-! ## 2. Work-Stealing Fork-Join (`parallel_workstealing_forkjoin.qnt`) -/

private def workStealingForkJoinBaseVars : List String :=
  [ "wState", "deques", "injectQ", "sleepers",
    "injectMutAcquiresOnEmpty", "lostWakeupFault",
    "rightState", "parentUnwound", "orphanedChildFault",
    "futureState", "futureRuns" ]

def workStealingForkJoinExtSpec : QntSpec :=
  buildLoadedExtension
    "parallel_workstealing_forkjoin_ext"
    "./parallel_workstealing_forkjoin"
    "parallel_workstealing_forkjoin_smp"
    workStealingForkJoinBaseVars
    [ addFaultAndRefutationMixin
        { name := "buggy_parent_unwind_while_right_running",
          guards :=
            [ QntExpr.eq (QntExpr.var "rightState") (.str "RUNNING"),
              QntExpr.not (QntExpr.var "parentUnwound") ],
          updates :=
            [ ("parentUnwound", .bool true),
              ("orphanedChildFault", .bool true) ] }
        "allInvariants"
        [ .call "fjSpawnRight" [] ]
        "redTeamOrphanedChildKilledTest"
        (some "stepNeg_parent_unwind_while_right_running"),
      addFaultAndRefutationMixin
        { name := "buggy_double_claim_future",
          guards := [QntExpr.eq (QntExpr.var "futureState") (.int 2)],
          updates := [("futureRuns", QntExpr.add (QntExpr.var "futureRuns") (.int 1))] }
        "allInvariants"
        [ .call "claimFuture" [] ]
        "redTeamDoubleRunFutureKilledTest"
        (some "stepNeg_double_claim_future"),
      addLifecycleRunMixin
        "forkJoinQuiescenceAndFutureClaimTest"
        [ .call "fjSpawnRight" [],
          .call "fjRightDone" [],
          .call "fjParentUnwindSafe" [],
          .call "claimFuture" [] ]
        "allInvariants"
        (some (QntExpr.and (QntExpr.var "parentUnwound") (QntExpr.eq (QntExpr.var "futureRuns") (.int 1)))) ]

def workStealingForkJoinExtEntry : LoadedExtensionEntry :=
  mkLoadedExtensionEntry
    "modern-design/work-stealing/quint/parallel_workstealing_forkjoin_ext.qnt"
    "parallel_workstealing_forkjoin_ext"
    "modern-design/work-stealing/quint/parallel_workstealing_forkjoin.qnt"
    "parallel_workstealing_forkjoin_smp"
    "allInvariants"
    workStealingForkJoinBaseVars
    ["stepNeg_parent_unwind_while_right_running", "stepNeg_double_claim_future"]
    "common/lean/QuintConcurrencyExtensions.lean"
    workStealingForkJoinExtSpec

/-! ## 3. Vyukov MPMC Channel & Nursery (`vyukov_mpmc_channel_and_fk_pool.qnt`) -/

private def vyukovMpmcChannelBaseVars : List String :=
  [ "rTail", "rHead", "seq0", "seq1", "buf0", "buf1",
    "waitLock", "recvWaiters", "sendWaiters",
    "parkedSendMsg", "parkedRecvFk", "parkedSendFk",
    "prodPhase", "nextSendId", "consPhase", "consGotMsg",
    "nextRecvExpected", "totalReceived",
    "fkState", "fkHasRawK", "childPhase", "nurseryActive", "afterRan" ]

def vyukovMpmcChannelExtSpec : QntSpec :=
  buildLoadedExtension
    "vyukov_mpmc_channel_ext"
    "./vyukov_mpmc_channel_and_fk_pool"
    "vyukov_mpmc_channel_and_fk_pool_smp"
    vyukovMpmcChannelBaseVars
    [ addFaultAndRefutationMixin
        { name := "buggy_park_recv_without_recheck",
          guards :=
            [ QntExpr.eq (QntExpr.var "prodPhase") (.int 0),
              QntExpr.gt (QntExpr.var "rTail") (QntExpr.var "rHead") ],
          updates := [("recvWaiters", QntExpr.add (QntExpr.var "recvWaiters") (.int 1))] }
        "inv_all"
        [ .call "prod_vyukov_push" [],
          .call "prod_check_no_waiters" [] ]
        "redTeamLostWakeupKilledTest"
        (some "stepNeg_park_recv_without_recheck"),
      addFaultAndRefutationMixin
        { name := "buggy_nursery_done_without_after",
          guards :=
            [ QntExpr.eq (QntExpr.var "childPhase") (.int 1),
              QntExpr.not (QntExpr.var "afterRan") ],
          updates := [("nurseryActive", .int 1)] }
        "inv_all"
        [ .call "nursery_child_raise" [] ]
        "redTeamNurseryUnwindSkipKilledTest"
        (some "stepNeg_nursery_done_without_after"),
      addLifecycleRunMixin
        "pushPopAndNurseryUnwindTest"
        [ .call "prod_vyukov_push" [],
          .call "prod_check_no_waiters" [],
          .call "cons_vyukov_pop" [],
          .call "cons_check_no_senders" [],
          .call "nursery_child_raise" [],
          .call "nursery_graft_runs_after" [],
          .call "nursery_abort_marks_done" [] ]
        "inv_all"
        (some (QntExpr.and (QntExpr.var "afterRan") (QntExpr.eq (QntExpr.var "totalReceived") (.int 1)))) ]

def vyukovMpmcChannelExtEntry : LoadedExtensionEntry :=
  mkLoadedExtensionEntry
    "modern-design/fiber-channels/quint/vyukov_mpmc_channel_ext.qnt"
    "vyukov_mpmc_channel_ext"
    "modern-design/fiber-channels/quint/vyukov_mpmc_channel_and_fk_pool.qnt"
    "vyukov_mpmc_channel_and_fk_pool_smp"
    "inv_all"
    vyukovMpmcChannelBaseVars
    ["stepNeg_park_recv_without_recheck", "stepNeg_nursery_done_without_after"]
    "common/lean/QuintConcurrencyExtensions.lean"
    vyukovMpmcChannelExtSpec

/-! ## 4. Direct Scoped Effect Handler & Tail-Resume (`effect_direct_scoped_handler_and_tail_resume.qnt`) -/

private def effectDirectScopedHandlerBaseVars : List String :=
  [ "threadDenv", "localParamVer", "cacheParamVer", "rawLiveSpans",
    "inHandlerClause", "inExactTailPos",
    "deepActive", "deepSavedDenv", "deepNonDestructive",
    "ecLive", "ecSubKDenv", "ecSubKLocalVer",
    "tailActive", "tailSavedDenv", "tailHandlerPushed",
    "denvMismatch", "memsetThrashes", "unsafeTailResumes",
    "rewindFrameWrites", "leakedTailHandler", "lostContinuableHandler" ]

def effectDirectScopedHandlerExtSpec : QntSpec :=
  buildLoadedExtension
    "effect_direct_scoped_handler_ext"
    "./effect_direct_scoped_handler_and_tail_resume"
    "effect_direct_scoped_handler_and_tail_resume_smp"
    effectDirectScopedHandlerBaseVars
    [ addFaultAndRefutationMixin
        { name := "buggy_exit_tail_handler_without_pop",
          guards := [QntExpr.var "tailActive", QntExpr.var "tailHandlerPushed"],
          updates := [("tailActive", .bool false)] }
        "invAll"
        [ .call "enterTailHandlerDirect" [] ]
        "redTeamLeakedTailHandlerKilledTest"
        (some "stepNeg_exit_tail_handler_without_pop"),
      addLifecycleRunMixin
        "deepPerformResumeAndTailExitTest"
        [ .call "enterScopedDeepHandler" [],
          .call "performSuspend" [],
          .call "resumeEffect" [],
          .call "normalReturnDeepHandler" [],
          .call "enterTailHandlerDirect" [],
          .call "exitTailHandlerDirect" [] ]
        "invAll"
        (some (QntExpr.not (QntExpr.var "tailHandlerPushed"))) ]

def effectDirectScopedHandlerExtEntry : LoadedExtensionEntry :=
  mkLoadedExtensionEntry
    "modern-design/effect-handlers/quint/effect_direct_scoped_handler_ext.qnt"
    "effect_direct_scoped_handler_ext"
    "modern-design/effect-handlers/quint/effect_direct_scoped_handler_and_tail_resume.qnt"
    "effect_direct_scoped_handler_and_tail_resume_smp"
    "invAll"
    effectDirectScopedHandlerBaseVars
    ["stepNeg_exit_tail_handler_without_pop"]
    "common/lean/QuintConcurrencyExtensions.lean"
    effectDirectScopedHandlerExtSpec

/-! ## 5. Fiber Parker In-Flight Wake Coalescing (`fiber_parker_inflight_wake_coalescing.qnt`) -/

private def fiberParkerCoalescingBaseVars : List String :=
  [ "c_state", "saved_seq", "dq_cnt", "waiters", "waking", "seq",
    "searching", "global_cnt", "shutdown",
    "shard_owner", "shard_sleeping", "shard_ready",
    "last_wake_overshoot" ]

def fiberParkerCoalescingExtSpec : QntSpec :=
  buildLoadedExtension
    "fiber_parker_inflight_wake_coalescing_ext"
    "./fiber_parker_inflight_wake_coalescing"
    "fiber_parker_inflight_wake_coalescing_smp"
    fiberParkerCoalescingBaseVars
    [ addFaultAndRefutationMixin
        { name := "buggy_shutdown_leaves_sleeper_stranded",
          guards :=
            [ QntExpr.gt (QntExpr.var "waiters") (.int 0),
              QntExpr.not (QntExpr.var "shutdown") ],
          updates := [("shutdown", .bool true)] }
        "invAll"
        [ .call "beginParkerWait" [.int 0],
          .call "enterParkerSleep" [.int 0] ]
        "redTeamStrandedSleeperOnShutdownKilledTest"
        (some "stepNeg_shutdown_leaves_sleeper_stranded"),
      addFaultAndRefutationMixin
        { name := "buggy_wake_overshoot",
          guards := [QntExpr.not (QntExpr.var "last_wake_overshoot")],
          updates := [("last_wake_overshoot", .bool true)] }
        "invAll"
        []
        "redTeamWakeOvershootKilledTest"
        (some "stepNeg_wake_overshoot"),
      addLifecycleRunMixin
        "parkSleepWakeAndShutdownTest"
        [ .call "pushLocalTask" [.int 0],
          .call "popTask" [.int 0],
          .call "beginParkerWait" [.int 0],
          .call "enterParkerSleep" [.int 0],
          .call "externalPushGlobal" [],
          .call "finishParkerWait" [.int 0],
          .call "triggerShutdown" [] ]
        "invAll"
        (some (QntExpr.var "shutdown")) ]

def fiberParkerCoalescingExtEntry : LoadedExtensionEntry :=
  mkLoadedExtensionEntry
    "modern-design/heterogeneous-parker-and-affinity/quint/fiber_parker_inflight_wake_coalescing_ext.qnt"
    "fiber_parker_inflight_wake_coalescing_ext"
    "modern-design/heterogeneous-parker-and-affinity/quint/fiber_parker_inflight_wake_coalescing.qnt"
    "fiber_parker_inflight_wake_coalescing_smp"
    "invAll"
    fiberParkerCoalescingBaseVars
    ["stepNeg_shutdown_leaves_sleeper_stranded", "stepNeg_wake_overshoot"]
    "common/lean/QuintConcurrencyExtensions.lean"
    fiberParkerCoalescingExtSpec

/-! ## 6. Zero-Closure Inline-CAS Generator & Linear EC (`effect_zeroclosure_generator.qnt`) -/

private def effectZeroClosureGeneratorBaseVars : List String :=
  [ "ecState", "ecResumedCount", "ecEscapedRetained", "ecCorruptReuseFault",
    "genState", "genActiveThreads", "genDoubleResumeFault",
    "pframeFrozen", "pframeMutatedWhileFrozenFault",
    "curDenv", "targetDenv", "dynamicWindSkippedFault",
    "satbActive", "satbUnshadedResumeFault" ]

def effectZeroClosureGeneratorExtSpec : QntSpec :=
  buildLoadedExtension
    "effect_zeroclosure_generator_ext"
    "./effect_zeroclosure_generator"
    "effect_zeroclosure_generator"
    effectZeroClosureGeneratorBaseVars
    [ addFaultAndRefutationMixin
        { name := "buggy_double_linear_ec_resume",
          guards := [QntExpr.eq (QntExpr.var "ecState") (.int 1)],
          updates := [("ecResumedCount", QntExpr.add (QntExpr.var "ecResumedCount") (.int 1))] }
        "allInvariants"
        [ .call "ecLinearResume" [.int 0] ]
        "redTeamDoubleLinearResumeKilledTest"
        (some "stepNeg_double_linear_ec_resume"),
      addFaultAndRefutationMixin
        { name := "buggy_mutate_frozen_pframe",
          guards := [QntExpr.var "pframeFrozen"],
          updates := [("pframeMutatedWhileFrozenFault", .bool true)] }
        "allInvariants"
        [ .call "ecPromoteMultishot" [.int 0] ]
        "redTeamMutateFrozenPframeKilledTest"
        (some "stepNeg_mutate_frozen_pframe"),
      addLifecycleRunMixin
        "linearEcAndGeneratorCycleTest"
        [ .call "ecLinearResume" [.int 0],
          .call "ecConsumedReject" [.int 1],
          .call "genStart" [.int 0],
          .call "genYield" [],
          .call "genResume" [.int 1],
          .call "genFinish" [] ]
        "allInvariants"
        (some (QntExpr.and (QntExpr.eq (QntExpr.var "ecResumedCount") (.int 1)) (QntExpr.eq (QntExpr.var "genState") (.int 3)))) ]

def effectZeroClosureGeneratorExtEntry : LoadedExtensionEntry :=
  mkLoadedExtensionEntry
    "modern-design/generators-and-unwind/quint/effect_zeroclosure_generator_ext.qnt"
    "effect_zeroclosure_generator_ext"
    "modern-design/generators-and-unwind/quint/effect_zeroclosure_generator.qnt"
    "effect_zeroclosure_generator"
    "allInvariants"
    effectZeroClosureGeneratorBaseVars
    ["stepNeg_double_linear_ec_resume", "stepNeg_mutate_frozen_pframe"]
    "common/lean/QuintConcurrencyExtensions.lean"
    effectZeroClosureGeneratorExtSpec

def concurrencyLoadedExtensions : List LoadedExtensionEntry :=
  [ fiberChannelWaiterBitExtEntry,
    workStealingForkJoinExtEntry,
    vyukovMpmcChannelExtEntry,
    effectDirectScopedHandlerExtEntry,
    fiberParkerCoalescingExtEntry,
    effectZeroClosureGeneratorExtEntry ]

theorem fiberChannelWaiterBitExt_is_extension :
    fiberChannelWaiterBitExtSpec.moduleKind = .extension fiberChannelWaiterBitBaseVars := rfl

theorem workStealingForkJoinExt_is_extension :
    workStealingForkJoinExtSpec.moduleKind = .extension workStealingForkJoinBaseVars := rfl

theorem vyukovMpmcChannelExt_is_extension :
    vyukovMpmcChannelExtSpec.moduleKind = .extension vyukovMpmcChannelBaseVars := rfl

theorem effectDirectScopedHandlerExt_is_extension :
    effectDirectScopedHandlerExtSpec.moduleKind = .extension effectDirectScopedHandlerBaseVars := rfl

theorem fiberParkerCoalescingExt_is_extension :
    fiberParkerCoalescingExtSpec.moduleKind = .extension fiberParkerCoalescingBaseVars := rfl

theorem effectZeroClosureGeneratorExt_is_extension :
    effectZeroClosureGeneratorExtSpec.moduleKind = .extension effectZeroClosureGeneratorBaseVars := rfl

end Gambit.Common.QuintConcurrencyExtensions
