import LeanPoo.Quint.Loader
import LeanPoo.Quint.Emit
import QuintLoadedMixins

/-!
  Zero-Rewrite Disk-Loaded Quint Extensions for SRFI-226 Scoped Prompts/Marks/Rebind
  and Weak-Table Overflow + SMP Serial-Number Registry
  (`Gambit.Common.QuintSrfi226AndWeakExtensions`).

  Replaces the legacy `PooQuintLoadedExtensionsRuntime.lean` / `Core.lean` SRFI-226
  and weak-table extensions with disk-verified `*_ext.qnt` modules carrying live
  `stepNeg_*` randomized mutants and deterministic refutation traces.
-/

namespace Gambit.Common.QuintSrfi226AndWeakExtensions

open LeanPoo.Quint
open Gambit.Common.QuintLoadedMixins

/-! ## 1. SRFI-226 Scoped Prompt & In-Place Rewind -/

private def srfi226ScopedPromptBaseVars : List String :=
  [ "stackBreak", "satbActive", "threadDenv", "localParamVer", "cacheParamVer",
    "promptActive", "promptHandler", "promptTop", "promptBreakAtCap",
    "promptSavedDenv", "promptHasEscapeK", "innerCapturedBelow",
    "cellState", "cellTargetActive", "aliasedReclaims", "danglingDirtyCardPf",
    "lostEscapeK", "denvMismatch", "staleParamCache", "burnedCellOnError" ]

def srfi226ScopedPromptExtSpec : QntSpec :=
  buildLoadedExtension
    "srfi226_scoped_prompt_ext"
    "./srfi226_scoped_prompt_denv_and_inplace_rewind"
    "srfi226_scoped_prompt_denv_and_inplace_rewind_smp"
    srfi226ScopedPromptBaseVars
    [ addFaultAndRefutationMixin
        { name := "buggy_aliased_prompt_reclaim",
          guards := [QntExpr.var "promptActive", QntExpr.var "innerCapturedBelow"],
          updates :=
            [ ("aliasedReclaims", QntExpr.add (QntExpr.var "aliasedReclaims") (.int 1)),
              ("promptActive", .bool false) ] }
        "invAll"
        [ .call "enterDirectScopedPrompt" [.bool false],
          .call "innerCaptureTargetingPrompt" [.bool true] ]
        "redTeamAliasedPromptReclaimKilledTest"
        (some "stepNeg_aliased_prompt_reclaim"),
      addFaultAndRefutationMixin
        { name := "buggy_skip_denv_restore",
          guards := [QntExpr.var "promptActive"],
          updates :=
            [ ("promptActive", .bool false),
              ("denvMismatch", QntExpr.add (QntExpr.var "denvMismatch") (.int 1)) ] }
        "invAll"
        [ .call "enterDirectScopedPrompt" [.bool false] ]
        "redTeamSkippedDenvRestoreKilledTest"
        (some "stepNeg_skip_denv_restore"),
      addLifecycleRunMixin
        "scopedPromptInplaceRewindAndCaptureFallbackTest"
        [ .call "enterDirectScopedPrompt" [.bool false],
          .call "promptReturn" [.bool true],
          .call "enterDirectScopedPrompt" [.bool false],
          .call "innerCaptureTargetingPrompt" [.bool true],
          .call "promptReturn" [.bool true] ]
        "invAll"
        (some (QntExpr.not (QntExpr.var "promptActive"))) ]

def srfi226ScopedPromptExtEntry : LoadedExtensionEntry :=
  mkLoadedExtensionEntry
    "modern-design/srfi-226-fibers/quint/srfi226_scoped_prompt_ext.qnt"
    "srfi226_scoped_prompt_ext"
    "modern-design/srfi-226-fibers/quint/srfi226_scoped_prompt_denv_and_inplace_rewind.qnt"
    "srfi226_scoped_prompt_denv_and_inplace_rewind_smp"
    "invAll"
    srfi226ScopedPromptBaseVars
    ["stepNeg_aliased_prompt_reclaim", "stepNeg_skip_denv_restore"]
    "common/lean/QuintSrfi226AndWeakExtensions.lean"
    srfi226ScopedPromptExtSpec

/-! ## 2. SRFI-226 One-Shot Atomic Inspect & SATB Reclaim -/

private def srfi226OneshotInspectBaseVars : List String :=
  [ "state", "isComposable", "marksLive", "prefixLive", "clearStage",
    "winners", "promoteWins", "errorContAttached",
    "obsPc", "obsSt1", "obsMarks", "obsPrefix", "tornReadObserved",
    "satbActive", "pfMature", "pfEscapeKLive", "satbMissed",
    "danglingDirtyCardPf", "lostDeclinedEscapeK" ]

def srfi226OneshotInspectExtSpec : QntSpec :=
  buildLoadedExtension
    "srfi226_oneshot_inspect_ext"
    "./srfi226_oneshot_atomic_inspect_and_satb_reclaim"
    "srfi226_oneshot_i6_atomic_inspect_and_satb_reclaim_smp"
    srfi226OneshotInspectBaseVars
    [ addFaultAndRefutationMixin
        { name := "buggy_double_consume_oneshot",
          guards := [QntExpr.eq (QntExpr.var "winners") (.int 1)],
          updates := [("winners", QntExpr.add (QntExpr.var "winners") (.int 1))] }
        "allInvariants"
        [ .call "consumeCommit" [] ]
        "redTeamDoubleConsumeKilledTest"
        (some "stepNeg_double_consume_oneshot"),
      addFaultAndRefutationMixin
        { name := "buggy_promote_after_consume",
          guards := [QntExpr.eq (QntExpr.var "winners") (.int 1)],
          updates := [("promoteWins", QntExpr.add (QntExpr.var "promoteWins") (.int 1))] }
        "allInvariants"
        [ .call "consumeCommit" [] ]
        "redTeamPromoteAfterConsumeKilledTest"
        (some "stepNeg_promote_after_consume"),
      addFaultAndRefutationMixin
        { name := "buggy_clear_promoted_marks",
          guards := [QntExpr.eq (QntExpr.var "state") (.int 2)],
          updates := [("marksLive", .bool false)] }
        "allInvariants"
        [ .call "promoteCommit" [] ]
        "redTeamClearPromotedMarksKilledTest"
        (some "stepNeg_clear_promoted_marks"),
      addLifecycleRunMixin
        "consumeClearInspectAndReclaimTest"
        [ .call "consumeCommit" [],
          .call "clearPrefixStep" [],
          .call "clearMarksStep" [],
          .call "invokeConsumed" [],
          .call "pfReclaimSuccess" [] ]
        "allInvariants"
        (some (QntExpr.eq (QntExpr.var "winners") (.int 1))) ]

def srfi226OneshotInspectExtEntry : LoadedExtensionEntry :=
  mkLoadedExtensionEntry
    "modern-design/srfi-226-fibers/quint/srfi226_oneshot_inspect_ext.qnt"
    "srfi226_oneshot_inspect_ext"
    "modern-design/srfi-226-fibers/quint/srfi226_oneshot_atomic_inspect_and_satb_reclaim.qnt"
    "srfi226_oneshot_i6_atomic_inspect_and_satb_reclaim_smp"
    "allInvariants"
    srfi226OneshotInspectBaseVars
    ["stepNeg_double_consume_oneshot", "stepNeg_promote_after_consume", "stepNeg_clear_promoted_marks"]
    "common/lean/QuintSrfi226AndWeakExtensions.lean"
    srfi226OneshotInspectExtSpec

/-! ## 3. SRFI-226 Direct Prompt Return & Call-In Fast Path -/

private def srfi226DirectPromptBaseVars : List String :=
  [ "cellState", "cellKind", "cellHasSubK", "cellTag", "cellHasBarrier",
    "promptActiveTag", "curBarrier", "curDw", "subDw",
    "lastRejected", "burnedOnReject", "clearedPromoted", "dwCommittedEarly",
    "retArityIn", "retArityOut", "inlineFrameTypeMatch", "inlineFrameSlotsMatch" ]

def srfi226DirectPromptReturnExtSpec : QntSpec :=
  buildLoadedExtension
    "srfi226_direct_prompt_return_ext"
    "./srfi226_direct_prompt_return_call_in_fast_and_inline_frame"
    "srfi226_direct_prompt_return_call_in_fast_and_inline_frame"
    srfi226DirectPromptBaseVars
    [ addFaultAndRefutationMixin
        { name := "buggy_clear_promoted_subk",
          guards := [QntExpr.eq (QntExpr.var "cellState") (.int 2)],
          updates := [("cellHasSubK", .bool false), ("clearedPromoted", .bool true)] }
        "AllInvariants"
        [ .call "promote" [] ]
        "redTeamClearPromotedSubKKilledTest"
        (some "stepNeg_clear_promoted_subk"),
      addFaultAndRefutationMixin
        { name := "buggy_burn_cell_on_reject",
          guards := [QntExpr.eq (QntExpr.var "cellState") (.int 0)],
          updates :=
            [ ("cellState", .int 1),
              ("lastRejected", .bool true),
              ("burnedOnReject", .bool true) ] }
        "AllInvariants"
        []
        "redTeamBurnOnRejectKilledTest"
        (some "stepNeg_burn_cell_on_reject"),
      addLifecycleRunMixin
        "directPromptReturnAndCallInLifecycleTest"
        [ .call "directPromptReturnAndInlineFrame" [],
          .call "promote" [],
          .call "returnToOneShot" [],
          .call "callInOneShot" [] ]
        "AllInvariants"
        (some (QntExpr.eq (QntExpr.var "cellState") (.int 2))) ]

def srfi226DirectPromptReturnExtEntry : LoadedExtensionEntry :=
  mkLoadedExtensionEntry
    "modern-design/srfi-226-fibers/quint/srfi226_direct_prompt_return_ext.qnt"
    "srfi226_direct_prompt_return_ext"
    "modern-design/srfi-226-fibers/quint/srfi226_direct_prompt_return_call_in_fast_and_inline_frame.qnt"
    "srfi226_direct_prompt_return_call_in_fast_and_inline_frame"
    "AllInvariants"
    srfi226DirectPromptBaseVars
    ["stepNeg_clear_promoted_subk", "stepNeg_burn_cell_on_reject"]
    "common/lean/QuintSrfi226AndWeakExtensions.lean"
    srfi226DirectPromptReturnExtSpec

/-! ## 4. SRFI-226 Direct Scoped Marks, Barriers & Fast First-Mark -/

private def srfi226DirectScopedMarksBaseVars : List String :=
  [ "curEh", "curDenvLocal", "paramCacheLocal", "curDwLevel",
    "guardActive", "guardEscapeK", "guardEntryDw",
    "guardSavedMarks", "guardSavedBarriers", "guardSavedEh", "guardSavedLocal",
    "mcDepth", "marksDepth", "barriersDepth", "inMarkBody",
    "guardAbiErrors", "cacheIncoherentErrors", "dwOrderErrors",
    "continuableLeakErrors", "tailGrowthErrors", "markStopErrors" ]

def srfi226DirectScopedMarksExtSpec : QntSpec :=
  buildLoadedExtension
    "srfi226_direct_scoped_marks_ext"
    "./srfi226_direct_scoped_marks_barriers_and_fast_first"
    "srfi226_direct_scoped_marks_barriers_and_fast_first"
    srfi226DirectScopedMarksBaseVars
    [ addFaultAndRefutationMixin
        { name := "buggy_install_escape_k_on_guard",
          guards := [QntExpr.var "guardActive"],
          updates :=
            [ ("guardEscapeK", .int 1),
              ("guardAbiErrors", QntExpr.add (QntExpr.var "guardAbiErrors") (.int 1)) ] }
        "invAll"
        [ .call "enterDirectScopedMark" [] ]
        "redTeamGuardEscapeKAbiViolationKilledTest"
        (some "stepNeg_install_escape_k_on_guard"),
      addFaultAndRefutationMixin
        { name := "buggy_desync_param_cache",
          guards := [QntExpr.var "guardActive"],
          updates := [("curDenvLocal", QntExpr.add (QntExpr.var "curDenvLocal") (.int 1))] }
        "invAll"
        [ .call "enterDirectScopedMark" [] ]
        "redTeamParamCacheDesyncKilledTest"
        (some "stepNeg_desync_param_cache"),
      addLifecycleRunMixin
        "directScopedMarkTailReplaceAndExitTest"
        [ .call "enterDirectScopedMark" [],
          .call "tailReplaceMark" [],
          .call "queryMarkFirstFast" [],
          .call "exitDirectScopedNormal" [],
          .call "enterDirectScopedBarrier" [],
          .call "exitDirectScopedNormal" [] ]
        "invAll"
        (some (QntExpr.not (QntExpr.var "guardActive"))) ]

def srfi226DirectScopedMarksExtEntry : LoadedExtensionEntry :=
  mkLoadedExtensionEntry
    "modern-design/srfi-226-fibers/quint/srfi226_direct_scoped_marks_ext.qnt"
    "srfi226_direct_scoped_marks_ext"
    "modern-design/srfi-226-fibers/quint/srfi226_direct_scoped_marks_barriers_and_fast_first.qnt"
    "srfi226_direct_scoped_marks_barriers_and_fast_first"
    "invAll"
    srfi226DirectScopedMarksBaseVars
    ["stepNeg_install_escape_k_on_guard", "stepNeg_desync_param_cache"]
    "common/lean/QuintSrfi226AndWeakExtensions.lean"
    srfi226DirectScopedMarksExtSpec

/-! ## 5. SRFI-226 Zero-Clone Rebind & Sparse One-Shot Clear -/

private def srfi226ZeroCloneRebindBaseVars : List String :=
  [ "origScope", "outerScope", "curEh", "subEh", "fastTarget", "fullTarget",
    "cellState", "slotSubK", "slotPrefix", "slotMarks", "slotHandlers", "slotDelta",
    "satbActive", "satbMissed" ]

def srfi226ZeroCloneRebindExtSpec : QntSpec :=
  buildLoadedExtension
    "srfi226_zero_clone_rebind_ext"
    "./srfi226_zero_clone_rebind_and_sparse_osc_clear"
    "srfi226_zero_clone_rebind_and_sparse_osc_clear"
    srfi226ZeroCloneRebindBaseVars
    [ addFaultAndRefutationMixin
        { name := "buggy_skip_sparse_slot_clear",
          guards := [QntExpr.eq (QntExpr.var "cellState") (.int 0)],
          updates := [("cellState", .int 1)] }
        "AllInvariants"
        [ .call "captureFreshCell" [] ]
        "redTeamConsumedCellRetainsPinnedSubKKilledTest"
        (some "stepNeg_skip_sparse_slot_clear"),
      addFaultAndRefutationMixin
        { name := "buggy_omit_satb_barrier_on_clear",
          guards := [QntExpr.eq (QntExpr.var "cellState") (.int 0)],
          updates :=
            [ ("cellState", .int 1),
              ("slotSubK", .int 0),
              ("slotPrefix", .int 0),
              ("slotMarks", .int 0),
              ("slotHandlers", .int 0),
              ("slotDelta", .int 0),
              ("satbMissed", .bool true) ] }
        "AllInvariants"
        [ .call "captureFreshCell" [] ]
        "redTeamMissedSatbBarrierOnSparseClearKilledTest"
        (some "stepNeg_omit_satb_barrier_on_clear"),
      addLifecycleRunMixin
        "zeroCloneRebindAndSparseClearLifecycleTest"
        [ .call "testTopPromptRebind" [],
          .call "testNestedPromptRebind" [],
          .call "captureFreshCell" [],
          .call "consumeAndSparseClear" [],
          .call "captureFreshCell" [],
          .call "promoteCell" [] ]
        "AllInvariants"
        (some (QntExpr.eq (QntExpr.var "cellState") (.int 2))) ]

def srfi226ZeroCloneRebindExtEntry : LoadedExtensionEntry :=
  mkLoadedExtensionEntry
    "modern-design/srfi-226-fibers/quint/srfi226_zero_clone_rebind_ext.qnt"
    "srfi226_zero_clone_rebind_ext"
    "modern-design/srfi-226-fibers/quint/srfi226_zero_clone_rebind_and_sparse_osc_clear.qnt"
    "srfi226_zero_clone_rebind_and_sparse_osc_clear"
    "AllInvariants"
    srfi226ZeroCloneRebindBaseVars
    ["stepNeg_skip_sparse_slot_clear", "stepNeg_omit_satb_barrier_on_clear"]
    "common/lean/QuintSrfi226AndWeakExtensions.lean"
    srfi226ZeroCloneRebindExtSpec

/-! ## 6. Weak-Table Overflow & SMP Serial-Number Registry -/

def weakTableOverflowAndSerialExtSpec : QntSpec :=
  buildLoadedExtension
    "weak_table_overflow_and_serial_ext"
    "./weak_table_overflow_and_serial"
    "weak_table_overflow_and_serial_smp"
    ["st"]
    [ addFaultAndRefutationMixin
        { name := "buggy_false_overwrite_serial",
          guards := [QntExpr.not (QntExpr.field (QntExpr.var "st") "falseOverwritten")],
          updates := [("st", .recordWith (QntExpr.var "st") [("falseOverwritten", .bool true)])] }
        "invAll"
        []
        "redTeamFalseOverwriteKilledTest"
        (some "stepNeg_false_overwrite_serial"),
      QntSpec.addRuns
        [ { name := "nominalOverflowGcAndSerialLifecycleTest",
            steps :=
              [ .call "gcStartMinorOverflow" [],
                .call "gcScanNextTableInCard" [], .call "gcFinishCard" [],
                .call "gcScanNextTableInCard" [], .call "gcScanNextTableInCard" [], .call "gcFinishCard" [],
                .call "gcScanNextTableInCard" [], .call "gcScanNextTableInCard" [], .call "gcFinishCard" [],
                .call "gcScanNextTableInCard" [], .call "gcFinishCard" [],
                .call "gcScanNextTableInCard" [], .call "gcFinishCard" [],
                .call "gcScanNextTableInCard" [], .call "gcFinishCard" [],
                .call "gcEnterCleanup" [],
                .call "gcCleanupStep" [], .call "gcCleanupStep" [], .call "gcCleanupStep" [],
                .call "gcCleanupStep" [], .call "gcCleanupStep" [], .call "gcCleanupStep" [],
                .call "serialStart" [.int 1, .int 2],
                .call "serialAcquireLock" [.int 1],
                .call "serialCheckAndDraft" [.int 1],
                .call "serialCheckAndDraft" [.int 1],
                .call "serialWriteFirstTable" [.int 1],
                .call "serialStwGcSync" [.int 1],
                .call "serialWriteSecondTableOk" [.int 1],
                .expect (QntExpr.var "invAll") ] },
          { name := "redTeamOverflowResetsCursorKilledTest",
            steps :=
              [ .call "initBug_OverflowResetsLastScannedEnd" [],
                .call "gcStartMinorOverflow" [],
                .call "gcScanNextTableInCard" [], .call "gcFinishCard" [],
                .call "gcScanNextTableInCard" [], .call "gcScanNextTableInCard" [], .call "gcFinishCard" [],
                .call "gcScanNextTableInCard" [],
                .expect (QntExpr.not (QntExpr.var "invAll")) ] },
          { name := "redTeamClippedVectorCursorKilledTest",
            steps :=
              [ .call "initBug_ClippedVectorSetsLastScannedEnd" [],
                .call "gcStartMinorOverflow" [],
                .call "gcScanNextTableInCard" [], .call "gcFinishCard" [],
                .call "gcScanNextTableInCard" [], .call "gcScanNextTableInCard" [], .call "gcFinishCard" [],
                .call "gcScanNextTableInCard" [], .call "gcScanNextTableInCard" [], .call "gcFinishCard" [],
                .call "gcScanNextTableInCard" [], .call "gcFinishCard" [],
                .call "gcScanNextTableInCard" [], .call "gcFinishCard" [],
                .call "gcScanNextTableInCard" [], .call "gcFinishCard" [],
                .call "gcEnterCleanup" [],
                .expect (QntExpr.not (QntExpr.var "invAll")) ] },
          { name := "redTeamSerialFalseOccupancyKilledTest",
            steps :=
              [ .call "initBug_SerialFalseOccupancy" [],
                .call "serialStart" [.int 1, .int 2],
                .call "serialAcquireLock" [.int 1],
                .call "serialCheckAndDraft" [.int 1],
                .call "serialWriteFirstTable" [.int 1],
                .expect (QntExpr.not (QntExpr.var "invAll")) ] },
          { name := "redTeamSerialOomLeaksLockKilledTest",
            steps :=
              [ .call "initBug_SerialOomLeaksLock" [],
                .call "serialStart" [.int 1, .int 2],
                .call "serialAcquireLock" [.int 1],
                .call "serialCheckAndDraft" [.int 1],
                .call "serialCheckAndDraft" [.int 1],
                .call "serialWriteFirstTable" [.int 1],
                .call "serialStwGcSync" [.int 1],
                .call "serialWriteSecondTableOom" [.int 1],
                .expect (QntExpr.not (QntExpr.var "invAll")) ] },
          { name := "redTeamSerialSpinBlocksStwGcKilledTest",
            steps :=
              [ .call "initBug_SerialSpinBlocksStwGc" [],
                .call "serialStart" [.int 1, .int 2],
                .call "serialAcquireLock" [.int 1],
                .call "serialStart" [.int 2, .int 3],
                .call "serialCheckAndDraft" [.int 1],
                .call "serialCheckAndDraft" [.int 1],
                .call "serialWriteFirstTable" [.int 1],
                .call "serialStwGcSync" [.int 1],
                .expect (QntExpr.not (QntExpr.var "invAll")) ] },
          { name := "redTeamUnsynchronizedSerialAssignKilledTest",
            steps :=
              [ .call "initBug_UnsynchronizedSerialAssign" [],
                .call "serialStart" [.int 1, .int 2],
                .call "serialStart" [.int 2, .int 2],
                .call "serialCheckAndDraft" [.int 1],
                .call "serialCheckAndDraft" [.int 1],
                .call "serialCheckAndDraft" [.int 2],
                .call "serialWriteFirstTable" [.int 1],
                .call "serialStwGcSync" [.int 1],
                .call "serialWriteSecondTableOk" [.int 1],
                .call "serialWriteFirstTable" [.int 2],
                .call "serialStwGcSync" [.int 2],
                .call "serialWriteSecondTableOk" [.int 2],
                .expect (QntExpr.not (QntExpr.var "invAll")) ] } ] ]

def weakTableOverflowAndSerialExtEntry : LoadedExtensionEntry :=
  mkLoadedExtensionEntry
    "modern-design/weak-admission-and-coverage/quint/weak_table_overflow_and_serial_ext.qnt"
    "weak_table_overflow_and_serial_ext"
    "modern-design/weak-admission-and-coverage/quint/weak_table_overflow_and_serial.qnt"
    "weak_table_overflow_and_serial_smp"
    "invAll"
    ["st"]
    ["stepNeg_false_overwrite_serial"]
    "common/lean/QuintSrfi226AndWeakExtensions.lean"
    weakTableOverflowAndSerialExtSpec

def srfi226AndWeakLoadedExtensions : List LoadedExtensionEntry :=
  [ srfi226ScopedPromptExtEntry,
    srfi226OneshotInspectExtEntry,
    srfi226DirectPromptReturnExtEntry,
    srfi226DirectScopedMarksExtEntry,
    srfi226ZeroCloneRebindExtEntry,
    weakTableOverflowAndSerialExtEntry ]

theorem srfi226ScopedPromptExt_is_extension :
    srfi226ScopedPromptExtSpec.moduleKind = .extension srfi226ScopedPromptBaseVars := rfl

theorem srfi226OneshotInspectExt_is_extension :
    srfi226OneshotInspectExtSpec.moduleKind = .extension srfi226OneshotInspectBaseVars := rfl

theorem srfi226DirectPromptReturnExt_is_extension :
    srfi226DirectPromptReturnExtSpec.moduleKind = .extension srfi226DirectPromptBaseVars := rfl

theorem srfi226DirectScopedMarksExt_is_extension :
    srfi226DirectScopedMarksExtSpec.moduleKind = .extension srfi226DirectScopedMarksBaseVars := rfl

theorem srfi226ZeroCloneRebindExt_is_extension :
    srfi226ZeroCloneRebindExtSpec.moduleKind = .extension srfi226ZeroCloneRebindBaseVars := rfl

theorem weakTableOverflowAndSerialExt_is_extension :
    weakTableOverflowAndSerialExtSpec.moduleKind = .extension ["st"] := rfl

end Gambit.Common.QuintSrfi226AndWeakExtensions
