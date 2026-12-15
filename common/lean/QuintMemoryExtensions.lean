import QuintLoadedMixins

/-!
  Zero-Rewrite Loaded-Quint Extensions Over Section 20 (GC & Memory) On-Disk `.qnt` Specs.

  Inherits real on-disk `.qnt` protocols directly via `LeanPoo.Quint.Loader`
  (`QntSpec.inheritFromFile`) and composes reusable `QuintLoadedMixins` with:
  - Automatic frame synthesis over 100% of imported base `var`s (verified against disk
    by `gambit-quint-emit --check` via `LeanPoo.Quint.loadQuintFile`).
  - Deterministic positive lifecycle runs + deterministic red-team refutation runs.
  - Live `stepNeg_*` inline mutant steps executed as randomized `[NEG-SIM]` attacks by
    `gambit-quint-emit --load`.
-/

namespace Gambit.Common.QuintMemoryExtensions

open LeanPoo.Quint
open Gambit.Common.QuintLoadedMixins

@[inline] private def v (name : String) : QntExpr := .var name

/-! ## 1. Generational Nursery From-Space Reclaim (`gc_fromspace_reclaim.qnt`, 21 vars) -/

private def gcFromspaceReclaimBaseVars : List String :=
  [ "phase", "destHalf", "allDrained", "sourcePins", "customAlloc",
    "nbSections", "pageSize", "baseOffset", "policy",
    "physMemBytes", "cpuCount", "minHeapBytes", "maxHeapBytes",
    "headerIntact", "destDataIntact", "metadataIntact", "liveSourceIntact",
    "reclaimOps", "lastPlo", "lastPhi", "lastReclaimedHalf" ]

def gcFromspaceReclaimExtSpec : QntSpec :=
  buildLoadedExtension
    "gc_fromspace_reclaim_ext"
    "./gc_fromspace_reclaim"
    "gc_fromspace_reclaim"
    gcFromspaceReclaimBaseVars
    [ addFaultAndRefutationMixin
        { name := "buggy_reclaim_while_source_pinned",
          guards :=
            [ (v "phase").eq (.str "DRAINING"),
              (v "sourcePins").gt (.int 0) ],
          updates :=
            [ ("liveSourceIntact", .bool false),
              ("lastReclaimedHalf", (QntExpr.int 1).sub (v "destHalf")) ] }
        "safetyInv"
        [ .call "beginStwCollection" [.int 1] ]
        "redTeamPinnedSourceReclaimKilledTest"
        (some "stepNeg_reclaim_while_source_pinned"),
      addFaultAndRefutationMixin
        { name := "buggy_reclaim_custom_alloc_section",
          guards :=
            [ (v "phase").eq (.str "DRAINING"),
              v "customAlloc" ],
          updates :=
            [ ("lastReclaimedHalf", (QntExpr.int 1).sub (v "destHalf")),
              ("reclaimOps", (v "reclaimOps").add (.int 1)) ] }
        "safetyInv"
        [ .call "configureGeometry"
            [.int 16384, .int 40, .bool true, .int 64, .int 0,
             .int 34359738368, .int 12, .int 2097152, .int 0],
          .call "beginStwCollection" [.int 0] ]
        "redTeamCustomAllocReclaimKilledTest"
        (some "stepNeg_reclaim_custom_alloc_section"),
      addLifecycleRunMixin
        "safeStwDrainRetireResumeTest"
        [ .call "beginStwCollection" [.int 1],
          .call "releaseSourcePin" [],
          .call "finishDrain" [],
          .call "retireAndMaybeReclaim" [],
          .call "resumeMutators" [.int 64] ]
        "safetyInv"
        (some ((v "phase").eq (.str "MUTATING"))) ]

def gcFromspaceReclaimExtEntry : LoadedExtensionEntry :=
  mkLoadedExtensionEntry
    "modern-design/generational-nursery/quint/gc_fromspace_reclaim_ext.qnt"
    "gc_fromspace_reclaim_ext"
    "modern-design/generational-nursery/quint/gc_fromspace_reclaim.qnt"
    "gc_fromspace_reclaim"
    "safetyInv"
    gcFromspaceReclaimBaseVars
    ["stepNeg_reclaim_while_source_pinned", "stepNeg_reclaim_custom_alloc_section"]
    "common/lean/QuintMemoryExtensions.lean"
    gcFromspaceReclaimExtSpec

/-! ## 2. Concurrent Major SATB Watermark & Fused Direct Switch (14 vars) -/

private def satbWatermarkFusedBaseVars : List String :=
  [ "satbActive", "satbBufYoung", "satbBufMature", "shadedMature", "liveAtInitMark",
    "conts", "fks", "rxFastFk", "ctxLifoFk", "dqFks",
    "faultDanglingFk", "faultLostWakeup", "faultLostMature", "faultYoungDeref" ]

def satbWatermarkFusedExtSpec : QntSpec :=
  buildLoadedExtension
    "satb_watermark_fused_switch_ext"
    "./satb_watermark_fused_direct_switch_smp"
    "satb_watermark_fused_direct_switch_smp"
    satbWatermarkFusedBaseVars
    [ addFaultAndRefutationMixin
        { name := "buggy_remark_drop_unshaded_mature",
          guards :=
            [ v "satbActive" ],
          updates :=
            [ ("satbActive", .bool false),
              ("faultLostMature", .bool true) ] }
        "invAll"
        [ .call "startSatbMajor" [] ]
        "redTeamDropUnshadedMatureKilledTest"
        (some "stepNeg_remark_drop_unshaded_mature"),
      addFaultAndRefutationMixin
        { name := "buggy_push_young_stack_into_satb",
          guards :=
            [ v "satbActive" ],
          updates :=
            [ ("faultYoungDeref", .bool true) ] }
        "invAll"
        [ .call "startSatbMajor" [] ]
        "redTeamYoungStackInSatbKilledTest"
        (some "stepNeg_push_young_stack_into_satb"),
      addLifecycleRunMixin
        "safeSatbCycleDrainAndRemarkTest"
        [ .call "startSatbMajor" [],
          .call "concurrentSatbDrain" [],
          .call "stwRemarkFinish" [] ]
        "invAll"
        (some ((v "satbActive").not)) ]

def satbWatermarkFusedExtEntry : LoadedExtensionEntry :=
  mkLoadedExtensionEntry
    "modern-design/concurrent-major/quint/satb_watermark_fused_switch_ext.qnt"
    "satb_watermark_fused_switch_ext"
    "modern-design/concurrent-major/quint/satb_watermark_fused_direct_switch_smp.qnt"
    "satb_watermark_fused_direct_switch_smp"
    "invAll"
    satbWatermarkFusedBaseVars
    ["stepNeg_remark_drop_unshaded_mature", "stepNeg_push_young_stack_into_satb"]
    "common/lean/QuintMemoryExtensions.lean"
    satbWatermarkFusedExtSpec

/-! ## 3. LXR-Immix Evacuation & Slab Lifecycle (`immix_evac_and_slab_lifecycle.qnt`) -/

private def immixEvacSlabBaseVars : List String := ["s"]

def immixEvacSlabExtSpec : QntSpec :=
  buildLoadedExtension
    "immix_evac_and_slab_lifecycle_ext"
    "./immix_evac_and_slab_lifecycle"
    "immix_evac_and_slab_lifecycle"
    immixEvacSlabBaseVars
    [ addExtensionHelpers
        [ "action stepNeg_evac_during_marking = any { step, buggyEvacDuringMarking }",
          "action stepNeg_slab_munmap_live = any { step, buggySlabMunmapLiveChunk }" ],
      addLifecycleRunMixin
        "safeMarkEvacAndSlabCycleTest"
        [ .call "safeEnterMarking" [],
          .call "safeFinishMarkingToIdle" [],
          .call "safeSelectiveEvacuate" [],
          .call "safeSlabAlloc" [.int 0],
          .call "safeSlabFree" [.int 0],
          .call "safeSlabPurgeEmpty" [] ]
        "inv",
      QntSpec.addRuns
        [ { name := "redTeamEvacDuringMarkingKilledTest",
            steps :=
              [ .call "safeEnterMarking" [],
                .call "buggyEvacDuringMarking" [],
                .expect (QntExpr.not (v "inv")) ] },
          { name := "redTeamSlabMunmapLiveKilledTest",
            steps :=
              [ .call "safeSlabAlloc" [.int 0],
                .call "buggySlabMunmapLiveChunk" [],
                .expect (QntExpr.not (v "inv")) ] } ] ]

def immixEvacSlabExtEntry : LoadedExtensionEntry :=
  mkLoadedExtensionEntry
    "modern-design/lxr-immix/quint/immix_evac_and_slab_lifecycle_ext.qnt"
    "immix_evac_and_slab_lifecycle_ext"
    "modern-design/lxr-immix/quint/immix_evac_and_slab_lifecycle.qnt"
    "immix_evac_and_slab_lifecycle"
    "inv"
    immixEvacSlabBaseVars
    ["stepNeg_evac_during_marking", "stepNeg_slab_munmap_live"]
    "common/lean/QuintMemoryExtensions.lean"
    immixEvacSlabExtSpec

/-! ## 4. Asymmetric GC Handshake Safepoint (`asymmetric_handshake_safepoint.qnt`, 4 vars) -/

private def asymmetricHandshakeBaseVars : List String :=
  [ "pState", "reqEpoch", "ackEpoch", "coordScanning" ]

def asymmetricHandshakeExtSpec : QntSpec :=
  buildLoadedExtension
    "asymmetric_handshake_safepoint_ext"
    "./asymmetric_handshake_safepoint"
    "asymmetric_handshake_safepoint"
    asymmetricHandshakeBaseVars
    [ addFaultAndRefutationMixin
        { name := "buggy_mutator_resume_during_coord_scan",
          guards :=
            [ (v "coordScanning").get (.int 1) ],
          updates :=
            [ ("pState", (v "pState").set (.int 1) (.str "RUNNING")) ] }
        "inv_all"
        [ .call "startEpoch" [],
          .call "enterFFI" [.int 1],
          .call "coordBeginFFIScan" [.int 1] ]
        "redTeamResumeDuringCoordScanKilledTest"
        (some "stepNeg_mutator_resume_during_coord_scan"),
      addFaultAndRefutationMixin
        { name := "buggy_ack_future_epoch",
          guards := [],
          updates :=
            [ ("ackEpoch", (v "ackEpoch").set (.int 1) ((v "reqEpoch").add (.int 1))) ] }
        "inv_all"
        []
        "redTeamAckFutureEpochKilledTest"
        (some "stepNeg_ack_future_epoch"),
      addLifecycleRunMixin
        "safeFfiCoordScanAndExitTest"
        [ .call "startEpoch" [],
          .call "enterFFI" [.int 1],
          .call "coordBeginFFIScan" [.int 1],
          .call "coordEndFFIScan" [.int 1],
          .call "exitFFI" [.int 1] ]
        "inv_all" ]

def asymmetricHandshakeExtEntry : LoadedExtensionEntry :=
  mkLoadedExtensionEntry
    "modern-design/asymmetric-gc-handshake/quint/asymmetric_handshake_safepoint_ext.qnt"
    "asymmetric_handshake_safepoint_ext"
    "modern-design/asymmetric-gc-handshake/quint/asymmetric_handshake_safepoint.qnt"
    "asymmetric_handshake_safepoint"
    "inv_all"
    asymmetricHandshakeBaseVars
    ["stepNeg_mutator_resume_during_coord_scan", "stepNeg_ack_future_epoch"]
    "common/lean/QuintMemoryExtensions.lean"
    asymmetricHandshakeExtSpec

/-! ## 5. FFI Roots & Pin Roster Lifecycle (`pin_roster_lifecycle.qnt`) -/

private def pinRosterBaseVars : List String := ["s"]

def pinRosterExtSpec : QntSpec :=
  buildLoadedExtension
    "pin_roster_lifecycle_ext"
    "./pin_roster_lifecycle"
    "pin_roster_lifecycle"
    pinRosterBaseVars
    [ addFaultAndRefutationMixin
        { name := "buggy_retire_while_pinned",
          guards := [ QntExpr.field (v "s") "pin" ],
          updates :=
            [ ("s", QntExpr.recordWith (v "s") [("retired", .bool true)]) ] }
        "invSafe"
        [ .call "register" [],
          .call "loadHandle" [],
          .call "publishPin" [] ]
        "redTeamRetireWhilePinnedKilledTest"
        (some "stepNeg_retire_while_pinned"),
      addFaultAndRefutationMixin
        { name := "buggy_clear_pin_during_access",
          guards := [ QntExpr.field (v "s") "access" ],
          updates :=
            [ ("s", QntExpr.recordWith (v "s") [("pin", .bool false)]) ] }
        "invSafe"
        [ .call "register" [],
          .call "loadHandle" [],
          .call "publishPin" [],
          .call "beginAccess" [] ]
        "redTeamClearPinDuringAccessKilledTest"
        (some "stepNeg_clear_pin_during_access"),
      addLifecycleRunMixin
        "safeRegisterPinAccessRetireTest"
        [ .call "register" [],
          .call "loadHandle" [],
          .call "publishPin" [],
          .call "beginAccess" [],
          .call "finishAccess" [],
          .call "clearPin" [],
          .call "close" [],
          .call "requestExit" [],
          .call "confirmStop" [],
          .call "joinSuccess" [],
          .call "withdraw" [],
          .call "retire" [] ]
        "invSafe"
        (some (QntExpr.field (v "s") "retired")) ]

def pinRosterExtEntry : LoadedExtensionEntry :=
  mkLoadedExtensionEntry
    "modern-design/ffi-roots-and-oldgen-reclaim/quint/pin_roster_lifecycle_ext.qnt"
    "pin_roster_lifecycle_ext"
    "modern-design/ffi-roots-and-oldgen-reclaim/quint/pin_roster_lifecycle.qnt"
    "pin_roster_lifecycle"
    "invSafe"
    pinRosterBaseVars
    ["stepNeg_retire_while_pinned", "stepNeg_clear_pin_during_access"]
    "common/lean/QuintMemoryExtensions.lean"
    pinRosterExtSpec

/-! ## 6. Will Cut & Action Drain (`will_action_drain.qnt`) -/

private def willActionDrainBaseVars : List String := ["s"]

def willActionDrainExtSpec : QntSpec :=
  buildLoadedExtension
    "will_action_drain_ext"
    "./will_action_drain"
    "will_action_drain"
    willActionDrainBaseVars
    [ addFaultAndRefutationMixin
        { name := "buggy_issue_drain_cert_with_live_will",
          guards := [ (QntExpr.field (v "s") "weak").gt (.int 0) ],
          updates :=
            [ ("s", QntExpr.recordWith (v "s") [("issued", .bool true)]) ] }
        "invSafe"
        [ .call "reserveExternal" [],
          .call "commitWill" [] ]
        "redTeamPrematureDrainCertKilledTest"
        (some "stepNeg_issue_drain_cert_with_live_will"),
      addFaultAndRefutationMixin
        { name := "buggy_double_retire_will",
          guards := [ (QntExpr.field (v "s") "created").gt (.int 0) ],
          updates :=
            [ ("s", QntExpr.recordWith (v "s")
                [("retired", (QntExpr.field (v "s") "created").add (.int 1))]) ] }
        "invSafe"
        [ .call "reserveExternal" [],
          .call "commitWill" [] ]
        "redTeamDoubleRetireWillKilledTest"
        (some "stepNeg_double_retire_will"),
      addLifecycleRunMixin
        "safeWillReserveCommitExecuteTest"
        [ .call "reserveExternal" [],
          .call "commitWill" [],
          .call "makeExecutable" [],
          .call "dequeue" [],
          .call "loadOperands" [],
          .call "zapWillFields" [] ]
        "invSafe"
        (some ((QntExpr.field (v "s") "runnable").eq (.int 1))) ]

def willActionDrainExtEntry : LoadedExtensionEntry :=
  mkLoadedExtensionEntry
    "modern-design/will-cut-and-drain/quint/will_action_drain_ext.qnt"
    "will_action_drain_ext"
    "modern-design/will-cut-and-drain/quint/will_action_drain.qnt"
    "will_action_drain"
    "invSafe"
    willActionDrainBaseVars
    ["stepNeg_issue_drain_cert_with_live_will", "stepNeg_double_retire_will"]
    "common/lean/QuintMemoryExtensions.lean"
    willActionDrainExtSpec

/-- All Section 20 GC & Memory loaded-Quint extensions. -/
def memoryLoadedExtensions : List LoadedExtensionEntry :=
  [ gcFromspaceReclaimExtEntry,
    satbWatermarkFusedExtEntry,
    immixEvacSlabExtEntry,
    asymmetricHandshakeExtEntry,
    pinRosterExtEntry,
    willActionDrainExtEntry ]

theorem memoryLoadedExtensions_all_are_extensions :
    gcFromspaceReclaimExtSpec.moduleKind = .extension gcFromspaceReclaimBaseVars ∧
    satbWatermarkFusedExtSpec.moduleKind = .extension satbWatermarkFusedBaseVars ∧
    immixEvacSlabExtSpec.moduleKind = .extension immixEvacSlabBaseVars ∧
    asymmetricHandshakeExtSpec.moduleKind = .extension asymmetricHandshakeBaseVars ∧
    pinRosterExtSpec.moduleKind = .extension pinRosterBaseVars ∧
    willActionDrainExtSpec.moduleKind = .extension willActionDrainBaseVars :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Gambit.Common.QuintMemoryExtensions
