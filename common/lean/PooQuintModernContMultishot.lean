import PooQuintTraits

/-!
  POO-Managed Split PR Tracks Domain Quint Specifications (`GambitProductionQuint`):
  Continuation Restore & Guard Admission and Oneshot/Multishot CAS Promotion
  & Modal Capability Regions.

  Migrates `continuation_restore_guards_interleaving` and
  `multishot_freeze_and_cap_interleaving` onto `LeanPoo.Quint` with automatic
  frame-condition synthesis and 6 surgical POO-derived mutants.
-/

namespace Gambit.Common.PooQuintModernContMultishot

open LeanPoo.Prototype
open LeanPoo.Object
open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open LeanPoo.Quint
open Gambit.Common.OwnershipAndPublication
open Gambit.Common.SafepointAndContextBoundary
open Gambit.Common.PooQuintTraits

@[inline] private def v (name : String) : QntExpr := .var name

inductive ContMultishotSuite
  | continuationRestoreGuards
  | multishotFreezeCap
  deriving DecidableEq

instance : C4Dispatch ContMultishotSuite where
  precedence
    | .continuationRestoreGuards => ["continuation_restore_guards"]
    | .multishotFreezeCap => ["modal_capability_region", "oneshot_multishot_cas"]

/-! ## 1. `continuation_restore_guards_interleaving` (1 POO Layer + 3 Mutants) -/

def continuationRestoreGuardsLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_no_frozen_mutation",
            expr := (v "mutated_frozen").not },
          { name := "inv_accepted_bounds",
            expr := ((v "outcome").eq (.str "accepted")).implies
              ((v "frozen").and
                ((((v "oversize").not).and
                  ((((v "alloc_failed").not).and
                    (((v "slot0_ready").and
                      (((v "slot1_ready").and
                        ((((QntExpr.int 4).le (v "r0")).and
                          ((((QntExpr.int 4).le (v "r1")).and
                            (((((v "r0").add (.int 8)).le (v "cap0")).and
                              (((v "r1").add (.int 8)).le (v "cap1"))))))))))))))))) } ],
      QntSpec.addActions
        [ { name := "freeze_normal",
            guards := [(v "frozen").not],
            updates := [("frozen", .bool true), ("oversize", .bool false)] },
          { name := "freeze_oversize",
            guards := [(v "frozen").not],
            updates := [("frozen", .bool true), ("oversize", .bool true)] },
          { name := "prepare_slot0",
            guards :=
              [ v "frozen", (v "outcome").eq (.str "pending"),
                (v "slot0_ready").not, (v "oversize").not ],
            updates := [("r0", .int 4), ("cap0", .int 16), ("slot0_ready", .bool true)] },
          { name := "prepare_slot1",
            guards :=
              [ v "frozen", (v "outcome").eq (.str "pending"),
                (v "slot1_ready").not, (v "oversize").not ],
            updates := [("r1", .int 6), ("cap1", .int 16), ("slot1_ready", .bool true)] },
          { name := "seal_accept",
            guards :=
              [ v "frozen", (v "outcome").eq (.str "pending"),
                v "slot0_ready", v "slot1_ready",
                ((v "oversize").not).and ((v "alloc_failed").not) ],
            updates := [("outcome", .str "accepted")] },
          { name := "seal_reject",
            guards := [v "frozen", (v "outcome").eq (.str "pending")],
            updates := [("outcome", .str "rejected")] },
          { name := "alloc_fail",
            guards := [(v "outcome").eq (.str "pending")],
            updates := [("alloc_failed", .bool true), ("outcome", .str "rejected")] },
          { name := "try_mutate",
            guards := [v "frozen"],
            updates := [("mutated_frozen", v "mutated_frozen")] },
          { name := "stutter", guards := [], updates := [] } ],
      QntSpec.addVars
        [ { name := "frozen", ty := .bool, init := .bool false },
          { name := "oversize", ty := .bool, init := .bool false },
          { name := "alloc_failed", ty := .bool, init := .bool false },
          { name := "slot0_ready", ty := .bool, init := .bool false },
          { name := "slot1_ready", ty := .bool, init := .bool false },
          { name := "r0", ty := .int, init := .int 0 },
          { name := "r1", ty := .int, init := .int 0 },
          { name := "cap0", ty := .int, init := .int 0 },
          { name := "cap1", ty := .int, init := .int 0 },
          { name := "outcome", ty := .str, init := .str "pending" },
          { name := "mutated_frozen", ty := .bool, init := .bool false } ] ]

private def continuationRestoreGuardsRegistry : List (String × QntSpec.Mixin) :=
  [("continuation_restore_guards", continuationRestoreGuardsLayer)]

def continuationRestoreGuardsSpec : QntSpec :=
  composeSpecByC4 continuationRestoreGuardsRegistry ContMultishotSuite.continuationRestoreGuards
    (QntSpec.empty "continuation_restore_guards_interleaving")

def negCrRestoreHeadroom : QntSpec :=
  QntSpec.deriveMutant continuationRestoreGuardsSpec "neg_cr_restore_headroom"
    [ QntSpec.replaceActionUpdate "prepare_slot0" "r0" (.int 2),
      QntSpec.replaceActionUpdate "prepare_slot0" "cap0" (.int 8),
      QntSpec.replaceActionUpdate "prepare_slot1" "r1" (.int 10),
      QntSpec.replaceActionUpdate "prepare_slot1" "cap1" (.int 12) ]

def negCrRestoreOversizeAccept : QntSpec :=
  QntSpec.deriveMutant continuationRestoreGuardsSpec "neg_cr_restore_oversize_accept"
    [ QntSpec.dropActionGuard "prepare_slot0" 3,
      QntSpec.dropActionGuard "prepare_slot1" 3,
      QntSpec.dropActionGuard "seal_accept" 4,
      QntSpec.replaceActionUpdate "alloc_fail" "outcome" (v "outcome") ]

def negCrRestoreMutateFrozen : QntSpec :=
  QntSpec.deriveMutant continuationRestoreGuardsSpec "neg_cr_restore_mutate_frozen"
    [QntSpec.replaceActionUpdate "try_mutate" "mutated_frozen" (.bool true)]

def continuationRestoreGuardsProjection :
    BoundedQuintProjection OwnershipTransferState OwnershipTransferEffect where
  protocol := ownershipTransferProtocol
  positiveSpec := continuationRestoreGuardsSpec
  mutants :=
    [ negCrRestoreHeadroom,
      negCrRestoreOversizeAccept,
      negCrRestoreMutateFrozen ]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintModernContMultishot.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Continuation restore & guard admission interleaving (3 POO mutants, zero `sed`)."

/-! ## 2. `multishot_freeze_and_cap_interleaving` (2 POO Layers + 3 Mutants) -/

def oneshotMultishotCasLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_oneshot_mutex",
            expr := ((v "oneshot_wins").le (.int 1)).and
              ((((v "t1_resumed").and (v "t2_resumed")).not).and
                (((v "cont_state").eq (.int 1)).implies ((v "replay_count").eq (.int 0)))) },
          { name := "inv_frozen_immutable",
            expr := ((v "cont_state").eq (.int 2)).implies
              (((v "oneshot_wins").eq (.int 0)).and ((v "inplace_writes").eq (.int 0))) } ],
      QntSpec.addActions
        [ { name := "t1_cas_oneshot",
            guards := [(v "cont_state").eq (.int 0), (v "t1_resumed").not],
            updates :=
              [ ("cont_state", .int 1),
                ("t1_resumed", .bool true),
                ("oneshot_wins", (v "oneshot_wins").add (.int 1)) ] },
          { name := "t2_cas_oneshot",
            guards := [(v "cont_state").eq (.int 0), (v "t2_resumed").not],
            updates :=
              [ ("cont_state", .int 1),
                ("t2_resumed", .bool true),
                ("oneshot_wins", (v "oneshot_wins").add (.int 1)) ] },
          { name := "cas_freeze_promote",
            guards := [(v "cont_state").eq (.int 0)],
            updates := [("cont_state", .int 2), ("inplace_writes", .int 0)] },
          { name := "concurrent_replay",
            guards := [(v "cont_state").eq (.int 2), (v "replay_count").lt (.int 3)],
            updates := [("replay_count", (v "replay_count").add (.int 1))] },
          { name := "stutter", guards := [], updates := [] } ],
      QntSpec.addVars
        [ { name := "cont_state", ty := .int, init := .int 0 },
          { name := "t1_resumed", ty := .bool, init := .bool false },
          { name := "t2_resumed", ty := .bool, init := .bool false },
          { name := "oneshot_wins", ty := .int, init := .int 0 },
          { name := "replay_count", ty := .int, init := .int 0 },
          { name := "inplace_writes", ty := .int, init := .int 0 } ] ]

def modalCapabilityRegionLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_capability_scoped",
            expr := (v "active_cap_max").le (v "region_depth") } ],
      QntSpec.addActions
        [ { name := "enter_region",
            guards := [(v "region_depth").lt (.int 3)],
            updates := [("region_depth", (v "region_depth").add (.int 1))] },
          { name := "mint_capability",
            guards := [(v "region_depth").gt (.int 0)],
            updates := [("active_cap_max", v "region_depth")] },
          { name := "revoke_top_capability",
            guards := [(v "active_cap_max").gt (.int 0)],
            updates := [("active_cap_max", (v "active_cap_max").sub (.int 1))] },
          { name := "exit_region",
            guards := [(v "region_depth").gt (.int 0), (v "active_cap_max").lt (v "region_depth")],
            updates := [("region_depth", (v "region_depth").sub (.int 1))] } ],
      QntSpec.addVars
        [ { name := "region_depth", ty := .int, init := .int 0 },
          { name := "active_cap_max", ty := .int, init := .int 0 } ] ]

private def multishotFreezeCapRegistry : List (String × QntSpec.Mixin) :=
  [ ("oneshot_multishot_cas", oneshotMultishotCasLayer),
    ("modal_capability_region", modalCapabilityRegionLayer) ]

def multishotFreezeCapSpec : QntSpec :=
  composeSpecByC4 multishotFreezeCapRegistry ContMultishotSuite.multishotFreezeCap
    (QntSpec.empty "multishot_freeze_and_cap_interleaving")

def negMfDoubleOneshotResume : QntSpec :=
  QntSpec.deriveMutant multishotFreezeCapSpec "neg_mf_double_oneshot_resume"
    [QntSpec.dropActionGuard "t2_cas_oneshot" 0]

def negMfInplaceRewindOnFrozen : QntSpec :=
  QntSpec.deriveMutant multishotFreezeCapSpec "neg_mf_inplace_rewind_on_frozen"
    [ QntSpec.injectAction
        { name := "mutant_inplace_rewind_on_frozen",
          guards := [(v "cont_state").eq (.int 2)],
          updates := [("inplace_writes", (v "inplace_writes").add (.int 1))] } ]

def negMfCapabilityEscapesRegion : QntSpec :=
  QntSpec.deriveMutant multishotFreezeCapSpec "neg_mf_capability_escapes_region"
    [QntSpec.dropActionGuard "exit_region" 1]

def multishotFreezeCapProjection :
    BoundedQuintProjection OwnershipTransferState OwnershipTransferEffect where
  protocol := ownershipTransferProtocol
  positiveSpec := multishotFreezeCapSpec
  mutants :=
    [ negMfDoubleOneshotResume,
      negMfInplaceRewindOnFrozen,
      negMfCapabilityEscapesRegion ]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintModernContMultishot.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Oneshot vs. Multishot CAS promotion race and modal capability region LIFO\n" ++
    "// escape prevention (3 POO-derived mutants, zero `sed`)."

/-! ## 3. Kernel-Checked Frame Coverage & Mutant Oracle-Preservation Proofs -/

theorem cont_multishot_frames_sound :
    (∀ act ∈ continuationRestoreGuardsSpec.actions, ∀ s,
      s ∈ continuationRestoreGuardsSpec.frameVars act → s ∉ act.updatedVars) ∧
    (∀ act ∈ multishotFreezeCapSpec.actions, ∀ s,
      s ∈ multishotFreezeCapSpec.frameVars act → s ∉ act.updatedVars) :=
  ⟨fun act _ s hv => frameVars_disjoint_updates continuationRestoreGuardsSpec act s hv,
   fun act _ s hv => frameVars_disjoint_updates multishotFreezeCapSpec act s hv⟩

theorem cont_multishot_mutants_preserve_oracles :
    negCrRestoreHeadroom.invariants = continuationRestoreGuardsSpec.invariants ∧
    negCrRestoreOversizeAccept.invariants = continuationRestoreGuardsSpec.invariants ∧
    negCrRestoreMutateFrozen.invariants = continuationRestoreGuardsSpec.invariants ∧
    negMfDoubleOneshotResume.invariants = multishotFreezeCapSpec.invariants ∧
    negMfInplaceRewindOnFrozen.invariants = multishotFreezeCapSpec.invariants ∧
    negMfCapabilityEscapesRegion.invariants = multishotFreezeCapSpec.invariants := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (QntSpec.deriveMutant_preserves_oracle continuationRestoreGuardsSpec _ _
      (by simp [QntSpec.replaceActionUpdate_oraclePreserving])).2
  · exact (QntSpec.deriveMutant_preserves_oracle continuationRestoreGuardsSpec _ _
      (by simp [QntSpec.dropActionGuard_oraclePreserving, QntSpec.replaceActionUpdate_oraclePreserving])).2
  · exact (QntSpec.deriveMutant_preserves_oracle continuationRestoreGuardsSpec _ _
      (by simp [QntSpec.replaceActionUpdate_oraclePreserving])).2
  · exact (QntSpec.deriveMutant_preserves_oracle multishotFreezeCapSpec _ _
      (by simp [QntSpec.dropActionGuard_oraclePreserving])).2
  · exact (QntSpec.deriveMutant_preserves_oracle multishotFreezeCapSpec _ _
      (by simp [QntSpec.injectAction_oraclePreserving])).2
  · exact (QntSpec.deriveMutant_preserves_oracle multishotFreezeCapSpec _ _
      (by simp [QntSpec.dropActionGuard_oraclePreserving])).2

end Gambit.Common.PooQuintModernContMultishot
