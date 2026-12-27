import PooQuintTraits

/-!
  POO-Managed Split PR Tracks Domain Quint Specifications (`GambitProductionQuint`):
  Frame Activation / Split Commit and VM Registry / Resize Transaction.

  Migrates `frame_activation_commit_interleaving` and `vm_registry_resize_interleaving`
  onto `LeanPoo.Quint` (`QntSpec.Mixin`, `composeSpecByC4`, `QntSpec.deriveMutant`, and
  `BoundedQuintProjection`) with automatic frame synthesis and 6 zero-`sed` mutants.
-/

namespace Gambit.Common.PooQuintModernFrameResize

open LeanPoo.Prototype
open LeanPoo.Object
open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open LeanPoo.Quint
open Gambit.Common.OwnershipAndPublication
open Gambit.Common.SafepointAndContextBoundary
open Gambit.Common.PooQuintTraits

@[inline] private def v (name : String) : QntExpr := .var name

inductive FrameResizeSuite
  | frameActivationCommit
  | vmRegistryResize
  deriving DecidableEq

instance : C4Dispatch FrameResizeSuite where
  precedence
    | .frameActivationCommit => ["frame_activation_commit"]
    | .vmRegistryResize => ["vm_registry_resize"]

/-! ## 1. `frame_activation_commit_interleaving` (1 POO Layer + 3 Mutants) -/

def frameActivationCommitLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_runtime_gc_excl",
            expr := ((v "runtime_gate").and (v "gc_active")).not },
          { name := "inv_single_grant",
            expr := ((v "local_grants").add (v "remote_grants")).le (.int 1) },
          { name := "inv_no_local_after_commit",
            expr := ((v "decision").eq (.str "committed")).implies
              ((v "local_grants").eq (.int 0)) },
          { name := "inv_single_copy",
            expr := ((v "copy_ops").le (.int 1)).and
              (((v "copy_ops").eq (.int 1)).implies ((v "copy_rev").eq (v "revision"))) } ],
      QntSpec.addActions
        [ { name := "enter_runtime",
            guards := [(v "runtime_gate").not, (v "gc_active").not],
            updates := [("runtime_gate", .bool true)] },
          { name := "leave_runtime",
            guards := [v "runtime_gate"],
            updates := [("runtime_gate", .bool false)] },
          { name := "allocate_copy",
            guards := [v "runtime_gate", (v "copy_ops").eq (.int 0)],
            updates :=
              [ ("copy_ops", (v "copy_ops").add (.int 1)),
                ("copy_rev", v "revision") ] },
          { name := "commit_split",
            guards :=
              [ v "runtime_gate", (v "copy_ops").eq (.int 1),
                (v "local_grants").eq (.int 0), (v "decision").eq (.str "undecided") ],
            updates := [("decision", .str "committed")] },
          { name := "grant_local",
            guards :=
              [ v "runtime_gate",
                ((v "decision").ne (.str "committed")).and
                  (((v "local_grants").add (v "remote_grants")).eq (.int 0)) ],
            updates := [("local_grants", (v "local_grants").add (.int 1))] },
          { name := "grant_remote",
            guards :=
              [ v "runtime_gate", (v "decision").eq (.str "committed"),
                ((v "local_grants").add (v "remote_grants")).eq (.int 0) ],
            updates := [("remote_grants", (v "remote_grants").add (.int 1))] },
          { name := "enter_gc",
            guards := [(v "gc_active").not, (v "runtime_gate").not],
            updates := [("gc_active", .bool true)] },
          { name := "forward_gc",
            guards := [v "gc_active", (v "revision").lt (.int 3)],
            updates :=
              [ ("revision", (v "revision").add (.int 1)),
                ("copy_rev",
                  QntExpr.ite ((v "copy_ops").eq (.int 1))
                    ((v "revision").add (.int 1)) (v "copy_rev")) ] },
          { name := "leave_gc",
            guards := [v "gc_active"],
            updates := [("gc_active", .bool false)] },
          { name := "stutter", guards := [], updates := [] } ],
      QntSpec.addVars
        [ { name := "runtime_gate", ty := .bool, init := .bool false },
          { name := "gc_active", ty := .bool, init := .bool false },
          { name := "copy_ops", ty := .int, init := .int 0 },
          { name := "copy_rev", ty := .int, init := .int 0 },
          { name := "revision", ty := .int, init := .int 0 },
          { name := "local_grants", ty := .int, init := .int 0 },
          { name := "remote_grants", ty := .int, init := .int 0 },
          { name := "decision", ty := .str, init := .str "undecided" } ] ]

private def frameActivationCommitRegistry : List (String × QntSpec.Mixin) :=
  [("frame_activation_commit", frameActivationCommitLayer)]

def frameActivationCommitSpec : QntSpec :=
  composeSpecByC4 frameActivationCommitRegistry FrameResizeSuite.frameActivationCommit
    (QntSpec.empty "frame_activation_commit_interleaving")

def negFcDualGrant : QntSpec :=
  QntSpec.deriveMutant frameActivationCommitSpec "neg_fc_dual_grant"
    [ QntSpec.overrideAction "grant_local" fun a =>
        { a with guards := [v "runtime_gate", (v "local_grants").lt (.int 2)] },
      QntSpec.overrideAction "grant_remote" fun a =>
        { a with guards :=
            [v "runtime_gate", (v "decision").eq (.str "committed"),
             (v "remote_grants").lt (.int 2)] } ]

def negFcGcRace : QntSpec :=
  QntSpec.deriveMutant frameActivationCommitSpec "neg_fc_gc_race"
    [ QntSpec.dropActionGuard "enter_runtime" 1,
      QntSpec.dropActionGuard "enter_gc" 1 ]

def negFcRecopy : QntSpec :=
  QntSpec.deriveMutant frameActivationCommitSpec "neg_fc_recopy"
    [ QntSpec.overrideAction "allocate_copy" fun a =>
        { a with guards := [v "runtime_gate", (v "copy_ops").lt (.int 2)] } ]

def frameActivationCommitProjection :
    BoundedQuintProjection SafepointLockState SafepointLockEffect where
  protocol := safepointLockProtocol
  positiveSpec := frameActivationCommitSpec
  mutants := [negFcDualGrant, negFcGcRace, negFcRecopy]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintModernFrameResize.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Frame activation, split commit & GC forwarding interleaving (3 POO mutants, zero `sed`)."

/-! ## 2. `vm_registry_resize_interleaving` (1 POO Layer + 3 Mutants) -/

def vmRegistryResizeLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_capacity_floor_respected",
            expr := (v "assigned").le (.int 6) },
          { name := "inv_publish_requires_all_created",
            expr := ((v "phase").eq (.str "published")).implies
              (((v "created_new").eq (v "pending_new")).and
                ((v "published_count").eq ((QntExpr.int 1).add (v "created_new")))) },
          { name := "inv_refund_requires_quiescence",
            expr := ((v "phase").eq (.str "refunded")).implies
              ((v "joined_new").eq (v "created_new")) } ],
      QntSpec.addActions
        [ { name := "reserve_grow",
            guards := [(v "phase").eq (.str "idle"), ((v "assigned").add (.int 4)).le (.int 6)],
            updates := [("phase", .str "reserved"), ("pending_new", .int 2)] },
          { name := "create_one_worker",
            guards :=
              [ ((v "phase").eq (.str "reserved")).or ((v "phase").eq (.str "creating")),
                (v "created_new").lt (v "pending_new") ],
            updates :=
              [ ("phase", .str "creating"),
                ("assigned", (v "assigned").add (.int 2)),
                ("created_new", (v "created_new").add (.int 1)) ] },
          { name := "publish_resize",
            guards := [(v "phase").eq (.str "creating"), (v "created_new").eq (v "pending_new")],
            updates :=
              [ ("phase", .str "published"),
                ("published_count", (QntExpr.int 1).add (v "pending_new")) ] },
          { name := "creation_failed_rollback",
            guards := [(v "phase").eq (.str "creating"), (v "created_new").lt (v "pending_new")],
            updates := [("phase", .str "rolling_back")] },
          { name := "join_rolled_back_worker",
            guards := [(v "phase").eq (.str "rolling_back"), (v "joined_new").lt (v "created_new")],
            updates := [("joined_new", (v "joined_new").add (.int 1))] },
          { name := "refund_capacity",
            guards := [(v "phase").eq (.str "rolling_back"), (v "joined_new").eq (v "created_new")],
            updates :=
              [ ("phase", .str "refunded"),
                ("assigned", .int 2),
                ("pending_new", .int 0) ] },
          { name := "stutter", guards := [], updates := [] } ],
      QntSpec.addVars
        [ { name := "phase", ty := .str, init := .str "idle" },
          { name := "assigned", ty := .int, init := .int 2 },
          { name := "pending_new", ty := .int, init := .int 0 },
          { name := "created_new", ty := .int, init := .int 0 },
          { name := "joined_new", ty := .int, init := .int 0 },
          { name := "published_count", ty := .int, init := .int 1 } ] ]

private def vmRegistryResizeRegistry : List (String × QntSpec.Mixin) :=
  [("vm_registry_resize", vmRegistryResizeLayer)]

def vmRegistryResizeSpec : QntSpec :=
  composeSpecByC4 vmRegistryResizeRegistry FrameResizeSuite.vmRegistryResize
    (QntSpec.empty "vm_registry_resize_interleaving")

def negVmrGrowWithoutCapacityFloor : QntSpec :=
  QntSpec.deriveMutant vmRegistryResizeSpec "neg_vmr_grow_without_capacity_floor"
    [ QntSpec.injectAction
        { name := "reserve_oversized_grow",
          guards := [(v "phase").eq (.str "idle")],
          updates := [("phase", .str "reserved"), ("pending_new", .int 3)] } ]

def negVmrPublishBeforeAllCreated : QntSpec :=
  QntSpec.deriveMutant vmRegistryResizeSpec "neg_vmr_publish_before_all_created"
    [ QntSpec.overrideAction "publish_resize" fun a =>
        { a with guards := [(v "phase").eq (.str "creating"), (v "created_new").gt (.int 0)] } ]

def negVmrRefundBeforeJoinQuiescence : QntSpec :=
  QntSpec.deriveMutant vmRegistryResizeSpec "neg_vmr_refund_before_join_quiescence"
    [QntSpec.dropActionGuard "refund_capacity" 1]

def vmRegistryResizeProjection :
    BoundedQuintProjection PublicationState PublicationEffect where
  protocol := monotonicPublicationProtocol
  positiveSpec := vmRegistryResizeSpec
  mutants :=
    [ negVmrGrowWithoutCapacityFloor,
      negVmrPublishBeforeAllCreated,
      negVmrRefundBeforeJoinQuiescence ]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintModernFrameResize.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// VM Registry & Resize Transaction: capacity floor, rollback join quiescence,\n" ++
    "// and safe capacity refund (3 POO-derived mutants, zero `sed`)."

/-! ## 3. Kernel-Checked Frame Coverage & Mutant Oracle-Preservation Proofs -/

theorem frame_resize_frames_sound :
    (∀ act ∈ frameActivationCommitSpec.actions, ∀ s,
      s ∈ frameActivationCommitSpec.frameVars act → s ∉ act.updatedVars) ∧
    (∀ act ∈ vmRegistryResizeSpec.actions, ∀ s,
      s ∈ vmRegistryResizeSpec.frameVars act → s ∉ act.updatedVars) :=
  ⟨fun act _ s hv => frameVars_disjoint_updates frameActivationCommitSpec act s hv,
   fun act _ s hv => frameVars_disjoint_updates vmRegistryResizeSpec act s hv⟩

theorem frame_resize_mutants_preserve_oracles :
    negFcDualGrant.invariants = frameActivationCommitSpec.invariants ∧
    negFcGcRace.invariants = frameActivationCommitSpec.invariants ∧
    negFcRecopy.invariants = frameActivationCommitSpec.invariants ∧
    negVmrGrowWithoutCapacityFloor.invariants = vmRegistryResizeSpec.invariants ∧
    negVmrPublishBeforeAllCreated.invariants = vmRegistryResizeSpec.invariants ∧
    negVmrRefundBeforeJoinQuiescence.invariants = vmRegistryResizeSpec.invariants := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (QntSpec.deriveMutant_preserves_oracle frameActivationCommitSpec _ _
      (by simp [QntSpec.overrideAction_oraclePreserving])).2
  · exact (QntSpec.deriveMutant_preserves_oracle frameActivationCommitSpec _ _
      (by simp [QntSpec.dropActionGuard_oraclePreserving])).2
  · exact (QntSpec.deriveMutant_preserves_oracle frameActivationCommitSpec _ _
      (by simp [QntSpec.overrideAction_oraclePreserving])).2
  · exact (QntSpec.deriveMutant_preserves_oracle vmRegistryResizeSpec _ _
      (by simp [QntSpec.injectAction_oraclePreserving])).2
  · exact (QntSpec.deriveMutant_preserves_oracle vmRegistryResizeSpec _ _
      (by simp [QntSpec.overrideAction_oraclePreserving])).2
  · exact (QntSpec.deriveMutant_preserves_oracle vmRegistryResizeSpec _ _
      (by simp [QntSpec.dropActionGuard_oraclePreserving])).2

end Gambit.Common.PooQuintModernFrameResize
