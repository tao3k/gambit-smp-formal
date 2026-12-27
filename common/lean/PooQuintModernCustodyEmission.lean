import PooQuintTraits

/-!
  POO-Managed Split PR Tracks Domain Quint Specifications (`GambitProductionQuint`):
  Dedicated Copy Leases, Dispatch Joint Custody, and Emission View Storage.

  Migrates three pure-scalar `pr-tracks/*/quint/` interleaving specifications onto
  `LeanPoo.Quint` (`QntSpec.Mixin`, `composeSpecByC4`, `QntSpec.deriveMutant`, and
  `BoundedQuintProjection`) with zero hand-copied frame conditions and zero `sed` mutants.
-/

namespace Gambit.Common.PooQuintModernCustodyEmission

open LeanPoo.Prototype
open LeanPoo.Object
open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open LeanPoo.Quint
open Gambit.Common.OwnershipAndPublication
open Gambit.Common.SafepointAndContextBoundary
open Gambit.Common.PooQuintTraits

@[inline] private def v (name : String) : QntExpr := .var name

inductive CustodyEmissionSuite
  | dedicatedCopyLeases
  | dispatchJointCustody
  | emissionViewStorage
  deriving DecidableEq

instance : C4Dispatch CustodyEmissionSuite where
  precedence
    | .dedicatedCopyLeases => ["dedicated_copy_leases"]
    | .dispatchJointCustody => ["dispatch_joint_custody"]
    | .emissionViewStorage => ["emission_window", "storage_reader_drain"]

/-! ## 1. `dedicated_copy_leases_interleaving` (1 POO Layer + 3 Mutants) -/

def dedicatedCopyLeasesLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_exclusive_owner",
            expr := (v "double_owner_bug").not },
          { name := "inv_capacity_conserved",
            expr := (((v "dedicated_bytes").ge (.int 0)).and ((v "free_bytes").ge (.int 0))).and
              (((v "dedicated_bytes").add (v "free_bytes")).eq (.int 4)) },
          { name := "inv_retire_drained",
            expr := (v "buffer_retired").implies
              (((v "lease_owner").eq (.int 0)).and ((v "dedicated_bytes").eq (.int 0))) } ],
      QntSpec.addActions
        [ { name := "w1_check",
            guards := [(v "w1_pc").eq (.int 0), (v "buffer_retired").not, (v "lease_owner").eq (.int 0)],
            updates := [("w1_pc", .int 1)] },
          { name := "w1_claim",
            guards :=
              [ (v "w1_pc").eq (.int 1),
                (v "buffer_retired").not,
                (v "lease_owner").eq (.int 0),
                (v "free_bytes").ge (.int 2) ],
            updates :=
              [ ("double_owner_bug", (v "double_owner_bug").or ((v "lease_owner").ne (.int 0))),
                ("lease_owner", .int 1),
                ("dedicated_bytes", (v "dedicated_bytes").add (.int 2)),
                ("free_bytes", (v "free_bytes").sub (.int 2)),
                ("w1_pc", .int 2) ] },
          { name := "w1_release",
            guards := [(v "w1_pc").eq (.int 2), (v "lease_owner").eq (.int 1)],
            updates :=
              [ ("lease_owner", .int 0),
                ("dedicated_bytes", .int 0),
                ("free_bytes", .int 4),
                ("w1_pc", .int 3) ] },
          { name := "w2_check",
            guards := [(v "w2_pc").eq (.int 0), (v "buffer_retired").not, (v "lease_owner").eq (.int 0)],
            updates := [("w2_pc", .int 1)] },
          { name := "w2_claim",
            guards :=
              [ (v "w2_pc").eq (.int 1),
                (v "buffer_retired").not,
                (v "lease_owner").eq (.int 0),
                (v "free_bytes").ge (.int 2) ],
            updates :=
              [ ("double_owner_bug", (v "double_owner_bug").or ((v "lease_owner").ne (.int 0))),
                ("lease_owner", .int 2),
                ("dedicated_bytes", (v "dedicated_bytes").add (.int 2)),
                ("free_bytes", (v "free_bytes").sub (.int 2)),
                ("w2_pc", .int 2) ] },
          { name := "w2_fallback",
            guards :=
              [ (v "w2_pc").eq (.int 1),
                (v "buffer_retired").not,
                (v "lease_owner").ne (.int 0) ],
            updates :=
              [ ("default_leases", (v "default_leases").add (.int 1)),
                ("w2_pc", .int 3) ] },
          { name := "burst_overcommit_claim",
            guards :=
              [ (v "buffer_retired").not,
                (v "lease_owner").eq (.int 0),
                (v "free_bytes").ge (.int 5) ],
            updates :=
              [ ("lease_owner", .int 1),
                ("dedicated_bytes", (v "dedicated_bytes").add (.int 5)),
                ("free_bytes", (v "free_bytes").sub (.int 5)) ] },
          { name := "w2_release",
            guards := [(v "w2_pc").eq (.int 2), (v "lease_owner").eq (.int 2)],
            updates :=
              [ ("lease_owner", .int 0),
                ("dedicated_bytes", .int 0),
                ("free_bytes", .int 4),
                ("w2_pc", .int 3) ] },
          { name := "retire_buffer",
            guards :=
              [ (v "buffer_retired").not,
                ((v "lease_owner").eq (.int 0)).and ((v "dedicated_bytes").eq (.int 0)) ],
            updates := [("buffer_retired", .bool true)] },
          { name := "stutter",
            guards := [],
            updates := [] } ],
      QntSpec.addVars
        [ { name := "lease_owner", ty := .int, init := .int 0 },
          { name := "dedicated_bytes", ty := .int, init := .int 0 },
          { name := "free_bytes", ty := .int, init := .int 4 },
          { name := "buffer_retired", ty := .bool, init := .bool false },
          { name := "default_leases", ty := .int, init := .int 0 },
          { name := "w1_pc", ty := .int, init := .int 0 },
          { name := "w2_pc", ty := .int, init := .int 0 },
          { name := "double_owner_bug", ty := .bool, init := .bool false } ] ]

private def dedicatedCopyLeasesRegistry : List (String × QntSpec.Mixin) :=
  [("dedicated_copy_leases", dedicatedCopyLeasesLayer)]

def dedicatedCopyLeasesSpec : QntSpec :=
  composeSpecByC4 dedicatedCopyLeasesRegistry CustodyEmissionSuite.dedicatedCopyLeases
    (QntSpec.empty "dedicated_copy_leases_interleaving")

def negDclSkipLeaseCas : QntSpec :=
  QntSpec.deriveMutant dedicatedCopyLeasesSpec "neg_dcl_skip_lease_cas"
    [ QntSpec.dropActionGuard "w2_claim" 2,
      QntSpec.dropActionGuard "w1_claim" 2 ]

def negDclSkipCapacityCap : QntSpec :=
  QntSpec.deriveMutant dedicatedCopyLeasesSpec "neg_dcl_skip_capacity_cap"
    [QntSpec.dropActionGuard "burst_overcommit_claim" 2]

def negDclRetireWithActiveLease : QntSpec :=
  QntSpec.deriveMutant dedicatedCopyLeasesSpec "neg_dcl_retire_with_active_lease"
    [QntSpec.dropActionGuard "retire_buffer" 1]

def dedicatedCopyLeasesProjection :
    BoundedQuintProjection PublicationState PublicationEffect where
  protocol := monotonicPublicationProtocol
  positiveSpec := dedicatedCopyLeasesSpec
  mutants :=
    [ negDclSkipLeaseCas,
      negDclSkipCapacityCap,
      negDclRetireWithActiveLease ]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintModernCustodyEmission.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Finite-state interleaving model for dedicated copy leases and default-lease fallback\n" ++
    "// (3 POO-derived mutants, zero `sed`)."

/-! ## 2. `dispatch_joint_custody_interleaving` (1 POO Layer + 3 Mutants) -/

def dispatchJointCustodyLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_dispatch_custody",
            expr := ((v "freeze_violation").not).and
              (((v "uaf_storage").not).and
                (((v "double_release").not).and
                  (((v "released_count").le (.int 1)).and
                    ((v "frozen").implies ((v "writer_leases").eq (.int 0)))))) } ],
      QntSpec.addActions
        [ { name := "enter_scope",
            guards := [v "storage_live", (v "live_scopes").lt (.int 3)],
            updates := [("live_scopes", (v "live_scopes").add (.int 1))] },
          { name := "leave_scope",
            guards := [(v "live_scopes").gt (.int 0), (v "writer_leases").eq (.int 0)],
            updates := [("live_scopes", (v "live_scopes").sub (.int 1))] },
          { name := "acquire_writer_lease",
            guards := [(v "live_scopes").gt (.int 0), (v "frozen").not, (v "writer_leases").lt (.int 2)],
            updates := [("writer_leases", (v "writer_leases").add (.int 1))] },
          { name := "release_writer_lease",
            guards := [(v "writer_leases").gt (.int 0)],
            updates := [("writer_leases", (v "writer_leases").sub (.int 1))] },
          { name := "gc_freeze_roots",
            guards := [(v "frozen").not, (v "writer_leases").eq (.int 0)],
            updates :=
              [ ("freeze_violation", (v "freeze_violation").or ((v "writer_leases").gt (.int 0))),
                ("frozen", .bool true) ] },
          { name := "gc_unfreeze_roots",
            guards := [v "frozen"],
            updates := [("frozen", .bool false)] },
          { name := "reclaim_storage",
            guards :=
              [ ((v "live_scopes").eq (.int 0)).and ((v "writer_leases").eq (.int 0)),
                (v "released_count").eq (.int 0) ],
            updates :=
              [ ("uaf_storage", (v "uaf_storage").or (((v "live_scopes").gt (.int 0)).or ((v "writer_leases").gt (.int 0)))),
                ("double_release", (v "double_release").or ((v "released_count").ge (.int 1))),
                ("storage_live", .bool false),
                ("released_count", (v "released_count").add (.int 1)) ] },
          { name := "stutter",
            guards := [],
            updates := [] } ],
      QntSpec.addVars
        [ { name := "live_scopes", ty := .int, init := .int 1 },
          { name := "writer_leases", ty := .int, init := .int 0 },
          { name := "frozen", ty := .bool, init := .bool false },
          { name := "storage_live", ty := .bool, init := .bool true },
          { name := "released_count", ty := .int, init := .int 0 },
          { name := "freeze_violation", ty := .bool, init := .bool false },
          { name := "uaf_storage", ty := .bool, init := .bool false },
          { name := "double_release", ty := .bool, init := .bool false } ] ]

private def dispatchJointCustodyRegistry : List (String × QntSpec.Mixin) :=
  [("dispatch_joint_custody", dispatchJointCustodyLayer)]

def dispatchJointCustodySpec : QntSpec :=
  composeSpecByC4 dispatchJointCustodyRegistry CustodyEmissionSuite.dispatchJointCustody
    (QntSpec.empty "dispatch_joint_custody_interleaving")

def negDjcFreezeWithActiveWriter : QntSpec :=
  QntSpec.deriveMutant dispatchJointCustodySpec "neg_djc_freeze_with_active_writer"
    [QntSpec.dropActionGuard "gc_freeze_roots" 1]

def negDjcFreeWithLiveScopes : QntSpec :=
  QntSpec.deriveMutant dispatchJointCustodySpec "neg_djc_free_with_live_scopes"
    [QntSpec.dropActionGuard "reclaim_storage" 0]

def negDjcDoubleRelease : QntSpec :=
  QntSpec.deriveMutant dispatchJointCustodySpec "neg_djc_double_release"
    [ QntSpec.overrideAction "reclaim_storage" fun a =>
        { a with guards :=
            [ ((v "live_scopes").eq (.int 0)).and ((v "writer_leases").eq (.int 0)),
              (v "released_count").lt (.int 2) ] } ]

def dispatchJointCustodyProjection :
    BoundedQuintProjection SafepointLockState SafepointLockEffect where
  protocol := safepointLockProtocol
  positiveSpec := dispatchJointCustodySpec
  mutants :=
    [ negDjcFreezeWithActiveWriter,
      negDjcFreeWithLiveScopes,
      negDjcDoubleRelease ]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintModernCustodyEmission.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Multi-actor interleaving specification for Dispatch Joint & Access Custody\n" ++
    "// (scope entry, writer leases, root freeze, and single release; 3 POO mutants)."

/-! ## 3. `emission_view_storage_interleaving` (2 POO Layers + 3 Mutants) -/

def emissionWindowLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_emission_window",
            expr := ((v "committed").le (v "written")).and ((v "written").le (.int 3)) },
          { name := "inv_transfer_frozen",
            expr := (v "authority_transferred").implies
              ((v "view_frozen").and ((v "committed").eq (v "written"))) } ],
      QntSpec.addActions
        [ { name := "emit_byte",
            guards := [(v "view_frozen").not, (v "written").lt (.int 3)],
            updates := [("written", (v "written").add (.int 1))] },
          { name := "commit_window",
            guards := [(v "committed").lt (v "written")],
            updates := [("committed", v "written")] },
          { name := "freeze_view",
            guards := [(v "view_frozen").not],
            updates := [("view_frozen", .bool true), ("committed", v "written")] },
          { name := "transfer_authority",
            guards :=
              [ (v "authority_transferred").not,
                (v "view_frozen").and ((v "committed").eq (v "written")) ],
            updates := [("authority_transferred", .bool true)] } ],
      QntSpec.addVars
        [ { name := "written", ty := .int, init := .int 0 },
          { name := "committed", ty := .int, init := .int 0 },
          { name := "view_frozen", ty := .bool, init := .bool false },
          { name := "authority_transferred", ty := .bool, init := .bool false } ] ]

def storageReaderDrainLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_reclaim_drained",
            expr := ((v "storage_reclaimed").implies
              ((v "authority_transferred").and ((v "readers").eq (.int 0)))).and
                ((v "reader_uaf_bug").not) } ],
      QntSpec.addActions
        [ { name := "reader_enter",
            guards := [(v "storage_reclaimed").not, (v "readers").lt (.int 2)],
            updates := [("readers", (v "readers").add (.int 1))] },
          { name := "reader_exit",
            guards := [(v "readers").gt (.int 0)],
            updates :=
              [ ("reader_uaf_bug", (v "reader_uaf_bug").or (v "storage_reclaimed")),
                ("readers", (v "readers").sub (.int 1)) ] },
          { name := "reclaim_storage",
            guards :=
              [ v "authority_transferred",
                (v "storage_reclaimed").not,
                (v "readers").eq (.int 0) ],
            updates :=
              [ ("storage_reclaimed", .bool true),
                ("reader_uaf_bug", (v "reader_uaf_bug").or ((v "readers").gt (.int 0))) ] },
          { name := "stutter",
            guards := [],
            updates := [] } ],
      QntSpec.addVars
        [ { name := "readers", ty := .int, init := .int 0 },
          { name := "storage_reclaimed", ty := .bool, init := .bool false },
          { name := "reader_uaf_bug", ty := .bool, init := .bool false } ] ]

private def emissionViewStorageRegistry : List (String × QntSpec.Mixin) :=
  [ ("emission_window", emissionWindowLayer),
    ("storage_reader_drain", storageReaderDrainLayer) ]

def emissionViewStorageSpec : QntSpec :=
  composeSpecByC4 emissionViewStorageRegistry CustodyEmissionSuite.emissionViewStorage
    (QntSpec.empty "emission_view_storage_interleaving")

def negEvsTransferBeforeFreeze : QntSpec :=
  QntSpec.deriveMutant emissionViewStorageSpec "neg_evs_transfer_before_freeze"
    [QntSpec.dropActionGuard "transfer_authority" 1]

def negEvsEmitAfterFreeze : QntSpec :=
  QntSpec.deriveMutant emissionViewStorageSpec "neg_evs_emit_after_freeze"
    [QntSpec.dropActionGuard "emit_byte" 0]

def negEvsReclaimWithReaders : QntSpec :=
  QntSpec.deriveMutant emissionViewStorageSpec "neg_evs_reclaim_with_readers"
    [QntSpec.dropActionGuard "reclaim_storage" 2]

def emissionViewStorageProjection :
    BoundedQuintProjection PublicationState PublicationEffect where
  protocol := monotonicPublicationProtocol
  positiveSpec := emissionViewStorageSpec
  mutants :=
    [ negEvsTransferBeforeFreeze,
      negEvsEmitAfterFreeze,
      negEvsReclaimWithReaders ]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintModernCustodyEmission.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Finite-state interleaving model for emission view freeze and node storage\n" ++
    "// authority transfer (3 POO-derived mutants, zero `sed`)."


/-! ## Oracle Preservation & Frame Soundness Theorems -/

theorem modern_custody_emission_frame_sound :
    ((∀ act ∈ dedicatedCopyLeasesSpec.actions, ∀ s ∈ dedicatedCopyLeasesSpec.frameVars act, s ∉ act.updatedVars) ∧
     (∀ act ∈ dedicatedCopyLeasesSpec.actions, ∀ s ∈ dedicatedCopyLeasesSpec.vars,
       s.name ∈ act.updatedVars ∨ s.name ∈ dedicatedCopyLeasesSpec.frameVars act)) ∧
    ((∀ act ∈ dispatchJointCustodySpec.actions, ∀ s ∈ dispatchJointCustodySpec.frameVars act, s ∉ act.updatedVars) ∧
     (∀ act ∈ dispatchJointCustodySpec.actions, ∀ s ∈ dispatchJointCustodySpec.vars,
       s.name ∈ act.updatedVars ∨ s.name ∈ dispatchJointCustodySpec.frameVars act)) ∧
    ((∀ act ∈ emissionViewStorageSpec.actions, ∀ s ∈ emissionViewStorageSpec.frameVars act, s ∉ act.updatedVars) ∧
     (∀ act ∈ emissionViewStorageSpec.actions, ∀ s ∈ emissionViewStorageSpec.vars,
       s.name ∈ act.updatedVars ∨ s.name ∈ emissionViewStorageSpec.frameVars act)) :=
  ⟨⟨fun act _ s hv => frameVars_disjoint_updates dedicatedCopyLeasesSpec act s hv,
    fun act _ s hv => frameVars_cover_all_vars dedicatedCopyLeasesSpec act s hv⟩,
   ⟨fun act _ s hv => frameVars_disjoint_updates dispatchJointCustodySpec act s hv,
    fun act _ s hv => frameVars_cover_all_vars dispatchJointCustodySpec act s hv⟩,
   ⟨fun act _ s hv => frameVars_disjoint_updates emissionViewStorageSpec act s hv,
    fun act _ s hv => frameVars_cover_all_vars emissionViewStorageSpec act s hv⟩⟩

theorem modern_custody_emission_mutants_preserve_oracles :
    (negDclSkipLeaseCas.vars = dedicatedCopyLeasesSpec.vars ∧
      negDclSkipLeaseCas.invariants = dedicatedCopyLeasesSpec.invariants) ∧
    (negDclSkipCapacityCap.vars = dedicatedCopyLeasesSpec.vars ∧
      negDclSkipCapacityCap.invariants = dedicatedCopyLeasesSpec.invariants) ∧
    (negDclRetireWithActiveLease.vars = dedicatedCopyLeasesSpec.vars ∧
      negDclRetireWithActiveLease.invariants = dedicatedCopyLeasesSpec.invariants) ∧
    (negDjcFreezeWithActiveWriter.vars = dispatchJointCustodySpec.vars ∧
      negDjcFreezeWithActiveWriter.invariants = dispatchJointCustodySpec.invariants) ∧
    (negDjcFreeWithLiveScopes.vars = dispatchJointCustodySpec.vars ∧
      negDjcFreeWithLiveScopes.invariants = dispatchJointCustodySpec.invariants) ∧
    (negDjcDoubleRelease.vars = dispatchJointCustodySpec.vars ∧
      negDjcDoubleRelease.invariants = dispatchJointCustodySpec.invariants) ∧
    (negEvsTransferBeforeFreeze.vars = emissionViewStorageSpec.vars ∧
      negEvsTransferBeforeFreeze.invariants = emissionViewStorageSpec.invariants) ∧
    (negEvsEmitAfterFreeze.vars = emissionViewStorageSpec.vars ∧
      negEvsEmitAfterFreeze.invariants = emissionViewStorageSpec.invariants) ∧
    (negEvsReclaimWithReaders.vars = emissionViewStorageSpec.vars ∧
      negEvsReclaimWithReaders.invariants = emissionViewStorageSpec.invariants) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl <;> exact QntSpec.dropActionGuard_oraclePreserving _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm; simp only [List.mem_singleton] at hm; subst hm; exact QntSpec.dropActionGuard_oraclePreserving _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm; simp only [List.mem_singleton] at hm; subst hm; exact QntSpec.dropActionGuard_oraclePreserving _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm; simp only [List.mem_singleton] at hm; subst hm; exact QntSpec.dropActionGuard_oraclePreserving _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm; simp only [List.mem_singleton] at hm; subst hm; exact QntSpec.dropActionGuard_oraclePreserving _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm; simp only [List.mem_singleton] at hm; subst hm; exact QntSpec.overrideAction_oraclePreserving _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm; simp only [List.mem_singleton] at hm; subst hm; exact QntSpec.dropActionGuard_oraclePreserving _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm; simp only [List.mem_singleton] at hm; subst hm; exact QntSpec.dropActionGuard_oraclePreserving _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm; simp only [List.mem_singleton] at hm; subst hm; exact QntSpec.dropActionGuard_oraclePreserving _ _

end Gambit.Common.PooQuintModernCustodyEmission
