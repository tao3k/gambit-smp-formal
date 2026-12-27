import PooQuintTraits

/-!
  POO-Managed Split PR Tracks Domain Quint Specifications (`GambitProductionQuint`):
  Host Admission/Platform Leases, Lazy Split Node Pool, and NR Inflight Anchor.

  Migrates three pure-scalar `pr-tracks/*/quint/` interleaving specifications onto
  `LeanPoo.Quint` (`QntSpec.Mixin`, `composeSpecByC4`, `QntSpec.deriveMutant`, and
  `BoundedQuintProjection`) with zero hand-copied frame conditions and zero `sed` mutants.
-/

namespace Gambit.Common.PooQuintModernHostSplitAnchor

open LeanPoo.Prototype
open LeanPoo.Object
open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open LeanPoo.Quint
open Gambit.Common.OwnershipAndPublication
open Gambit.Common.SafepointAndContextBoundary
open Gambit.Common.PooQuintTraits

@[inline] private def v (name : String) : QntExpr := .var name

inductive HostSplitAnchorSuite
  | hostAdmissionPlatformLeases
  | lazySplitNodePool
  | nrInflightAnchor
  deriving DecidableEq

instance : C4Dispatch HostSplitAnchorSuite where
  precedence
    | .hostAdmissionPlatformLeases => ["compiled_host_cursor", "platform_target_leases"]
    | .lazySplitNodePool => ["lazy_split_publication", "node_pool_retirement"]
    | .nrInflightAnchor => ["nr_inflight_anchor"]

/-! ## 4. `host_admission_platform_leases_interleaving` (2 POO Layers + 3 Mutants) -/

def compiledHostCursorLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_cursor_epoch",
            expr := ((v "cursor_epoch").le (v "gc_epoch")).and ((v "stale_write_bug").not) } ],
      QntSpec.addActions
        [ { name := "trigger_gc",
            guards := [(v "gc_epoch").lt (.int 3)],
            updates := [("gc_epoch", (v "gc_epoch").add (.int 1))] },
          { name := "reload_cursor",
            guards := [(v "cursor_epoch").lt (v "gc_epoch")],
            updates := [("cursor_epoch", v "gc_epoch")] },
          { name := "compiled_write",
            guards := [(v "cursor_epoch").eq (v "gc_epoch")],
            updates := [("stale_write_bug", v "stale_write_bug")] } ],
      QntSpec.addVars
        [ { name := "gc_epoch", ty := .int, init := .int 1 },
          { name := "cursor_epoch", ty := .int, init := .int 1 },
          { name := "stale_write_bug", ty := .bool, init := .bool false } ] ]

def platformTargetLeasesLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_free_family",
            expr := (v "free_applied").implies ((v "free_family").eq (v "alloc_family")) },
          { name := "inv_retire_leases",
            expr := (v "retired").implies ((v "active_leases").eq (.int 0)) } ],
      QntSpec.addActions
        [ { name := "acquire_lease",
            guards := [(v "retired").not, (v "active_leases").lt (.int 2)],
            updates := [("active_leases", (v "active_leases").add (.int 1))] },
          { name := "release_lease",
            guards := [(v "active_leases").gt (.int 0)],
            updates := [("active_leases", (v "active_leases").sub (.int 1))] },
          { name := "apply_free",
            guards := [(v "free_applied").not],
            updates := [("free_applied", .bool true), ("free_family", v "alloc_family")] },
          { name := "retire_provider",
            guards := [(v "retired").not, (v "active_leases").eq (.int 0)],
            updates := [("retired", .bool true)] },
          { name := "stutter",
            guards := [],
            updates := [] } ],
      QntSpec.addVars
        [ { name := "active_leases", ty := .int, init := .int 0 },
          { name := "alloc_family", ty := .int, init := .int 1 },
          { name := "free_family", ty := .int, init := .int 0 },
          { name := "free_applied", ty := .bool, init := .bool false },
          { name := "retired", ty := .bool, init := .bool false } ] ]

private def hostAdmissionPlatformLeasesRegistry : List (String × QntSpec.Mixin) :=
  [ ("compiled_host_cursor", compiledHostCursorLayer),
    ("platform_target_leases", platformTargetLeasesLayer) ]

def hostAdmissionPlatformLeasesSpec : QntSpec :=
  composeSpecByC4 hostAdmissionPlatformLeasesRegistry HostSplitAnchorSuite.hostAdmissionPlatformLeases
    (QntSpec.empty "host_admission_platform_leases_interleaving")

def negHaplMismatchFreeFamily : QntSpec :=
  QntSpec.deriveMutant hostAdmissionPlatformLeasesSpec "neg_hapl_mismatch_free_family"
    [QntSpec.replaceActionUpdate "apply_free" "free_family" (.int 2)]

def negHaplRetireWithLeases : QntSpec :=
  QntSpec.deriveMutant hostAdmissionPlatformLeasesSpec "neg_hapl_retire_with_leases"
    [QntSpec.dropActionGuard "retire_provider" 1]

def negHaplStaleCompiledWrite : QntSpec :=
  QntSpec.deriveMutant hostAdmissionPlatformLeasesSpec "neg_hapl_stale_compiled_write"
    [ QntSpec.dropActionGuard "compiled_write" 0,
      QntSpec.replaceActionUpdate "compiled_write" "stale_write_bug"
        ((v "stale_write_bug").or ((v "cursor_epoch").ne (v "gc_epoch"))) ]

def hostAdmissionPlatformLeasesProjection :
    BoundedQuintProjection PublicationState PublicationEffect where
  protocol := monotonicPublicationProtocol
  positiveSpec := hostAdmissionPlatformLeasesSpec
  mutants :=
    [ negHaplMismatchFreeFamily,
      negHaplRetireWithLeases,
      negHaplStaleCompiledWrite ]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintModernHostSplitAnchor.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Multi-actor interleaving model for compiled host admission (post-GC cursor\n" ++
    "// reload) and platform target-lease allocator-family matching & retirement (3 POO mutants)."

/-! ## 5. `lazy_split_node_pool_interleaving` (2 POO Layers + 3 Mutants) -/

def lazySplitPublicationLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_commit_requires_ready",
            expr := (v "split_committed").implies ((v "copy_ready").and ((v "aborted").not)) } ],
      QntSpec.addActions
        [ { name := "claim_split",
            guards := [(v "split_claimed").not],
            updates := [("split_claimed", .bool true)] },
          { name := "alloc_and_init_copy",
            guards :=
              [ v "split_claimed",
                (v "aborted").not,
                (v "copy_inited").not,
                (v "pool_torn_down").not,
                (v "active_nodes").lt (.int 2) ],
            updates :=
              [ ("copy_allocated", .bool true),
                ("copy_inited", .bool true),
                ("active_nodes", (v "active_nodes").add (.int 1)) ] },
          { name := "publish_ready",
            guards := [v "copy_inited", (v "aborted").not, (v "copy_ready").not],
            updates := [("copy_ready", .bool true)] },
          { name := "commit_split",
            guards := [v "split_claimed", (v "copy_ready").and ((v "aborted").not)],
            updates := [("split_committed", .bool true)] },
          { name := "abort_private",
            guards := [v "split_claimed", (v "copy_ready").not, (v "split_committed").not, (v "aborted").not],
            updates := [("aborted", .bool true)] } ],
      QntSpec.addVars
        [ { name := "split_claimed", ty := .bool, init := .bool false },
          { name := "copy_allocated", ty := .bool, init := .bool false },
          { name := "copy_inited", ty := .bool, init := .bool false },
          { name := "copy_ready", ty := .bool, init := .bool false },
          { name := "split_committed", ty := .bool, init := .bool false },
          { name := "aborted", ty := .bool, init := .bool false } ] ]

def nodePoolRetirementLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_retire_requires_drained_roots",
            expr := (v "desc_retired").implies (((v "retired_roots").eq (.int 2)).and ((v "gc_scanning").not)) },
          { name := "inv_pool_teardown_clean",
            expr := (v "pool_torn_down").implies ((v "active_nodes").eq (.int 0)) } ],
      QntSpec.addActions
        [ { name := "gc_toggle_scan",
            guards := [(v "desc_retired").not],
            updates := [("gc_scanning", (v "gc_scanning").not)] },
          { name := "retire_root",
            guards := [(v "retired_roots").lt (.int 2)],
            updates := [("retired_roots", (v "retired_roots").add (.int 1))] },
          { name := "retire_descriptor",
            guards :=
              [ (v "desc_retired").not,
                ((v "retired_roots").eq (.int 2)).and ((v "gc_scanning").not) ],
            updates := [("desc_retired", .bool true)] },
          { name := "release_node",
            guards := [(v "active_nodes").gt (.int 0)],
            updates := [("active_nodes", (v "active_nodes").sub (.int 1))] },
          { name := "teardown_pool",
            guards := [(v "pool_torn_down").not, (v "active_nodes").eq (.int 0)],
            updates := [("pool_torn_down", .bool true)] },
          { name := "stutter",
            guards := [],
            updates := [] } ],
      QntSpec.addVars
        [ { name := "retired_roots", ty := .int, init := .int 0 },
          { name := "gc_scanning", ty := .bool, init := .bool false },
          { name := "desc_retired", ty := .bool, init := .bool false },
          { name := "active_nodes", ty := .int, init := .int 0 },
          { name := "pool_torn_down", ty := .bool, init := .bool false } ] ]

private def lazySplitNodePoolRegistry : List (String × QntSpec.Mixin) :=
  [ ("lazy_split_publication", lazySplitPublicationLayer),
    ("node_pool_retirement", nodePoolRetirementLayer) ]

def lazySplitNodePoolSpec : QntSpec :=
  composeSpecByC4 lazySplitNodePoolRegistry HostSplitAnchorSuite.lazySplitNodePool
    (QntSpec.empty "lazy_split_node_pool_interleaving")

def negLsnpCommitBeforeReady : QntSpec :=
  QntSpec.deriveMutant lazySplitNodePoolSpec "neg_lsnp_commit_before_ready"
    [QntSpec.dropActionGuard "commit_split" 1]

def negLsnpRetireDuringScan : QntSpec :=
  QntSpec.deriveMutant lazySplitNodePoolSpec "neg_lsnp_retire_during_scan"
    [QntSpec.dropActionGuard "retire_descriptor" 1]

def negLsnpTeardownWithActive : QntSpec :=
  QntSpec.deriveMutant lazySplitNodePoolSpec "neg_lsnp_teardown_with_active"
    [QntSpec.dropActionGuard "teardown_pool" 1]

def lazySplitNodePoolProjection :
    BoundedQuintProjection SafepointLockState SafepointLockEffect where
  protocol := safepointLockProtocol
  positiveSpec := lazySplitNodePoolSpec
  mutants :=
    [ negLsnpCommitBeforeReady,
      negLsnpRetireDuringScan,
      negLsnpTeardownWithActive ]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintModernHostSplitAnchor.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Lazy Split Copy Publication / GC Root Retirement & Node Pool Custody\n" ++
    "// (3 POO-derived mutants, zero `sed`)."

/-! ## 6. `nr_inflight_anchor_interleaving` (1 POO Layer + 3 Mutants) -/

def nrInflightAnchorLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_order",
            expr := ((v "released_nodes").le (v "confirmed_tokens")).and
              (((v "confirmed_tokens").le (v "inflight_tokens")).and
                ((v "inflight_tokens").le (v "popped_nodes"))) },
          { name := "inv_retire_clean",
            expr := (v "anchor_retired").implies
              ((v "escrow_sealed").and
                (((v "confirmed_tokens").eq (v "inflight_tokens")).and
                  ((v "released_nodes").eq (v "popped_nodes")))) } ],
      QntSpec.addActions
        [ { name := "prepare_escrow",
            guards := [(v "escrow_prepared").not],
            updates := [("escrow_prepared", .bool true)] },
          { name := "pop_node",
            guards :=
              [ v "escrow_prepared",
                (v "popped_nodes").lt (.int 2),
                ((v "escrow_sealed").not).and ((v "anchor_retired").not) ],
            updates := [("popped_nodes", (v "popped_nodes").add (.int 1))] },
          { name := "begin_token",
            guards := [(v "anchor_retired").not, (v "inflight_tokens").lt (v "popped_nodes")],
            updates := [("inflight_tokens", (v "inflight_tokens").add (.int 1))] },
          { name := "confirm_token",
            guards := [(v "confirmed_tokens").lt (v "inflight_tokens")],
            updates := [("confirmed_tokens", (v "confirmed_tokens").add (.int 1))] },
          { name := "release_node",
            guards := [(v "released_nodes").lt (v "popped_nodes"), (v "released_nodes").lt (v "confirmed_tokens")],
            updates := [("released_nodes", (v "released_nodes").add (.int 1))] },
          { name := "seal_escrow",
            guards := [v "escrow_prepared", (v "escrow_sealed").not],
            updates := [("escrow_sealed", .bool true)] },
          { name := "retire_anchor",
            guards :=
              [ (v "anchor_retired").not,
                (v "escrow_sealed").and
                  (((v "confirmed_tokens").eq (v "inflight_tokens")).and
                    ((v "released_nodes").eq (v "popped_nodes"))) ],
            updates := [("anchor_retired", .bool true)] },
          { name := "stutter",
            guards := [],
            updates := [] } ],
      QntSpec.addVars
        [ { name := "escrow_prepared", ty := .bool, init := .bool false },
          { name := "escrow_sealed", ty := .bool, init := .bool false },
          { name := "popped_nodes", ty := .int, init := .int 0 },
          { name := "inflight_tokens", ty := .int, init := .int 0 },
          { name := "confirmed_tokens", ty := .int, init := .int 0 },
          { name := "released_nodes", ty := .int, init := .int 0 },
          { name := "anchor_retired", ty := .bool, init := .bool false } ] ]

private def nrInflightAnchorRegistry : List (String × QntSpec.Mixin) :=
  [("nr_inflight_anchor", nrInflightAnchorLayer)]

def nrInflightAnchorSpec : QntSpec :=
  composeSpecByC4 nrInflightAnchorRegistry HostSplitAnchorSuite.nrInflightAnchor
    (QntSpec.empty "nr_inflight_anchor_interleaving")

def negNriaRetireBeforeDrain : QntSpec :=
  QntSpec.deriveMutant nrInflightAnchorSpec "neg_nria_retire_before_drain"
    [QntSpec.dropActionGuard "retire_anchor" 1]

def negNriaReleaseUnconfirmed : QntSpec :=
  QntSpec.deriveMutant nrInflightAnchorSpec "neg_nria_release_unconfirmed"
    [QntSpec.dropActionGuard "release_node" 1]

def negNriaPopAfterRetire : QntSpec :=
  QntSpec.deriveMutant nrInflightAnchorSpec "neg_nria_pop_after_retire"
    [QntSpec.dropActionGuard "pop_node" 2]

def nrInflightAnchorProjection :
    BoundedQuintProjection SafepointLockState SafepointLockEffect where
  protocol := safepointLockProtocol
  positiveSpec := nrInflightAnchorSpec
  mutants :=
    [ negNriaRetireBeforeDrain,
      negNriaReleaseUnconfirmed,
      negNriaPopAfterRetire ]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintModernHostSplitAnchor.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Non-Retiring Inflight Token Handoff & Anchor Retirement\n" ++
    "// (3 POO-derived mutants, zero `sed`)."


/-! ## Oracle Preservation & Frame Soundness Theorems -/

theorem modern_host_split_anchor_frame_sound :
    ((∀ act ∈ hostAdmissionPlatformLeasesSpec.actions, ∀ s ∈ hostAdmissionPlatformLeasesSpec.frameVars act, s ∉ act.updatedVars) ∧
     (∀ act ∈ hostAdmissionPlatformLeasesSpec.actions, ∀ s ∈ hostAdmissionPlatformLeasesSpec.vars,
       s.name ∈ act.updatedVars ∨ s.name ∈ hostAdmissionPlatformLeasesSpec.frameVars act)) ∧
    ((∀ act ∈ lazySplitNodePoolSpec.actions, ∀ s ∈ lazySplitNodePoolSpec.frameVars act, s ∉ act.updatedVars) ∧
     (∀ act ∈ lazySplitNodePoolSpec.actions, ∀ s ∈ lazySplitNodePoolSpec.vars,
       s.name ∈ act.updatedVars ∨ s.name ∈ lazySplitNodePoolSpec.frameVars act)) ∧
    ((∀ act ∈ nrInflightAnchorSpec.actions, ∀ s ∈ nrInflightAnchorSpec.frameVars act, s ∉ act.updatedVars) ∧
     (∀ act ∈ nrInflightAnchorSpec.actions, ∀ s ∈ nrInflightAnchorSpec.vars,
       s.name ∈ act.updatedVars ∨ s.name ∈ nrInflightAnchorSpec.frameVars act)) :=
  ⟨⟨fun act _ s hv => frameVars_disjoint_updates hostAdmissionPlatformLeasesSpec act s hv,
    fun act _ s hv => frameVars_cover_all_vars hostAdmissionPlatformLeasesSpec act s hv⟩,
   ⟨fun act _ s hv => frameVars_disjoint_updates lazySplitNodePoolSpec act s hv,
    fun act _ s hv => frameVars_cover_all_vars lazySplitNodePoolSpec act s hv⟩,
   ⟨fun act _ s hv => frameVars_disjoint_updates nrInflightAnchorSpec act s hv,
    fun act _ s hv => frameVars_cover_all_vars nrInflightAnchorSpec act s hv⟩⟩

theorem modern_host_split_anchor_mutants_preserve_oracles :
    (negHaplMismatchFreeFamily.vars = hostAdmissionPlatformLeasesSpec.vars ∧
      negHaplMismatchFreeFamily.invariants = hostAdmissionPlatformLeasesSpec.invariants) ∧
    (negHaplRetireWithLeases.vars = hostAdmissionPlatformLeasesSpec.vars ∧
      negHaplRetireWithLeases.invariants = hostAdmissionPlatformLeasesSpec.invariants) ∧
    (negHaplStaleCompiledWrite.vars = hostAdmissionPlatformLeasesSpec.vars ∧
      negHaplStaleCompiledWrite.invariants = hostAdmissionPlatformLeasesSpec.invariants) ∧
    (negLsnpCommitBeforeReady.vars = lazySplitNodePoolSpec.vars ∧
      negLsnpCommitBeforeReady.invariants = lazySplitNodePoolSpec.invariants) ∧
    (negLsnpRetireDuringScan.vars = lazySplitNodePoolSpec.vars ∧
      negLsnpRetireDuringScan.invariants = lazySplitNodePoolSpec.invariants) ∧
    (negLsnpTeardownWithActive.vars = lazySplitNodePoolSpec.vars ∧
      negLsnpTeardownWithActive.invariants = lazySplitNodePoolSpec.invariants) ∧
    (negNriaRetireBeforeDrain.vars = nrInflightAnchorSpec.vars ∧
      negNriaRetireBeforeDrain.invariants = nrInflightAnchorSpec.invariants) ∧
    (negNriaReleaseUnconfirmed.vars = nrInflightAnchorSpec.vars ∧
      negNriaReleaseUnconfirmed.invariants = nrInflightAnchorSpec.invariants) ∧
    (negNriaPopAfterRetire.vars = nrInflightAnchorSpec.vars ∧
      negNriaPopAfterRetire.invariants = nrInflightAnchorSpec.invariants) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm; simp only [List.mem_singleton] at hm; subst hm; exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm; simp only [List.mem_singleton] at hm; subst hm; exact QntSpec.dropActionGuard_oraclePreserving _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl; exact QntSpec.dropActionGuard_oraclePreserving _ _; exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm; simp only [List.mem_singleton] at hm; subst hm; exact QntSpec.dropActionGuard_oraclePreserving _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm; simp only [List.mem_singleton] at hm; subst hm; exact QntSpec.dropActionGuard_oraclePreserving _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm; simp only [List.mem_singleton] at hm; subst hm; exact QntSpec.dropActionGuard_oraclePreserving _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm; simp only [List.mem_singleton] at hm; subst hm; exact QntSpec.dropActionGuard_oraclePreserving _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm; simp only [List.mem_singleton] at hm; subst hm; exact QntSpec.dropActionGuard_oraclePreserving _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm; simp only [List.mem_singleton] at hm; subst hm; exact QntSpec.dropActionGuard_oraclePreserving _ _

end Gambit.Common.PooQuintModernHostSplitAnchor
