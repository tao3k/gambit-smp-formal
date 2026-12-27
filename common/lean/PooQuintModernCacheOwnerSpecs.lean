import PooQuintTraits

/-!
  POO-Managed Split PR Tracks Domain Quint Specifications (`GambitProductionQuint`):
  1. `smp-runtime/cache-ready-publication/quint/cache_ready_publication_interleaving.qnt`
     (2 POO layers + 3 zero-`sed` mutants)
  2. `smp-runtime/atomic-owner-outcomes/quint/atomic_owner_claim_interleaving.qnt`
     (2 POO layers + 3 zero-`sed` mutants)
-/

namespace Gambit.Common.PooQuintModernCacheOwnerSpecs

open LeanPoo.Prototype
open LeanPoo.Object
open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open LeanPoo.Quint
open Gambit.Common.OwnershipAndPublication
open Gambit.Common.PooQuintTraits

@[inline] private def v (name : String) : QntExpr := .var name

/-! ## 1. Split PR Tracks Track: `cache_ready_publication_interleaving` -/

def cacheReadyPublisherLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_no_uninit_read",
            expr := (v "read_uninitialized").not },
          { name := "inv_no_uaf",
            expr := ((v "entry_freed").implies (((v "entry_visible").not).and ((v "active_pins").eq (.int 0)))).and
              ((v "read_after_free").not) } ],
      QntSpec.addActions
        [ { name := "pub_initialize",
            guards := [(v "pub_phase").eq (.int 0)],
            updates := [("pub_phase", .int 1), ("entry_initialized", .bool true)] },
          { name := "pub_publish",
            guards := [(v "pub_phase").eq (.int 1)],
            updates := [("pub_phase", .int 2), ("entry_visible", .bool true)] },
          { name := "pub_rollback",
            guards := [((v "pub_phase").eq (.int 0)).or ((v "pub_phase").eq (.int 1))],
            updates :=
              [ ("pub_phase", .int 3),
                ("entry_visible", .bool false),
                ("entry_freed", .bool true),
                ("read_after_free", (v "read_after_free").or ((v "active_pins").gt (.int 0))) ] },
          { name := "pub_retire",
            guards := [(v "pub_phase").eq (.int 2)],
            updates := [("pub_phase", .int 4), ("entry_visible", .bool false)] },
          { name := "pub_reclaim",
            guards := [(v "pub_phase").eq (.int 4), (v "active_pins").eq (.int 0)],
            updates :=
              [ ("pub_phase", .int 5),
                ("entry_freed", .bool true),
                ("read_after_free", (v "read_after_free").or ((v "active_pins").gt (.int 0))) ] } ],
      QntSpec.addVars
        [ { name := "pub_phase", ty := .int, init := .int 0 },
          { name := "entry_initialized", ty := .bool, init := .bool false },
          { name := "entry_visible", ty := .bool, init := .bool false },
          { name := "entry_freed", ty := .bool, init := .bool false },
          { name := "read_uninitialized", ty := .bool, init := .bool false },
          { name := "read_after_free", ty := .bool, init := .bool false } ] ]

def cacheReaderPinLayer : QntSpec.Mixin :=
  let pinSum :=
    (QntExpr.ite (v "r1_pinned") (.int 1) (.int 0)).add
      (QntExpr.ite (v "r2_pinned") (.int 1) (.int 0))
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_pin_count",
            expr := (v "active_pins").eq pinSum } ],
      QntSpec.addActions
        [ { name := "r1_pin",
            guards := [(v "r1_pinned").not, v "entry_visible"],
            updates :=
              [ ("r1_pinned", .bool true),
                ("active_pins", (v "active_pins").add (.int 1)),
                ("read_uninitialized", (v "read_uninitialized").or ((v "entry_initialized").not)),
                ("read_after_free", (v "read_after_free").or (v "entry_freed")) ] },
          { name := "r1_unpin",
            guards := [v "r1_pinned"],
            updates :=
              [ ("r1_pinned", .bool false),
                ("active_pins", (v "active_pins").sub (.int 1)),
                ("read_after_free", (v "read_after_free").or (v "entry_freed")) ] },
          { name := "r2_pin",
            guards := [(v "r2_pinned").not, v "entry_visible"],
            updates :=
              [ ("r2_pinned", .bool true),
                ("active_pins", (v "active_pins").add (.int 1)),
                ("read_uninitialized", (v "read_uninitialized").or ((v "entry_initialized").not)),
                ("read_after_free", (v "read_after_free").or (v "entry_freed")) ] },
          { name := "r2_unpin",
            guards := [v "r2_pinned"],
            updates :=
              [ ("r2_pinned", .bool false),
                ("active_pins", (v "active_pins").sub (.int 1)),
                ("read_after_free", (v "read_after_free").or (v "entry_freed")) ] } ],
      QntSpec.addVars
        [ { name := "r1_pinned", ty := .bool, init := .bool false },
          { name := "r2_pinned", ty := .bool, init := .bool false },
          { name := "active_pins", ty := .int, init := .int 0 } ] ]

/-! ## 2. Split PR Tracks Track: `atomic_owner_claim_interleaving` -/

def atomicOwnerCustodyLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_custody",
            expr := ((v "orphaned_parent_custody").not).and
              (((v "activation_word").ne (.int 1)).or (v "parent_holds_custody")) },
          { name := "inv_single_claim",
            expr := ((v "dual_claim_violation").not).and ((v "active_claimants").le (.int 1)) },
          { name := "inv_ownership_trait",
            expr := ((v "activation_word").ne (.int 0)).implies
              (((v "active_claimants").le (.int 1)).and
                ((((v "activation_word").eq (.int 1)).implies (v "parent_holds_custody")).and
                  (((v "dual_claim_violation").or (v "orphaned_parent_custody")).not))) } ],
      QntSpec.addActions
        [ { name := "parent_activate",
            guards := [(v "activation_word").eq (.int 0), (v "current_epoch").lt (.int 3)],
            updates :=
              [ ("activation_word", .int 1),
                ("parent_holds_custody", .bool true),
                ("current_epoch", (v "current_epoch").add (.int 1)),
                ("observer_floor", (v "current_epoch").add (.int 1)),
                ("claim_winner", .int 0),
                ("active_claimants", .int 0) ] },
          { name := "worker_weak_cas_spurious_fail",
            guards := [(v "activation_word").eq (.int 1)],
            updates := [("parent_holds_custody", v "parent_holds_custody")] },
          { name := "w1_claim",
            guards := [(v "activation_word").eq (.int 1), (v "claim_winner").ne (.int 1)],
            updates :=
              [ ("activation_word", .int 2),
                ("parent_holds_custody", .bool false),
                ("claim_winner", .int 1),
                ("active_claimants", (v "active_claimants").add (.int 1)),
                ("w1_commit_epoch", v "current_epoch"),
                ("dual_claim_violation", (v "dual_claim_violation").or ((v "active_claimants").gt (.int 0))) ] },
          { name := "w2_claim",
            guards := [(v "activation_word").eq (.int 1), (v "claim_winner").ne (.int 2)],
            updates :=
              [ ("activation_word", .int 2),
                ("parent_holds_custody", .bool false),
                ("claim_winner", .int 2),
                ("active_claimants", (v "active_claimants").add (.int 1)),
                ("w2_commit_epoch", v "current_epoch"),
                ("dual_claim_violation", (v "dual_claim_violation").or ((v "active_claimants").gt (.int 0))) ] },
          { name := "winner_complete",
            guards := [(v "activation_word").eq (.int 2), (v "active_claimants").gt (.int 0)],
            updates :=
              [ ("activation_word", .int 0),
                ("active_claimants", .int 0),
                ("claim_winner", .int 0),
                ("parent_holds_custody", .bool true) ] } ],
      QntSpec.addVars
        [ { name := "activation_word", ty := .int, init := .int 0 },
          { name := "parent_holds_custody", ty := .bool, init := .bool true },
          { name := "claim_winner", ty := .int, init := .int 0 },
          { name := "active_claimants", ty := .int, init := .int 0 },
          { name := "current_epoch", ty := .int, init := .int 1 },
          { name := "observer_floor", ty := .int, init := .int 1 },
          { name := "w1_commit_epoch", ty := .int, init := .int 0 },
          { name := "w2_commit_epoch", ty := .int, init := .int 0 },
          { name := "orphaned_parent_custody", ty := .bool, init := .bool false },
          { name := "dual_claim_violation", ty := .bool, init := .bool false } ] ]

def observationFloorLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_floor",
            expr := (v "stale_commit_accepted").not } ],
      QntSpec.addActions
        [ { name := "stale_worker_commit_attempt",
            guards := [(v "observer_floor").gt (.int 1)],
            updates := [("stale_commit_accepted", v "stale_commit_accepted")] } ],
      QntSpec.addVars
        [ { name := "stale_commit_accepted", ty := .bool, init := .bool false } ] ]

/-! ## 3. C4-MOP Composition & Six Surgical Zero-`sed` Negative Mutants -/

def cacheOwnerLayers : List (String × QntSpec.Mixin) :=
  [ ("CacheReadyPublisherLayer", cacheReadyPublisherLayer),
    ("CacheReaderPinLayer", cacheReaderPinLayer),
    ("AtomicOwnerCustodyLayer", atomicOwnerCustodyLayer),
    ("ObservationFloorLayer", observationFloorLayer) ]

inductive CacheOwnerSuite where
  | cacheReadyPublication
  | atomicOwnerClaim
  deriving DecidableEq, Repr

instance : C4Dispatch CacheOwnerSuite where
  precedence
    | .cacheReadyPublication =>
        ["CacheReaderPinLayer", "CacheReadyPublisherLayer"]
    | .atomicOwnerClaim =>
        ["ObservationFloorLayer", "AtomicOwnerCustodyLayer"]

def cacheReadyPublicationSpec : QntSpec :=
  composeSpecByC4 cacheOwnerLayers CacheOwnerSuite.cacheReadyPublication
    (QntSpec.empty "cache_ready_publication_interleaving")

def atomicOwnerClaimSpec : QntSpec :=
  composeSpecByC4 cacheOwnerLayers CacheOwnerSuite.atomicOwnerClaim
    (QntSpec.empty "atomic_owner_claim_interleaving")

def negPublishBeforeInit : QntSpec :=
  QntSpec.deriveMutant cacheReadyPublicationSpec "neg_publish_before_init"
    [ QntSpec.dropActionGuard "pub_publish" 0,
      QntSpec.extendActionGuards "pub_publish"
        [ ((v "pub_phase").eq (.int 0)).or ((v "pub_phase").eq (.int 1)) ] ]

def negRollbackAfterPublish : QntSpec :=
  QntSpec.deriveMutant cacheReadyPublicationSpec "neg_rollback_after_publish"
    [ QntSpec.dropActionGuard "pub_rollback" 0,
      QntSpec.extendActionGuards "pub_rollback" [(v "pub_phase").le (.int 2)] ]

def negRetireIgnoringPins : QntSpec :=
  QntSpec.deriveMutant cacheReadyPublicationSpec "neg_retire_ignoring_pins"
    [ QntSpec.dropActionGuard "pub_reclaim" 1 ]

def negWeakCasReleasesParent : QntSpec :=
  QntSpec.deriveMutant atomicOwnerClaimSpec "neg_weak_cas_releases_parent"
    [ QntSpec.replaceActionUpdate "worker_weak_cas_spurious_fail" "parent_holds_custody" (.bool false),
      QntSpec.replaceActionUpdate "worker_weak_cas_spurious_fail" "orphaned_parent_custody"
        ((v "orphaned_parent_custody").or ((v "claim_winner").eq (.int 0))) ]

def negDualWorkerClaimRace : QntSpec :=
  QntSpec.deriveMutant atomicOwnerClaimSpec "neg_dual_worker_claim_race"
    [ QntSpec.dropActionGuard "w1_claim" 0,
      QntSpec.extendActionGuards "w1_claim"
        [ ((v "activation_word").eq (.int 1)).or ((v "activation_word").eq (.int 2)) ],
      QntSpec.dropActionGuard "w2_claim" 0,
      QntSpec.extendActionGuards "w2_claim"
        [ ((v "activation_word").eq (.int 1)).or ((v "activation_word").eq (.int 2)) ] ]

def negStaleCommitBypassesFloor : QntSpec :=
  QntSpec.deriveMutant atomicOwnerClaimSpec "neg_stale_commit_bypasses_floor"
    [ QntSpec.replaceActionUpdate "stale_worker_commit_attempt" "stale_commit_accepted" (.bool true) ]

/-! ## 4. Dual-Projection Bundles & Kernel-Checked Oracle / Frame Proofs -/

def cacheReadyPublicationProjection :
    BoundedQuintProjection
      (PublicationState × RefcountState)
      (PublicationEffect ⊕ RefcountEffect) where
  protocol := monotonicPublicationProtocol.product refcountReclamationProtocol
  positiveSpec := cacheReadyPublicationSpec
  mutants := [negPublishBeforeInit, negRollbackAfterPublish, negRetireIgnoringPins]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintModernCacheOwnerSpecs.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Split PR Tracks: cache-ready publication & reader pin reclamation via LeanPoo C4-MOP."

def atomicOwnerClaimProjection :
    BoundedQuintProjection OwnershipTransferState OwnershipTransferEffect where
  protocol := ownershipTransferProtocol
  positiveSpec := atomicOwnerClaimSpec
  mutants := [negWeakCasReleasesParent, negDualWorkerClaimRace, negStaleCommitBypassesFloor]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintModernCacheOwnerSpecs.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Split PR Tracks: atomic owner custody, CAS worker claim & observation floor via LeanPoo C4-MOP."

theorem modern_cache_owner_frame_disjoint_and_total :
    (∀ act ∈ cacheReadyPublicationSpec.actions,
      ∀ slot ∈ cacheReadyPublicationSpec.vars,
        slot.name ∈ act.updatedVars ∨ slot.name ∈ cacheReadyPublicationSpec.frameVars act) ∧
    (∀ act ∈ atomicOwnerClaimSpec.actions,
      ∀ slot ∈ atomicOwnerClaimSpec.vars,
        slot.name ∈ act.updatedVars ∨ slot.name ∈ atomicOwnerClaimSpec.frameVars act) :=
  ⟨fun act _ slot hv => frameVars_cover_all_vars cacheReadyPublicationSpec act slot hv,
   fun act _ slot hv => frameVars_cover_all_vars atomicOwnerClaimSpec act slot hv⟩

theorem modern_cache_owner_mutants_preserve_oracle :
    (negPublishBeforeInit.vars = cacheReadyPublicationSpec.vars ∧
      negPublishBeforeInit.invariants = cacheReadyPublicationSpec.invariants) ∧
    (negRollbackAfterPublish.vars = cacheReadyPublicationSpec.vars ∧
      negRollbackAfterPublish.invariants = cacheReadyPublicationSpec.invariants) ∧
    (negRetireIgnoringPins.vars = cacheReadyPublicationSpec.vars ∧
      negRetireIgnoringPins.invariants = cacheReadyPublicationSpec.invariants) ∧
    (negWeakCasReleasesParent.vars = atomicOwnerClaimSpec.vars ∧
      negWeakCasReleasesParent.invariants = atomicOwnerClaimSpec.invariants) ∧
    (negDualWorkerClaimRace.vars = atomicOwnerClaimSpec.vars ∧
      negDualWorkerClaimRace.invariants = atomicOwnerClaimSpec.invariants) ∧
    (negStaleCommitBypassesFloor.vars = atomicOwnerClaimSpec.vars ∧
      negStaleCommitBypassesFloor.invariants = atomicOwnerClaimSpec.invariants) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact QntSpec.dropActionGuard_oraclePreserving _ _
    · exact QntSpec.overrideAction_oraclePreserving _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact QntSpec.dropActionGuard_oraclePreserving _ _
    · exact QntSpec.overrideAction_oraclePreserving _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_singleton] at hm; subst hm
    exact QntSpec.dropActionGuard_oraclePreserving _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact QntSpec.dropActionGuard_oraclePreserving _ _
    · exact QntSpec.overrideAction_oraclePreserving _ _
    · exact QntSpec.dropActionGuard_oraclePreserving _ _
    · exact QntSpec.overrideAction_oraclePreserving _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_singleton] at hm; subst hm
    exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _

#guard cacheReadyPublicationSpec.vars.length == 9
#guard cacheReadyPublicationSpec.invariants.length == 3
#guard atomicOwnerClaimSpec.vars.length == 11
#guard atomicOwnerClaimSpec.invariants.length == 4

end Gambit.Common.PooQuintModernCacheOwnerSpecs
