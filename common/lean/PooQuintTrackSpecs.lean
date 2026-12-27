import PooQuintTraits

/-!
  Cross-Track POO Quint Specializations (`Official Gambit SMP` & `Split PR Tracks`).

  Demonstrates single-source-of-truth POO inheritance from `commonTraitLayers`
  across BOTH runtime tracks using `LeanPoo.Quint.composeSpecByC4`:
  - `officialRuntimeTraitSpec`: inherits `OwnershipTransferLayer`,
    `MonotonicPublicationLayer`, `RefcountReclamationLayer`, and
    `SafepointLockLayer`, then specializes them via `OfficialTrackLayer`
    (coupling still-object reclamation and reciprocal-cache publication with
    leaf-mutex safepoint disjointness via `extendActionGuards` + track slots).
  - `modernRuntimeTraitSpec`: inherits `OwnershipTransferLayer`,
    `RefcountReclamationLayer`, `SafepointLockLayer`, and
    `ExecutionContextLayer`, then specializes them via `ModernTrackLayer`
    (coupling oneshot continuation claim, split-stream refcount drain,
    carry-release leaf-lock handoff, and concurrent-major handshake epochs).

  Every track specialization:
  1. Synthesizes all untouched variable frame conditions automatically.
  2. Derives surgical POO red-team negative mutants (`QntSpec.deriveMutant`)
     with kernel-checked `OraclePreserving` proofs (zero `sed` scripts).
  3. Binds its bounded `QntSpec` to an unbounded `GambitCommon` product
     `Protocol` inside a `BoundedQuintProjection`.
-/

namespace Gambit.Common.PooQuintTrackSpecs

open LeanPoo.Prototype
open LeanPoo.Object
open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open LeanPoo.Quint
open Gambit.Common.OwnershipAndPublication
open Gambit.Common.SafepointAndContextBoundary
open Gambit.Common.RuntimeArchitectureTraits
open Gambit.Common.PooQuintTraits

@[inline] private def v (name : String) : QntExpr := .var name

/-! ## 1. Track-Specific POO Specialization Mixin Layers -/

/-- Official Gambit SMP specialization layer:
    couples still-object refcount reclamation and reciprocal-cache publication
    with leaf-mutex / GC-safepoint disjointness (`os_db` / `still_rc`). -/
def officialTrackLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_official_still_rc_no_reclaim_under_gc",
            expr := (v "gc_active").implies ((v "still_gc_conflict").not) },
          { name := "inv_official_cache_ready_consistent",
            expr := (v "cache_served").implies ((v "pub_phase").eq (.int 2)) } ],
      QntSpec.extendActionGuards "refcount_drop_base_step"
        [ (v "gc_active").not ],
      QntSpec.addActions
        [ { name := "official_serve_published_cache",
            guards := [(v "pub_phase").eq (.int 2)],
            updates := [("cache_served", .bool true)] },
          { name := "official_still_reclaim_audit",
            guards := [(v "gc_active").not, v "reclaimed"],
            updates := [("still_gc_conflict", (v "still_gc_conflict").or (v "gc_active"))] } ],
      QntSpec.addVars
        [ { name := "cache_served", ty := .bool, init := .bool false },
          { name := "still_gc_conflict", ty := .bool, init := .bool false } ] ]

/-- Split PR Tracks specialization layer:
    couples oneshot continuation exclusive claim, split-stream refcount drain,
    carry-release leaf-lock safepoints, and concurrent-major handshake epochs. -/
def modernTrackLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_modern_oneshot_resumed_once",
            expr := (v "oneshot_resumes").le (.int 1) },
          { name := "inv_modern_carry_handshake_safe",
            expr := (v "carry_gc_violation").not } ],
      QntSpec.extendActionGuards "ownership_claim_step"
        [ (v "oneshot_resumes").eq (.int 0) ],
      QntSpec.addActions
        [ { name := "modern_oneshot_resume",
            guards := [(v "claimable").not, (v "oneshot_resumes").eq (.int 0)],
            updates := [("oneshot_resumes", (v "oneshot_resumes").add (.int 1))] },
          { name := "modern_carry_safepoint_handshake",
            guards := [(v "leaf_holders").eq (.int 0), (v "parent_lock_held").not],
            updates :=
              [ ("drained_epoch", v "signal_epoch"),
                ("carry_gc_violation", (v "carry_gc_violation").or ((v "leaf_holders").gt (.int 0))) ] } ],
      QntSpec.addVars
        [ { name := "oneshot_resumes", ty := .int, init := .int 0 },
          { name := "carry_gc_violation", ty := .bool, init := .bool false } ] ]

/-- Combined layer registry extending top-level `commonTraitLayers` with track layers. -/
def trackSpecLayers : List (String × QntSpec.Mixin) :=
  commonTraitLayers ++
    [ ("OfficialTrackLayer", officialTrackLayer),
      ("ModernTrackLayer", modernTrackLayer) ]

/-! ## 2. C4-MOP Track Profiles & Composed Positive Specifications -/

inductive TrackRuntimeSuite where
  | officialRuntimeTraits
  | modernRuntimeTraits
  deriving DecidableEq, Repr

instance : C4Dispatch TrackRuntimeSuite where
  precedence
    | .officialRuntimeTraits =>
        [ "OfficialTrackLayer",
          "SafepointLockLayer",
          "RefcountReclamationLayer",
          "MonotonicPublicationLayer",
          "OwnershipTransferLayer" ]
    | .modernRuntimeTraits =>
        [ "ModernTrackLayer",
          "ExecutionContextLayer",
          "SafepointLockLayer",
          "RefcountReclamationLayer",
          "OwnershipTransferLayer" ]

def officialRuntimeTraitSpec : QntSpec :=
  composeSpecByC4 trackSpecLayers TrackRuntimeSuite.officialRuntimeTraits
    (QntSpec.empty "official_runtime_trait_contracts")

def modernRuntimeTraitSpec : QntSpec :=
  composeSpecByC4 trackSpecLayers TrackRuntimeSuite.modernRuntimeTraits
    (QntSpec.empty "production_runtime_trait_contracts")

/-! ## 3. Four Surgical Track-Level POO Red-Team Negative Mutants -/

/-- Official mutant 1: serves cache before monotonic publication reaches phase 2. -/
def negOfficialCacheServeUnpublished : QntSpec :=
  QntSpec.deriveMutant officialRuntimeTraitSpec "neg_official_cache_serve_unpublished"
    [ QntSpec.dropActionGuard "official_serve_published_cache" 0 ]

/-- Official mutant 2: enters GC safepoint while `os_db` / `still_rc` leaf lock is held. -/
def negOfficialOsDbGcUnderLeaf : QntSpec :=
  QntSpec.deriveMutant officialRuntimeTraitSpec "neg_official_os_db_gc_under_leaf"
    [ QntSpec.dropActionGuard "gc_safepoint_enter" 1 ]

/-- Modern mutant 1: drops single-resume guard on oneshot continuation -> double resume! -/
def negModernOneshotReplay : QntSpec :=
  QntSpec.deriveMutant modernRuntimeTraitSpec "neg_modern_oneshot_replay"
    [ QntSpec.dropActionGuard "modern_oneshot_resume" 1 ]

/-- Modern mutant 2: drops `leaf_holders == 0` guard on carry-release handshake -> GC violation! -/
def negModernCarryGcWhileLeafHeld : QntSpec :=
  QntSpec.deriveMutant modernRuntimeTraitSpec "neg_modern_carry_gc_while_leaf_held"
    [ QntSpec.dropActionGuard "modern_carry_safepoint_handshake" 0 ]

/-! ## 4. Unbounded Dual-Projection Bundles for Both Tracks -/

@[instance_reducible] def officialTrackProductProtocol :=
  lifecycleArchitectureProtocol.product safepointLockProtocol

@[instance_reducible] def modernTrackProductProtocol :=
  (ownershipTransferProtocol.product refcountReclamationProtocol).product
    (safepointLockProtocol.product executionContextProtocol)

def officialTrackProjection :
    BoundedQuintProjection
      (((OwnershipTransferState × PublicationState) × RefcountState) × SafepointLockState)
      (((OwnershipTransferEffect ⊕ PublicationEffect) ⊕ RefcountEffect) ⊕ SafepointLockEffect) where
  protocol := officialTrackProductProtocol
  positiveSpec := officialRuntimeTraitSpec
  mutants := [negOfficialCacheServeUnpublished, negOfficialOsDbGcUnderLeaf]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintTrackSpecs.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Official Gambit SMP C4-MOP specialization inheriting top-level POO trait layers."

def modernTrackProjection :
    BoundedQuintProjection
      ((OwnershipTransferState × RefcountState) × (SafepointLockState × ContextBoundaryState))
      ((OwnershipTransferEffect ⊕ RefcountEffect) ⊕ (SafepointLockEffect ⊕ ContextBoundaryEffect)) where
  protocol := modernTrackProductProtocol
  positiveSpec := modernRuntimeTraitSpec
  mutants := [negModernOneshotReplay, negModernCarryGcWhileLeafHeld]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintTrackSpecs.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Split PR Tracks C4-MOP specialization inheriting top-level POO trait layers."

/-! ## 5. Kernel-Checked Cross-Track Frame, Oracle & Soundness Proofs -/

theorem officialTrack_frame_disjoint_and_total :
    (∀ act ∈ officialRuntimeTraitSpec.actions,
      ∀ v ∈ officialRuntimeTraitSpec.frameVars act, v ∉ act.updatedVars) ∧
    (∀ act ∈ officialRuntimeTraitSpec.actions,
      ∀ v ∈ officialRuntimeTraitSpec.vars,
        v.name ∈ act.updatedVars ∨ v.name ∈ officialRuntimeTraitSpec.frameVars act) :=
  ⟨fun act _ v hv => frameVars_disjoint_updates officialRuntimeTraitSpec act v hv,
   fun act _ v hv => frameVars_cover_all_vars officialRuntimeTraitSpec act v hv⟩

theorem modernTrack_frame_disjoint_and_total :
    (∀ act ∈ modernRuntimeTraitSpec.actions,
      ∀ v ∈ modernRuntimeTraitSpec.frameVars act, v ∉ act.updatedVars) ∧
    (∀ act ∈ modernRuntimeTraitSpec.actions,
      ∀ v ∈ modernRuntimeTraitSpec.vars,
        v.name ∈ act.updatedVars ∨ v.name ∈ modernRuntimeTraitSpec.frameVars act) :=
  ⟨fun act _ v hv => frameVars_disjoint_updates modernRuntimeTraitSpec act v hv,
   fun act _ v hv => frameVars_cover_all_vars modernRuntimeTraitSpec act v hv⟩

theorem track_mutants_preserve_oracle :
    (negOfficialCacheServeUnpublished.vars = officialRuntimeTraitSpec.vars ∧
      negOfficialCacheServeUnpublished.invariants = officialRuntimeTraitSpec.invariants) ∧
    (negOfficialOsDbGcUnderLeaf.vars = officialRuntimeTraitSpec.vars ∧
      negOfficialOsDbGcUnderLeaf.invariants = officialRuntimeTraitSpec.invariants) ∧
    (negModernOneshotReplay.vars = modernRuntimeTraitSpec.vars ∧
      negModernOneshotReplay.invariants = modernRuntimeTraitSpec.invariants) ∧
    (negModernCarryGcWhileLeafHeld.vars = modernRuntimeTraitSpec.vars ∧
      negModernCarryGcWhileLeafHeld.invariants = modernRuntimeTraitSpec.invariants) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (
    apply QntSpec.deriveMutant_preserves_oracle
    intro m hm
    simp only [List.mem_singleton] at hm
    subst hm
    exact QntSpec.dropActionGuard_oraclePreserving _ _)

theorem officialTrack_projection_unbounded_trace_sound
    {s0 s1 : ((OwnershipTransferState × PublicationState) × RefcountState) × SafepointLockState}
    {tr : List (((OwnershipTransferEffect ⊕ PublicationEffect) ⊕ RefcountEffect) ⊕ SafepointLockEffect)}
    (hInit : ((ownershipTransferInv s0.1.1.1 ∧ monotonicPublicationInv s0.1.1.2) ∧
        refcountReclamationInv s0.1.2) ∧ safepointLockInv s0.2)
    (hTr : AuthorizedTrace officialTrackProjection.protocol.toEffectSystem s0 tr s1) :
    ((ownershipTransferInv s1.1.1.1 ∧ monotonicPublicationInv s1.1.1.2) ∧
      refcountReclamationInv s1.1.2) ∧ safepointLockInv s1.2 :=
  officialTrackProjection.trace_sound hInit hTr

theorem modernTrack_projection_unbounded_trace_sound
    {s0 s1 : (OwnershipTransferState × RefcountState) × (SafepointLockState × ContextBoundaryState)}
    {tr : List ((OwnershipTransferEffect ⊕ RefcountEffect) ⊕ (SafepointLockEffect ⊕ ContextBoundaryEffect))}
    (hInit : (ownershipTransferInv s0.1.1 ∧ refcountReclamationInv s0.1.2) ∧
      (safepointLockInv s0.2.1 ∧ contextBoundaryInv s0.2.2))
    (hTr : AuthorizedTrace modernTrackProjection.protocol.toEffectSystem s0 tr s1) :
    (ownershipTransferInv s1.1.1 ∧ refcountReclamationInv s1.1.2) ∧
      (safepointLockInv s1.2.1 ∧ contextBoundaryInv s1.2.2) :=
  modernTrackProjection.trace_sound hInit hTr

#guard officialRuntimeTraitSpec.vars.length == 17
#guard officialRuntimeTraitSpec.invariants.length == 16
#guard modernRuntimeTraitSpec.vars.length == 18
#guard modernRuntimeTraitSpec.invariants.length == 14

end Gambit.Common.PooQuintTrackSpecs
