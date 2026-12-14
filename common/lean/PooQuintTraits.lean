import LeanPoo.Quint.Emit
import RuntimeArchitectureTraits

/-!
  Top-Level POO-Managed Quint Architectural Trait Prototypes (`GambitCommon`).

  Built directly on upstream `LeanPoo.Quint` (`QntSpec`, `QntSpec.Mixin`,
  `composeSpecByC4`, `QntSpec.deriveMutant`, `BoundedQuintProjection`) and
  `LeanPoo.Object.MOP` (`C4Dispatch`):
  - Encodes all 6 GC-agnostic Gambit SMP runtime architecture traits as
    composable POO `QntSpec.Mixin` layers with automatic frame conditions
    (`Slots \ modified` synthesized by `QntSpec.frameVars`).
  - Composes `ownership_publication_contracts` and
    `safepoint_context_boundary_contracts` via `composeSpecByC4`, binding each
    to its unbounded `GambitCommon` product `Protocol` inside a
    `BoundedQuintProjection`.
  - Derives all 6 red-team negative mutant modules surgically via
    `QntSpec.deriveMutant` (~3 lines each, zero `sed` patching, zero synthetic
    `enforce_*` switches), with kernel-checked `OraclePreserving` proofs
    guaranteeing identical state schema and `invAll` oracle.
-/

namespace Gambit.Common.PooQuintTraits

open LeanPoo.Prototype
open LeanPoo.Object
open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open LeanPoo.Quint
open Gambit.Common.OwnershipAndPublication
open Gambit.Common.SafepointAndContextBoundary
open Gambit.Common.RuntimeArchitectureTraits

@[inline] private def v (name : String) : QntExpr := .var name

/-- Compose an ordered list of `QntSpec.Mixin`s (most-specific first) into one mixin. -/
def composeMixins (ms : List QntSpec.Mixin) : QntSpec.Mixin :=
  ms.foldr LeanPoo.Prototype.compose LeanPoo.Prototype.identity

/-- Reusable Trait 1 (`ownership_transfer_inv`) expression builder for self-contained specs. -/
def ownershipTransferInvExpr (claimable payloadLive claimCount nullCall : QntExpr) : QntExpr :=
  (claimCount.le (.int 1)).and
    ((claimable.eq (claimCount.eq (.int 0))).and
      ((claimable.implies payloadLive).and nullCall.not))

/-- Reusable Trait 3 (`refcount_reclamation_inv`) expression builder for self-contained specs. -/
def refcountReclamationInvExpr
    (baseAlive borrows reclaimed reclaimCount uaf : QntExpr) : QntExpr :=
  (reclaimCount.le (.int 1)).and
    ((reclaimed.eq (reclaimCount.eq (.int 1))).and
      ((reclaimed.implies (baseAlive.not.and (borrows.eq (.int 0)))).and uaf.not))

/-- Reusable Trait 4 (`safepoint_lock_inv`) expression builder for self-contained specs. -/
def safepointLockInvExpr (leafHolders gcActive deadlock : QntExpr) : QntExpr :=
  (gcActive.implies (leafHolders.eq (.int 0))).and deadlock.not

/-! ## 1. Six Composable POO Architectural Trait Layers (`QntSpec.Mixin`) -/

/-- Trait 1 POO layer: exclusive atomic ownership transfer (single-winner claim). -/
def ownershipTransferLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_ownership_claim_bound",
            expr := (v "claim_count").le (.int 1) },
          { name := "inv_ownership_claimable_exact",
            expr := (v "claimable").eq ((v "claim_count").eq (.int 0)) },
          { name := "inv_ownership_payload_live",
            expr := (v "claimable").implies (v "payload_live") },
          { name := "inv_ownership_no_null_call",
            expr := (v "null_call").not } ],
      QntSpec.addActions
        [ { name := "ownership_claim_step",
            guards := [v "claimable"],
            updates :=
              [ ("claimable", .bool false),
                ("payload_live", .bool false),
                ("claim_count", (v "claim_count").add (.int 1)),
                ("null_call", (v "null_call").or ((v "payload_live").not)) ] } ],
      QntSpec.addVars
        [ { name := "claimable", ty := .bool, init := .bool true },
          { name := "payload_live", ty := .bool, init := .bool true },
          { name := "claim_count", ty := .int, init := .int 0 },
          { name := "null_call", ty := .bool, init := .bool false } ] ]

/-- Trait 2 POO layer: monotonic 3-state publication lattice (0=uninit, 1=initing, 2=ready)
    with failure rollback to 0 and single-winner CAS initialization. -/
def monotonicPublicationLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_pub_single_initializer",
            expr := (v "active_init").le (.int 1) },
          { name := "inv_pub_initing_iff_active",
            expr := ((v "pub_phase").eq (.int 1)).eq ((v "active_init").eq (.int 1)) },
          { name := "inv_pub_monotonic_ready",
            expr := (v "ever_published").implies ((v "pub_phase").eq (.int 2)) },
          { name := "inv_pub_ready_quiescent",
            expr := ((v "pub_phase").eq (.int 2)).implies ((v "active_init").eq (.int 0)) } ],
      QntSpec.addActions
        [ { name := "publication_begin_step",
            guards := [(v "pub_phase").eq (.int 0)],
            updates :=
              [ ("pub_phase", .int 1),
                ("active_init", (v "active_init").add (.int 1)) ] },
          { name := "publication_commit_step",
            guards := [(v "pub_phase").eq (.int 1)],
            updates :=
              [ ("pub_phase", .int 2),
                ("active_init", QntExpr.ite ((v "active_init").gt (.int 0))
                  ((v "active_init").sub (.int 1)) (.int 0)),
                ("ever_published", .bool true) ] },
          { name := "publication_rollback_step",
            guards := [(v "pub_phase").eq (.int 1)],
            updates :=
              [ ("pub_phase", .int 0),
                ("active_init", QntExpr.ite ((v "active_init").gt (.int 0))
                  ((v "active_init").sub (.int 1)) (.int 0)) ] } ],
      QntSpec.addVars
        [ { name := "pub_phase", ty := .int, init := .int 0 },
          { name := "active_init", ty := .int, init := .int 0 },
          { name := "ever_published", ty := .bool, init := .bool false } ] ]

/-- Trait 3 POO layer: reference-counted reclamation (zero UAF, at-most-once free). -/
def refcountReclamationLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_rc_at_most_once_free",
            expr := (v "reclaim_count").le (.int 1) },
          { name := "inv_rc_reclaimed_exact",
            expr := (v "reclaimed").eq ((v "reclaim_count").eq (.int 1)) },
          { name := "inv_rc_reclaimed_drained",
            expr := (v "reclaimed").implies (((v "base_alive").not).and ((v "borrows").eq (.int 0))) },
          { name := "inv_rc_no_uaf",
            expr := (v "uaf").not } ],
      QntSpec.addActions
        [ { name := "refcount_retain_step",
            guards := [(v "reclaimed").not, (v "borrows").lt (.int 2)],
            updates := [("borrows", (v "borrows").add (.int 1))] },
          { name := "refcount_drop_base_step",
            guards := [v "base_alive"],
            updates :=
              [ ("base_alive", .bool false),
                ("reclaimed", QntExpr.ite ((v "borrows").eq (.int 0)) (.bool true) (v "reclaimed")),
                ("reclaim_count", QntExpr.ite ((v "borrows").eq (.int 0))
                  ((v "reclaim_count").add (.int 1)) (v "reclaim_count")) ] },
          { name := "refcount_drop_borrow_step",
            guards := [(v "borrows").gt (.int 0)],
            updates :=
              [ ("borrows", (v "borrows").sub (.int 1)),
                ("reclaimed", QntExpr.ite (((v "base_alive").not).and ((v "borrows").eq (.int 1)))
                  (.bool true) (v "reclaimed")),
                ("reclaim_count", QntExpr.ite (((v "base_alive").not).and ((v "borrows").eq (.int 1)))
                  ((v "reclaim_count").add (.int 1)) (v "reclaim_count")),
                ("uaf", (v "uaf").or (v "reclaimed")) ] } ],
      QntSpec.addVars
        [ { name := "base_alive", ty := .bool, init := .bool true },
          { name := "borrows", ty := .int, init := .int 0 },
          { name := "reclaimed", ty := .bool, init := .bool false },
          { name := "reclaim_count", ty := .int, init := .int 0 },
          { name := "uaf", ty := .bool, init := .bool false } ] ]

/-- Trait 4 POO layer: leaf-lock vs GC-safepoint disjointness. -/
def safepointLockLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_safepoint_disjoint",
            expr := (v "gc_active").implies ((v "leaf_holders").eq (.int 0)) },
          { name := "inv_safepoint_no_deadlock",
            expr := (v "deadlock").not } ],
      QntSpec.addActions
        [ { name := "leaf_lock_acquire",
            guards := [(v "gc_active").not, (v "leaf_holders").lt (.int 2)],
            updates := [("leaf_holders", (v "leaf_holders").add (.int 1))] },
          { name := "leaf_lock_release",
            guards := [(v "leaf_holders").gt (.int 0)],
            updates := [("leaf_holders", (v "leaf_holders").sub (.int 1))] },
          { name := "gc_safepoint_enter",
            guards := [(v "gc_active").not, (v "leaf_holders").eq (.int 0)],
            updates :=
              [ ("gc_active", .bool true),
                ("deadlock", (v "deadlock").or ((v "leaf_holders").gt (.int 0))) ] },
          { name := "gc_safepoint_exit",
            guards := [v "gc_active"],
            updates := [("gc_active", .bool false)] } ],
      QntSpec.addVars
        [ { name := "leaf_holders", ty := .int, init := .int 0 },
          { name := "gc_active", ty := .bool, init := .bool false },
          { name := "deadlock", ty := .bool, init := .bool false } ] ]

/-- Trait 5 POO layer: execution-context capability boundary
    (`mutator` / `async_signal` / `post_fork_child`). -/
def executionContextLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_context_epoch_monotone",
            expr := (v "drained_epoch").le (v "signal_epoch") },
          { name := "inv_context_zero_unsafe_ops",
            expr := (v "unsafe_ops").eq (.int 0) } ],
      QntSpec.addActions
        [ { name := "mutator_lock_toggle",
            guards := [],
            updates := [("parent_lock_held", (v "parent_lock_held").not)] },
          { name := "signal_atomic_bump",
            guards := [(v "signal_epoch").lt (.int 2)],
            updates := [("signal_epoch", (v "signal_epoch").add (.int 1))] },
          { name := "mutator_drain_epoch",
            guards := [(v "parent_lock_held").not],
            updates := [("drained_epoch", v "signal_epoch")] },
          { name := "postfork_lockfree_reset",
            guards := [],
            updates := [("parent_lock_held", .bool false)] } ],
      QntSpec.addVars
        [ { name := "parent_lock_held", ty := .bool, init := .bool false },
          { name := "signal_epoch", ty := .int, init := .int 0 },
          { name := "drained_epoch", ty := .int, init := .int 0 },
          { name := "unsafe_ops", ty := .int, init := .int 0 } ] ]

/-- Trait 6 POO layer: owner-partitioned state isolation across distinct owners. -/
def ownerPartitionLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_owner1_isolated",
            expr := (v "slot1").eq (v "exp1") },
          { name := "inv_owner2_isolated",
            expr := (v "slot2").eq (v "exp2") } ],
      QntSpec.addActions
        [ { name := "owner1_write_step",
            guards := [(v "slot1").lt (.int 2)],
            updates :=
              [ ("slot1", (v "slot1").add (.int 1)),
                ("exp1", (v "exp1").add (.int 1)) ] },
          { name := "owner2_write_step",
            guards := [(v "slot2").lt (.int 2)],
            updates :=
              [ ("slot2", (v "slot2").add (.int 1)),
                ("exp2", (v "exp2").add (.int 1)) ] } ],
      QntSpec.addVars
        [ { name := "slot1", ty := .int, init := .int 0 },
          { name := "slot2", ty := .int, init := .int 0 },
          { name := "exp1", ty := .int, init := .int 0 },
          { name := "exp2", ty := .int, init := .int 0 } ] ]

/-- Shared registry of all 6 GC-agnostic top-level POO Quint trait layers. -/
def commonTraitLayers : List (String × QntSpec.Mixin) :=
  [ ("OwnershipTransferLayer", ownershipTransferLayer),
    ("MonotonicPublicationLayer", monotonicPublicationLayer),
    ("RefcountReclamationLayer", refcountReclamationLayer),
    ("SafepointLockLayer", safepointLockLayer),
    ("ExecutionContextLayer", executionContextLayer),
    ("OwnerPartitionLayer", ownerPartitionLayer) ]

/-! ## 2. C4-MOP Suite Profiles & Composed Positive Prototypes -/

inductive CommonTraitSuite where
  | lifecycleSuite
  | boundarySuite
  deriving DecidableEq, Repr

instance : C4Dispatch CommonTraitSuite where
  precedence
    | .lifecycleSuite =>
        ["RefcountReclamationLayer", "MonotonicPublicationLayer", "OwnershipTransferLayer"]
    | .boundarySuite =>
        ["OwnerPartitionLayer", "ExecutionContextLayer", "SafepointLockLayer"]

def lifecyclePositiveSpec : QntSpec :=
  composeSpecByC4 commonTraitLayers CommonTraitSuite.lifecycleSuite
    (QntSpec.empty "ownership_publication_contracts")

def boundaryPositiveSpec : QntSpec :=
  composeSpecByC4 commonTraitLayers CommonTraitSuite.boundarySuite
    (QntSpec.empty "safepoint_context_boundary_contracts")

/-! ## 3. Six Surgical POO Red-Team Negative Mutants (Zero `sed`, Zero Switches) -/

/-- Red-team mutant 1: drops atomic `claimable` guard -> double claim + null call. -/
def negOwnershipDoubleClaim : QntSpec :=
  QntSpec.deriveMutant lifecyclePositiveSpec "neg_ownership_double_claim"
    [ QntSpec.dropActionGuard "ownership_claim_step" 0 ]

/-- Red-team mutant 2: replaces `pub_phase == 0` guard with allowing concurrent init at phase 1. -/
def negPublicationConcurrentInit : QntSpec :=
  QntSpec.deriveMutant lifecyclePositiveSpec "neg_publication_concurrent_init"
    [ QntSpec.dropActionGuard "publication_begin_step" 0,
      QntSpec.extendActionGuards "publication_begin_step"
        [((v "pub_phase").eq (.int 0)).or ((v "pub_phase").eq (.int 1))] ]

/-- Red-team mutant 3: drops `borrows == 0` drain check on base drop -> premature free + UAF. -/
def negRefcountPrematureFree : QntSpec :=
  QntSpec.deriveMutant lifecyclePositiveSpec "neg_refcount_premature_free"
    [ QntSpec.replaceActionUpdate "refcount_drop_base_step" "reclaimed" (.bool true),
      QntSpec.replaceActionUpdate "refcount_drop_base_step" "reclaim_count"
        ((v "reclaim_count").add (.int 1)),
      QntSpec.replaceActionUpdate "refcount_drop_base_step" "uaf"
        ((v "uaf").or ((v "borrows").gt (.int 0))) ]

/-- Red-team mutant 4: drops `leaf_holders == 0` guard on GC safepoint entry -> deadlock. -/
def negSafepointUnderLeafLock : QntSpec :=
  QntSpec.deriveMutant boundaryPositiveSpec "neg_safepoint_under_leaf_lock"
    [ QntSpec.dropActionGuard "gc_safepoint_enter" 1 ]

/-- Red-team mutant 5: injects unsafe lock acquisition from async-signal/post-fork context. -/
def negContextUnsafeLock : QntSpec :=
  QntSpec.deriveMutant boundaryPositiveSpec "neg_context_unsafe_lock"
    [ QntSpec.injectAction
        { name := "signal_unsafe_lock_acquire",
          guards := [(v "unsafe_ops").lt (.int 2)],
          updates := [("unsafe_ops", (v "unsafe_ops").add (.int 1))] } ]

/-- Red-team mutant 6: owner 1 clobbers owner 2's slot -> breaks owner-partition isolation. -/
def negOwnerCrossClobber : QntSpec :=
  QntSpec.deriveMutant boundaryPositiveSpec "neg_owner_cross_clobber"
    [ QntSpec.replaceActionUpdate "owner1_write_step" "slot2" ((v "slot2").add (.int 1)) ]

/-! ## 4. Dual-Projection Bundles (`Protocol` ↔ `QntSpec`) -/

def lifecycleProjection :
    BoundedQuintProjection
      ((OwnershipTransferState × PublicationState) × RefcountState)
      ((OwnershipTransferEffect ⊕ PublicationEffect) ⊕ RefcountEffect) where
  protocol := lifecycleArchitectureProtocol
  positiveSpec := lifecyclePositiveSpec
  mutants := [negOwnershipDoubleClaim, negPublicationConcurrentInit, negRefcountPrematureFree]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintTraits.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Composes OwnershipTransfer + MonotonicPublication + RefcountReclamation via LeanPoo C4-MOP."

def boundaryProjection :
    BoundedQuintProjection
      ((SafepointLockState × ContextBoundaryState) × OwnerPartitionedState Nat Nat)
      ((SafepointLockEffect ⊕ ContextBoundaryEffect) ⊕ OwnerWriteEffect Nat Nat) where
  protocol := boundaryArchitectureProtocol Nat Nat
  positiveSpec := boundaryPositiveSpec
  mutants := [negSafepointUnderLeafLock, negContextUnsafeLock, negOwnerCrossClobber]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintTraits.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Composes SafepointLock + ExecutionContextBoundary + OwnerPartition via LeanPoo C4-MOP."

/-! ## 5. Kernel-Checked Frame, Oracle-Preservation, Dictionary & Soundness Proofs -/

theorem lifecycle_frame_disjoint_and_total :
    (∀ act ∈ lifecyclePositiveSpec.actions,
      ∀ v ∈ lifecyclePositiveSpec.frameVars act, v ∉ act.updatedVars) ∧
    (∀ act ∈ lifecyclePositiveSpec.actions,
      ∀ v ∈ lifecyclePositiveSpec.vars,
        v.name ∈ act.updatedVars ∨ v.name ∈ lifecyclePositiveSpec.frameVars act) :=
  ⟨fun act _ v hv => frameVars_disjoint_updates lifecyclePositiveSpec act v hv,
   fun act _ v hv => frameVars_cover_all_vars lifecyclePositiveSpec act v hv⟩

theorem boundary_frame_disjoint_and_total :
    (∀ act ∈ boundaryPositiveSpec.actions,
      ∀ v ∈ boundaryPositiveSpec.frameVars act, v ∉ act.updatedVars) ∧
    (∀ act ∈ boundaryPositiveSpec.actions,
      ∀ v ∈ boundaryPositiveSpec.vars,
        v.name ∈ act.updatedVars ∨ v.name ∈ boundaryPositiveSpec.frameVars act) :=
  ⟨fun act _ v hv => frameVars_disjoint_updates boundaryPositiveSpec act v hv,
   fun act _ v hv => frameVars_cover_all_vars boundaryPositiveSpec act v hv⟩

theorem lifecycle_mutants_preserve_oracle :
    (negOwnershipDoubleClaim.vars = lifecyclePositiveSpec.vars ∧
      negOwnershipDoubleClaim.invariants = lifecyclePositiveSpec.invariants) ∧
    (negPublicationConcurrentInit.vars = lifecyclePositiveSpec.vars ∧
      negPublicationConcurrentInit.invariants = lifecyclePositiveSpec.invariants) ∧
    (negRefcountPrematureFree.vars = lifecyclePositiveSpec.vars ∧
      negRefcountPrematureFree.invariants = lifecyclePositiveSpec.invariants) := by
  refine ⟨?_, ?_, ?_⟩
  · apply QntSpec.deriveMutant_preserves_oracle
    intro m hm
    simp only [List.mem_singleton] at hm
    subst hm
    exact QntSpec.dropActionGuard_oraclePreserving _ _
  · apply QntSpec.deriveMutant_preserves_oracle
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact QntSpec.dropActionGuard_oraclePreserving _ _
    · exact QntSpec.overrideAction_oraclePreserving _ _
  · apply QntSpec.deriveMutant_preserves_oracle
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _

theorem boundary_mutants_preserve_oracle :
    (negSafepointUnderLeafLock.vars = boundaryPositiveSpec.vars ∧
      negSafepointUnderLeafLock.invariants = boundaryPositiveSpec.invariants) ∧
    (negContextUnsafeLock.vars = boundaryPositiveSpec.vars ∧
      negContextUnsafeLock.invariants = boundaryPositiveSpec.invariants) ∧
    (negOwnerCrossClobber.vars = boundaryPositiveSpec.vars ∧
      negOwnerCrossClobber.invariants = boundaryPositiveSpec.invariants) := by
  refine ⟨?_, ?_, ?_⟩
  · apply QntSpec.deriveMutant_preserves_oracle
    intro m hm
    simp only [List.mem_singleton] at hm
    subst hm
    exact QntSpec.dropActionGuard_oraclePreserving _ _
  · apply QntSpec.deriveMutant_preserves_oracle
    intro m hm
    simp only [List.mem_singleton] at hm
    subst hm
    exact QntSpec.injectAction_oraclePreserving _
  · apply QntSpec.deriveMutant_preserves_oracle
    intro m hm
    simp only [List.mem_singleton] at hm
    subst hm
    exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _

theorem qnt_trait_mixin_dictionary_commutes (m1 m2 : QntSpec.Mixin) :
    let bridge := QntSpec.dictionaryBridge
    bridge.toPrototype bridge bridge (compose m2 m1) =
      compose (bridge.toPrototype bridge bridge m2)
              (bridge.toPrototype bridge bridge m1) :=
  QntSpec.mixin_dictionary_commutes m1 m2

theorem lifecycle_projection_unbounded_trace_sound
    {s0 s1 : (OwnershipTransferState × PublicationState) × RefcountState}
    {tr : List ((OwnershipTransferEffect ⊕ PublicationEffect) ⊕ RefcountEffect)}
    (hInit : (ownershipTransferInv s0.1.1 ∧ monotonicPublicationInv s0.1.2) ∧
      refcountReclamationInv s0.2)
    (hTr : AuthorizedTrace lifecycleProjection.protocol.toEffectSystem s0 tr s1) :
    (ownershipTransferInv s1.1.1 ∧ monotonicPublicationInv s1.1.2) ∧
      refcountReclamationInv s1.2 :=
  lifecycleProjection.trace_sound hInit hTr

theorem boundary_projection_unbounded_trace_sound
    {s0 s1 : (SafepointLockState × ContextBoundaryState) × OwnerPartitionedState Nat Nat}
    {tr : List ((SafepointLockEffect ⊕ ContextBoundaryEffect) ⊕ OwnerWriteEffect Nat Nat)}
    (hInit : (safepointLockInv s0.1.1 ∧ contextBoundaryInv s0.1.2) ∧ ownerPartitionedInv s0.2)
    (hTr : AuthorizedTrace boundaryProjection.protocol.toEffectSystem s0 tr s1) :
    (safepointLockInv s1.1.1 ∧ contextBoundaryInv s1.1.2) ∧ ownerPartitionedInv s1.2 :=
  boundaryProjection.trace_sound hInit hTr

#guard lifecyclePositiveSpec.vars.length == 12
#guard lifecyclePositiveSpec.invariants.length == 12
#guard boundaryPositiveSpec.vars.length == 11
#guard boundaryPositiveSpec.invariants.length == 6

end Gambit.Common.PooQuintTraits
