import PooContracts
import OwnershipAndPublication
import SafepointAndContextBoundary

/-!
  Unified Top-Level Runtime Architecture Traits Composition (`GambitCommon`).

  Composes the orthogonal Gambit SMP runtime architecture traits via LeanPoo's
  `ProofObject` + `Proof.Reuse` (`registry_patch_preserves_certificate`) and
  `SmpProtocol.product` — with zero hardcoded strings, target lists, or bug
  taxonomies. Both `official-gambit/` and `modern-design/` instantiate these
  traits through `ProtocolRefinement` homomorphisms.
-/

namespace Gambit.Common.RuntimeArchitectureTraits

open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open Gambit.PooContracts
open Gambit.Common.OwnershipAndPublication
open Gambit.Common.SafepointAndContextBoundary

/-! ## 1. Unified LeanPoo `ProofObject` Over Orthogonal Runtime Architecture Traits -/

inductive ArchitectureTrait where
  | ownershipTransfer
  | monotonicPublication
  | refcountReclamation
  | safepointDisjointness
  | executionContextBoundary
  | ownerPartitionedIsolation
  deriving DecidableEq, Repr

def ArchitectureTraitState (Owner Val : Type) : ArchitectureTrait → Type
  | .ownershipTransfer         => OwnershipTransferState
  | .monotonicPublication      => PublicationState
  | .refcountReclamation       => RefcountState
  | .safepointDisjointness     => SafepointLockState
  | .executionContextBoundary  => ContextBoundaryState
  | .ownerPartitionedIsolation => OwnerPartitionedState Owner Val

def architectureTraitInv {Owner Val : Type} :
    ∀ t : ArchitectureTrait, ArchitectureTraitState Owner Val t → Prop
  | .ownershipTransfer         => ownershipTransferInv
  | .monotonicPublication      => monotonicPublicationInv
  | .refcountReclamation       => refcountReclamationInv
  | .safepointDisjointness     => safepointLockInv
  | .executionContextBoundary  => contextBoundaryInv
  | .ownerPartitionedIsolation => ownerPartitionedInv

def allArchitectureTraits : List ArchitectureTrait :=
  [.ownershipTransfer, .monotonicPublication, .refcountReclamation,
   .safepointDisjointness, .executionContextBoundary, .ownerPartitionedIsolation]

def architectureTraitObligations (Owner Val : Type) :
    List (Obligation ArchitectureTrait (ArchitectureTraitState Owner Val)) :=
  registryObligations allArchitectureTraits (architectureTraitInv (Owner := Owner) (Val := Val))

/-- Generic LeanPoo `Proof.Reuse` certificate preservation across ALL 6
    orthogonal runtime architecture traits for ANY owner/value types. -/
theorem architecture_trait_patch_preserves_certificate
    {Owner Val : Type}
    (obj : ProofObject ArchitectureTrait (ArchitectureTraitState Owner Val))
    (hObls : obj.obligations = architectureTraitObligations Owner Val)
    (cert : Certificate obj)
    (tPatch : ArchitectureTrait) (nextVal : ArchitectureTraitState Owner Val tPatch)
    (hNextInv : architectureTraitInv tPatch nextVal) :
    Certificate (append obj (Patch.set tPatch nextVal)) :=
  registry_patch_preserves_certificate allArchitectureTraits
    (architectureTraitInv (Owner := Owner) (Val := Val))
    obj hObls cert tPatch nextVal hNextInv

/-! ## 2. Composed Product Protocols Over Orthogonal Architecture Traits -/

/-- Joint lifecycle architecture (`OwnershipTransfer × MonotonicPublication × RefcountReclamation`). -/
@[instance_reducible] def lifecycleArchitectureProtocol :=
  (ownershipTransferProtocol.product monotonicPublicationProtocol).product
    refcountReclamationProtocol

theorem lifecycle_architecture_trace_sound
    {s0 s1 : (OwnershipTransferState × PublicationState) × RefcountState}
    {tr : List ((OwnershipTransferEffect ⊕ PublicationEffect) ⊕ RefcountEffect)}
    (hInit : (ownershipTransferInv s0.1.1 ∧ monotonicPublicationInv s0.1.2) ∧ refcountReclamationInv s0.2)
    (hTr : AuthorizedTrace lifecycleArchitectureProtocol.toEffectSystem s0 tr s1) :
    (ownershipTransferInv s1.1.1 ∧ monotonicPublicationInv s1.1.2) ∧ refcountReclamationInv s1.2 :=
  lifecycleArchitectureProtocol.trace_sound hInit hTr

/-- Joint boundary/isolation architecture
    (`SafepointLock × ExecutionContextBoundary × OwnerPartitionedState Owner Val`)
    parameterized over arbitrary `Owner` and `Val` types. -/
@[instance_reducible] def boundaryArchitectureProtocol (Owner Val : Type) [DecidableEq Owner] :=
  (safepointLockProtocol.product executionContextProtocol).product
    (ownerPartitionedProtocol Owner Val)

theorem boundary_architecture_trace_sound
    {Owner Val : Type} [DecidableEq Owner]
    {s0 s1 : (SafepointLockState × ContextBoundaryState) × OwnerPartitionedState Owner Val}
    {tr : List ((SafepointLockEffect ⊕ ContextBoundaryEffect) ⊕ OwnerWriteEffect Owner Val)}
    (hInit : (safepointLockInv s0.1.1 ∧ contextBoundaryInv s0.1.2) ∧ ownerPartitionedInv s0.2)
    (hTr : AuthorizedTrace (boundaryArchitectureProtocol Owner Val).toEffectSystem s0 tr s1) :
    (safepointLockInv s1.1.1 ∧ contextBoundaryInv s1.1.2) ∧ ownerPartitionedInv s1.2 :=
  (boundaryArchitectureProtocol Owner Val).trace_sound hInit hTr

end Gambit.Common.RuntimeArchitectureTraits
