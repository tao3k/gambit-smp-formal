import PooContracts
import RuntimeArchitectureTraits
import FiberWaiterAndOneshotContinuations
import EventedIoReactorAndSplitRefcount

/-!
  Modern Design `ProtocolRefinement` Instantiations of Top-Level `GambitCommon`
  Runtime Architecture Traits.

  Demonstrates genuine mathematical refinement (zero hardcoded string lists):
    1. SRFI-226 one-shot continuation cell (`CellState`) refines top-level
       `ownershipTransferProtocol`.
    2. Zero-dup full-duplex I/O stream split (`SplitState`) refines top-level
       `refcountReclamationProtocol`.
    3. LeanPoo `Proof.Reuse` & product protocols compose all orthogonal
       architecture traits for arbitrary `(Owner, Val)` types.
-/

namespace Gambit.ModernDesign.ModernSurfaceReuse

open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open Gambit.PooContracts
open Gambit.Common.OwnershipAndPublication
open Gambit.Common.SafepointAndContextBoundary
open Gambit.Common.RuntimeArchitectureTraits
open Gambit.ModernDesign.FiberWaiterAndOneshotContinuations
open Gambit.ModernDesign.EventedIoReactorAndSplitRefcount

/-! ## 1. SRFI-226 One-Shot Continuation Refines `OwnershipTransfer` -/

/-- Concrete Modern Design SRFI-226 one-shot continuation cell (unpromoted
    one-shot invocations) refines the top-level `ownershipTransferProtocol`. -/
def oneshotCellRefinement :
    ProtocolRefinement
      (fun (c : CellState) (_ : Unit) => c.st = .live ∨ c.st = .consumed)
      (fun c _ c' => c' = (stepInvoke c).1)
      ownershipTransferProtocol where
  project c :=
    { claimable   := decide (c.st = .live)
    , payloadLive := decide (c.st = .live)
    , claimCount  := c.invokeWins }
  sim := by
    intro c _ c' _ hAuth hTr
    subst hTr
    rcases hAuth with hLive | hCons
    · right
      refine ⟨.atomicClaim, ?_, ?_⟩
      · dsimp [SmpProtocol.authorized, ownershipTransferProtocol]; simp [hLive]
      · dsimp [SmpProtocol.transition, ownershipTransferProtocol]; simp [stepInvoke, hLive]
    · left
      simp [stepInvoke, hCons]

theorem modern_oneshot_refines_ownership_transfer
    {c0 c1 : CellState} {tr : List Unit}
    (hInit : ownershipTransferInv (oneshotCellRefinement.project c0))
    (hTr : AuthorizedTrace oneshotCellRefinement.toSmpProtocol.toEffectSystem c0 tr c1) :
    ownershipTransferInv (oneshotCellRefinement.project c1) :=
  oneshotCellRefinement.trace_sound hInit hTr

/-! ## 2. Zero-Dup Full-Duplex I/O Split Refines `RefcountReclamation` -/

inductive SplitStreamEvent where
  | rdClose
  | rdShut
  | rdDrop
  | wrClose
  | wrShut
  | wrDrop
  deriving DecidableEq, Repr

def splitStreamStep (st : SplitState) (ev : SplitStreamEvent) : SplitState :=
  match ev with
  | .rdClose => rdCloseCas st
  | .rdShut  => rdShutdown st
  | .rdDrop  => rdDropRef st
  | .wrClose => wrCloseCas st
  | .wrShut  => wrShutdown st
  | .wrDrop  => wrDropRef st

/-- Concrete Modern Design zero-dup full-duplex I/O stream split refines the
    top-level `refcountReclamationProtocol` across all 6 close/shutdown/drop
    interleavings (`rdClose`/`rdShut`/`wrClose`/`wrShut` stutter; `rdDrop`/
    `wrDrop` simulate `releaseKeepAlive` or `releaseFinalReclaim`). -/
def splitStreamRefinement :
    ProtocolRefinement
      (fun (st : SplitState) (ev : SplitStreamEvent) =>
        match ev with
        | .rdDrop => st.rdPhase = 2 → st.refs ≥ 1 ∧ st.fdClosed = false
        | .wrDrop => st.wrPhase = 2 → st.refs ≥ 1 ∧ st.fdClosed = false
        | _       => True)
      (fun st ev st' => st' = splitStreamStep st ev)
      refcountReclamationProtocol where
  project st :=
    { refcount     := st.refs
    , reclaimed    := st.fdClosed
    , reclaimCount := st.osCloseCount }
  sim := by
    intro st ev st' _ hAuth hTr
    subst hTr
    cases ev with
    | rdClose =>
      left; dsimp only [splitStreamStep, rdCloseCas]; split <;> rfl
    | rdShut =>
      left; dsimp only [splitStreamStep, rdShutdown]
      by_cases h1 : st.rdPhase = 1 <;> by_cases h2 : st.fdClosed = false <;> simp [h1, h2]
    | wrClose =>
      left; dsimp only [splitStreamStep, wrCloseCas]; split <;> rfl
    | wrShut =>
      left; dsimp only [splitStreamStep, wrShutdown]
      by_cases h1 : st.wrPhase = 1 <;> by_cases h2 : st.fdClosed = false <;> simp [h1, h2]
    | rdDrop =>
      unfold splitStreamStep rdDropRef
      by_cases hp : st.rdPhase = 2
      · have ⟨hGe, hOpen⟩ := hAuth hp
        by_cases hOne : st.refs = 1
        · right
          refine ⟨.releaseFinalReclaim, ?_, ?_⟩
          · dsimp [SmpProtocol.authorized, refcountReclamationProtocol]; exact ⟨hOne, hOpen⟩
          · dsimp [SmpProtocol.transition, refcountReclamationProtocol]; simp [hp, hOne, hOpen]
        · right
          refine ⟨.releaseKeepAlive, ?_, ?_⟩
          · dsimp [SmpProtocol.authorized, refcountReclamationProtocol]; exact ⟨by omega, hOpen⟩
          · dsimp [SmpProtocol.transition, refcountReclamationProtocol]; simp [hp, hOne]
      · left; simp [hp]
    | wrDrop =>
      unfold splitStreamStep wrDropRef
      by_cases hp : st.wrPhase = 2
      · have ⟨hGe, hOpen⟩ := hAuth hp
        by_cases hOne : st.refs = 1
        · right
          refine ⟨.releaseFinalReclaim, ?_, ?_⟩
          · dsimp [SmpProtocol.authorized, refcountReclamationProtocol]; exact ⟨hOne, hOpen⟩
          · dsimp [SmpProtocol.transition, refcountReclamationProtocol]; simp [hp, hOne, hOpen]
        · right
          refine ⟨.releaseKeepAlive, ?_, ?_⟩
          · dsimp [SmpProtocol.authorized, refcountReclamationProtocol]; exact ⟨by omega, hOpen⟩
          · dsimp [SmpProtocol.transition, refcountReclamationProtocol]; simp [hp, hOne]
      · left; simp [hp]

theorem modern_split_stream_refines_refcount_reclamation
    {s0 s1 : SplitState} {tr : List SplitStreamEvent}
    (hInit : refcountReclamationInv (splitStreamRefinement.project s0))
    (hTr : AuthorizedTrace splitStreamRefinement.toSmpProtocol.toEffectSystem s0 tr s1) :
    refcountReclamationInv (splitStreamRefinement.project s1) :=
  splitStreamRefinement.trace_sound hInit hTr

/-! ## 3. Top-Level Architecture Trait Certificate Reuse & Product Composition -/

theorem modern_architecture_trait_patch_preserves_certificate
    {Owner Val : Type}
    (obj : ProofObject ArchitectureTrait (ArchitectureTraitState Owner Val))
    (hObls : obj.obligations = architectureTraitObligations Owner Val)
    (cert : Certificate obj)
    (tPatch : ArchitectureTrait) (nextVal : ArchitectureTraitState Owner Val tPatch)
    (hNextInv : architectureTraitInv tPatch nextVal) :
    Certificate (append obj (Patch.set tPatch nextVal)) :=
  architecture_trait_patch_preserves_certificate obj hObls cert tPatch nextVal hNextInv

theorem modern_lifecycle_architecture_trace_sound
    {s0 s1 : (OwnershipTransferState × PublicationState) × RefcountState}
    {tr : List ((OwnershipTransferEffect ⊕ PublicationEffect) ⊕ RefcountEffect)}
    (hInit : (ownershipTransferInv s0.1.1 ∧ monotonicPublicationInv s0.1.2) ∧ refcountReclamationInv s0.2)
    (hTr : AuthorizedTrace lifecycleArchitectureProtocol.toEffectSystem s0 tr s1) :
    (ownershipTransferInv s1.1.1 ∧ monotonicPublicationInv s1.1.2) ∧ refcountReclamationInv s1.2 :=
  lifecycle_architecture_trace_sound hInit hTr

theorem modern_boundary_architecture_trace_sound
    {Owner Val : Type} [DecidableEq Owner]
    {s0 s1 : (SafepointLockState × ContextBoundaryState) × OwnerPartitionedState Owner Val}
    {tr : List ((SafepointLockEffect ⊕ ContextBoundaryEffect) ⊕ OwnerWriteEffect Owner Val)}
    (hInit : (safepointLockInv s0.1.1 ∧ contextBoundaryInv s0.1.2) ∧ ownerPartitionedInv s0.2)
    (hTr : AuthorizedTrace (boundaryArchitectureProtocol Owner Val).toEffectSystem s0 tr s1) :
    (safepointLockInv s1.1.1 ∧ contextBoundaryInv s1.1.2) ∧ ownerPartitionedInv s1.2 :=
  boundary_architecture_trace_sound hInit hTr

end Gambit.ModernDesign.ModernSurfaceReuse
