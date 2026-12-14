import PooContracts
import PooObjectSystem
import RuntimeArchitectureTraits
import RuntimeCapabilityDispatch
import CacheReadyPublicationLaws
import CallbackProducerCarryLaws
import ConcurrentMajorSatbAndHandshake
import FiberWaiterAndOneshotContinuations
import EventedIoReactorAndSplitRefcount

/-!
  Modern Design `ProtocolRefinement` Instantiations of All 6 Top-Level
  `GambitCommon` Runtime Architecture Traits.

  Demonstrates genuine mathematical refinement across every trait (zero
  hardcoded string lists):
    1. `OwnershipTransfer`: SRFI-226 one-shot continuation cell (`CellState`).
    2. `RefcountReclamation`: zero-dup full-duplex I/O stream split (`SplitState`).
    3. `MonotonicPublication`: cache-ready entry publication (`CacheEntryState`).
    4. `SafepointLock`: carry-result pin & settlement boundary (`CarryReleaseState`).
    5. `ExecutionContext`: asymmetric per-processor handshake epoch (`HandshakeState Proc`).
    6. `OwnerPartitioned`: per-processor coordinator FFI scan lease (`HandshakeState Proc`).
    7. LeanPoo `Proof.Reuse`, MOP `DispatchTable`, CLOS `standardDispatchProtocol`,
       and product composition across arbitrary `(Owner, Val)` types.
-/

namespace Gambit.ModernDesign.ModernSurfaceReuse

open LeanPoo.Proof
open LeanPoo.Proof.DispatchProtocol
open LeanPoo.Object
open LeanPoo.Functional.Transformation
open Gambit.PooContracts
open Gambit.PooObjectSystem
open Gambit.Common.OwnershipAndPublication
open Gambit.Common.SafepointAndContextBoundary
open Gambit.Common.RuntimeArchitectureTraits
open Gambit.Common.RuntimeCapabilityDispatch
open Gambit.ModernDesign.CacheReadyPublication
open Gambit.ModernDesign.CallbackProducerAndCarry
open Gambit.ModernDesign.ConcurrentMajorSatbAndHandshake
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
    (hTr : AuthorizedTrace oneshotCellRefinement.toProtocol.toEffectSystem c0 tr c1) :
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
    (hTr : AuthorizedTrace splitStreamRefinement.toProtocol.toEffectSystem s0 tr s1) :
    refcountReclamationInv (splitStreamRefinement.project s1) :=
  splitStreamRefinement.trace_sound hInit hTr

/-! ## 3. Cache-Ready Publication Refines `MonotonicPublication` -/

/-- Concrete Modern Design `CacheEntryState` (`CacheReadyPublication`) refines
    the top-level `MonotonicPublication` architecture trait across all 5
    actions (`publish` simulates `commitReady`; `pin`/`unpin`/`retire`/`reclaim`
    stutter on `ready`). -/
def cacheEntryPublicationRefinement :
    ProtocolRefinement
      pubAuth
      (fun s a s' => s' = pubStep s a)
      monotonicPublicationProtocol where
  project s :=
    { phase :=
        match s.phase with
        | .unallocated | .rolledBack   => .uninit
        | .constructing | .initialized => .initializing
        | .published | .retired        => .ready
    , activeInit :=
        match s.phase with
        | .constructing | .initialized => 1
        | _                            => 0
    , everPublished :=
        match s.phase with
        | .published | .retired => true
        | _                     => false }
  sim := by
    intro s a s' _ hAuth hTr
    subst hTr
    cases a with
    | publish =>
      rcases hAuth with ⟨hInit, _, _⟩
      right
      refine ⟨.commitReady, ?_, ?_⟩
      · dsimp [SmpProtocol.authorized, monotonicPublicationProtocol]; simp [hInit]
      · dsimp [SmpProtocol.transition, monotonicPublicationProtocol, pubStep]
    | pin =>
      left; simp [pubStep]
    | unpin =>
      left; simp [pubStep]
    | retire =>
      dsimp only [pubAuth] at hAuth
      left; simp [pubStep, hAuth]
    | reclaim =>
      left; simp [pubStep]

theorem modern_cache_entry_refines_monotonic_publication
    {s0 s1 : CacheEntryState} {tr : List PubAct}
    (hInit : monotonicPublicationInv (cacheEntryPublicationRefinement.project s0))
    (hTr : AuthorizedTrace cacheEntryPublicationRefinement.toProtocol.toEffectSystem s0 tr s1) :
    monotonicPublicationInv (cacheEntryPublicationRefinement.project s1) :=
  cacheEntryPublicationRefinement.trace_sound hInit hTr

/-! ## 3b. Carry-Release Pin Settlement Refines `SafepointLock` -/

/-- Concrete Modern Design `CarryReleaseState` (`CallbackProducerCarryLaws`)
    refines the top-level `SafepointLock` architecture trait: active carry pins
    block release settlement (safepoint entry), and once settled (`gcSafepoint`)
    no new pins can be acquired. -/
def carryReleaseSafepointRefinement :
    ProtocolRefinement
      (CS := CarryReleaseState) (CE := CarryAct)
      (@SmpProtocol.authorized _ _ carryProtocol)
      (@SmpProtocol.transition _ _ carryProtocol)
      safepointLockProtocol where
  project s :=
    { leafLockHolders := s.carryPins
    , gcSafepoint     := s.releaseSettled }
  sim := by
    intro s a s' _ hAuth hTr
    dsimp [SmpProtocol.authorized, SmpProtocol.transition, carryProtocol] at hAuth hTr
    subst hTr
    cases a with
    | addPin =>
      right
      refine ⟨.acquireLeafLock, hAuth, ?_⟩
      dsimp [SmpProtocol.transition, safepointLockProtocol, carryStep]
      simp [hAuth]
    | dropPin =>
      right
      refine ⟨.releaseLeafLock, hAuth, ?_⟩
      dsimp [SmpProtocol.transition, safepointLockProtocol, carryStep]
      simp [hAuth]
    | settleRelease =>
      cases hSet : s.releaseSettled with
      | false =>
        right
        refine ⟨.enterSafepoint, ⟨rfl, hAuth⟩, ?_⟩
        dsimp [SmpProtocol.transition, safepointLockProtocol, carryStep]
        simp [hAuth]
      | true =>
        left
        simp [carryStep, hAuth]
    | retireDomain =>
      left
      simp [carryStep, hAuth.1, hAuth.2]

theorem modern_carry_release_refines_safepoint_lock
    {s0 s1 : CarryReleaseState} {tr : List CarryAct}
    (hInit : safepointLockInv (carryReleaseSafepointRefinement.project s0))
    (hTr : AuthorizedTrace carryReleaseSafepointRefinement.toProtocol.toEffectSystem s0 tr s1) :
    safepointLockInv (carryReleaseSafepointRefinement.project s1) :=
  carryReleaseSafepointRefinement.trace_sound hInit hTr

/-! ## 3c. Asymmetric Handshake Refines `ExecutionContext` & `OwnerPartitioned` (`∀ Proc`) -/

inductive ConcurrentHandshakeAct (Proc : Type) where
  | bumpReqEpoch
  | selfHandshake (q : Proc)
  | beginFfiScan (q : Proc)
  deriving DecidableEq, Repr

def concurrentHandshakeStep {Proc : Type} [DecidableEq Proc]
    (s : HandshakeState Proc) : ConcurrentHandshakeAct Proc → HandshakeState Proc
  | .bumpReqEpoch    => { s with reqEpoch := s.reqEpoch + 1 }
  | .selfHandshake q => mutatorSelfHandshake s q
  | .beginFfiScan q  => coordBeginFFIScan s q

/-- Concrete Modern Design `HandshakeState Proc` refines the top-level
    `ExecutionContext` architecture trait for EVERY processor `p : Proc` in an
    arbitrary unbounded processor type: coordinator epoch bumps simulate
    lock-free signal-epoch publication, and mutator self-handshakes drain the
    epoch without outrunning `reqEpoch`. -/
def concurrentMajorHandshakeEpochRefinement (Proc : Type) [DecidableEq Proc] (p : Proc) :
    ProtocolRefinement
      (fun (_ : HandshakeState Proc) (_ : ConcurrentHandshakeAct Proc) => True)
      (fun s a s' => s' = concurrentHandshakeStep s a)
      executionContextProtocol where
  project s :=
    { signalEpoch       := s.reqEpoch
    , drainedEpoch      := s.ackEpoch p
    , unsafeOpsObserved := 0 }
  sim := by
    intro s a s' _ _ hTr
    subst hTr
    cases a with
    | bumpReqEpoch =>
      right
      refine ⟨.perform .asyncSignal .atomicSignalBump, rfl, ?_⟩
      dsimp [SmpProtocol.transition, executionContextProtocol, concurrentHandshakeStep]
    | selfHandshake q =>
      by_cases hqp : q = p
      · subst hqp
        right
        refine ⟨.drainSignalEpoch, trivial, ?_⟩
        dsimp [SmpProtocol.transition, executionContextProtocol,
               concurrentHandshakeStep, mutatorSelfHandshake]
        simp
      · left
        have hNe : p ≠ q := Ne.symm hqp
        dsimp [concurrentHandshakeStep, mutatorSelfHandshake]
        simp [hNe]
    | beginFfiScan q =>
      left
      dsimp [concurrentHandshakeStep, coordBeginFFIScan]

theorem modern_handshake_epoch_refines_execution_context
    {Proc : Type} [DecidableEq Proc] (p : Proc)
    {s0 s1 : HandshakeState Proc} {tr : List (ConcurrentHandshakeAct Proc)}
    (hInit : contextBoundaryInv ((concurrentMajorHandshakeEpochRefinement Proc p).project s0))
    (hTr : AuthorizedTrace (concurrentMajorHandshakeEpochRefinement Proc p).toProtocol.toEffectSystem s0 tr s1) :
    contextBoundaryInv ((concurrentMajorHandshakeEpochRefinement Proc p).project s1) :=
  (concurrentMajorHandshakeEpochRefinement Proc p).trace_sound hInit hTr

/-- Concrete Modern Design `HandshakeState Proc` refines the top-level
    `OwnerPartitioned` architecture trait across arbitrary unbounded processor
    types `Proc`: coordinator FFI-scan claims update `pState` and
    `coordScanning` coherently for target `q` with zero cross-processor
    interference. -/
def concurrentMajorScanPartitionRefinement (Proc : Type) [DecidableEq Proc] :
    ProtocolRefinement
      (fun (_ : HandshakeState Proc) (_ : ConcurrentHandshakeAct Proc) => True)
      (fun s a s' => s' = concurrentHandshakeStep s a)
      (ownerPartitionedProtocol Proc Bool) where
  project s :=
    { slot     := fun q => decide (s.pState q = .inHandshake)
    , expected := s.coordScanning }
  sim := by
    intro s a s' _ _ hTr
    subst hTr
    cases a with
    | bumpReqEpoch =>
      left
      dsimp [concurrentHandshakeStep]; rfl
    | selfHandshake q =>
      left
      dsimp [concurrentHandshakeStep, mutatorSelfHandshake]; rfl
    | beginFfiScan q =>
      right
      refine ⟨.write q true, trivial, ?_⟩
      dsimp [SmpProtocol.transition, ownerPartitionedProtocol,
             concurrentHandshakeStep, coordBeginFFIScan]
      congr 1
      funext r; unfold updateOwner
      by_cases hrq : r = q <;> simp [hrq]

theorem modern_handshake_scan_refines_owner_partitioned
    {Proc : Type} [DecidableEq Proc]
    {s0 s1 : HandshakeState Proc} {tr : List (ConcurrentHandshakeAct Proc)}
    (hInit : ownerPartitionedInv ((concurrentMajorScanPartitionRefinement Proc).project s0))
    (hTr : AuthorizedTrace (concurrentMajorScanPartitionRefinement Proc).toProtocol.toEffectSystem s0 tr s1) :
    ownerPartitionedInv ((concurrentMajorScanPartitionRefinement Proc).project s1) :=
  (concurrentMajorScanPartitionRefinement Proc).trace_sound hInit hTr

/-! ## 4. Shared MOP Capability Dispatch, `DispatchTable` & CLOS Lifecycle Reuse -/

/-- Modern Design's `modernDesignCapabilityPolicy` refines the shared base
    capability protocol across arbitrary unbounded traces. -/
theorem modern_capability_trace_refines_base
    {s0 s1 : RuntimeDispatchState} {tr : List CapabilityCall}
    (hInit : runtimeDispatchInv s0)
    (hTr : AuthorizedTrace modernDesignCapabilityRefinement.toProtocol.toEffectSystem s0 tr s1) :
    runtimeDispatchInv s1 :=
  modernDesignCapabilityRefinement.trace_sound hInit hTr

/-- Modern Design's live warming shape-cache preserves both
    `runtimeDispatchInv` and `CacheSound` over arbitrary traces. -/
theorem modern_cached_capability_trace_sound
    {cs0 cs1 : CachedState RuntimeDispatchState CapabilityCall (CapabilityInput → Bool)}
    {tr : List CapabilityCall}
    (hInit : runtimeDispatchInv cs0.domain ∧ cs0.policy.CacheSound)
    (hTr : AuthorizedTrace (cachedPolicyProtocol runtimeDispatchBaseProtocol).toEffectSystem cs0 tr cs1) :
    runtimeDispatchInv cs1.domain ∧ cs1.policy.CacheSound :=
  blue_live_cached_capability_trace_sound hInit hTr

/-- Modern Design inherits CLOS `:around`/`:before`/`:primary`/`:after`
    lifecycle trace soundness from `GambitCommon`. -/
theorem modern_clos_lifecycle_trace_sound
    {s0 s1 : RuntimeDispatchState} {tr : List CapabilityCall}
    (hInit : runtimeDispatchInv s0)
    (hTr : AuthorizedTrace gambitLifecycleProtocol.toEffectSystem s0 tr s1) :
    runtimeDispatchInv s1 :=
  blue_standard_lifecycle_trace_sound hInit hTr

/-- Modern Design calls into the shared `runtimeDispatchTable` with exact
    reference equivalence and preserved table-wide `DispatchTable.Sound`. -/
theorem modern_dispatch_table_call_correct
    (req : TargetSubsystemRequest)
    (res : List String × List String × List String)
    (updated : DispatchTable RuntimeGenericKey RuntimeGenericArgs RuntimeGenericMethod RuntimeGenericResult)
    (hCall : runtimeDispatchTable.call .subsystemStrategy req = .ok (res, updated)) :
    unifiedRuntimePopulated.referenceCall req = .ok res ∧ updated.Sound :=
  runtimeDispatchTable_call_correct req res updated hCall

/-! ## 5. Top-Level Architecture Trait Certificate Reuse & Product Composition -/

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
