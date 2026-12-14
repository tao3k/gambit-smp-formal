import PooContracts
import PooObjectSystem
import RuntimeArchitectureTraits
import RuntimeCapabilityDispatch
import SharedStructuresAndLifecycle

/-!
  LeanPoo record-style prototype & MOP integration for the Official Gambit SMP
  Runtime.

  Demonstrates zero-boilerplate reuse via `Gambit.PooContracts` and
  `Gambit.PooObjectSystem`:
    1. Generic `registry_patch_preserves_certificate`: updating ANY single
       subsystem in the 5-subsystem runtime `ProofObject` transports all
       untouched certificates in ONE line (no manual per-subsystem case splits).
    2. Record-style `SmpProtocol` + `SmpProtocol.product` + `guardMixin`:
       composes `reciprocalCacheProtocol` and `osDbMutexProtocol` into a single
       joint unbounded `AuthorizedTrace` theorem automatically.
    3. Shared `PooObjectSystem` C4 precedence & 2-argument MOP multiple dispatch.
    4. Shared MOP capability dispatch, shape-cache & CLOS lifecycle reuse
       (concrete 6/6 `ProtocolRefinement` homomorphisms live in
       `PooRuntimeRefinements.lean`).
-/

namespace Gambit.Official.PooRuntimeReuse

open LeanPoo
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
open Gambit.SharedStructuresAndLifecycle

/-! ## 1. Zero-Boilerplate Subsystem Registry Proof Reuse -/

inductive RuntimeSubsystem where
  | willExec
  | finalWillReg
  | reciprocalCache
  | handlerTables
  | osDbLocks
  deriving DecidableEq

def RuntimeSubsystemValue : RuntimeSubsystem → Type
  | .willExec        => WillExecState
  | .finalWillReg    => FinalWillRegState
  | .reciprocalCache => ReciprocalCacheState
  | .handlerTables   => HandlerTableLockState
  | .osDbLocks       => OsDbMutexState

def runtimeSubsystemInvs : ∀ k : RuntimeSubsystem, RuntimeSubsystemValue k → Prop
  | .willExec        => willExecInv
  | .finalWillReg    => finalWillRegInv
  | .reciprocalCache => reciprocalCacheInv
  | .handlerTables   => handlerTableLockInv
  | .osDbLocks       => osDbMutexInv

def officialSubsystemKeys : List RuntimeSubsystem :=
  [.willExec, .finalWillReg, .reciprocalCache, .handlerTables, .osDbLocks]

def officialRuntimeObligations : List (Obligation RuntimeSubsystem RuntimeSubsystemValue) :=
  registryObligations officialSubsystemKeys runtimeSubsystemInvs

def officialSmpRuntimeObject
    (sWill : WillExecState) (sFReg : FinalWillRegState)
    (sRC : ReciprocalCacheState) (sHdl : HandlerTableLockState)
    (sDb : OsDbMutexState) :
    ProofObject RuntimeSubsystem RuntimeSubsystemValue where
  state := fun
    | .willExec        => sWill
    | .finalWillReg    => sFReg
    | .reciprocalCache => sRC
    | .handlerTables   => sHdl
    | .osDbLocks       => sDb
  obligations := officialRuntimeObligations

/-- One-line certificate transport for ANY official subsystem patch. -/
theorem official_subsystem_patch_preserves_certificate
    (obj : ProofObject RuntimeSubsystem RuntimeSubsystemValue)
    (hObls : obj.obligations = officialRuntimeObligations)
    (cert : Certificate obj)
    (kPatch : RuntimeSubsystem) (nextVal : RuntimeSubsystemValue kPatch)
    (hNextInv : runtimeSubsystemInvs kPatch nextVal) :
    Certificate (append obj (Patch.set kPatch nextVal)) :=
  registry_patch_preserves_certificate officialSubsystemKeys runtimeSubsystemInvs
    obj hObls cert kPatch nextVal hNextInv

theorem reciprocal_cache_patch_preserves_full_runtime_certificate
    (obj : ProofObject RuntimeSubsystem RuntimeSubsystemValue)
    (hObls : obj.obligations = officialRuntimeObligations)
    (cert : Certificate obj)
    (nextRC : ReciprocalCacheState) (hNextInv : reciprocalCacheInv nextRC) :
    Certificate (append obj (Patch.set .reciprocalCache nextRC)) :=
  official_subsystem_patch_preserves_certificate obj hObls cert .reciprocalCache nextRC hNextInv

theorem os_db_patch_preserves_full_runtime_certificate
    (obj : ProofObject RuntimeSubsystem RuntimeSubsystemValue)
    (hObls : obj.obligations = officialRuntimeObligations)
    (cert : Certificate obj)
    (nextDb : OsDbMutexState) (hNextInv : osDbMutexInv nextDb) :
    Certificate (append obj (Patch.set .osDbLocks nextDb)) :=
  official_subsystem_patch_preserves_certificate obj hObls cert .osDbLocks nextDb hNextInv

/-! ## 2. Record-Style `SmpProtocol` Instances & Automatic Product Composition -/

inductive ReciprocalCacheEffect where
  | tryAcquireWin (tid : Nat)
  | tryAcquireContended
  | storeMonotonic (tid bits : Nat)
  | releaseOrAbort (tid : Nat)

/-- `##reciprocal-cache-box` declared as a LeanPoo record-style `SmpProtocol`. -/
@[instance_reducible] def reciprocalCacheProtocol : SmpProtocol ReciprocalCacheState ReciprocalCacheEffect where
  inv := reciprocalCacheInv
  authorized := fun s e =>
    match e with
    | .tryAcquireWin _      => s.boxHasTable = true
    | .tryAcquireContended  => s.boxHasTable = false
    | .storeMonotonic tid _ => s.owner = some tid
    | .releaseOrAbort tid   => s.owner = some tid
  transition := fun s e s' =>
    match e with
    | .tryAcquireWin tid =>
        s' = { s with boxHasTable := false, owner := some tid }
    | .tryAcquireContended =>
        s' = s
    | .storeMonotonic _ bits =>
        s' = { s with
               cachedBits  := if s.cachedBits < bits then bits else s.cachedBits
             , maxEverBits := max s.maxEverBits bits }
    | .releaseOrAbort _ =>
        s' = { s with boxHasTable := true, owner := none }
  step_sound := by
    intro s e s' hInv hAuth hTrans
    rcases hInv with ⟨hConc, hLeak, hBits, hBi⟩
    cases e with
    | tryAcquireWin tid =>
      subst hTrans
      refine ⟨hConc, hLeak, hBits, ?_⟩
      constructor <;> intro h <;> cases h
    | tryAcquireContended =>
      subst hTrans
      exact ⟨hConc, hLeak, hBits, hBi⟩
    | storeMonotonic tid bits =>
      subst hTrans
      refine ⟨hConc, hLeak, ?_, hBi⟩
      rw [hBits]
      by_cases hlt : s.maxEverBits < bits
      · simp [hlt, Nat.max_eq_right (Nat.le_of_lt hlt)]
      · simp [hlt, Nat.max_eq_left (Nat.le_of_not_lt hlt)]
    | releaseOrAbort tid =>
      subst hTrans
      exact ⟨hConc, hLeak, hBits, ⟨fun _ => rfl, fun _ => rfl⟩⟩

inductive OsDbEffect where
  | lockAcq (fam : OsDbFamily) (tid : Nat)
  | releaseAtDone (fam : OsDbFamily) (tid : Nat)

/-- Per-family OS database leaf mutexes declared as a LeanPoo `SmpProtocol`. -/
@[instance_reducible] def osDbMutexProtocol : SmpProtocol OsDbMutexState OsDbEffect where
  inv := osDbMutexInv
  authorized := fun s e =>
    match e with
    | .lockAcq fam _       => s.holder fam = none ∧ s.activeRead fam = 0
    | .releaseAtDone fam t => s.holder fam = some t
  transition := fun s e s' =>
    match e with
    | .lockAcq fam t =>
        s' = { s with
               holder     := fun f => if f = fam then some t else s.holder f
             , activeRead := fun f => if f = fam then 1 else s.activeRead f }
    | .releaseAtDone fam _ =>
        s' = { s with
               holder     := fun f => if f = fam then none else s.holder f
             , activeRead := fun f => if f = fam then 0 else s.activeRead f }
  step_sound := by
    intro s e s' hInv hAuth hTrans
    rcases hInv with ⟨hCorr, hFam⟩
    cases e with
    | lockAcq fam t =>
      subst hTrans
      refine ⟨hCorr, fun f => ?_⟩
      by_cases hf : f = fam
      · subst hf; simp
      · simp [hf]; exact hFam f
    | releaseAtDone fam t =>
      subst hTrans
      refine ⟨hCorr, fun f => ?_⟩
      by_cases hf : f = fam
      · subst hf; simp
      · simp [hf]; exact hFam f

/-- Unbounded `AuthorizedTrace` safety derived automatically in ONE line from
    `SmpProtocol.trace_sound`. -/
theorem reciprocal_cache_authorized_trace_preserves_inv
    {s0 s1 : ReciprocalCacheState} {tr : List ReciprocalCacheEffect}
    (hInit : reciprocalCacheInv s0)
    (hTr : AuthorizedTrace reciprocalCacheProtocol.toEffectSystem s0 tr s1) :
    reciprocalCacheInv s1 :=
  reciprocalCacheProtocol.trace_sound hInit hTr

/-- Interleaved product protocol (`reciprocalCacheProtocol × osDbMutexProtocol`)
    preserves BOTH invariants over arbitrary unbounded traces in ONE line via
    `SmpProtocol.product_trace_sound`. -/
theorem reciprocal_cache_and_os_db_joint_trace_sound
    {s0 s1 : ReciprocalCacheState × OsDbMutexState}
    {tr : List (ReciprocalCacheEffect ⊕ OsDbEffect)}
    (hInit : reciprocalCacheInv s0.1 ∧ osDbMutexInv s0.2)
    (hTr : AuthorizedTrace
      (reciprocalCacheProtocol.product osDbMutexProtocol).toEffectSystem s0 tr s1) :
    reciprocalCacheInv s1.1 ∧ osDbMutexInv s1.2 :=
  (reciprocalCacheProtocol.product osDbMutexProtocol).trace_sound hInit hTr

/-! ## 3. Shared MOP Multiple-Dispatch Re-Exports over `PooObjectSystem` -/

theorem target_c4_merge_precedence_exact :
    (C4.Precedence.mergeReferenceWithFuel [officialPosixSmpOrder, ["CTargetRuntime", "BaseRuntime"]] 12).map
      (·.output) = .ok officialPosixSmpOrder ∧
    (C4.Precedence.mergeReferenceWithFuel [universalJsOrder, ["BaseRuntime"]] 12).map
      (·.output) = .ok universalJsOrder :=
  ⟨rfl, rfl⟩

theorem runtime_sync_mop_dispatch_sound
    (generic updated : Multimethod TargetSubsystemRequest (Sigma MopStep)
      (List String × List String × List String))
    (hSound : generic.CacheSound)
    (req : TargetSubsystemRequest)
    (res : List String × List String × List String)
    (hCall : generic.call req = .ok (res, updated)) :
    generic.referenceCall req = .ok res ∧ updated.CacheSound :=
  mop_dispatch_cached_eq_reference_and_preserves_soundness generic updated hSound req res hCall

/-! ## 4. Shared MOP Capability Dispatch, Shape-Cache & CLOS Lifecycle Reuse -/

/-- Official Gambit's `officialGambitCapabilityPolicy` refines the shared base
    capability protocol across arbitrary unbounded traces. -/
theorem official_capability_trace_refines_base
    {s0 s1 : RuntimeDispatchState} {tr : List CapabilityCall}
    (hInit : runtimeDispatchInv s0)
    (hTr : AuthorizedTrace officialGambitCapabilityRefinement.toProtocol.toEffectSystem s0 tr s1) :
    runtimeDispatchInv s1 :=
  officialGambitCapabilityRefinement.trace_sound hInit hTr

/-- Official Gambit's live warming shape-cache preserves both
    `runtimeDispatchInv` and `CacheSound` over arbitrary traces. -/
theorem official_cached_capability_trace_sound
    {cs0 cs1 : CachedState RuntimeDispatchState CapabilityCall (CapabilityInput → Bool)}
    {tr : List CapabilityCall}
    (hInit : runtimeDispatchInv cs0.domain ∧ cs0.policy.CacheSound)
    (hTr : AuthorizedTrace (cachedPolicyProtocol runtimeDispatchBaseProtocol).toEffectSystem cs0 tr cs1) :
    runtimeDispatchInv cs1.domain ∧ cs1.policy.CacheSound :=
  blue_live_cached_capability_trace_sound hInit hTr

/-- Official Gambit inherits CLOS `:around`/`:before`/`:primary`/`:after`
    lifecycle trace soundness from `GambitCommon`. -/
theorem official_clos_lifecycle_trace_sound
    {s0 s1 : RuntimeDispatchState} {tr : List CapabilityCall}
    (hInit : runtimeDispatchInv s0)
    (hTr : AuthorizedTrace gambitLifecycleProtocol.toEffectSystem s0 tr s1) :
    runtimeDispatchInv s1 :=
  blue_standard_lifecycle_trace_sound hInit hTr

/-- Official Gambit inherits the composed lifecycle & boundary architecture
    product theorems directly from `GambitCommon`. -/
theorem official_lifecycle_architecture_trace_sound
    {s0 s1 : (OwnershipTransferState × PublicationState) × RefcountState}
    {tr : List ((OwnershipTransferEffect ⊕ PublicationEffect) ⊕ RefcountEffect)}
    (hInit : (ownershipTransferInv s0.1.1 ∧ monotonicPublicationInv s0.1.2) ∧ refcountReclamationInv s0.2)
    (hTr : AuthorizedTrace lifecycleArchitectureProtocol.toEffectSystem s0 tr s1) :
    (ownershipTransferInv s1.1.1 ∧ monotonicPublicationInv s1.1.2) ∧ refcountReclamationInv s1.2 :=
  lifecycle_architecture_trace_sound hInit hTr

theorem official_boundary_architecture_trace_sound
    {Owner Val : Type} [DecidableEq Owner]
    {s0 s1 : (SafepointLockState × ContextBoundaryState) × OwnerPartitionedState Owner Val}
    {tr : List ((SafepointLockEffect ⊕ ContextBoundaryEffect) ⊕ OwnerWriteEffect Owner Val)}
    (hInit : (safepointLockInv s0.1.1 ∧ contextBoundaryInv s0.1.2) ∧ ownerPartitionedInv s0.2)
    (hTr : AuthorizedTrace (boundaryArchitectureProtocol Owner Val).toEffectSystem s0 tr s1) :
    (safepointLockInv s1.1.1 ∧ contextBoundaryInv s1.1.2) ∧ ownerPartitionedInv s1.2 :=
  boundary_architecture_trace_sound hInit hTr

end Gambit.Official.PooRuntimeReuse
