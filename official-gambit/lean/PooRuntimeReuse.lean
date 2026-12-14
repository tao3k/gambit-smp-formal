import PooContracts
import PooObjectSystem
import RuntimeArchitectureTraits
import RuntimeCapabilityDispatch
import SharedStructuresAndLifecycle
import ForeignTlsForkSafety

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

/-! ## 4. Concrete `ProtocolRefinement` Homomorphisms onto Top-Level Architecture Traits -/

/-- Concrete Official Gambit `___release_foreign` state machine refines the
    top-level `OwnershipTransfer` architecture trait via `ProtocolRefinement`. -/
def foreignReleaseRefinement :
    ProtocolRefinement
      (fun (_ : ForeignReleaseState) (_ : Unit) => True)
      (fun s _ s' => s' = foreignReleaseStep s)
      ownershipTransferProtocol where
  project s :=
    { claimable   := decide (s.fnVal ≠ 0)
    , payloadLive := decide (s.ptrVal ≠ 0)
    , claimCount  := s.calls }
  sim := by
    intro s _ s' _ _ hTr
    subst hTr
    unfold foreignReleaseStep
    by_cases hFn : s.fnVal ≠ 0
    · right
      refine ⟨.atomicClaim, ?_, ?_⟩
      · dsimp [SmpProtocol.authorized, ownershipTransferProtocol]; simp [hFn]
      · dsimp [SmpProtocol.transition, ownershipTransferProtocol]; simp [hFn]
    · left
      simp [hFn]

/-- Official Gambit `___release_foreign` inherits unbounded `ownershipTransferInv`
    directly through `ProtocolRefinement.trace_sound`. -/
theorem official_foreign_release_refines_ownership_transfer
    {s0 s1 : ForeignReleaseState} {tr : List Unit}
    (hInit : ownershipTransferInv (foreignReleaseRefinement.project s0))
    (hTr : AuthorizedTrace foreignReleaseRefinement.toProtocol.toEffectSystem s0 tr s1) :
    ownershipTransferInv (foreignReleaseRefinement.project s1) :=
  foreignReleaseRefinement.trace_sound hInit hTr

/-- Concrete Official Gambit 3-state `openssl_initialized` state machine
    refines the top-level `MonotonicPublication` architecture trait. -/
def opensslInitRefinement :
    ProtocolRefinement
      (fun (s : OpensslInitState) (ev : OpensslEvent) =>
        match ev with
        | .claimStart       => s.phase = 0 ∧ s.activeIniters = 0
        | .initSuccess      => s.phase = 1 ∧ s.activeIniters = 1
        | .initFailRollback => s.phase = 1 ∧ s.activeIniters = 1
        | .observeReady     => s.phase = 2)
      (fun s ev s' => s' = opensslStep s ev)
      monotonicPublicationProtocol where
  project s :=
    { phase         := if s.phase = 0 then .uninit
                       else if s.phase = 1 then .initializing
                       else .ready
    , activeInit    := s.activeIniters
    , everPublished := decide (s.completedInits > 0) }
  sim := by
    intro s ev s' _ hAuth hTr
    subst hTr
    cases ev with
    | claimStart =>
      rcases hAuth with ⟨hp, ha⟩
      right
      refine ⟨.beginInit, ?_, ?_⟩
      · dsimp [SmpProtocol.authorized, monotonicPublicationProtocol]; simp [hp]
      · dsimp [SmpProtocol.transition, monotonicPublicationProtocol]; simp [opensslStep, hp, ha]
    | initSuccess =>
      rcases hAuth with ⟨hp, ha⟩
      right
      refine ⟨.commitReady, ?_, ?_⟩
      · dsimp [SmpProtocol.authorized, monotonicPublicationProtocol]; simp [hp]
      · dsimp [SmpProtocol.transition, monotonicPublicationProtocol]; simp [opensslStep, hp, ha]
    | initFailRollback =>
      rcases hAuth with ⟨hp, ha⟩
      right
      refine ⟨.rollbackFailedInit, ?_, ?_⟩
      · dsimp [SmpProtocol.authorized, monotonicPublicationProtocol]; simp [hp]
      · dsimp [SmpProtocol.transition, monotonicPublicationProtocol]; simp [opensslStep, hp, ha]
    | observeReady =>
      left
      rfl

/-- Official Gambit `openssl_initialized` inherits unbounded
    `monotonicPublicationInv` directly through `ProtocolRefinement.trace_sound`. -/
theorem official_openssl_refines_monotonic_publication
    {s0 s1 : OpensslInitState} {tr : List OpensslEvent}
    (hInit : monotonicPublicationInv (opensslInitRefinement.project s0))
    (hTr : AuthorizedTrace opensslInitRefinement.toProtocol.toEffectSystem s0 tr s1) :
    monotonicPublicationInv (opensslInitRefinement.project s1) :=
  opensslInitRefinement.trace_sound hInit hTr

inductive RcBlockEffect where
  | addref
  | releaseNonFinal
  | releaseFinal
  deriving DecidableEq, Repr

/-- Concrete Official Gambit `___rc_header` atomic refcount state machine
    refines the top-level `RefcountReclamation` architecture trait. -/
def rcBlockRefinement :
    ProtocolRefinement
      (fun (s : RcBlockState) (e : RcBlockEffect) =>
        match e with
        | .addref          => s.rc > 0
        | .releaseNonFinal => s.rc > 1
        | .releaseFinal    => s.rc = 1)
      (fun s e s' =>
        match e with
        | .addref          => s' = { s with rc := s.rc + 1 }
        | .releaseNonFinal => s' = { s with rc := s.rc - 1 }
        | .releaseFinal    => s' = { rc := 0, frees := s.frees + 1 })
      refcountReclamationProtocol where
  project s :=
    { refcount     := s.rc
    , reclaimed    := decide (s.rc = 0)
    , reclaimCount := s.frees }
  sim := by
    intro s e s' _ hAuth hTr
    cases e with
    | addref =>
      dsimp only at hAuth hTr; subst hTr
      right
      refine ⟨.retain, ?_, ?_⟩
      · dsimp [SmpProtocol.authorized, refcountReclamationProtocol]
        exact ⟨hAuth, by simp [Nat.ne_of_gt hAuth]⟩
      · dsimp [SmpProtocol.transition, refcountReclamationProtocol]
        simp [Nat.ne_of_gt hAuth]
    | releaseNonFinal =>
      dsimp only at hAuth hTr; subst hTr
      right
      refine ⟨.releaseKeepAlive, ?_, ?_⟩
      · dsimp [SmpProtocol.authorized, refcountReclamationProtocol]
        exact ⟨hAuth, by simp [show s.rc ≠ 0 by omega]⟩
      · dsimp [SmpProtocol.transition, refcountReclamationProtocol]
        simp [show s.rc ≠ 0 by omega, show s.rc - 1 ≠ 0 by omega]
    | releaseFinal =>
      dsimp only at hAuth hTr; subst hTr
      right
      refine ⟨.releaseFinalReclaim, ?_, ?_⟩
      · dsimp [SmpProtocol.authorized, refcountReclamationProtocol]
        exact ⟨hAuth, by simp [hAuth]⟩
      · dsimp [SmpProtocol.transition, refcountReclamationProtocol]
        simp

theorem official_rc_block_refines_refcount_reclamation
    {s0 s1 : RcBlockState} {tr : List RcBlockEffect}
    (hInit : refcountReclamationInv (rcBlockRefinement.project s0))
    (hTr : AuthorizedTrace rcBlockRefinement.toProtocol.toEffectSystem s0 tr s1) :
    refcountReclamationInv (rcBlockRefinement.project s1) :=
  rcBlockRefinement.trace_sound hInit hTr

inductive LeafMutexProcEffect where
  | acquire (q : Nat)
  | release (q : Nat)
  | enterGc (q : Nat)
  | exitGc (q : Nat)
  deriving DecidableEq, Repr

/-- For EVERY processor `p : Nat`, Official Gambit's `LeafMutexGcState` refines
    the top-level `SafepointLock` architecture trait via per-processor projection
    (peer processor steps stutter; own processor steps map 1-to-1). -/
def leafMutexSafepointRefinement (p : Nat) :
    ProtocolRefinement
      (fun (s : LeafMutexGcState) (e : LeafMutexProcEffect) =>
        match e with
        | .acquire q => s.mutexHolder = none ∧ s.inStwGc q = false
        | .release q => s.mutexHolder = some q
        | .enterGc q => s.mutexHolder ≠ some q
        | .exitGc _  => True)
      (fun s e s' =>
        match e with
        | .acquire q => s' = { s with mutexHolder := some q }
        | .release _ => s' = { s with mutexHolder := none }
        | .enterGc q => s' = { s with inStwGc := fun r => if r = q then true else s.inStwGc r }
        | .exitGc q  => s' = { s with inStwGc := fun r => if r = q then false else s.inStwGc r })
      safepointLockProtocol where
  project s :=
    { leafLockHolders := if s.mutexHolder = some p then 1 else 0
    , gcSafepoint     := s.inStwGc p }
  sim := by
    intro s e s' _ hAuth hTr
    cases e with
    | acquire q =>
      dsimp only at hAuth hTr; subst hTr
      by_cases hqp : q = p
      · subst hqp
        right
        refine ⟨.acquireLeafLock, ?_, ?_⟩
        · dsimp [SmpProtocol.authorized, safepointLockProtocol]; exact hAuth.2
        · dsimp [SmpProtocol.transition, safepointLockProtocol]; simp [hAuth.1]
      · left
        have hNe : some q ≠ some p := fun h => hqp (Option.some.inj h)
        simp [hAuth.1, hNe]
    | release q =>
      dsimp only at hAuth hTr; subst hTr
      by_cases hqp : q = p
      · subst hqp
        right
        refine ⟨.releaseLeafLock, ?_, ?_⟩
        · dsimp [SmpProtocol.authorized, safepointLockProtocol]; simp [hAuth]
        · dsimp [SmpProtocol.transition, safepointLockProtocol]; simp [hAuth]
      · left
        have hNe : some q ≠ some p := fun h => hqp (Option.some.inj h)
        simp [hAuth, hNe]
    | enterGc q =>
      dsimp only at hAuth hTr; subst hTr
      by_cases hqp : q = p
      · subst hqp
        cases hGc : s.inStwGc q with
        | false =>
          right
          refine ⟨.enterSafepoint, ?_, ?_⟩
          · dsimp [SmpProtocol.authorized, safepointLockProtocol]; simp [hAuth]
          · dsimp [SmpProtocol.transition, safepointLockProtocol]; simp
        | true =>
          left; simp
      · left
        have hNe : p ≠ q := Ne.symm hqp
        simp [hNe]
    | exitGc q =>
      dsimp only at hAuth hTr; subst hTr
      by_cases hqp : q = p
      · subst hqp
        cases hGc : s.inStwGc q with
        | true =>
          right
          refine ⟨.exitSafepoint, ?_, ?_⟩
          · dsimp [SmpProtocol.authorized, safepointLockProtocol]
          · dsimp [SmpProtocol.transition, safepointLockProtocol]; simp
        | false =>
          left; simp
      · left
        have hNe : p ≠ q := Ne.symm hqp
        simp [hNe]

theorem official_leaf_mutex_refines_safepoint_lock (p : Nat)
    {s0 s1 : LeafMutexGcState} {tr : List LeafMutexProcEffect}
    (hInit : safepointLockInv ((leafMutexSafepointRefinement p).project s0))
    (hTr : AuthorizedTrace (leafMutexSafepointRefinement p).toProtocol.toEffectSystem s0 tr s1) :
    safepointLockInv ((leafMutexSafepointRefinement p).project s1) :=
  (leafMutexSafepointRefinement p).trace_sound hInit hTr

/-- Concrete Official Gambit `ProcessReapState` (`SIGCHLD` async-signal flag +
    ordinary-context per-PID `waitpid(WNOHANG)` reaping) refines the top-level
    `ExecutionContext` architecture trait: signal handlers perform zero mutex
    calls and status collection never outruns child exit publication. -/
def processReapContextRefinement :
    ProtocolRefinement
      (fun (_ : ProcessReapState) (_ : Unit) => True)
      (fun s _ s' => ProcessReapStep s s')
      executionContextProtocol where
  project s :=
    { signalEpoch       := if s.childExited then 1 else 0
    , drainedEpoch      := if s.statusCollected then 1 else 0
    , unsafeOpsObserved := s.handlerMutexCalls }
  sim := by
    intro s _ s' _ _ hTr
    cases hTr with
    | forkChild _ _ _ => left; rfl
    | childExit _ =>
      cases hEx : s.childExited with
      | false =>
        right
        refine ⟨.perform .asyncSignal .atomicSignalBump, rfl, ?_⟩
        dsimp [SmpProtocol.transition, executionContextProtocol]
      | true =>
        left; simp
    | sigchldFlagOnly => left; rfl
    | registerDevice _ => left; rfl
    | perPidPollReap _ hExit =>
      right
      refine ⟨.drainSignalEpoch, trivial, ?_⟩
      dsimp [SmpProtocol.transition, executionContextProtocol]
      simp [hExit]

theorem official_process_reap_refines_execution_context
    {s0 s1 : ProcessReapState} {tr : List Unit}
    (hInit : contextBoundaryInv (processReapContextRefinement.project s0))
    (hTr : AuthorizedTrace processReapContextRefinement.toProtocol.toEffectSystem s0 tr s1) :
    contextBoundaryInv (processReapContextRefinement.project s1) :=
  processReapContextRefinement.trace_sound hInit hTr

/-- Concrete Official Gambit `OsDbMutexState` (per-`OsDbFamily` isolated leaf
    mutex ownership and active reader bit) refines the top-level
    `OwnerPartitioned` architecture trait across all 5 libc database families. -/
def osDbOwnerPartitionRefinement :
    ProtocolRefinement
      (CS := OsDbMutexState) (CE := OsDbEffect)
      (@SmpProtocol.authorized _ _ osDbMutexProtocol)
      (@SmpProtocol.transition _ _ osDbMutexProtocol)
      (ownerPartitionedProtocol OsDbFamily (Option Nat)) where
  project s :=
    { slot     := s.holder
    , expected := fun f => if s.activeRead f = 1 then s.holder f else none }
  sim := by
    intro s e s' _ _ hTr
    cases e with
    | lockAcq fam t =>
      dsimp [SmpProtocol.transition, osDbMutexProtocol] at hTr; subst hTr
      right
      refine ⟨.write fam (some t), trivial, ?_⟩
      dsimp [SmpProtocol.transition, ownerPartitionedProtocol]
      congr 1
      funext f; unfold updateOwner
      by_cases hf : f = fam <;> simp [hf]
    | releaseAtDone fam t =>
      dsimp [SmpProtocol.transition, osDbMutexProtocol] at hTr; subst hTr
      right
      refine ⟨.write fam none, trivial, ?_⟩
      dsimp [SmpProtocol.transition, ownerPartitionedProtocol]
      congr 1
      funext f; unfold updateOwner
      by_cases hf : f = fam <;> simp [hf]

theorem official_os_db_refines_owner_partitioned
    {s0 s1 : OsDbMutexState} {tr : List OsDbEffect}
    (hInit : ownerPartitionedInv (osDbOwnerPartitionRefinement.project s0))
    (hTr : AuthorizedTrace osDbOwnerPartitionRefinement.toProtocol.toEffectSystem s0 tr s1) :
    ownerPartitionedInv (osDbOwnerPartitionRefinement.project s1) :=
  osDbOwnerPartitionRefinement.trace_sound hInit hTr

/-! ## 5. Shared MOP Capability Dispatch, Shape-Cache & CLOS Lifecycle Reuse -/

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
