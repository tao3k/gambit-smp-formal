import PooContracts
import RuntimeArchitectureTraits
import SharedStructuresAndLifecycle
import ForeignTlsForkSafety
import PooRuntimeReuse

/-!
  Concrete `ProtocolRefinement` Homomorphisms for Official Gambit SMP Runtime.

  Maps all 6 GC-agnostic top-level `GambitCommon` architecture traits
  (`OwnershipTransfer`, `MonotonicPublication`, `RefcountReclamation`,
  `SafepointLock`, `ExecutionContext`, and `OwnerPartitioned`) onto concrete
  Official Gambit state machines so every concrete trace inherits unbounded
  invariants directly through `ProtocolRefinement.trace_sound`.
-/

namespace Gambit.Official.PooRuntimeRefinements

open LeanPoo
open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open Gambit.PooContracts
open Gambit.Common.OwnershipAndPublication
open Gambit.Common.SafepointAndContextBoundary
open Gambit.Common.RuntimeArchitectureTraits
open Gambit.SharedStructuresAndLifecycle
open Gambit.Official.PooRuntimeReuse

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

end Gambit.Official.PooRuntimeRefinements
