import PooContracts

/-!
  Top-Level Runtime Architecture Traits: Ownership, Monotonic Publication &
  Reference-Counted Reclamation (`GambitCommon`).

  Three orthogonal, GC-agnostic runtime architecture protocols parameterized
  purely over abstract state and transitions (zero target-specific strings or
  lists). Both `official-gambit/` and `modern-design/` instantiate these traits
  via `ProtocolRefinement` homomorphisms to inherit unbounded trace safety.
-/

namespace Gambit.Common.OwnershipAndPublication

open LeanPoo.Functional.Transformation
open Gambit.PooContracts

/-! ## 1. Exclusive Ownership Transfer (Single-Winner Atomic Claim & Release) -/

structure OwnershipTransferState where
  claimable  : Bool
  payloadLive : Bool
  claimCount : Nat
  deriving DecidableEq, Repr

def ownershipTransferInv (s : OwnershipTransferState) : Prop :=
  s.claimCount ≤ 1 ∧
  (s.claimable = true ↔ s.claimCount = 0) ∧
  (s.claimable = true → s.payloadLive = true)

inductive OwnershipTransferEffect where
  | atomicClaim
  | contenderNoop
  deriving DecidableEq, Repr

@[instance_reducible] def ownershipTransferProtocol :
    SmpProtocol OwnershipTransferState OwnershipTransferEffect where
  inv := ownershipTransferInv
  authorized := fun s e =>
    match e with
    | .atomicClaim   => s.claimable = true
    | .contenderNoop => s.claimable = false
  transition := fun s e s' =>
    match e with
    | .atomicClaim =>
        s' = { claimable := false, payloadLive := false, claimCount := s.claimCount + 1 }
    | .contenderNoop =>
        s' = s
  step_sound := by
    intro s e s' hInv hAuth hTr
    rcases hInv with ⟨hLe, hBi, hLive⟩
    cases e with
    | atomicClaim =>
      dsimp only at hAuth hTr
      subst hTr
      have hZero : s.claimCount = 0 := hBi.mp hAuth
      refine ⟨by dsimp only; omega, ?_, by intro h; cases h⟩
      constructor <;> intro h <;> first | cases h | (dsimp only at *; omega)
    | contenderNoop =>
      dsimp only at hAuth hTr
      subst hTr
      exact ⟨hLe, hBi, hLive⟩

theorem ownership_transfer_trace_sound
    {s0 s1 : OwnershipTransferState} {tr : List OwnershipTransferEffect}
    (hInit : ownershipTransferInv s0)
    (hTr : AuthorizedTrace ownershipTransferProtocol.toEffectSystem s0 tr s1) :
    ownershipTransferInv s1 :=
  ownershipTransferProtocol.trace_sound hInit hTr

/-! ## 2. Monotonic Publication Lattice (3-State Init with Rollback & Sticky Ready) -/

inductive PublicationPhase where
  | uninit
  | initializing
  | ready
  deriving DecidableEq, Repr

structure PublicationState where
  phase          : PublicationPhase
  activeInit     : Nat
  everPublished  : Bool
  deriving DecidableEq, Repr

def monotonicPublicationInv (s : PublicationState) : Prop :=
  s.activeInit ≤ 1 ∧
  (s.phase = .initializing ↔ s.activeInit = 1) ∧
  (s.everPublished = true → s.phase = .ready) ∧
  (s.phase = .ready → s.activeInit = 0)

inductive PublicationEffect where
  | beginInit
  | commitReady
  | rollbackFailedInit
  | observeReady
  deriving DecidableEq, Repr

@[instance_reducible] def monotonicPublicationProtocol :
    SmpProtocol PublicationState PublicationEffect where
  inv := monotonicPublicationInv
  authorized := fun s e =>
    match e with
    | .beginInit          => s.phase = .uninit
    | .commitReady        => s.phase = .initializing
    | .rollbackFailedInit => s.phase = .initializing
    | .observeReady       => s.phase = .ready
  transition := fun s e s' =>
    match e with
    | .beginInit =>
        s' = { phase := .initializing, activeInit := 1, everPublished := s.everPublished }
    | .commitReady =>
        s' = { phase := .ready, activeInit := 0, everPublished := true }
    | .rollbackFailedInit =>
        s' = { phase := .uninit, activeInit := 0, everPublished := s.everPublished }
    | .observeReady =>
        s' = s
  step_sound := by
    intro s e s' hInv hAuth hTr
    rcases hInv with ⟨hLe, hBi, hSticky, hReadyZero⟩
    cases e with
    | beginInit =>
      dsimp only at hAuth hTr
      subst hTr
      refine ⟨by dsimp only; omega, ⟨fun _ => rfl, fun _ => rfl⟩, ?_, by intro h; cases h⟩
      intro hEver
      have hR := hSticky hEver
      rw [hAuth] at hR
      cases hR
    | commitReady =>
      dsimp only at hAuth hTr
      subst hTr
      refine ⟨by dsimp only; omega, ?_, fun _ => rfl, fun _ => rfl⟩
      constructor <;> intro h <;> cases h
    | rollbackFailedInit =>
      dsimp only at hAuth hTr
      subst hTr
      refine ⟨by dsimp only; omega, ?_, ?_, by intro h; cases h⟩
      · constructor <;> intro h <;> cases h
      · intro hEver
        have hR := hSticky hEver
        rw [hAuth] at hR
        cases hR
    | observeReady =>
      dsimp only at hAuth hTr
      subst hTr
      exact ⟨hLe, hBi, hSticky, hReadyZero⟩

theorem monotonic_publication_trace_sound
    {s0 s1 : PublicationState} {tr : List PublicationEffect}
    (hInit : monotonicPublicationInv s0)
    (hTr : AuthorizedTrace monotonicPublicationProtocol.toEffectSystem s0 tr s1) :
    monotonicPublicationInv s1 :=
  monotonicPublicationProtocol.trace_sound hInit hTr

/-! ## 3. Reference-Counted Reclamation (Borrow / Drop / At-Most-Once Free) -/

structure RefcountState where
  refcount     : Nat
  reclaimed    : Bool
  reclaimCount : Nat
  deriving DecidableEq, Repr

def refcountReclamationInv (s : RefcountState) : Prop :=
  s.reclaimCount ≤ 1 ∧
  (s.reclaimed = true ↔ s.reclaimCount = 1) ∧
  (s.reclaimed = true → s.refcount = 0) ∧
  (s.refcount > 0 → s.reclaimed = false)

inductive RefcountEffect where
  | retain
  | releaseKeepAlive
  | releaseFinalReclaim
  deriving DecidableEq, Repr

@[instance_reducible] def refcountReclamationProtocol :
    SmpProtocol RefcountState RefcountEffect where
  inv := refcountReclamationInv
  authorized := fun s e =>
    match e with
    | .retain              => s.refcount ≥ 1 ∧ s.reclaimed = false
    | .releaseKeepAlive    => s.refcount ≥ 2 ∧ s.reclaimed = false
    | .releaseFinalReclaim => s.refcount = 1 ∧ s.reclaimed = false
  transition := fun s e s' =>
    match e with
    | .retain =>
        s' = { s with refcount := s.refcount + 1 }
    | .releaseKeepAlive =>
        s' = { s with refcount := s.refcount - 1 }
    | .releaseFinalReclaim =>
        s' = { refcount := 0, reclaimed := true, reclaimCount := s.reclaimCount + 1 }
  step_sound := by
    intro s e s' hInv hAuth hTr
    rcases hInv with ⟨hLe, hBi, hZero, hLive⟩
    cases e with
    | retain =>
      dsimp only at hAuth hTr
      subst hTr
      refine ⟨hLe, hBi, ?_, fun _ => hAuth.2⟩
      intro hF; rw [hAuth.2] at hF; cases hF
    | releaseKeepAlive =>
      dsimp only at hAuth hTr
      subst hTr
      refine ⟨hLe, hBi, ?_, fun _ => hAuth.2⟩
      intro hF; rw [hAuth.2] at hF; cases hF
    | releaseFinalReclaim =>
      dsimp only at hAuth hTr
      subst hTr
      have hRcZero : s.reclaimCount = 0 := by
        cases hrc : s.reclaimCount with
        | zero => rfl
        | succ k =>
          have hk : k = 0 := by omega
          subst hk
          have hT := hBi.mpr hrc
          rw [hAuth.2] at hT
          cases hT
      refine ⟨by dsimp only; omega, ?_, fun _ => rfl, by intro h; dsimp only at h; omega⟩
      exact ⟨fun _ => by dsimp only; omega, fun _ => rfl⟩

theorem refcount_reclamation_trace_sound
    {s0 s1 : RefcountState} {tr : List RefcountEffect}
    (hInit : refcountReclamationInv s0)
    (hTr : AuthorizedTrace refcountReclamationProtocol.toEffectSystem s0 tr s1) :
    refcountReclamationInv s1 :=
  refcountReclamationProtocol.trace_sound hInit hTr

end Gambit.Common.OwnershipAndPublication
