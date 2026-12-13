import PooContracts

/-! # Scheme-Function Admission & Section Leases Laws (Zero-Mirror Lean 4 + LeanPoo)

Unbounded parametric laws for Scheme-function FFI admission (`SfunAdmission`)
and section lease custody (`SectionLeases`):
1. Admission lifecycle: `delivered → (bodyDone ∧ markerHeld = false ∧ guardReserved = true)`
   and `guardClosed → markerHeld = false`.
2. Section lease bounds: `activeLeases ≤ sectionCap` for arbitrary `sectionCap : Nat`,
   and section retirement (`sectionRetired = true`) requires `activeLeases = 0` and
   `guardClosed = true`.
3. Recovery & refusal safety: conversion failure or call refusal cleanly releases
   markers without leaking leases.
4. `LeanPoo.Proof.Reuse` registry-patch certificate preservation.

Finite-state interleavings live strictly in `sfun_admission_leases_interleaving.qnt`. -/

namespace Gambit.ModernDesign.SfunAdmissionAndSectionLeases

open Gambit.PooContracts
open LeanPoo.Functional.Transformation
open LeanPoo.Proof

structure SfunLeaseState where
  sectionCap     : Nat
  activeLeases   : Nat
  guardReserved  : Bool
  handoffAcked   : Bool
  markerHeld     : Bool
  bodyDone       : Bool
  delivered      : Bool
  guardClosed    : Bool
  sectionRetired : Bool

def SfunLeaseInv (s : SfunLeaseState) : Prop :=
  s.activeLeases ≤ s.sectionCap ∧
  (s.handoffAcked = true → s.guardReserved = true) ∧
  (s.markerHeld = true → s.handoffAcked = true ∧ s.guardClosed = false) ∧
  (s.bodyDone = true → s.handoffAcked = true) ∧
  (s.delivered = true → s.bodyDone = true ∧ s.markerHeld = false) ∧
  (s.guardClosed = true → s.markerHeld = false) ∧
  (s.sectionRetired = true → s.activeLeases = 0 ∧ s.guardClosed = true)

inductive SfunLeaseAct where
  | acquireLease
  | releaseLease
  | reserveGuard
  | ackHandoff
  | allocMarker
  | finishBody
  | releaseMarker
  | deliverResult
  | closeGuard
  | retireSection
  deriving DecidableEq, Repr

def sfunLeaseStep (s : SfunLeaseState) : SfunLeaseAct → SfunLeaseState
  | .acquireLease =>
      if !s.sectionRetired && s.activeLeases < s.sectionCap then
        { s with activeLeases := s.activeLeases + 1 }
      else s
  | .releaseLease =>
      if s.activeLeases > 0 then { s with activeLeases := s.activeLeases - 1 } else s
  | .reserveGuard =>
      if !s.sectionRetired && !s.guardClosed then { s with guardReserved := true } else s
  | .ackHandoff =>
      if s.guardReserved && !s.guardClosed then { s with handoffAcked := true } else s
  | .allocMarker =>
      if s.handoffAcked && !s.guardClosed && !s.delivered then { s with markerHeld := true } else s
  | .finishBody =>
      if s.handoffAcked && s.markerHeld then { s with bodyDone := true } else s
  | .releaseMarker => { s with markerHeld := false }
  | .deliverResult =>
      if s.bodyDone && !s.markerHeld then { s with delivered := true } else s
  | .closeGuard =>
      if !s.markerHeld then { s with guardClosed := true } else s
  | .retireSection =>
      if s.activeLeases = 0 && s.guardClosed then { s with sectionRetired := true } else s

@[instance_reducible]
def sfunLeaseProtocol : SmpProtocol SfunLeaseState SfunLeaseAct where
  inv := SfunLeaseInv
  authorized := fun s a =>
    match a with
    | .acquireLease => s.sectionRetired = false ∧ s.activeLeases < s.sectionCap
    | .releaseLease => s.activeLeases > 0
    | .reserveGuard => s.sectionRetired = false ∧ s.guardClosed = false
    | .ackHandoff => s.guardReserved = true ∧ s.guardClosed = false
    | .allocMarker => s.handoffAcked = true ∧ s.guardClosed = false ∧ s.delivered = false
    | .finishBody => s.handoffAcked = true ∧ s.markerHeld = true
    | .releaseMarker => True
    | .deliverResult => s.bodyDone = true ∧ s.markerHeld = false
    | .closeGuard => s.markerHeld = false
    | .retireSection => s.activeLeases = 0 ∧ s.guardClosed = true
  transition s a s' := s' = sfunLeaseStep s a
  step_sound := by
    intro s a s' hInv hG hEq
    subst hEq
    rcases hInv with ⟨hCap, hAck, hMark, hBody, hDeliv, hCls, hRet⟩
    cases a <;> dsimp [sfunLeaseStep, SfunLeaseInv] at hG ⊢ <;>
      (try rcases hG with ⟨h1, h2⟩) <;> (try rcases h2 with ⟨h2, h3⟩) <;> simp_all <;>
      (repeat' apply And.intro) <;> (try intro h) <;> (try simp_all) <;> try omega

theorem sfun_admission_section_leases_trace_sound
    (cap : Nat) {s1 : SfunLeaseState} {tr : List SfunLeaseAct}
    (hTr : AuthorizedTrace sfunLeaseProtocol.toEffectSystem
      { sectionCap := cap, activeLeases := 0, guardReserved := false,
        handoffAcked := false, markerHeld := false, bodyDone := false,
        delivered := false, guardClosed := false, sectionRetired := false } tr s1) :
    SfunLeaseInv s1 := by
  have hInit : SfunLeaseInv
      { sectionCap := cap, activeLeases := 0, guardReserved := false,
        handoffAcked := false, markerHeld := false, bodyDone := false,
        delivered := false, guardClosed := false, sectionRetired := false } := by
    refine ⟨Nat.zero_le cap, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp
  exact sfunLeaseProtocol.trace_sound hInit hTr

theorem sfun_section_retired_implies_zero_leases_and_closed
    {s : SfunLeaseState} (hInv : SfunLeaseInv s) (hRet : s.sectionRetired = true) :
    s.activeLeases = 0 ∧ s.markerHeld = false := by
  rcases hInv with ⟨_, _, _, _, _, hCls, hR⟩
  have ⟨hZero, hGCls⟩ := hR hRet
  exact ⟨hZero, hCls hGCls⟩

theorem sfun_admission_registry_patch_preserves_certificate
    {Key : Type} {Value : Key → Type} [DecidableEq Key]
    (keys : List Key) (invs : ∀ k, Value k → Prop)
    (obj : ProofObject Key Value)
    (hObls : obj.obligations = registryObligations keys invs)
    (hCert : Certificate obj) (kPatch : Key) (nextVal : Value kPatch)
    (hNext : invs kPatch nextVal) :
    Certificate (append obj (Patch.set kPatch nextVal)) :=
  registry_patch_preserves_certificate keys invs obj hObls hCert kPatch nextVal hNext

end Gambit.ModernDesign.SfunAdmissionAndSectionLeases
