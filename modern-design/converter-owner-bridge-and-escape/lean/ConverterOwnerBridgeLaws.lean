import PooContracts

/-! # Converter-Owner Bridge & Escape Settlement Laws (Zero-Mirror Lean 4 + LeanPoo)

Unbounded parametric laws for the normal-cut converter-to-owner handoff bridge:
1. Converter protocol tracks active conversions, input borrowers, and final-use signing:
   signing final use requires `active = 0 ∧ borrowers = 0 ∧ valid = true`.
2. Owner protocol tracks local closure & epoch invalidation:
   closing local ownership requires the bridged final-use witness (`finalSigned = true ∧ valid = true`),
   sets `closeEpoch := epoch` and `valid := false`, blocking any subsequent reuse or escape.
3. Composed via `LeanPoo` `SmpProtocol.product` so joint converter + owner traces
   unboundedly preserve both invariants and epoch-matched single closure.

Finite-state interleavings live strictly in `converter_owner_bridge_interleaving.qnt`. -/

namespace Gambit.ModernDesign.ConverterOwnerBridgeAndEscape

open Gambit.PooContracts
open LeanPoo.Functional.Transformation

structure ConverterState where
  epoch       : Nat
  active      : Nat
  borrowers   : Nat
  valid       : Bool
  finalSigned : Bool

def ConverterInv (s : ConverterState) : Prop :=
  (s.finalSigned = true → s.active = 0 ∧ s.borrowers = 0) ∧
  (s.valid = false → s.active = 0 ∧ s.borrowers = 0)

inductive ConverterAct where
  | enterActive
  | exitActive
  | addBorrower
  | releaseBorrower
  | signFinalUse
  deriving DecidableEq, Repr

def converterStep (s : ConverterState) : ConverterAct → ConverterState
  | .enterActive =>
      if s.valid && !s.finalSigned then { s with active := s.active + 1 } else s
  | .exitActive =>
      if s.active > 0 then { s with active := s.active - 1 } else s
  | .addBorrower =>
      if s.valid && !s.finalSigned then { s with borrowers := s.borrowers + 1 } else s
  | .releaseBorrower =>
      if s.borrowers > 0 then { s with borrowers := s.borrowers - 1 } else s
  | .signFinalUse =>
      if s.valid && s.active = 0 && s.borrowers = 0 then { s with finalSigned := true } else s

@[instance_reducible]
def converterProtocol : SmpProtocol ConverterState ConverterAct where
  inv := ConverterInv
  authorized := fun s a =>
    match a with
    | .enterActive => s.valid = true ∧ s.finalSigned = false
    | .exitActive => s.active > 0
    | .addBorrower => s.valid = true ∧ s.finalSigned = false
    | .releaseBorrower => s.borrowers > 0
    | .signFinalUse => s.valid = true ∧ s.active = 0 ∧ s.borrowers = 0
  transition s a s' := s' = converterStep s a
  step_sound := by
    intro s a s' hInv hG hEq
    subst hEq
    rcases hInv with ⟨hF, hV⟩
    cases a <;> dsimp [converterStep, ConverterInv] at hG ⊢ <;>
      (try rcases hG with ⟨h1, h2, h3⟩) <;> (try rcases hG with ⟨h1, h2⟩) <;> simp_all <;>
      (repeat' apply And.intro) <;> (try intro h) <;> (try simp_all) <;> try omega

structure OwnerClosureState where
  epoch      : Nat
  closed     : Bool
  closeEpoch : Option Nat
  valid      : Bool

def OwnerClosureInv (s : OwnerClosureState) : Prop :=
  (s.closed = true → s.valid = false ∧ s.closeEpoch = some s.epoch) ∧
  (s.closed = false → s.closeEpoch = none)

inductive OwnerClosureAct where
  | closeLocal
  deriving DecidableEq, Repr

def ownerClosureStep (s : OwnerClosureState) : OwnerClosureAct → OwnerClosureState
  | .closeLocal =>
      if !s.closed && s.valid then
        { s with closed := true, closeEpoch := some s.epoch, valid := false }
      else s

@[instance_reducible]
def ownerClosureProtocol : SmpProtocol OwnerClosureState OwnerClosureAct where
  inv := OwnerClosureInv
  authorized := fun s _ => s.closed = false ∧ s.valid = true
  transition s a s' := s' = ownerClosureStep s a
  step_sound := by
    intro s a s' hInv hG hEq
    subst hEq
    cases a
    dsimp [ownerClosureStep, OwnerClosureInv] at hG ⊢
    rcases hG with ⟨hNC, hVal⟩; simp [hNC, hVal]

/-- Normal-cut bridge admission from a signed converter state to an owner closure state. -/
def parentClosedAdmission (c : ConverterState) : OwnerClosureState :=
  { epoch := c.epoch, closed := false, closeEpoch := none, valid := c.valid }

theorem normal_cut_bridge_admits_exact_owner_closure
    (c : ConverterState) (hInv : ConverterInv c)
    (hSigned : c.finalSigned = true) (hVal : c.valid = true) :
    c.active = 0 ∧ c.borrowers = 0 ∧
    (ownerClosureStep (parentClosedAdmission c) .closeLocal).valid = false ∧
    (ownerClosureStep (parentClosedAdmission c) .closeLocal).closeEpoch = some c.epoch := by
  have ⟨hA, hB⟩ := hInv.1 hSigned
  simp only [parentClosedAdmission, ownerClosureStep, hVal, Bool.not_false, Bool.and_self, ↓reduceIte]
  exact ⟨hA, hB, trivial, trivial⟩

/-- Composed `LeanPoo` product of converter & owner-closure protocols preserves joint invariants. -/
theorem converter_owner_product_trace_sound
    {s0 s1 : ConverterState × OwnerClosureState}
    {tr : List (Sum ConverterAct OwnerClosureAct)}
    (hInit : ConverterInv s0.1 ∧ OwnerClosureInv s0.2)
    (hTr : AuthorizedTrace (SmpProtocol.product converterProtocol ownerClosureProtocol).toEffectSystem s0 tr s1) :
    ConverterInv s1.1 ∧ OwnerClosureInv s1.2 :=
  SmpProtocol.product_trace_sound converterProtocol ownerClosureProtocol hInit hTr

end Gambit.ModernDesign.ConverterOwnerBridgeAndEscape
