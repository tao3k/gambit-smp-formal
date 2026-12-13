import PooContracts

/-! # Callback Producer & Carry-Result Settlement Laws (Zero-Mirror Lean 4 + LeanPoo)

Unbounded parametric laws for callback producer root closure, child landing settlement,
result publication, carry-object pin release, and domain retirement — composed as a
`LeanPoo` `SmpProtocol.product` over independent producer and carry-release protocols.
Finite-state interleavings live strictly in `callback_producer_carry_interleaving.qnt`. -/

namespace Gambit.ModernDesign.CallbackProducerAndCarry

open Gambit.PooContracts
open LeanPoo.Functional.Transformation

/-- Unbounded callback producer state with arbitrary pending child dispatches. -/
structure ProducerState where
  rootsOpen       : Bool
  pendingChildren : Nat
  sealed          : Bool
  resultPublished : Bool
  deriving DecidableEq, Repr

def ProducerInv (s : ProducerState) : Prop :=
  (s.sealed = true → s.rootsOpen = false ∧ s.pendingChildren = 0) ∧
  (s.resultPublished = true → s.sealed = true)

inductive ProducerAct where
  | dispatchChild
  | childLanded
  | closeRoots
  | sealProducer
  | publishResult
  deriving DecidableEq, Repr

def producerStep (s : ProducerState) : ProducerAct → ProducerState
  | .dispatchChild =>
      if s.rootsOpen then { s with pendingChildren := s.pendingChildren + 1 } else s
  | .childLanded =>
      if s.pendingChildren > 0 then { s with pendingChildren := s.pendingChildren - 1 } else s
  | .closeRoots => { s with rootsOpen := false }
  | .sealProducer =>
      if !s.rootsOpen && s.pendingChildren == 0 then { s with sealed := true } else s
  | .publishResult =>
      if s.sealed then { s with resultPublished := true } else s

@[instance_reducible]
def producerProtocol : SmpProtocol ProducerState ProducerAct where
  inv := ProducerInv
  authorized := fun s a =>
    match a with
    | .dispatchChild => s.rootsOpen = true ∧ s.sealed = false
    | .childLanded => s.pendingChildren > 0
    | .closeRoots => s.rootsOpen = true
    | .sealProducer => s.rootsOpen = false ∧ s.pendingChildren = 0
    | .publishResult => s.sealed = true
  transition s a s' := s' = producerStep s a
  step_sound := by
    intro s a s' hInv hG hEq
    subst hEq
    rcases hInv with ⟨hSeal, hPub⟩
    cases a with
    | dispatchChild =>
      dsimp at hG
      rcases hG with ⟨hOpen, hNotSealed⟩
      simp only [producerStep, ProducerInv, hOpen, ↓reduceIte]
      refine ⟨?_, hPub⟩
      intro hS; rw [hNotSealed] at hS; cases hS
    | childLanded =>
      dsimp at hG
      simp [producerStep, ProducerInv, hG]
      refine ⟨?_, hPub⟩
      intro hS; have ⟨_, hZ⟩ := hSeal hS; omega
    | closeRoots =>
      simp [producerStep, ProducerInv]
      exact ⟨fun hS => (hSeal hS).2, hPub⟩
    | sealProducer =>
      dsimp at hG
      rcases hG with ⟨hClosed, hZero⟩
      simp [producerStep, ProducerInv, hClosed, hZero]
    | publishResult =>
      dsimp at hG
      simp [producerStep, ProducerInv, hG]
      exact hSeal hG

/-- Unbounded carry-result release & domain retirement state with arbitrary active pins. -/
structure CarryReleaseState where
  carryPins      : Nat
  releaseSettled : Bool
  domainRetired  : Bool
  deriving DecidableEq, Repr

def CarryReleaseInv (s : CarryReleaseState) : Prop :=
  (s.releaseSettled = true → s.carryPins = 0) ∧
  (s.domainRetired = true → s.releaseSettled = true ∧ s.carryPins = 0)

inductive CarryAct where
  | addPin
  | dropPin
  | settleRelease
  | retireDomain
  deriving DecidableEq, Repr

def carryStep (s : CarryReleaseState) : CarryAct → CarryReleaseState
  | .addPin =>
      if !s.releaseSettled then { s with carryPins := s.carryPins + 1 } else s
  | .dropPin =>
      if s.carryPins > 0 then { s with carryPins := s.carryPins - 1 } else s
  | .settleRelease =>
      if s.carryPins == 0 then { s with releaseSettled := true } else s
  | .retireDomain =>
      if s.releaseSettled && s.carryPins == 0 then { s with domainRetired := true } else s

@[instance_reducible]
def carryProtocol : SmpProtocol CarryReleaseState CarryAct where
  inv := CarryReleaseInv
  authorized := fun s a =>
    match a with
    | .addPin => s.releaseSettled = false
    | .dropPin => s.carryPins > 0
    | .settleRelease => s.carryPins = 0
    | .retireDomain => s.releaseSettled = true ∧ s.carryPins = 0
  transition s a s' := s' = carryStep s a
  step_sound := by
    intro s a s' hInv hG hEq
    subst hEq
    rcases hInv with ⟨hSet, hRet⟩
    cases a with
    | addPin =>
      dsimp at hG
      simp only [carryStep, CarryReleaseInv, hG, Bool.not_false, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · intro hS; cases hS
      · intro hR; have hS := (hRet hR).1; rw [hG] at hS; cases hS
    | dropPin =>
      dsimp at hG
      simp [carryStep, CarryReleaseInv, hG]
      refine ⟨?_, ?_⟩
      · intro hS; have hZ := hSet hS; omega
      · intro hR; have ⟨_, hZ⟩ := hRet hR; omega
    | settleRelease =>
      dsimp at hG
      simp [carryStep, CarryReleaseInv, hG]
    | retireDomain =>
      dsimp at hG
      rcases hG with ⟨hS, hZ⟩
      simp [carryStep, CarryReleaseInv, hS, hZ]

/-- Unbounded theorem: producer sealing requires closed roots and zero pending children,
    and result publication requires sealed state. -/
theorem producer_seal_and_publish_sound
    {s0 s1 : ProducerState} {tr : List ProducerAct}
    (hInit : ProducerInv s0)
    (hTr : AuthorizedTrace producerProtocol.toEffectSystem s0 tr s1) :
    ProducerInv s1 :=
  producerProtocol.trace_sound hInit hTr

/-- Unbounded theorem: carry domain retirement requires release settlement and zero pins. -/
theorem carry_retire_requires_zero_pins_and_settlement
    {s0 s1 : CarryReleaseState} {tr : List CarryAct}
    (hInit : CarryReleaseInv s0)
    (hTr : AuthorizedTrace carryProtocol.toEffectSystem s0 tr s1) :
    CarryReleaseInv s1 :=
  carryProtocol.trace_sound hInit hTr

/-- Unbounded `LeanPoo` product-composition theorem: joint traces of the callback
    producer and carry-release protocols preserve both invariants simultaneously. -/
theorem callback_producer_carry_product_sound
    {s0 s1 : ProducerState × CarryReleaseState}
    {tr : List (Sum ProducerAct CarryAct)}
    (hInit : ProducerInv s0.1 ∧ CarryReleaseInv s0.2)
    (hTr : AuthorizedTrace (producerProtocol.product carryProtocol).toEffectSystem s0 tr s1) :
    ProducerInv s1.1 ∧ CarryReleaseInv s1.2 :=
  SmpProtocol.product_trace_sound producerProtocol carryProtocol hInit hTr

end Gambit.ModernDesign.CallbackProducerAndCarry
