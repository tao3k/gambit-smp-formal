import PooContracts

/-! # Binding Observer & Reentry Epoch Laws (Zero-Mirror Lean 4 + LeanPoo)

Unbounded parametric laws for binding-observer reentry, writer demand conservation,
epoch monotonicity, and closure safety across arbitrary numbers of writers and epoch
advances, composed via `LeanPoo` `SmpProtocol` and `guardMixin`. Finite-state
multi-actor interleavings live in `binding_observer_reentry_interleaving.qnt`. -/

namespace Gambit.ModernDesign.BindingObserverAndReentry

open Gambit.PooContracts
open LeanPoo.Functional.Transformation

/-- Unbounded binding-observer & writer-reentry state. -/
structure BindingObserverState where
  writers   : Nat
  demand    : Nat
  epoch     : Nat
  planEpoch : Nat
  closed    : Bool
  deriving DecidableEq, Repr

/-- Safety invariant: active writers never exceed registered demand, `planEpoch` never
    outruns `epoch`, and once closed zero writers remain active. -/
def BindingObserverInv (s : BindingObserverState) : Prop :=
  s.writers ≤ s.demand ∧
  s.planEpoch ≤ s.epoch ∧
  (s.closed = true → s.writers = 0)

inductive BindingObserverAct where
  | registerDemand
  | enterWriter
  | exitWriter
  | advanceEpoch
  | syncPlanEpoch
  | closeBinding
  deriving DecidableEq, Repr

def bindingObserverStep (s : BindingObserverState) : BindingObserverAct → BindingObserverState
  | .registerDemand =>
      if s.closed = false then { s with demand := s.demand + 1 } else s
  | .enterWriter =>
      if s.closed = false ∧ s.writers < s.demand then
        { s with writers := s.writers + 1 }
      else s
  | .exitWriter =>
      if s.writers > 0 then { s with writers := s.writers - 1 } else s
  | .advanceEpoch =>
      { s with epoch := s.epoch + 1 }
  | .syncPlanEpoch =>
      if s.writers = 0 then { s with planEpoch := s.epoch } else s
  | .closeBinding =>
      if s.writers = 0 then { s with closed := true } else s

@[instance_reducible]
def bindingObserverProtocol : SmpProtocol BindingObserverState BindingObserverAct where
  inv := BindingObserverInv
  authorized := fun s a =>
    match a with
    | .registerDemand => s.closed = false
    | .enterWriter => s.closed = false ∧ s.writers < s.demand
    | .exitWriter => s.writers > 0
    | .advanceEpoch => True
    | .syncPlanEpoch => s.writers = 0
    | .closeBinding => s.writers = 0
  transition s a s' := s' = bindingObserverStep s a
  step_sound := by
    intro s a s' hInv hG hEq
    subst hEq
    rcases hInv with ⟨hWD, hPE, hCl⟩
    cases a <;> dsimp only [bindingObserverStep, BindingObserverInv] at hG ⊢
    · split
      · dsimp only; exact ⟨by omega, hPE, fun hc => by simp [hG] at hc⟩
      · contradiction
    · split
      · dsimp only; exact ⟨by omega, hPE, fun hc => by simp [hG.1] at hc⟩
      · contradiction
    · split
      · dsimp only; exact ⟨by omega, hPE, fun hc => by have := hCl hc; omega⟩
      · contradiction
    · exact ⟨hWD, by omega, hCl⟩
    · split
      · dsimp only; exact ⟨hWD, by omega, hCl⟩
      · contradiction
    · split
      · dsimp only; exact ⟨hWD, hPE, fun _ => hG⟩
      · contradiction

/-- Guard-mixin requiring epoch sync before closing and forbidding writer entry on stale plan. -/
def closeRequiresSyncedEpoch : BindingObserverState → BindingObserverAct → Prop
  | s, .closeBinding => s.planEpoch = s.epoch
  | _, _ => True

def writerRequiresSyncedPlan : BindingObserverState → BindingObserverAct → Prop
  | s, .enterWriter => s.planEpoch = s.epoch
  | _, _ => True

/-- Unbounded `LeanPoo` guard-mixin composition theorem. -/
theorem binding_observer_guard_mixin_compose_sound
    {s0 s1 : BindingObserverState} {tr : List BindingObserverAct}
    (hInit : BindingObserverInv s0)
    (hTr : AuthorizedTrace
      ((LeanPoo.Prototype.compose
          (guardMixin closeRequiresSyncedEpoch)
          (guardMixin writerRequiresSyncedPlan))
        bindingObserverProtocol bindingObserverProtocol).toEffectSystem
      s0 tr s1) :
    BindingObserverInv s1 :=
  guard_mixin_compose_trace_sound bindingObserverProtocol
    writerRequiresSyncedPlan closeRequiresSyncedEpoch hInit hTr

/-- Unbounded base trace soundness for `bindingObserverProtocol`. -/
theorem binding_observer_authorized_trace_sound
    {s0 s1 : BindingObserverState} {tr : List BindingObserverAct}
    (hInit : BindingObserverInv s0)
    (hTr : AuthorizedTrace bindingObserverProtocol.toEffectSystem s0 tr s1) :
    BindingObserverInv s1 :=
  bindingObserverProtocol.trace_sound hInit hTr

end Gambit.ModernDesign.BindingObserverAndReentry
