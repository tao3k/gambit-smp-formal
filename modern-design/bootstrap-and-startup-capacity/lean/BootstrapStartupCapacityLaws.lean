import PooContracts

/-! # Bootstrap Cohort & Startup Capacity Laws (Zero-Mirror Lean 4 + LeanPoo)

Unbounded parametric laws for context startup physical section reservation
(`assigned + 2 * (target - active) + resume ≤ capacity`) and bootstrap self-host
cohort coverage across arbitrary processor counts and capacity budgets, composed
via `LeanPoo` `SmpProtocol` and `guardMixin`. Finite-state interleavings live in
`bootstrap_startup_capacity_interleaving.qnt`. -/

namespace Gambit.ModernDesign.BootstrapAndStartupCapacity

open Gambit.PooContracts
open LeanPoo.Functional.Transformation

/-- Required physical sections for growing `active -> target` plus `resume` reserve. -/
def requiredSections (assigned active target resume : Nat) : Nat :=
  assigned + 2 * (target - active) + resume

/-- Unbounded startup reservation & bootstrap cohort state. -/
structure StartupCapacityState where
  active      : Nat
  target      : Nat
  assigned    : Nat
  resume      : Nat
  capacity    : Nat
  granted     : Bool
  unknown     : Bool
  covered     : Nat
  requiredCls : Nat
  selfBuilt   : Bool
  deriving DecidableEq, Repr

/-- Safety invariant: any granted startup plan fits within physical capacity,
    never commits while an allocation outcome is unknown, and self-built
    cohorts have complete coverage. -/
def StartupCapacityInv (s : StartupCapacityState) : Prop :=
  (s.granted = true → requiredSections s.assigned s.active s.target s.resume ≤ s.capacity ∧ s.unknown = false) ∧
  (s.selfBuilt = true → s.covered ≥ s.requiredCls)

inductive StartupCapacityAct where
  | addCapacity (delta : Nat)
  | requestTarget (newTarget : Nat)
  | markUnknown
  | resolveUnknown
  | grantPlan
  | coverClass
  | markSelfBuilt
  deriving DecidableEq, Repr

def startupCapacityStep (s : StartupCapacityState) : StartupCapacityAct → StartupCapacityState
  | .addCapacity d => { s with capacity := s.capacity + d }
  | .requestTarget nt =>
      if s.granted = false then { s with target := nt } else s
  | .markUnknown =>
      if s.granted = false then { s with unknown := true } else s
  | .resolveUnknown =>
      { s with unknown := false }
  | .grantPlan =>
      if s.unknown = false ∧ requiredSections s.assigned s.active s.target s.resume ≤ s.capacity then
        { s with granted := true }
      else s
  | .coverClass =>
      { s with covered := s.covered + 1 }
  | .markSelfBuilt =>
      if s.covered ≥ s.requiredCls then { s with selfBuilt := true } else s

@[instance_reducible]
def startupCapacityProtocol : SmpProtocol StartupCapacityState StartupCapacityAct where
  inv := StartupCapacityInv
  authorized := fun s a =>
    match a with
    | .addCapacity _ => True
    | .requestTarget _ => s.granted = false
    | .markUnknown => s.granted = false
    | .resolveUnknown => True
    | .grantPlan =>
        s.unknown = false ∧ requiredSections s.assigned s.active s.target s.resume ≤ s.capacity
    | .coverClass => True
    | .markSelfBuilt => s.covered ≥ s.requiredCls
  transition s a s' := s' = startupCapacityStep s a
  step_sound := by
    intro s a s' hInv hG hEq
    subst hEq
    rcases hInv with ⟨hGr, hSB⟩
    cases a with
    | addCapacity d =>
      dsimp only [startupCapacityStep, StartupCapacityInv]
      exact ⟨fun hg => by rcases hGr hg with ⟨hCap, hUnk⟩; exact ⟨by omega, hUnk⟩, hSB⟩
    | requestTarget nt =>
      dsimp only [startupCapacityStep, StartupCapacityInv] at hG ⊢
      split
      · exact ⟨fun hg => by simp [hG] at hg, hSB⟩
      · contradiction
    | markUnknown =>
      dsimp only [startupCapacityStep, StartupCapacityInv] at hG ⊢
      split
      · exact ⟨fun hg => by simp [hG] at hg, hSB⟩
      · contradiction
    | resolveUnknown =>
      dsimp only [startupCapacityStep, StartupCapacityInv]
      exact ⟨fun hg => by rcases hGr hg with ⟨hCap, _⟩; exact ⟨hCap, rfl⟩, hSB⟩
    | grantPlan =>
      dsimp only [startupCapacityStep, StartupCapacityInv] at hG ⊢
      split
      · exact ⟨fun _ => ⟨hG.2, hG.1⟩, hSB⟩
      · contradiction
    | coverClass =>
      dsimp only [startupCapacityStep, StartupCapacityInv]
      exact ⟨hGr, fun hsb => by have := hSB hsb; omega⟩
    | markSelfBuilt =>
      dsimp only [startupCapacityStep, StartupCapacityInv] at hG ⊢
      split
      · exact ⟨hGr, fun _ => hG⟩
      · contradiction

/-- Guard-mixin requiring non-zero target before granting and full cohort before self-build. -/
def grantRequiresPositiveTarget : StartupCapacityState → StartupCapacityAct → Prop
  | s, .grantPlan => s.target > 0
  | _, _ => True

def selfBuildRequiresGrantedPlan : StartupCapacityState → StartupCapacityAct → Prop
  | s, .markSelfBuilt => s.granted = true
  | _, _ => True

/-- Unbounded `LeanPoo` guard-mixin composition theorem. -/
theorem startup_capacity_guard_mixin_compose_sound
    {s0 s1 : StartupCapacityState} {tr : List StartupCapacityAct}
    (hInit : StartupCapacityInv s0)
    (hTr : AuthorizedTrace
      ((LeanPoo.Prototype.compose
          (guardMixin selfBuildRequiresGrantedPlan)
          (guardMixin grantRequiresPositiveTarget))
        startupCapacityProtocol startupCapacityProtocol).toEffectSystem
      s0 tr s1) :
    StartupCapacityInv s1 :=
  guard_mixin_compose_trace_sound startupCapacityProtocol
    grantRequiresPositiveTarget selfBuildRequiresGrantedPlan hInit hTr

/-- Unbounded base trace soundness for `startupCapacityProtocol`. -/
theorem startup_capacity_authorized_trace_sound
    {s0 s1 : StartupCapacityState} {tr : List StartupCapacityAct}
    (hInit : StartupCapacityInv s0)
    (hTr : AuthorizedTrace startupCapacityProtocol.toEffectSystem s0 tr s1) :
    StartupCapacityInv s1 :=
  startupCapacityProtocol.trace_sound hInit hTr

end Gambit.ModernDesign.BootstrapAndStartupCapacity
