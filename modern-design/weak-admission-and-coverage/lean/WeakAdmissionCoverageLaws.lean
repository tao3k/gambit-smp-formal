import PooContracts

/-! # Weak-Phase Producer Admission & Coverage Laws (Zero-Mirror Lean 4 + LeanPoo)

Unbounded parametric laws for weak-phase producer admission across arbitrary
producer families (`list`, `repair`, `freshWill`, `graph`, `continuation`, `still`)
and child-task coverage:
1. Weak admission is authorized ONLY after strong-phase freeze (`strongFrozen = true`)
   and before weak-phase finish (`weakFinished = false`).
2. Producer admission + child derivation + settlement strictly preserves
   `pendingTasks + settledTasks = admittedTotal`.
3. Root closure & cleanup require `pendingTasks = 0 ∧ weakFinished = true`.
4. Composed via `LeanPoo` `guardMixin` and `SmpProtocol`.

Finite-state interleavings live strictly in `weak_admission_coverage_interleaving.qnt`. -/

namespace Gambit.ModernDesign.WeakAdmissionAndCoverage

open Gambit.PooContracts
open LeanPoo.Functional.Transformation

inductive ProducerKind where
  | list | repair | freshWill | graph | continuation | still
  deriving DecidableEq, Repr

structure WeakAdmissionState where
  strongFrozen  : Bool
  weakOpen      : Bool
  weakFinished  : Bool
  cleanedUp     : Bool
  admittedTotal : Nat
  pendingTasks  : Nat
  settledTasks  : Nat

def WeakAdmissionInv (s : WeakAdmissionState) : Prop :=
  (s.weakOpen = true → s.strongFrozen = true) ∧
  (s.weakFinished = true → s.weakOpen = true ∧ s.pendingTasks = 0) ∧
  (s.cleanedUp = true → s.weakFinished = true) ∧
  s.pendingTasks + s.settledTasks = s.admittedTotal

inductive WeakAdmissionAct where
  | freezeStrong
  | openWeak
  | admitProducer (k : ProducerKind)
  | settleTask
  | finishWeak
  | cleanup
  deriving DecidableEq, Repr

def weakAdmissionStep (s : WeakAdmissionState) : WeakAdmissionAct → WeakAdmissionState
  | .freezeStrong => { s with strongFrozen := true }
  | .openWeak =>
      if s.strongFrozen && !s.weakFinished then { s with weakOpen := true } else s
  | .admitProducer _ =>
      if s.weakOpen && !s.weakFinished then
        { s with admittedTotal := s.admittedTotal + 1, pendingTasks := s.pendingTasks + 1 }
      else s
  | .settleTask =>
      if s.weakOpen && s.pendingTasks > 0 then
        { s with pendingTasks := s.pendingTasks - 1, settledTasks := s.settledTasks + 1 }
      else s
  | .finishWeak =>
      if s.weakOpen && s.pendingTasks = 0 then { s with weakFinished := true } else s
  | .cleanup =>
      if s.weakFinished then { s with cleanedUp := true } else s

@[instance_reducible]
def weakAdmissionProtocol : SmpProtocol WeakAdmissionState WeakAdmissionAct where
  inv := WeakAdmissionInv
  authorized := fun s a =>
    match a with
    | .freezeStrong => true
    | .openWeak => s.strongFrozen = true ∧ s.weakFinished = false
    | .admitProducer _ => s.weakOpen = true ∧ s.weakFinished = false
    | .settleTask => s.weakOpen = true ∧ s.pendingTasks > 0
    | .finishWeak => s.weakOpen = true ∧ s.pendingTasks = 0
    | .cleanup => s.weakFinished = true
  transition s a s' := s' = weakAdmissionStep s a
  step_sound := by
    intro s a s' hInv hG hEq
    subst hEq
    rcases hInv with ⟨hW, hF, hC, hSum⟩
    cases a <;> dsimp [weakAdmissionStep, WeakAdmissionInv] at hG ⊢ <;>
      (try rcases hG with ⟨h1, h2⟩) <;> simp_all <;>
      (repeat' apply And.intro) <;> (try intro h) <;> (try simp_all) <;> try omega

/-- `LeanPoo` prototype guards ensuring no producer admits after `weakFinished`
    and cleanup runs only when `pendingTasks = 0`. -/
def noAdmitAfterFinish : WeakAdmissionState → WeakAdmissionAct → Prop
  | s, .admitProducer _ => s.weakFinished = false
  | _, _ => True

def cleanupOnlyWhenDrained : WeakAdmissionState → WeakAdmissionAct → Prop
  | s, .cleanup => s.pendingTasks = 0
  | _, _ => True

theorem weak_admission_authorized_trace_sound
    {s0 s1 : WeakAdmissionState} {tr : List WeakAdmissionAct}
    (hInit : WeakAdmissionInv s0)
    (hTr : AuthorizedTrace weakAdmissionProtocol.toEffectSystem s0 tr s1) :
    WeakAdmissionInv s1 :=
  weakAdmissionProtocol.trace_sound hInit hTr

theorem weak_cleanup_implies_full_producer_coverage
    {s0 s1 : WeakAdmissionState} {tr : List WeakAdmissionAct}
    (hInit : WeakAdmissionInv s0)
    (hTr : AuthorizedTrace weakAdmissionProtocol.toEffectSystem s0 tr s1)
    (hClean : s1.cleanedUp = true) :
    s1.pendingTasks = 0 ∧ s1.settledTasks = s1.admittedTotal := by
  have hInv := weakAdmissionProtocol.trace_sound hInit hTr
  rcases hInv with ⟨_, hF, hC, hSum⟩
  have hFin := hC hClean
  have ⟨_, hZero⟩ := hF hFin
  exact ⟨hZero, by omega⟩

theorem weak_guard_mixin_trace_sound
    {s0 s1 : WeakAdmissionState} {tr : List WeakAdmissionAct}
    (hInit : WeakAdmissionInv s0)
    (hTr : AuthorizedTrace
      ((LeanPoo.Prototype.compose
          (guardMixin noAdmitAfterFinish)
          (guardMixin cleanupOnlyWhenDrained))
        weakAdmissionProtocol weakAdmissionProtocol).toEffectSystem
      s0 tr s1) :
    WeakAdmissionInv s1 :=
  guard_mixin_compose_trace_sound weakAdmissionProtocol
    cleanupOnlyWhenDrained noAdmitAfterFinish hInit hTr

end Gambit.ModernDesign.WeakAdmissionAndCoverage
