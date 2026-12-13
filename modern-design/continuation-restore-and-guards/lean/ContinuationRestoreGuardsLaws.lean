import PooContracts

/-! # Continuation Restore & Guard Admission Laws (Zero-Mirror Lean 4 + LeanPoo)

Unbounded parametric laws for continuation restore admission & guard checking
(`ContinuationRestore` + `RestoreGuardAlgebra`):
1. Frozen-frame immutability: once frozen (`frozen = true`), any direct mutation
   attempt is denied (`mutated = false` across all traces).
2. Accepted restore headroom guarantee (arbitrary `cap0 cap1 r0 r1 : Nat`):
   `outcome = .accepted → 4 ≤ r0 ∧ 4 ≤ r1 ∧ r0 + 8 ≤ cap0 ∧ r1 + 8 ≤ cap1`.
3. Oversize / allocation-failure exclusivity: oversize freeze or allocation
   failure forces rejection (`outcome ≠ .accepted`).
4. `LeanPoo` `guardMixin` composition over `SmpProtocol`.

Finite-state interleavings live strictly in `continuation_restore_guards_interleaving.qnt`. -/

namespace Gambit.ModernDesign.ContinuationRestoreAndGuards

open Gambit.PooContracts
open LeanPoo.Functional.Transformation

inductive RestoreOutcome where
  | pending
  | accepted
  | rejected
  deriving DecidableEq, Repr

structure RestoreState where
  frozen        : Bool
  oversize      : Bool
  allocFailed   : Bool
  slot0Ready    : Bool
  slot1Ready    : Bool
  r0            : Nat
  r1            : Nat
  cap0          : Nat
  cap1          : Nat
  outcome       : RestoreOutcome
  mutatedFrozen : Bool

def RestoreInv (s : RestoreState) : Prop :=
  s.mutatedFrozen = false ∧
  (s.slot0Ready = true → s.frozen = true ∧ 4 ≤ s.r0 ∧ s.r0 + 8 ≤ s.cap0) ∧
  (s.slot1Ready = true → s.frozen = true ∧ 4 ≤ s.r1 ∧ s.r1 + 8 ≤ s.cap1) ∧
  (s.outcome = .accepted →
    s.frozen = true ∧ s.oversize = false ∧ s.allocFailed = false ∧
    s.slot0Ready = true ∧ s.slot1Ready = true ∧
    4 ≤ s.r0 ∧ 4 ≤ s.r1 ∧ s.r0 + 8 ≤ s.cap0 ∧ s.r1 + 8 ≤ s.cap1)

inductive RestoreAct where
  | freezeNormal
  | freezeOversize
  | prepareSlot0 (r cap : Nat)
  | prepareSlot1 (r cap : Nat)
  | sealAccept
  | sealReject
  | allocFail
  | denyMutation
  deriving DecidableEq, Repr

def restoreStep (s : RestoreState) : RestoreAct → RestoreState
  | .freezeNormal =>
      if !s.frozen then { s with frozen := true, oversize := false } else s
  | .freezeOversize =>
      if !s.frozen then { s with frozen := true, oversize := true } else s
  | .prepareSlot0 r cap =>
      if s.frozen && !s.oversize && s.outcome = .pending && 4 ≤ r && r + 8 ≤ cap then
        { s with slot0Ready := true, r0 := r, cap0 := cap }
      else s
  | .prepareSlot1 r cap =>
      if s.frozen && !s.oversize && s.outcome = .pending && 4 ≤ r && r + 8 ≤ cap then
        { s with slot1Ready := true, r1 := r, cap1 := cap }
      else s
  | .sealAccept =>
      if s.frozen && !s.oversize && !s.allocFailed &&
         s.slot0Ready && s.slot1Ready && s.outcome = .pending then
        { s with outcome := .accepted }
      else s
  | .sealReject =>
      if s.frozen && s.outcome = .pending then
        { s with outcome := .rejected }
      else s
  | .allocFail =>
      if s.outcome = .pending then
        { s with allocFailed := true, outcome := .rejected }
      else s
  | .denyMutation => s

@[instance_reducible]
def restoreProtocol : SmpProtocol RestoreState RestoreAct where
  inv := RestoreInv
  authorized := fun s a =>
    match a with
    | .freezeNormal => s.frozen = false
    | .freezeOversize => s.frozen = false
    | .prepareSlot0 r cap =>
        s.frozen = true ∧ s.oversize = false ∧ s.outcome = .pending ∧ 4 ≤ r ∧ r + 8 ≤ cap
    | .prepareSlot1 r cap =>
        s.frozen = true ∧ s.oversize = false ∧ s.outcome = .pending ∧ 4 ≤ r ∧ r + 8 ≤ cap
    | .sealAccept =>
        s.frozen = true ∧ s.oversize = false ∧ s.allocFailed = false ∧
        s.slot0Ready = true ∧ s.slot1Ready = true ∧ s.outcome = .pending
    | .sealReject => s.frozen = true ∧ s.outcome = .pending
    | .allocFail => s.outcome = .pending
    | .denyMutation => s.frozen = true
  transition s a s' := s' = restoreStep s a
  step_sound := by
    intro s a s' hInv hG hEq
    subst hEq
    rcases hInv with ⟨hMut, hS0, hS1, hAcc⟩
    cases a <;> dsimp [restoreStep, RestoreInv] at hG ⊢ <;>
      (try rcases hG with ⟨h1, h2⟩) <;> simp_all <;>
      (repeat' apply And.intro) <;> (try intro h) <;> (try simp_all) <;> try omega

theorem continuation_restore_accepted_bounds
    {s0 s1 : RestoreState} {tr : List RestoreAct}
    (hInit : RestoreInv s0)
    (hTr : AuthorizedTrace restoreProtocol.toEffectSystem s0 tr s1)
    (hAcc : s1.outcome = .accepted) :
    4 ≤ s1.r0 ∧ 4 ≤ s1.r1 ∧ s1.r0 + 8 ≤ s1.cap0 ∧ s1.r1 + 8 ≤ s1.cap1 ∧
    s1.mutatedFrozen = false := by
  have hInv := restoreProtocol.trace_sound hInit hTr
  rcases hInv with ⟨hMut, _, _, hOut⟩
  have ⟨_, _, _, _, _, hr0, hr1, hc0, hc1⟩ := hOut hAcc
  exact ⟨hr0, hr1, hc0, hc1, hMut⟩

def noOversizeAccept : RestoreState → RestoreAct → Prop
  | s, .sealAccept => s.oversize = false ∧ s.allocFailed = false
  | _, _ => True

def frozenRequiredForPrep : RestoreState → RestoreAct → Prop
  | s, .prepareSlot0 _ _ => s.frozen = true
  | s, .prepareSlot1 _ _ => s.frozen = true
  | _, _ => True

theorem continuation_restore_guarded_mixin_sound
    {s0 s1 : RestoreState} {tr : List RestoreAct}
    (hInit : RestoreInv s0)
    (hTr : AuthorizedTrace
      ((LeanPoo.Prototype.compose
          (guardMixin noOversizeAccept)
          (guardMixin frozenRequiredForPrep))
        restoreProtocol restoreProtocol).toEffectSystem
      s0 tr s1) :
    RestoreInv s1 :=
  guard_mixin_compose_trace_sound restoreProtocol
    frozenRequiredForPrep noOversizeAccept hInit hTr

end Gambit.ModernDesign.ContinuationRestoreAndGuards
