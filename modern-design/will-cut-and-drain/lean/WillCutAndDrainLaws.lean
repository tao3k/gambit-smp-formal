import PooContracts

/-! # Managed Will-Cut Consensus & Cleanup-Ingress Drain Laws (Zero-Mirror Lean 4 + LeanPoo)

Unbounded parametric laws for managed GC will-cut epoch classification, unanimous
cross-worker cut agreement across arbitrary worker sets `Nat → Option Bool`, monotonic
will-drain accounting, and `LeanPoo.Proof.Reuse` registry-patch certificate reuse.
Finite-state interleavings live strictly in `will_cut_drain_interleaving.qnt`. -/

namespace Gambit.ModernDesign.WillCutAndDrain

open Gambit.PooContracts
open LeanPoo.Functional.Transformation
open LeanPoo.Proof

/-- Unbounded managed will-cut & drain state across arbitrary workers `Nat`. -/
structure WillCutDrainState where
  strongReachable : Bool
  cutClassified   : Bool
  cutAliveResult  : Bool
  workerDecision  : Nat → Option Bool
  pendingWills    : Nat
  drainedWills    : Nat

/-- Safety invariant:
    1. Once `cutClassified = true`, `cutAliveResult` matches `strongReachable`.
    2. Every worker decision recorded after `cutClassified = true` agrees with `cutAliveResult`
       (no cross-worker disagreement on whether a testator is alive or executable).
    3. No worker may record a decision before `cutClassified = true`. -/
def WillCutDrainInv (s : WillCutDrainState) : Prop :=
  (s.cutClassified = true → s.cutAliveResult = s.strongReachable) ∧
  (∀ w b, s.workerDecision w = some b → s.cutClassified = true ∧ b = s.cutAliveResult)

inductive WillCutAct where
  | markStrong
  | classifyCut
  | recordWorkerDecision (w : Nat)
  | drainOneWill
  deriving DecidableEq, Repr

def willCutStep (s : WillCutDrainState) : WillCutAct → WillCutDrainState
  | .markStrong =>
      if !s.cutClassified then { s with strongReachable := true } else s
  | .classifyCut =>
      if !s.cutClassified then
        { s with cutClassified := true, cutAliveResult := s.strongReachable }
      else s
  | .recordWorkerDecision w =>
      if s.cutClassified then
        { s with workerDecision := fun q => if q = w then some s.cutAliveResult else s.workerDecision q }
      else s
  | .drainOneWill =>
      if s.cutClassified && s.pendingWills > 0 then
        { s with pendingWills := s.pendingWills - 1, drainedWills := s.drainedWills + 1 }
      else s

@[instance_reducible]
def willCutProtocol : SmpProtocol WillCutDrainState WillCutAct where
  inv := WillCutDrainInv
  authorized := fun s a =>
    match a with
    | .markStrong => s.cutClassified = false
    | .classifyCut => s.cutClassified = false
    | .recordWorkerDecision _ => s.cutClassified = true
    | .drainOneWill => s.cutClassified = true ∧ s.pendingWills > 0
  transition s a s' := s' = willCutStep s a
  step_sound := by
    intro s a s' hInv hG hEq
    subst hEq
    rcases hInv with ⟨hCut, hDec⟩
    cases a with
    | markStrong =>
      dsimp at hG
      simp only [willCutStep, WillCutDrainInv, hG, Bool.not_false, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · intro hC; cases hC
      · intro w b hW; have ⟨hC, _⟩ := hDec w b hW; rw [hG] at hC; cases hC
    | classifyCut =>
      dsimp at hG
      simp only [willCutStep, WillCutDrainInv, hG, Bool.not_false, ↓reduceIte]
      refine ⟨fun _ => trivial, fun w b hW => ?_⟩
      have ⟨hC, _⟩ := hDec w b hW
      rw [hG] at hC; cases hC
    | recordWorkerDecision w =>
      dsimp at hG
      simp only [willCutStep, WillCutDrainInv, hG, ↓reduceIte]
      refine ⟨fun _ => hCut hG, fun q b hQ => ?_⟩
      by_cases hqw : q = w
      · simp [hqw] at hQ; exact ⟨trivial, hQ.symm⟩
      · simp [hqw] at hQ; exact ⟨trivial, (hDec q b hQ).2⟩
    | drainOneWill =>
      dsimp at hG
      rcases hG with ⟨hC, hPos⟩
      simp only [willCutStep, WillCutDrainInv, hC, hPos, decide_true, Bool.and_self, ↓reduceIte]
      exact ⟨fun _ => hCut hC, fun w b hW => ⟨trivial, (hDec w b hW).2⟩⟩

/-- Unbounded cross-worker consensus theorem: for ANY two workers `w1, w2 : Nat`
    and ANY authorized trace from `willCutProtocol`, if both recorded a decision,
    they MUST agree (`b1 = b2`). -/
theorem managed_will_cut_unanimous_across_workers
    {s0 s1 : WillCutDrainState} {tr : List WillCutAct}
    (hInit : WillCutDrainInv s0)
    (hTr : AuthorizedTrace willCutProtocol.toEffectSystem s0 tr s1)
    {w1 w2 : Nat} {b1 b2 : Bool}
    (h1 : s1.workerDecision w1 = some b1)
    (h2 : s1.workerDecision w2 = some b2) :
    b1 = b2 := by
  have hInv := willCutProtocol.trace_sound hInit hTr
  have ⟨_, hb1⟩ := hInv.2 w1 b1 h1
  have ⟨_, hb2⟩ := hInv.2 w2 b2 h2
  rw [hb1, hb2]

/-- Unbounded will-drain conservation: each `drainOneWill` step strictly preserves
    `pendingWills + drainedWills`. -/
theorem will_drain_step_conserves_total (s : WillCutDrainState)
    (hC : s.cutClassified = true) (hPos : s.pendingWills > 0) :
    (willCutStep s .drainOneWill).pendingWills + (willCutStep s .drainOneWill).drainedWills =
      s.pendingWills + s.drainedWills := by
  simp only [willCutStep, hC, hPos, decide_true, Bool.and_self, ↓reduceIte]
  omega

/-- `LeanPoo.Proof.Reuse` certificate theorem: patching the will-cut subsystem slot in
    a runtime certificate registry preserves all untouched sibling subsystem certificates. -/
theorem will_cut_registry_patch_preserves
    {Key : Type} {Value : Key → Type} [DecidableEq Key]
    (keys : List Key) (invs : ∀ k, Value k → Prop)
    (obj : ProofObject Key Value)
    (hObls : obj.obligations = registryObligations keys invs)
    (hCert : Certificate obj)
    (kPatch : Key) (nextVal : Value kPatch)
    (hNext : invs kPatch nextVal) :
    Certificate (append obj (Patch.set kPatch nextVal)) :=
  registry_patch_preserves_certificate keys invs obj hObls hCert kPatch nextVal hNext

end Gambit.ModernDesign.WillCutAndDrain
