import PooContracts

/-! # Non-Retiring Inflight Handoff & Anchor Retirement Laws (Zero-Mirror Lean 4 + LeanPoo)

Unbounded parametric laws for arbitrary-batch non-retiring inflight token handoff
(`NrInflightHandoff`) and anchor retirement (`NrAnchorRetirement`):
1. Escrow & node monotonicity: `confirmedTokens ≤ inflightTokens ≤ poppedNodes ≤ escrowCap`,
   and `releasedNodes ≤ confirmedTokens`.
2. Anchor retirement discipline: an anchor may retire ONLY after escrow is sealed,
   all inflight tokens are confirmed (`confirmedTokens = inflightTokens`), and all
   popped nodes are released (`releasedNodes = poppedNodes`).
3. Post-retirement immutability: once `anchorRetired = true`, no new nodes may be
   popped or new inflight tokens begun.
4. `LeanPoo.Proof.Reuse` registry-patch certificate preservation.

Finite-state interleavings live strictly in `nr_inflight_anchor_interleaving.qnt`. -/

namespace Gambit.ModernDesign.NrInflightAndAnchorRetirement

open Gambit.PooContracts
open LeanPoo.Functional.Transformation
open LeanPoo.Proof

structure NrHandoffState where
  escrowCap       : Nat
  escrowPrepared  : Bool
  escrowSealed    : Bool
  poppedNodes     : Nat
  inflightTokens  : Nat
  confirmedTokens : Nat
  releasedNodes   : Nat
  anchorRetired   : Bool

def NrHandoffInv (s : NrHandoffState) : Prop :=
  (s.escrowSealed = true → s.escrowPrepared = true) ∧
  (s.poppedNodes > 0 → s.escrowPrepared = true) ∧
  s.releasedNodes ≤ s.confirmedTokens ∧
  s.confirmedTokens ≤ s.inflightTokens ∧
  s.inflightTokens ≤ s.poppedNodes ∧
  s.poppedNodes ≤ s.escrowCap ∧
  (s.anchorRetired = true →
    s.escrowSealed = true ∧
    s.confirmedTokens = s.inflightTokens ∧
    s.releasedNodes = s.poppedNodes)

inductive NrHandoffAct where
  | prepareEscrow
  | popNode
  | beginToken
  | confirmToken
  | releaseNode
  | sealEscrow
  | retireAnchor
  deriving DecidableEq, Repr

def nrHandoffStep (s : NrHandoffState) : NrHandoffAct → NrHandoffState
  | .prepareEscrow => { s with escrowPrepared := true }
  | .popNode =>
      if s.escrowPrepared && !s.escrowSealed && !s.anchorRetired && s.poppedNodes < s.escrowCap then
        { s with poppedNodes := s.poppedNodes + 1 }
      else s
  | .beginToken =>
      if !s.anchorRetired && s.inflightTokens < s.poppedNodes then
        { s with inflightTokens := s.inflightTokens + 1 }
      else s
  | .confirmToken =>
      if s.confirmedTokens < s.inflightTokens then
        { s with confirmedTokens := s.confirmedTokens + 1 }
      else s
  | .releaseNode =>
      if s.releasedNodes < s.confirmedTokens then
        { s with releasedNodes := s.releasedNodes + 1 }
      else s
  | .sealEscrow =>
      if s.escrowPrepared then { s with escrowSealed := true } else s
  | .retireAnchor =>
      if s.escrowSealed && s.confirmedTokens = s.inflightTokens &&
         s.releasedNodes = s.poppedNodes then
        { s with anchorRetired := true }
      else s

@[instance_reducible]
def nrHandoffProtocol : SmpProtocol NrHandoffState NrHandoffAct where
  inv := NrHandoffInv
  authorized := fun s a =>
    match a with
    | .prepareEscrow => True
    | .popNode => s.escrowPrepared = true ∧ s.escrowSealed = false ∧
                  s.anchorRetired = false ∧ s.poppedNodes < s.escrowCap
    | .beginToken => s.anchorRetired = false ∧ s.inflightTokens < s.poppedNodes
    | .confirmToken => s.confirmedTokens < s.inflightTokens
    | .releaseNode => s.releasedNodes < s.confirmedTokens
    | .sealEscrow => s.escrowPrepared = true
    | .retireAnchor => s.escrowSealed = true ∧ s.confirmedTokens = s.inflightTokens ∧
                       s.releasedNodes = s.poppedNodes
  transition s a s' := s' = nrHandoffStep s a
  step_sound := by
    intro s a s' hInv hG hEq
    subst hEq
    rcases hInv with ⟨hSeal, hPopPrep, hRel, hConf, hInf, hCap, hRet⟩
    cases a <;> dsimp [nrHandoffStep, NrHandoffInv] at hG ⊢ <;>
      (try rcases hG with ⟨h1, h2⟩) <;> (try rcases h2 with ⟨h2, h3⟩) <;>
      (try rcases h3 with ⟨h3, h4⟩) <;> simp_all <;>
      (repeat' apply And.intro) <;> (try intro h) <;> (try simp_all) <;> try omega

theorem nr_inflight_anchor_arbitrary_cap_trace_sound
    (cap : Nat) {s1 : NrHandoffState} {tr : List NrHandoffAct}
    (hTr : AuthorizedTrace nrHandoffProtocol.toEffectSystem
      { escrowCap := cap, escrowPrepared := false, escrowSealed := false,
        poppedNodes := 0, inflightTokens := 0, confirmedTokens := 0,
        releasedNodes := 0, anchorRetired := false } tr s1) :
    NrHandoffInv s1 := by
  have hInit : NrHandoffInv
      { escrowCap := cap, escrowPrepared := false, escrowSealed := false,
        poppedNodes := 0, inflightTokens := 0, confirmedTokens := 0,
        releasedNodes := 0, anchorRetired := false } := by
    refine ⟨?_, ?_, Nat.le_refl 0, Nat.le_refl 0, Nat.le_refl 0, Nat.zero_le cap, ?_⟩ <;> simp
  exact nrHandoffProtocol.trace_sound hInit hTr

theorem nr_inflight_anchor_zero_dangling_at_retire
    {s : NrHandoffState} (hInv : NrHandoffInv s) (hRet : s.anchorRetired = true) :
    s.inflightTokens - s.confirmedTokens = 0 ∧ s.poppedNodes - s.releasedNodes = 0 := by
  rcases hInv with ⟨_, _, _, _, _, _, hR⟩
  have ⟨_, hC, hRel⟩ := hR hRet
  omega

theorem nr_inflight_registry_patch_preserves_certificate
    {Key : Type} {Value : Key → Type} [DecidableEq Key]
    (keys : List Key) (invs : ∀ k, Value k → Prop)
    (obj : ProofObject Key Value)
    (hObls : obj.obligations = registryObligations keys invs)
    (hCert : Certificate obj) (kPatch : Key) (nextVal : Value kPatch)
    (hNext : invs kPatch nextVal) :
    Certificate (append obj (Patch.set kPatch nextVal)) :=
  registry_patch_preserves_certificate keys invs obj hObls hCert kPatch nextVal hNext

end Gambit.ModernDesign.NrInflightAndAnchorRetirement
