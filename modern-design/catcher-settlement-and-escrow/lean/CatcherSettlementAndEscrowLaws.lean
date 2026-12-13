import PooContracts

/-! # Catcher Settlement, Escrow & Descriptor Grace Laws (Zero-Mirror Lean 4 + LeanPoo)

Unbounded parametric laws for nested catcher escrow/landing settlement, inner-before-outer
release ordering across arbitrary nesting depths, GC root-admission closure before root
retirement, descriptor grace acknowledgement prior to reclamation, and `LeanPoo`
`SmpProtocol` + `Proof.Reuse` composition. Multi-actor interleavings live strictly in
`catcher_settlement_escrow_interleaving.qnt` (Zero-Mirror separation). -/

namespace Gambit.ModernDesign.CatcherSettlementAndEscrow

open Gambit.PooContracts
open LeanPoo.Proof
open LeanPoo.Functional.Transformation

/-- Unbounded catcher settlement & GC retirement state over arbitrary nested guards. -/
structure CatcherEscrowState where
  innerRefs        : Nat
  outerRefs        : Nat
  rootAdmissionOpen : Bool
  rootsRetired     : Bool
  graceAcked       : Bool
  descriptorLive   : Bool
  deriving DecidableEq, Repr

/-- Safety invariant across arbitrary unbounded reference counts:
    1. Outer release cannot complete (`outerRefs = 0`) while inner references remain (`innerRefs > 0`).
    2. Roots can only retire after root admission is closed.
    3. Grace acknowledgement requires roots retired.
    4. Descriptor reclamation (`descriptorLive = false`) requires grace acked and zero refs. -/
def CatcherEscrowInv (s : CatcherEscrowState) : Prop :=
  (s.innerRefs > 0 → s.outerRefs > 0) ∧
  (s.rootsRetired = true → s.rootAdmissionOpen = false) ∧
  (s.graceAcked = true → s.rootsRetired = true) ∧
  (s.descriptorLive = false → s.graceAcked = true ∧ s.innerRefs = 0 ∧ s.outerRefs = 0)

/-- For ANY unbounded nesting depth `innerRefs, outerRefs : Nat`, retiring the descriptor
    while any inner/outer reference is live or before grace acknowledgement is impossible. -/
theorem catcher_descriptor_requires_grace_and_zero_refs
    (s : CatcherEscrowState) (hInv : CatcherEscrowInv s) :
    ((s.innerRefs > 0 ∨ s.outerRefs > 0 ∨ s.graceAcked = false) → s.descriptorLive = true) ∧
    (s.rootAdmissionOpen = true → s.rootsRetired = false ∧ s.graceAcked = false) := by
  rcases hInv with ⟨_, hRet, hGr, hDesc⟩
  refine ⟨?_, ?_⟩
  · intro hAny
    cases hd : s.descriptorLive with
    | true => rfl
    | false =>
      have ⟨hG, hI, hO⟩ := hDesc hd
      rcases hAny with h1 | h2 | h3
      · omega
      · omega
      · rw [h3] at hG; cases hG
  · intro hOpen
    have hNR : s.rootsRetired = false := by
      cases hr : s.rootsRetired with
      | false => rfl
      | true => have := hRet hr; rw [hOpen] at this; cases this
    refine ⟨hNR, ?_⟩
    cases hg : s.graceAcked with
    | false => rfl
    | true => have := hGr hg; rw [hNR] at this; cases this

inductive CatcherAct where
  | decInner
  | decOuter
  | closeAdmission
  | retireRoots
  | ackGrace
  | retireDescriptor
  deriving DecidableEq

def catcherStep (s : CatcherEscrowState) : CatcherAct → CatcherEscrowState
  | .decInner         => { s with innerRefs := s.innerRefs - 1 }
  | .decOuter         => { s with outerRefs := s.outerRefs - 1 }
  | .closeAdmission   => { s with rootAdmissionOpen := false }
  | .retireRoots      => { s with rootsRetired := true }
  | .ackGrace         => { s with graceAcked := true }
  | .retireDescriptor => { s with descriptorLive := false }

def catcherAuth (s : CatcherEscrowState) : CatcherAct → Prop
  | .decInner         => s.innerRefs > 0
  | .decOuter         => s.outerRefs > 0 ∧ (s.outerRefs = 1 → s.innerRefs = 0)
  | .closeAdmission   => s.rootAdmissionOpen = true
  | .retireRoots      => s.rootAdmissionOpen = false
  | .ackGrace         => s.rootsRetired = true
  | .retireDescriptor => s.graceAcked = true ∧ s.innerRefs = 0 ∧ s.outerRefs = 0

@[instance_reducible]
def catcherEscrowProtocol : SmpProtocol CatcherEscrowState CatcherAct where
  inv := CatcherEscrowInv
  authorized := catcherAuth
  transition s a s' := s' = catcherStep s a
  step_sound := by
    intro s a s' hInv hAuth hEq
    subst hEq
    rcases hInv with ⟨hIO, hRet, hGr, hDesc⟩
    cases a with
    | decInner =>
      simp only [catcherStep, CatcherEscrowInv]
      refine ⟨fun hPos => hIO (by omega), hRet, hGr, ?_⟩
      intro hDL
      have ⟨hG, hI, hO⟩ := hDesc hDL
      exact ⟨hG, by omega, hO⟩
    | decOuter =>
      rcases hAuth with ⟨hPos, hLast⟩
      simp only [catcherStep, CatcherEscrowInv]
      refine ⟨?_, hRet, hGr, ?_⟩
      · intro hI
        have hNotOne : s.outerRefs ≠ 1 := fun h1 => by have := hLast h1; omega
        omega
      · intro hDL
        have ⟨hG, hI, hO⟩ := hDesc hDL
        omega
    | closeAdmission =>
      simp only [catcherStep, CatcherEscrowInv]
      exact ⟨hIO, fun _ => trivial, hGr, hDesc⟩
    | retireRoots =>
      simp only [catcherStep, CatcherEscrowInv]
      exact ⟨hIO, fun _ => hAuth, fun _ => trivial, hDesc⟩
    | ackGrace =>
      simp only [catcherStep, CatcherEscrowInv]
      refine ⟨hIO, hRet, fun _ => hAuth, ?_⟩
      intro hDL
      have ⟨_, hI, hO⟩ := hDesc hDL
      exact ⟨trivial, hI, hO⟩
    | retireDescriptor =>
      simp only [catcherStep, CatcherEscrowInv]
      exact ⟨hIO, hRet, hGr, fun _ => hAuth⟩

/-- Unbounded `LeanPoo` authorized trace theorem: any sequence of authorized settlement
    and GC-retirement transitions preserves `CatcherEscrowInv`. -/
theorem catcher_escrow_authorized_trace_sound
    {s0 sN : CatcherEscrowState} {tr : List CatcherAct}
    (hInit : CatcherEscrowInv s0)
    (hAuth : AuthorizedTrace catcherEscrowProtocol.toEffectSystem s0 tr sN) :
    CatcherEscrowInv sN :=
  catcherEscrowProtocol.trace_sound hInit hAuth

/-- `LeanPoo.Proof.Reuse` certificate preservation for catcher-escrow registry patches. -/
theorem catcher_escrow_registry_patch_preserves
    {Key : Type} {Value : Key → Type} [DecidableEq Key]
    (keys : List Key) (invs : ∀ k, Value k → Prop)
    (obj : ProofObject Key Value)
    (hObls : obj.obligations = registryObligations keys invs)
    (hCert : Certificate obj)
    (kPatch : Key) (nextVal : Value kPatch)
    (hNext : invs kPatch nextVal) :
    Certificate (append obj (Patch.set kPatch nextVal)) :=
  registry_patch_preserves_certificate keys invs obj hObls hCert kPatch nextVal hNext

end Gambit.ModernDesign.CatcherSettlementAndEscrow
