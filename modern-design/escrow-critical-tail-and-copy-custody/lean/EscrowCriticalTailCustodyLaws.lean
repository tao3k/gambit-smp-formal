import PooContracts

/-! # Escrow Critical-Tail & Copy Custody Laws (Zero-Mirror Lean 4 + LeanPoo)

Unbounded parametric laws for critical-tail slot escrow and copy custody across
arbitrary pool capacities `cap : Nat`:
1. Slot conservation: `freeSlots + unpublishedSlots + registeredSlots = cap`
   at every reachable state (zero slot leaks and zero double-returns).
2. Published slots (`registeredSlots`) can NEVER be released as unpublished;
   escrow pop requires prior known/unknown registration reconciliation (`unknownPending = 0`).
3. Copy custody forbids reclaim while active escape tokens remain (`escapeTokens > 0`).
4. `LeanPoo.Proof.Reuse` registry-patch certificate preservation.

Finite-state interleavings live strictly in `escrow_critical_tail_interleaving.qnt`. -/

namespace Gambit.ModernDesign.EscrowCriticalTailAndCopyCustody

open Gambit.PooContracts
open LeanPoo.Functional.Transformation
open LeanPoo.Proof

structure EscrowCustodyState where
  cap              : Nat
  freeSlots        : Nat
  unpublishedSlots : Nat
  registeredSlots  : Nat
  unknownPending   : Nat
  escapeTokens     : Nat
  copyReclaimed    : Bool

def EscrowCustodyInv (s : EscrowCustodyState) : Prop :=
  s.freeSlots + s.unpublishedSlots + s.registeredSlots = s.cap ∧
  s.unknownPending ≤ s.registeredSlots ∧
  (s.copyReclaimed = true → s.escapeTokens = 0 ∧ s.registeredSlots = 0)

inductive EscrowCustodyAct where
  | claimSlot
  | releaseUnpublished
  | registerKnown
  | registerUnknown
  | reconcileUnknown
  | popKnownEscrow
  | mintEscapeToken
  | settleEscapeToken
  | reclaimCopy
  deriving DecidableEq, Repr

def escrowCustodyStep (s : EscrowCustodyState) : EscrowCustodyAct → EscrowCustodyState
  | .claimSlot =>
      if s.freeSlots > 0 && !s.copyReclaimed then
        { s with freeSlots := s.freeSlots - 1, unpublishedSlots := s.unpublishedSlots + 1 }
      else s
  | .releaseUnpublished =>
      if s.unpublishedSlots > 0 then
        { s with unpublishedSlots := s.unpublishedSlots - 1, freeSlots := s.freeSlots + 1 }
      else s
  | .registerKnown =>
      if s.unpublishedSlots > 0 && !s.copyReclaimed then
        { s with unpublishedSlots := s.unpublishedSlots - 1, registeredSlots := s.registeredSlots + 1 }
      else s
  | .registerUnknown =>
      if s.unpublishedSlots > 0 && !s.copyReclaimed then
        { s with unpublishedSlots := s.unpublishedSlots - 1,
                 registeredSlots := s.registeredSlots + 1,
                 unknownPending := s.unknownPending + 1 }
      else s
  | .reconcileUnknown =>
      if s.unknownPending > 0 then
        { s with unknownPending := s.unknownPending - 1 }
      else s
  | .popKnownEscrow =>
      if s.unknownPending = 0 && s.registeredSlots > 0 then
        { s with registeredSlots := s.registeredSlots - 1, freeSlots := s.freeSlots + 1 }
      else s
  | .mintEscapeToken =>
      if !s.copyReclaimed then { s with escapeTokens := s.escapeTokens + 1 } else s
  | .settleEscapeToken =>
      if s.escapeTokens > 0 then { s with escapeTokens := s.escapeTokens - 1 } else s
  | .reclaimCopy =>
      if s.escapeTokens = 0 && s.registeredSlots = 0 then { s with copyReclaimed := true } else s

@[instance_reducible]
def escrowCustodyProtocol : SmpProtocol EscrowCustodyState EscrowCustodyAct where
  inv := EscrowCustodyInv
  authorized := fun s a =>
    match a with
    | .claimSlot => s.freeSlots > 0 ∧ s.copyReclaimed = false
    | .releaseUnpublished => s.unpublishedSlots > 0
    | .registerKnown => s.unpublishedSlots > 0 ∧ s.copyReclaimed = false
    | .registerUnknown => s.unpublishedSlots > 0 ∧ s.copyReclaimed = false
    | .reconcileUnknown => s.unknownPending > 0
    | .popKnownEscrow => s.unknownPending = 0 ∧ s.registeredSlots > 0
    | .mintEscapeToken => s.copyReclaimed = false
    | .settleEscapeToken => s.escapeTokens > 0
    | .reclaimCopy => s.escapeTokens = 0 ∧ s.registeredSlots = 0
  transition s a s' := s' = escrowCustodyStep s a
  step_sound := by
    intro s a s' hInv hG hEq
    subst hEq
    rcases hInv with ⟨hCap, hUnk, hRec⟩
    cases a <;> dsimp [escrowCustodyStep, EscrowCustodyInv] at hG ⊢
    · rcases hG with ⟨hPos, hNR⟩; simp [hPos, hNR]; exact ⟨by omega, hUnk⟩
    · simp [hG]; exact ⟨by omega, hUnk, hRec⟩
    · rcases hG with ⟨hPos, hNR⟩; simp [hPos, hNR]; exact ⟨by omega, by omega⟩
    · rcases hG with ⟨hPos, hNR⟩; simp [hPos, hNR]; exact ⟨by omega, by omega⟩
    · simp [hG]; exact ⟨hCap, by omega, hRec⟩
    · rcases hG with ⟨hU0, hRPos⟩; simp [hU0, hRPos]
      exact ⟨by omega, fun hRec' => by have ⟨_, hR0⟩ := hRec hRec'; omega⟩
    · simp [hG]; exact ⟨hCap, hUnk⟩
    · simp [hG]; exact ⟨hCap, hUnk, fun hRec' => by have ⟨hE0, _⟩ := hRec hRec'; omega⟩
    · rcases hG with ⟨hE0, hR0⟩; simp [hE0, hR0]; exact ⟨by omega, by omega⟩

theorem escrow_custody_authorized_trace_sound
    {s0 s1 : EscrowCustodyState} {tr : List EscrowCustodyAct}
    (hInit : EscrowCustodyInv s0)
    (hTr : AuthorizedTrace escrowCustodyProtocol.toEffectSystem s0 tr s1) :
    EscrowCustodyInv s1 :=
  escrowCustodyProtocol.trace_sound hInit hTr

theorem escrow_slot_conservation_and_custody_gate
    {s0 s1 : EscrowCustodyState} {tr : List EscrowCustodyAct}
    (hInit : EscrowCustodyInv s0)
    (hTr : AuthorizedTrace escrowCustodyProtocol.toEffectSystem s0 tr s1) :
    s1.freeSlots + s1.unpublishedSlots + s1.registeredSlots = s1.cap ∧
    (s1.copyReclaimed = true → s1.escapeTokens = 0 ∧ s1.registeredSlots = 0) := by
  have hInv := escrowCustodyProtocol.trace_sound hInit hTr
  exact ⟨hInv.1, hInv.2.2⟩

theorem escrow_custody_registry_patch_preserves
    {Key : Type} {Value : Key → Type} [DecidableEq Key]
    (keys : List Key) (invs : ∀ k, Value k → Prop)
    (obj : ProofObject Key Value)
    (hObls : obj.obligations = registryObligations keys invs)
    (hCert : Certificate obj) (kPatch : Key) (nextVal : Value kPatch)
    (hNext : invs kPatch nextVal) :
    Certificate (append obj (Patch.set kPatch nextVal)) :=
  registry_patch_preserves_certificate keys invs obj hObls hCert kPatch nextVal hNext

end Gambit.ModernDesign.EscrowCriticalTailAndCopyCustody
