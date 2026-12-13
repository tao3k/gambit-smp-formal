import PooContracts

/-! # Delayed-Ledger Weak-Phase Accounting & Settlement Laws (Zero-Mirror Lean 4 + LeanPoo)

Unbounded parametric laws for delayed-ledger weak-phase accounting:
1. Strong-phase freeze strictly precedes weak-phase admission and delayed-ledger acceptance.
2. Receipts are observable ONLY after the delayed ledger is sealed (`sealed = true`),
   fixing the total accepted count `acceptedCount : Nat` across arbitrary workloads.
3. Parent/child settlement conservation: `settledCount ≤ claimedCount ≤ acceptedCount`
   at every reachable state, and roots may close ONLY when `settledCount = acceptedCount`.
4. `LeanPoo.Proof.Reuse` registry-patch certificate preservation.

Finite-state interleavings live strictly in `delayed_ledger_interleaving.qnt`. -/

namespace Gambit.ModernDesign.DelayedLedgerAndAccounting

open Gambit.PooContracts
open LeanPoo.Functional.Transformation
open LeanPoo.Proof

structure DelayedLedgerState where
  strongFrozen   : Bool
  weakOpen       : Bool
  ledgerSealed   : Bool
  receiptsPub    : Bool
  rootsClosed    : Bool
  acceptedCount  : Nat
  claimedCount   : Nat
  settledCount   : Nat

def DelayedLedgerInv (s : DelayedLedgerState) : Prop :=
  (s.weakOpen = true → s.strongFrozen = true) ∧
  (s.ledgerSealed = true → s.weakOpen = true) ∧
  (s.receiptsPub = true → s.ledgerSealed = true) ∧
  s.claimedCount ≤ s.acceptedCount ∧
  s.settledCount ≤ s.claimedCount ∧
  (s.rootsClosed = true → s.receiptsPub = true ∧ s.settledCount = s.acceptedCount)

inductive DelayedLedgerAct where
  | freezeStrong
  | openWeak
  | acceptDelayed
  | sealLedger
  | publishReceipts
  | claimOne
  | settleOne
  | closeRoots
  deriving DecidableEq, Repr

def delayedLedgerStep (s : DelayedLedgerState) : DelayedLedgerAct → DelayedLedgerState
  | .freezeStrong => { s with strongFrozen := true }
  | .openWeak =>
      if s.strongFrozen && !s.rootsClosed then { s with weakOpen := true } else s
  | .acceptDelayed =>
      if s.weakOpen && !s.ledgerSealed then { s with acceptedCount := s.acceptedCount + 1 } else s
  | .sealLedger =>
      if s.weakOpen && !s.ledgerSealed then { s with ledgerSealed := true } else s
  | .publishReceipts =>
      if s.ledgerSealed then { s with receiptsPub := true } else s
  | .claimOne =>
      if s.receiptsPub && s.claimedCount < s.acceptedCount then
        { s with claimedCount := s.claimedCount + 1 }
      else s
  | .settleOne =>
      if s.receiptsPub && s.settledCount < s.claimedCount then
        { s with settledCount := s.settledCount + 1 }
      else s
  | .closeRoots =>
      if s.receiptsPub && s.settledCount = s.acceptedCount then
        { s with rootsClosed := true }
      else s

@[instance_reducible]
def delayedLedgerProtocol : SmpProtocol DelayedLedgerState DelayedLedgerAct where
  inv := DelayedLedgerInv
  authorized := fun s a =>
    match a with
    | .freezeStrong => true
    | .openWeak => s.strongFrozen = true ∧ s.rootsClosed = false
    | .acceptDelayed => s.weakOpen = true ∧ s.ledgerSealed = false
    | .sealLedger => s.weakOpen = true ∧ s.ledgerSealed = false
    | .publishReceipts => s.ledgerSealed = true
    | .claimOne => s.receiptsPub = true ∧ s.claimedCount < s.acceptedCount
    | .settleOne => s.receiptsPub = true ∧ s.settledCount < s.claimedCount
    | .closeRoots => s.receiptsPub = true ∧ s.settledCount = s.acceptedCount
  transition s a s' := s' = delayedLedgerStep s a
  step_sound := by
    intro s a s' hInv hG hEq
    subst hEq
    rcases hInv with ⟨hW, hS, hP, hCA, hSC, hR⟩
    cases a <;> dsimp [delayedLedgerStep, DelayedLedgerInv] at hG ⊢ <;>
      (try rcases hG with ⟨h1, h2⟩) <;> simp_all <;>
      (repeat' apply And.intro) <;> (try intro h) <;> (try simp_all) <;> try omega

theorem delayed_ledger_authorized_trace_sound
    {s0 s1 : DelayedLedgerState} {tr : List DelayedLedgerAct}
    (hInit : DelayedLedgerInv s0)
    (hTr : AuthorizedTrace delayedLedgerProtocol.toEffectSystem s0 tr s1) :
    DelayedLedgerInv s1 :=
  delayedLedgerProtocol.trace_sound hInit hTr

theorem delayed_ledger_roots_close_implies_all_settled
    {s0 s1 : DelayedLedgerState} {tr : List DelayedLedgerAct}
    (hInit : DelayedLedgerInv s0)
    (hTr : AuthorizedTrace delayedLedgerProtocol.toEffectSystem s0 tr s1)
    (hClosed : s1.rootsClosed = true) :
    s1.settledCount = s1.acceptedCount ∧ s1.claimedCount = s1.acceptedCount := by
  have hInv := delayedLedgerProtocol.trace_sound hInit hTr
  rcases hInv with ⟨_, _, _, hCA, hSC, hR⟩
  have ⟨_, hEq⟩ := hR hClosed
  exact ⟨hEq, by omega⟩

theorem delayed_ledger_registry_patch_preserves
    {Key : Type} {Value : Key → Type} [DecidableEq Key]
    (keys : List Key) (invs : ∀ k, Value k → Prop)
    (obj : ProofObject Key Value)
    (hObls : obj.obligations = registryObligations keys invs)
    (hCert : Certificate obj) (kPatch : Key) (nextVal : Value kPatch)
    (hNext : invs kPatch nextVal) :
    Certificate (append obj (Patch.set kPatch nextVal)) :=
  registry_patch_preserves_certificate keys invs obj hObls hCert kPatch nextVal hNext

end Gambit.ModernDesign.DelayedLedgerAndAccounting
