import PooContracts

/-! # Allocation Ticket & Capture Conservation Laws (Zero-Mirror Lean 4 + LeanPoo)

Unbounded parametric conservation and exclusivity laws for allocator tickets across
arbitrary issuance, capture, index commit, unknown-outcome resolution, and private-free
abort paths, composed via `LeanPoo` `SmpProtocol` and `guardMixin`. Finite-state
multi-actor interleavings live strictly in `allocation_ticket_capture_interleaving.qnt`. -/

namespace Gambit.ModernDesign.AllocationTicketAndCapture

open Gambit.PooContracts
open LeanPoo.Functional.Transformation

/-- Unbounded ticket ledger tracking arbitrary numbers of issued, captured,
    committed, private-freed, and unresolved-unknown allocation tickets. -/
structure TicketLedgerState where
  issued           : Nat
  captured         : Nat
  committed        : Nat
  privateFreed     : Nat
  unknownOutcome   : Nat
  deriving DecidableEq, Repr

/-- Conservation invariant: every accounted ticket (captured + committed + privateFreed +
    unknownOutcome) originates from an issued ticket, and no ticket is double-counted
    between committed and private-freed outcomes. -/
def TicketLedgerInv (s : TicketLedgerState) : Prop :=
  s.captured + s.committed + s.privateFreed + s.unknownOutcome ≤ s.issued

inductive TicketAct where
  | issue
  | capture
  | markUnknown
  | resolveCommit
  | resolveAbsentPrivateFree
  | commitCaptured
  | abortPrivateFreeCaptured
  deriving DecidableEq, Repr

def ticketStep (s : TicketLedgerState) : TicketAct → TicketLedgerState
  | .issue => { s with issued := s.issued + 1 }
  | .capture =>
      if s.captured + s.committed + s.privateFreed + s.unknownOutcome < s.issued then
        { s with captured := s.captured + 1 }
      else s
  | .markUnknown =>
      if s.captured > 0 then
        { s with captured := s.captured - 1, unknownOutcome := s.unknownOutcome + 1 }
      else s
  | .resolveCommit =>
      if s.unknownOutcome > 0 then
        { s with unknownOutcome := s.unknownOutcome - 1, committed := s.committed + 1 }
      else s
  | .resolveAbsentPrivateFree =>
      if s.unknownOutcome > 0 then
        { s with unknownOutcome := s.unknownOutcome - 1, privateFreed := s.privateFreed + 1 }
      else s
  | .commitCaptured =>
      if s.captured > 0 then
        { s with captured := s.captured - 1, committed := s.committed + 1 }
      else s
  | .abortPrivateFreeCaptured =>
      if s.captured > 0 then
        { s with captured := s.captured - 1, privateFreed := s.privateFreed + 1 }
      else s

@[instance_reducible]
def ticketProtocol : SmpProtocol TicketLedgerState TicketAct where
  inv := TicketLedgerInv
  authorized := fun s a =>
    match a with
    | .issue => True
    | .capture => s.captured + s.committed + s.privateFreed + s.unknownOutcome < s.issued
    | .markUnknown => s.captured > 0
    | .resolveCommit => s.unknownOutcome > 0
    | .resolveAbsentPrivateFree => s.unknownOutcome > 0
    | .commitCaptured => s.captured > 0
    | .abortPrivateFreeCaptured => s.captured > 0
  transition s a s' := s' = ticketStep s a
  step_sound := by
    intro s a s' hInv hG hEq
    subst hEq
    cases a <;> simp only [ticketStep, TicketLedgerInv] at hInv hG ⊢
    · omega
    · simp only [hG, decide_true, ↓reduceIte]; omega
    · simp only [hG, decide_true, ↓reduceIte]; omega
    · simp only [hG, decide_true, ↓reduceIte]; omega
    · simp only [hG, decide_true, ↓reduceIte]; omega
    · simp only [hG, decide_true, ↓reduceIte]; omega
    · simp only [hG, decide_true, ↓reduceIte]; omega

/-- Unbounded single-ticket exclusivity: a single ticket (`issued = 1`) can NEVER be both
    committed (`committed ≥ 1`) and private-freed (`privateFreed ≥ 1`). -/
theorem single_ticket_commit_and_private_free_exclusive
    (s : TicketLedgerState) (hInv : TicketLedgerInv s) (hOne : s.issued = 1) :
    ¬ (s.committed ≥ 1 ∧ s.privateFreed ≥ 1) := by
  unfold TicketLedgerInv at hInv
  omega

/-- Guard-mixin restriction forbidding private-free abort while unknown outcomes remain
    unresolved, composed cleanly with a capture-gate guard via `LeanPoo`. -/
def noPrivateFreeWhileUnknown : TicketLedgerState → TicketAct → Prop
  | s, .abortPrivateFreeCaptured => s.unknownOutcome = 0
  | _, _ => True

def captureOnlyWhenUnbounded : TicketLedgerState → TicketAct → Prop
  | s, .capture => s.issued > 0
  | _, _ => True

/-- Unbounded `LeanPoo` guard-mixin composition theorem: stacking resolution-first and
    issuance-checked guards onto `ticketProtocol` preserves `TicketLedgerInv` over
    arbitrary traces. -/
theorem ticket_guard_mixin_compose_trace_sound
    {s0 s1 : TicketLedgerState} {tr : List TicketAct}
    (hInit : TicketLedgerInv s0)
    (hTr : AuthorizedTrace
      ((LeanPoo.Prototype.compose
          (guardMixin noPrivateFreeWhileUnknown)
          (guardMixin captureOnlyWhenUnbounded))
        ticketProtocol ticketProtocol).toEffectSystem
      s0 tr s1) :
    TicketLedgerInv s1 :=
  guard_mixin_compose_trace_sound ticketProtocol
    captureOnlyWhenUnbounded noPrivateFreeWhileUnknown hInit hTr

/-- Unbounded base trace soundness for `ticketProtocol`. -/
theorem ticket_authorized_trace_sound
    {s0 s1 : TicketLedgerState} {tr : List TicketAct}
    (hInit : TicketLedgerInv s0)
    (hTr : AuthorizedTrace ticketProtocol.toEffectSystem s0 tr s1) :
    TicketLedgerInv s1 :=
  ticketProtocol.trace_sound hInit hTr

end Gambit.ModernDesign.AllocationTicketAndCapture
