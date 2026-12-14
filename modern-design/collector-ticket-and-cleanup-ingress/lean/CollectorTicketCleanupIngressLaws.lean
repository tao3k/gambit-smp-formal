import PooContracts

/-! # Collector Ticket, Cleanup Ingress & Detachment Certificate Laws (Zero-Mirror Lean 4 + LeanPoo)

Unbounded parametric laws for FIFO collector ticket claiming (`serving ≤ head`),
cleanup-ingress retirement gating (`retired = true → outer = 0 ∧ child = 0 ∧ resultDebt = 0`),
and detachment-certificate validation (`freed = true → certLayout = layout ∧ certCode = code ∧ active = 0`),
composed via `LeanPoo` `SmpProtocol` and `guardMixin`. Finite-state interleavings live in
`collector_ticket_cleanup_ingress_interleaving.qnt`. -/

namespace Gambit.ModernDesign.CollectorTicketAndCleanupIngress

open Gambit.PooContracts
open LeanPoo.Functional.Transformation

/-- Unbounded collector ticket, cleanup ingress, and detachment certificate state. -/
structure CollectorCleanupState where
  serving    : Nat
  head       : Nat
  outer      : Nat
  child      : Nat
  resultDebt : Nat
  retired    : Bool
  layout     : Nat
  codeVer    : Nat
  certLayout : Nat
  certCode   : Nat
  active     : Nat
  freed      : Bool
  deriving DecidableEq, Repr

/-- Safety invariant: FIFO ticket serving never overtakes issued head; retirement occurs
    only once outer/child/debt drain to 0; freeing requires matching detachment certificate
    and zero active observers. -/
def CollectorCleanupInv (s : CollectorCleanupState) : Prop :=
  s.serving ≤ s.head ∧
  (s.child > 0 → s.outer > 0) ∧
  (s.retired = true → s.outer = 0 ∧ s.child = 0 ∧ s.resultDebt = 0) ∧
  (s.freed = true → s.certLayout = s.layout ∧ s.certCode = s.codeVer ∧ s.active = 0)

inductive CollectorCleanupAct where
  | claimTicket
  | serveTicket
  | settleChild
  | settleOuter
  | payDebt
  | retireIngress
  | issueCertificate
  | freeDetached
  deriving DecidableEq, Repr

def collectorCleanupStep (s : CollectorCleanupState) : CollectorCleanupAct → CollectorCleanupState
  | .claimTicket => { s with head := s.head + 1 }
  | .serveTicket =>
      if s.serving < s.head then { s with serving := s.serving + 1 } else s
  | .settleChild =>
      if s.child > 0 then { s with child := s.child - 1 } else s
  | .settleOuter =>
      if s.outer > 0 ∧ s.child = 0 then { s with outer := s.outer - 1 } else s
  | .payDebt =>
      if s.resultDebt > 0 then { s with resultDebt := s.resultDebt - 1 } else s
  | .retireIngress =>
      if s.outer = 0 ∧ s.child = 0 ∧ s.resultDebt = 0 then { s with retired := true } else s
  | .issueCertificate =>
      if s.active = 0 then { s with certLayout := s.layout, certCode := s.codeVer } else s
  | .freeDetached =>
      if s.certLayout = s.layout ∧ s.certCode = s.codeVer ∧ s.active = 0 then
        { s with freed := true }
      else s

@[instance_reducible]
def collectorCleanupProtocol : SmpProtocol CollectorCleanupState CollectorCleanupAct where
  inv := CollectorCleanupInv
  authorized := fun s a =>
    match a with
    | .claimTicket => True
    | .serveTicket => s.serving < s.head
    | .settleChild => s.child > 0
    | .settleOuter => s.outer > 0 ∧ s.child = 0
    | .payDebt => s.resultDebt > 0
    | .retireIngress => s.outer = 0 ∧ s.child = 0 ∧ s.resultDebt = 0
    | .issueCertificate => s.active = 0
    | .freeDetached => s.certLayout = s.layout ∧ s.certCode = s.codeVer ∧ s.active = 0
  transition s a s' := s' = collectorCleanupStep s a
  step_sound := by
    intro s a s' hInv hG hEq
    subst hEq
    rcases hInv with ⟨hSH, hCO, hRet, hFree⟩
    cases a <;> dsimp only [collectorCleanupStep, CollectorCleanupInv] at hG ⊢
    · exact ⟨by omega, hCO, hRet, hFree⟩
    · split
      · dsimp only; exact ⟨by omega, hCO, hRet, hFree⟩
      · contradiction
    · split
      · dsimp only; exact ⟨hSH, fun hc => hCO (by omega), fun hr => by rcases hRet hr with ⟨ho, hc, hd⟩; omega, hFree⟩
      · contradiction
    · split
      · dsimp only; exact ⟨hSH, fun hc => by omega, fun hr => by rcases hRet hr with ⟨ho, _, _⟩; omega, hFree⟩
      · contradiction
    · split
      · dsimp only; exact ⟨hSH, hCO, fun hr => by rcases hRet hr with ⟨ho, hc, hd⟩; omega, hFree⟩
      · contradiction
    · split
      · dsimp only; exact ⟨hSH, hCO, fun _ => hG, hFree⟩
      · contradiction
    · split
      · dsimp only; exact ⟨hSH, hCO, hRet, fun _ => ⟨rfl, rfl, hG⟩⟩
      · contradiction
    · split
      · dsimp only; exact ⟨hSH, hCO, hRet, fun _ => hG⟩
      · contradiction

/-- Guard-mixins coupling ticket drain to retirement and retirement to detachment free. -/
def retireRequiresDrainedTickets : CollectorCleanupState → CollectorCleanupAct → Prop
  | s, .retireIngress => s.serving = s.head
  | _, _ => True

def freeRequiresRetiredIngress : CollectorCleanupState → CollectorCleanupAct → Prop
  | s, .freeDetached => s.retired = true
  | _, _ => True

/-- Unbounded `LeanPoo` guard-mixin composition theorem. -/
theorem collector_cleanup_guard_mixin_compose_sound
    {s0 s1 : CollectorCleanupState} {tr : List CollectorCleanupAct}
    (hInit : CollectorCleanupInv s0)
    (hTr : AuthorizedTrace
      ((LeanPoo.Prototype.compose
          (guardMixin freeRequiresRetiredIngress)
          (guardMixin retireRequiresDrainedTickets))
        collectorCleanupProtocol collectorCleanupProtocol).toEffectSystem
      s0 tr s1) :
    CollectorCleanupInv s1 :=
  guard_mixin_compose_trace_sound collectorCleanupProtocol
    retireRequiresDrainedTickets freeRequiresRetiredIngress hInit hTr

/-- Unbounded base trace soundness for `collectorCleanupProtocol`. -/
theorem collector_cleanup_authorized_trace_sound
    {s0 s1 : CollectorCleanupState} {tr : List CollectorCleanupAct}
    (hInit : CollectorCleanupInv s0)
    (hTr : AuthorizedTrace collectorCleanupProtocol.toEffectSystem s0 tr s1) :
    CollectorCleanupInv s1 :=
  collectorCleanupProtocol.trace_sound hInit hTr

end Gambit.ModernDesign.CollectorTicketAndCleanupIngress
