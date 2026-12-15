import PooContracts

/-! # VM Registry & Resize Transaction Capacity Laws (Zero-Mirror Lean 4 + LeanPoo)

Unbounded parametric capacity-floor, msection-pair consumption, resume-headroom budget,
quiescent rollback refund, and `LeanPoo` `SmpProtocol` trace soundness laws for VM
registry lifecycle and multi-processor resize transactions. Finite-state grow/rollback/
refund interleavings live strictly in `vm_registry_resize_interleaving.qnt`. -/

namespace Gambit.ModernDesign.VmRegistryAndResizeTransaction

open Gambit.PooContracts
open LeanPoo.Functional.Transformation

/-- Unbounded msection capacity coverage floor: assigned msections plus two msections
    per pending processor plus resume reserve never exceeds total VM capacity. -/
def Covered (capacity assigned pending resume : Nat) : Prop :=
  assigned + 2 * pending + resume ≤ capacity

/-- Unbounded resume-headroom budget over 131,072-word msections. -/
def ResumeReady (capacity assigned overflow fudge : Nat) : Prop :=
  assigned * 131072 + overflow + 4 * fudge ≤ capacity * 131072

/-- Unbounded refund quiescence predicate: capacity refund is sound iff no processor
    creation outcome is unknown and every created processor has been joined. -/
def RefundAllowed (unknown : Bool) (created joined : Nat → Prop) : Prop :=
  unknown = false ∧ ∀ i, created i → joined i

/-- Consuming one pair of msections for a newly initialized processor preserves `Covered`. -/
theorem consume_pair_preserves_covered (capacity assigned pending resume : Nat)
    (h : Covered capacity assigned (pending + 1) resume) :
    Covered capacity (assigned + 2) pending resume := by
  unfold Covered at *; omega

/-- Free msection reserve headroom covers both overflow and `4 * fudge` stack budget. -/
theorem free_headroom_covers_resume_budget
    (capacity assigned reserve overflow fudge : Nat)
    (hRegions : assigned + reserve ≤ capacity)
    (hRounding : overflow + 4 * fudge ≤ reserve * 131072) :
    ResumeReady capacity assigned overflow fudge := by
  unfold ResumeReady; omega

/-- Stack subdivision by four preserves the required fudge floor for arbitrary sizes. -/
theorem stack_subdivision_covers_fudge (free fudge : Nat) (h : 4 * fudge ≤ free) :
    fudge ≤ (free / 2) / 2 := by
  omega

/-- Unknown processor-creation outcome strictly forbids refunding reserved capacity. -/
theorem unknown_outcome_forbids_refund (created joined : Nat → Prop) :
    ¬ RefundAllowed true created joined := by
  intro h; cases h.1

/-- Unbounded VM resize transaction protocol state via `LeanPoo` `SmpProtocol`. -/
structure VmResizeTxState where
  capacity     : Nat
  assigned     : Nat
  pending      : Nat
  resume       : Nat
  created      : Nat
  joined       : Nat
  unknownAlive : Bool
  deriving DecidableEq, Repr

def VmResizeTxInv (s : VmResizeTxState) : Prop :=
  Covered s.capacity s.assigned s.pending s.resume ∧
  s.joined ≤ s.created

inductive VmResizeAct where
  | reservePair
  | assignFromPending
  | createWorker
  | joinWorker
  | refundPending
  deriving DecidableEq, Repr

def vmResizeStep (s : VmResizeTxState) : VmResizeAct → VmResizeTxState
  | .reservePair =>
      if s.assigned + 2 * (s.pending + 1) + s.resume ≤ s.capacity then
        { s with pending := s.pending + 1 }
      else s
  | .assignFromPending =>
      if s.pending > 0 then
        { s with assigned := s.assigned + 2, pending := s.pending - 1 }
      else s
  | .createWorker =>
      { s with created := s.created + 1 }
  | .joinWorker =>
      if s.joined < s.created then { s with joined := s.joined + 1 } else s
  | .refundPending =>
      if !s.unknownAlive && s.joined == s.created && s.pending > 0 then
        { s with pending := s.pending - 1 }
      else s

@[instance_reducible]
def vmResizeProtocol : SmpProtocol VmResizeTxState VmResizeAct where
  inv := VmResizeTxInv
  authorized := fun s a =>
    match a with
    | .reservePair => s.assigned + 2 * (s.pending + 1) + s.resume ≤ s.capacity
    | .assignFromPending => s.pending > 0
    | .createWorker => True
    | .joinWorker => s.joined < s.created
    | .refundPending => s.unknownAlive = false ∧ s.joined = s.created ∧ s.pending > 0
  transition s a s' := s' = vmResizeStep s a
  step_sound := by
    intro s a s' hInv hG hEq
    subst hEq
    rcases hInv with ⟨hCov, hJoin⟩
    unfold Covered at hCov
    cases a with
    | reservePair =>
      dsimp at hG
      simp only [vmResizeStep, VmResizeTxInv, Covered, hG, ↓reduceIte]
      exact ⟨trivial, hJoin⟩
    | assignFromPending =>
      dsimp at hG
      simp only [vmResizeStep, VmResizeTxInv, Covered, hG, ↓reduceIte]
      exact ⟨by omega, hJoin⟩
    | createWorker =>
      simp only [vmResizeStep, VmResizeTxInv, Covered]
      exact ⟨hCov, by omega⟩
    | joinWorker =>
      dsimp at hG
      simp only [vmResizeStep, VmResizeTxInv, Covered, hG, ↓reduceIte]
      exact ⟨hCov, by omega⟩
    | refundPending =>
      dsimp at hG
      rcases hG with ⟨hUnk, hEq, hPos⟩
      simp only [vmResizeStep, VmResizeTxInv, Covered, hUnk, hEq, hPos,
                 Bool.not_false, beq_self_eq_true, decide_true, Bool.and_self, ↓reduceIte]
      exact ⟨by omega, Nat.le_refl _⟩

/-- Unbounded `LeanPoo` trace soundness: arbitrary sequences of VM capacity reservations,
    msection pair assignments, worker creates/joins, and quiescent refunds preserve both
    capacity coverage and join accounting. -/
theorem vm_resize_tx_authorized_trace_sound
    {s0 s1 : VmResizeTxState} {tr : List VmResizeAct}
    (hInit : VmResizeTxInv s0)
    (hTr : AuthorizedTrace vmResizeProtocol.toEffectSystem s0 tr s1) :
    VmResizeTxInv s1 :=
  vmResizeProtocol.trace_sound hInit hTr

/-! ## Online Shrink Quiescence & Idle-Processor Deque Conservation (VM-Resize ↔ Parker Boundary) -/

/-- Processor quiescence predicate matching `processor_is_retireable()` in
    `lib/_setup/interrupts-and-sync.inc`: a processor may retire during online
    shrink iff it has no running thread, empty runq (`btq`), empty sleepq (`toq`),
    no waiting condvar, and no pending high/low-level interrupts. -/
structure ProcessorShrinkActivity where
  hasCurrentThread : Bool
  btqNonEmpty      : Bool
  toqNonEmpty      : Bool
  condvarWaiting   : Bool
  intrPending      : Bool
  deriving DecidableEq, Repr

def processorRetireable (a : ProcessorShrinkActivity) : Bool :=
  !a.hasCurrentThread && !a.btqNonEmpty && !a.toqNonEmpty &&
  !a.condvarWaiting && !a.intrPending

theorem retireable_implies_no_live_threads (a : ProcessorShrinkActivity)
    (h : processorRetireable a = true) :
    a.hasCurrentThread = false ∧ a.btqNonEmpty = false ∧
    a.toqNonEmpty = false ∧ a.condvarWaiting = false ∧ a.intrPending = false := by
  unfold processorRetireable at h
  cases a
  simp_all

/-- Exact conservation of `vm->idle_processor_count` when STW shrink unlinks
    retiring processors from `vm->processor-deq` (`unlink_retiring_processor_deq()`).
    Unlinking a linked idle processor decrements `idleCount` by 1; unlinking an
    already-unlinked processor leaves `idleCount` unchanged. -/
structure IdleDeqState where
  linkedCount : Nat
  idleCount   : Nat
  deriving DecidableEq, Repr

def IdleDeqInv (s : IdleDeqState) : Prop :=
  s.idleCount = s.linkedCount

def unlinkRetiringProcessor (s : IdleDeqState) (wasLinked : Bool) : IdleDeqState :=
  if wasLinked && s.linkedCount > 0 then
    { linkedCount := s.linkedCount - 1, idleCount := s.idleCount - 1 }
  else s

theorem unlink_retiring_preserves_idle_count (s : IdleDeqState) (wasLinked : Bool)
    (hInv : IdleDeqInv s) :
    IdleDeqInv (unlinkRetiringProcessor s wasLinked) := by
  unfold IdleDeqInv unlinkRetiringProcessor at *
  by_cases h : (wasLinked && decide (s.linkedCount > 0)) = true
  · simp only [h, ↓reduceIte]; omega
  · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact hInv

end Gambit.ModernDesign.VmRegistryAndResizeTransaction
