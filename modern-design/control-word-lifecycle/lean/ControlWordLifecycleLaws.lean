import PooContracts

/-! # Control-Word Lifecycle, Bit-Packing & Release-Acquire Handoff Laws (Zero-Mirror Lean 4 + LeanPoo)

Unbounded parametric laws for control-word route/ready bit-packing injectivity,
monotonic epoch rejection of stale CAS commits, abstract happens-before release-acquire
handoff transitivity over arbitrary event universes, and `LeanPoo` guard-mixin trace
composition. Multi-actor reservation/commit/activation/reclaim interleavings live
strictly in `control_word_lifecycle_interleaving.qnt` (Zero-Mirror separation). -/

namespace Gambit.ModernDesign.ControlWordLifecycle

open Gambit.PooContracts
open LeanPoo.Functional.Transformation

/-- Bit-packed control word encoding `route ∈ [0, 3]` and `ready ∈ [0, 1]`. -/
def encodeControlWord (route ready : Int) : Int := route + 4 * ready

/-- Injectivity of control-word packing across all valid route and ready fields:
    distinct `(route, ready)` pairs never alias to the same packed word. -/
theorem control_word_encoding_injective
    (d r d' r' : Int)
    (dlo : 0 ≤ d) (dhi : d ≤ 3) (_rlo : 0 ≤ r) (_rhi : r ≤ 1)
    (dlo' : 0 ≤ d') (dhi' : d' ≤ 3) (_rlo' : 0 ≤ r') (_rhi' : r' ≤ 1)
    (hEq : encodeControlWord d r = encodeControlWord d' r') :
    d = d' ∧ r = r' := by
  unfold encodeControlWord at hEq
  omega

/-- Abstract release-acquire handoff chain across arbitrary event types and
    transitive happens-before relation `hb`. -/
structure ReleaseAcquireHandoff (Event : Type) (hb : Event → Event → Prop) where
  transitive : ∀ {a b c}, hb a b → hb b c → hb a c
  payload : Event
  commit : Event
  acquireCommit : Event
  activate : Event
  acquireActive : Event
  use : Event
  payloadBeforeCommit : hb payload commit
  commitSynchronizesAcquire : hb commit acquireCommit
  acquireBeforeActivate : hb acquireCommit activate
  activateSynchronizesWorker : hb activate acquireActive
  workerBeforeUse : hb acquireActive use

/-- Transitive release-acquire composition guarantees payload writes happen-before
    worker consumption across arbitrary event universes. -/
theorem control_word_release_acquire_handoff
    {Event : Type} {hb : Event → Event → Prop}
    (h : ReleaseAcquireHandoff Event hb) :
    hb h.payload h.use :=
  h.transitive h.payloadBeforeCommit
    (h.transitive h.commitSynchronizesAcquire
      (h.transitive h.acquireBeforeActivate
        (h.transitive h.activateSynchronizesWorker h.workerBeforeUse)))

/-- Unbounded control-word lifecycle state over arbitrary epochs and worker activations. -/
structure ControlWordState where
  epoch      : Nat
  committed  : Bool
  active     : Nat
  reclaimed  : Bool
  deriving DecidableEq, Repr

/-- Safety invariant:
    1. Workers can only be active once the control word is committed.
    2. Reclamation happens only when zero workers remain active. -/
def ControlWordInv (s : ControlWordState) : Prop :=
  (s.active > 0 → s.committed = true) ∧
  (s.reclaimed = true → s.active = 0)

inductive ControlWordAct where
  | commit (expectedEpoch : Nat)
  | activate
  | deactivate
  | reclaim
  deriving DecidableEq

def cwStep (s : ControlWordState) : ControlWordAct → ControlWordState
  | .commit _   => { s with epoch := s.epoch + 1, committed := true }
  | .activate   => { s with active := s.active + 1 }
  | .deactivate => { s with active := s.active - 1 }
  | .reclaim    => { s with reclaimed := true }

def cwAuth (s : ControlWordState) : ControlWordAct → Prop
  | .commit exp => exp = s.epoch ∧ s.committed = false ∧ s.reclaimed = false
  | .activate   => s.committed = true ∧ s.reclaimed = false
  | .deactivate => s.active > 0
  | .reclaim    => s.committed = true ∧ s.active = 0

/-- Stale CAS commit with `expectedEpoch ≠ s.epoch` is unconditionally rejected. -/
theorem stale_cas_commit_rejected
    (s : ControlWordState) (exp : Nat) (hStale : exp ≠ s.epoch) :
    ¬ cwAuth s (.commit exp) := by
  intro ⟨hEq, _, _⟩
  exact hStale hEq

/-- `LeanPoo` `SmpProtocol` for the control-word lifecycle. -/
@[instance_reducible]
def controlWordProtocol : SmpProtocol ControlWordState ControlWordAct where
  inv := ControlWordInv
  authorized := cwAuth
  transition s a s' := s' = cwStep s a
  step_sound := by
    intro s a s' hInv hAuth hEq
    subst hEq
    rcases hInv with ⟨hAct, hRec⟩
    cases a with
    | commit _ =>
      rcases hAuth with ⟨_, _, hNR⟩
      refine ⟨fun _ => rfl, fun hR => by simp [cwStep] at hR; rw [hNR] at hR; cases hR⟩
    | activate =>
      rcases hAuth with ⟨hC, hNR⟩
      refine ⟨fun _ => hC, fun hR => by simp [cwStep] at hR; rw [hNR] at hR; cases hR⟩
    | deactivate =>
      simp only [cwStep, ControlWordInv]
      refine ⟨fun hPos => hAct (by omega), fun hR => ?_⟩
      have h0 := hRec hR
      omega
    | reclaim =>
      rcases hAuth with ⟨hC, hZ⟩
      simp only [cwStep, ControlWordInv]
      exact ⟨fun _ => hC, fun _ => hZ⟩

/-- `LeanPoo` guard-mixin composition preserves `ControlWordInv` over arbitrary
    unbounded traces when composed with two external admission guards. -/
theorem control_word_guard_mixin_trace_sound
    (g1 g2 : ControlWordState → ControlWordAct → Prop)
    {s0 sN : ControlWordState} {tr : List ControlWordAct}
    (hInit : ControlWordInv s0)
    (hTr : AuthorizedTrace
      ((LeanPoo.Prototype.compose (guardMixin g2) (guardMixin g1))
        controlWordProtocol controlWordProtocol).toEffectSystem
      s0 tr sN) :
    ControlWordInv sN :=
  guard_mixin_compose_trace_sound controlWordProtocol g1 g2 hInit hTr

theorem control_word_authorized_trace_sound
    {s0 sN : ControlWordState} {tr : List ControlWordAct}
    (hInit : ControlWordInv s0)
    (hAuth : AuthorizedTrace controlWordProtocol.toEffectSystem s0 tr sN) :
    ControlWordInv sN :=
  controlWordProtocol.trace_sound hInit hAuth

end Gambit.ModernDesign.ControlWordLifecycle
