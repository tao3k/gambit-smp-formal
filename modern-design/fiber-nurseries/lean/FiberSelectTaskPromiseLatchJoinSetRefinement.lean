/-
Lean 4 Refinement Proofs for zero-channel native
  `fiber-select` integration of:
    (A) `fiber-task` & `fiber-promise` (OK/ERR propagation, 0 channel alloc),
    (B) `fiber-latch` (atomic countdown to 0, broadcast wake, 0 channel alloc),
    (C) `fiber-join-set` (completion conservation, no premature EOF, cancel-safety).
-/

namespace FiberSelectTaskPromiseLatchJoinSet

-- ============================================================================
-- Part A: Zero-Channel fiber-task / fiber-promise Select Semantics
-- ============================================================================

inductive TpState where
  | pending | ok | err
  deriving DecidableEq

structure TpSelectState where
  st      : TpState
  chAlloc : Nat
  selReg  : Bool

def tpInv (s : TpSelectState) : Prop :=
  s.chAlloc = 0

/-- Completing a task/promise in OK or ERR clears `selReg` and allocates 0 channels. -/
theorem tp_complete_zero_channel
    (s : TpSelectState) (h : tpInv s) (target : TpState) (hne : target ≠ .pending) :
    let s' := { s with st := target, selReg := false }
    tpInv s' ∧ s'.st ≠ .pending ∧ s'.selReg = false := by
  exact ⟨h, hne, rfl⟩

/-- Unregistering when another select arm wins leaves pending task/promise intact. -/
theorem tp_cancel_safe_other_arm
    (s : TpSelectState) (h : tpInv s) :
    let s' := { s with selReg := false }
    tpInv s' ∧ s'.st = s.st ∧ s'.selReg = false := by
  exact ⟨h, rfl, rfl⟩

-- ============================================================================
-- Part B: Zero-Channel fiber-latch Countdown Select Semantics
-- ============================================================================

structure LatchSelectState where
  cnt     : Nat
  chAlloc : Nat
  selReg  : Bool

def latchInv (s : LatchSelectState) : Prop :=
  s.chAlloc = 0

/-- Countdown from `cnt > 0` by `delta` clamps at 0; only `cnt' = 0` triggers wake. -/
theorem latch_countdown_zero_iff_ready
    (s : LatchSelectState) (h : latchInv s) (delta : Nat) :
    let nxt := s.cnt - delta
    let woke := decide (nxt = 0)
    let s' := { s with cnt := nxt, selReg := if woke then false else s.selReg }
    latchInv s' ∧ (woke = true ↔ s'.cnt = 0) := by
  refine ⟨h, ?_⟩
  simp

-- ============================================================================
-- Part C: fiber-join-set Conservation, No Premature EOF & Cancel-Safety
-- ============================================================================

structure JoinSetSelectState where
  spawned  : Nat
  pending  : Nat
  done     : Nat
  consumed : Nat
  selReg   : Bool

def jsInv (s : JoinSetSelectState) : Prop :=
  s.done ≤ s.pending ∧ s.consumed + s.pending = s.spawned

/-- Pushing a completed task result increments `done` while preserving `jsInv`. -/
theorem js_push_preserves_inv
    (s : JoinSetSelectState) (h : jsInv s) (hact : s.done < s.pending) :
    jsInv { s with done := s.done + 1, selReg := false } := by
  rcases h with ⟨_, hcons⟩
  dsimp only [jsInv]
  exact ⟨by omega, hcons⟩

/-- Popping one completed result via `fiber-select` decrements `done` and `pending`,
    increments `consumed`, and preserves exact conservation. -/
theorem js_select_pop_preserves_inv
    (s : JoinSetSelectState) (h : jsInv s) (hd : s.done ≥ 1) :
    jsInv { s with done := s.done - 1, pending := s.pending - 1, consumed := s.consumed + 1 } := by
  rcases h with ⟨hle, hcons⟩
  dsimp only [jsInv]
  refine ⟨by omega, by omega⟩

/-- Returning `#!eof` when `pending = 0` implies every spawned task was already consumed. -/
theorem js_eof_implies_all_consumed
    (s : JoinSetSelectState) (h : jsInv s) (hp0 : s.pending = 0) :
    s.done = 0 ∧ s.consumed = s.spawned := by
  rcases h with ⟨hle, hcons⟩
  omega

/-- If another `fiber-select` arm wins, neither `done`, `pending`, nor `consumed` changes. -/
theorem js_cancel_safe_other_arm
    (s : JoinSetSelectState) (h : jsInv s) :
    let s' := { s with selReg := false }
    jsInv s' ∧ s'.done = s.done ∧ s'.pending = s.pending ∧ s'.consumed = s.consumed := by
  exact ⟨h, rfl, rfl, rfl⟩

end FiberSelectTaskPromiseLatchJoinSet
