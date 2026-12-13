/-
  Unbounded Lean 4 proofs for structured fiber nurseries, cooperative
  cancellation, scheduler boundary guards, 3-phase unwind-hook coherency
  across non-local escapes, and post-close fast-slot ABA prevention.
-/

namespace Gambit.ModernDesign.FiberNurseriesAndUnwindGuards

/-! ## 1. Structured Nursery Cancellation & Scheduler Boundary Guards -/

structure Nursery where
  schedId   : Nat
  active    : Nat
  cancelled : Bool
  hasErr    : Bool
  firstErr  : Option Nat
  deriving DecidableEq, Repr

def cancelNursery (n : Nursery) : Nursery :=
  { n with cancelled := true }

def recordError (n : Nursery) (e : Nat) : Nursery :=
  { n with
      cancelled := true
    , hasErr := true
    , firstErr := match n.firstErr with | none => some e | some prev => some prev }

def canExit (n : Nursery) : Bool :=
  n.active == 0

theorem record_error_implies_cancelled_and_preserves_first (n : Nursery) (e1 e2 : Nat) :
    let n1 := recordError { n with hasErr := false, firstErr := none } e1
    let n2 := recordError n1 e2
    n1.cancelled = true ∧ n1.hasErr = true ∧ n1.firstErr = some e1 ∧
    n2.cancelled = true ∧ n2.firstErr = some e1 := by
  simp [recordError]

theorem cancel_is_idempotent_and_preserves_error (n : Nursery) (e : Nat) :
    let n1 := recordError n e
    let n2 := cancelNursery n1
    let n3 := cancelNursery n2
    n2 = n3 ∧ n3.cancelled = true ∧ n3.hasErr = true ∧ n3.firstErr = n1.firstErr := by
  simp [cancelNursery, recordError]

theorem exit_requires_zero_active (n : Nursery) (h : canExit n = true) :
    n.active = 0 := by
  simpa [canExit] using h

def checkSpawnNursery (callerSched : Option Nat) (n : Nursery) : Bool :=
  match callerSched with
  | none => false
  | some s => s == n.schedId

theorem spawn_guard_rejects_outside_and_foreign (n : Nursery) (s : Nat) (hne : s ≠ n.schedId) :
    checkSpawnNursery none n = false ∧ checkSpawnNursery (some s) n = false := by
  simp [checkSpawnNursery, hne]

/-! ## 2. 3-Phase Unwind-Hook Coherency & Post-Close Fast-Slot ABA Guard -/

inductive UnwindPhase where
  | unwind   -- permanent escape: abort-current-continuation, call/1cc, exception
  | suspend  -- suspendable escape: outer algebraic effect perform
  | restore  -- resumption of suspended continuation
  deriving DecidableEq, Repr

inductive NurseryState where
  | live
  | cancelled
  | closed
  deriving DecidableEq, Repr

structure ScopedNursery where
  state  : NurseryState
  active : Int
  joined : Bool
  deriving DecidableEq, Repr

structure FinallyState where
  done : Bool
  runs : Nat
  deriving DecidableEq, Repr

def nurseryTeardown (n : ScopedNursery) : ScopedNursery :=
  if n.joined then n else { state := NurseryState.closed, active := 0, joined := true }

def nurseryUnwindHook (phase : UnwindPhase) (n : ScopedNursery) : ScopedNursery :=
  match phase with
  | UnwindPhase.unwind  => nurseryTeardown { n with state := NurseryState.cancelled }
  | UnwindPhase.suspend => n
  | UnwindPhase.restore => n

def finallyRunOnce (f : FinallyState) : FinallyState :=
  if f.done then f else { done := true, runs := f.runs + 1 }

def finallyUnwindHook (phase : UnwindPhase) (f : FinallyState) : FinallyState :=
  match phase with
  | UnwindPhase.unwind  => finallyRunOnce f
  | UnwindPhase.suspend => f
  | UnwindPhase.restore => f

def tryParkFastSlot (closed : Bool) (slotOccupied : Bool) : Bool :=
  if closed then slotOccupied else true

theorem nursery_unwind_cancels_joins_and_closes (n : ScopedNursery) (hNotJoined : n.joined = false) :
    let n' := nurseryUnwindHook UnwindPhase.unwind n
    n'.state = NurseryState.closed ∧ n'.active = 0 ∧ n'.joined = true := by
  simp [nurseryUnwindHook, nurseryTeardown, hNotJoined]

theorem nursery_suspend_preserves_liveness (n : ScopedNursery) :
    nurseryUnwindHook UnwindPhase.suspend n = n ∧
    nurseryUnwindHook UnwindPhase.restore n = n := by
  simp [nurseryUnwindHook]

theorem nursery_teardown_idempotent_on_multishot (n : ScopedNursery) :
    nurseryTeardown (nurseryTeardown n) = nurseryTeardown n := by
  cases h : n.joined <;> simp [nurseryTeardown, h]

theorem with_finally_exact_once_across_escapes_and_suspends :
    let f0 : FinallyState := { done := false, runs := 0 }
    let fSusp := finallyUnwindHook UnwindPhase.restore (finallyUnwindHook UnwindPhase.suspend f0)
    let fExit := finallyRunOnce (finallyUnwindHook UnwindPhase.unwind fSusp)
    fSusp.runs = 0 ∧ fExit.runs = 1 ∧ fExit.done = true := by
  decide

theorem close_guard_prevents_post_close_fast_slot_park :
    tryParkFastSlot true false = false := by
  rfl

end Gambit.ModernDesign.FiberNurseriesAndUnwindGuards
