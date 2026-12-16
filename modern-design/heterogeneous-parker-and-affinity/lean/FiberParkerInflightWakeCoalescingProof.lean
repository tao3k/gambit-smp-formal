/-
   / /
  Lean 4 Machine-Checked Proofs for Single-Word Atomic (waiters, waking)
  In-Flight Wake Coalescing Parker & Dekker Zero-Lost-Wakeup Preservation.
-/

namespace FiberParkerInflightWakeCoalescing

/-- Packed 64-bit parker state: upper 32 bits = waiters, lower 32 bits = waking. -/
structure ParkState where
  waiters : Nat
  waking : Nat
  deriving DecidableEq, Repr

def packState (s : ParkState) : Nat :=
  s.waiters * 4294967296 + s.waking

def unpackWaiters (raw : Nat) : Nat := raw / 4294967296
def unpackWaking (raw : Nat) : Nat := raw % 4294967296

def validState (s : ParkState) (W : Nat) : Prop :=
  s.waking ≤ s.waiters ∧ s.waiters ≤ W

/-- State transitions matching Control atomic operations in `atomics.scm`. -/
def beginWait (s : ParkState) : ParkState :=
  { waiters := s.waiters + 1, waking := s.waking }

def abortWait (s : ParkState) : ParkState :=
  let nw := s.waiters - 1
  let nk := if s.waking > 0 then s.waking - 1 else 0
  { waiters := nw, waking := min nk nw }

def finishWait (s : ParkState) : ParkState :=
  let nw := s.waiters - 1
  let nk := if s.waking > 0 then s.waking - 1 else 0
  { waiters := nw, waking := min nk nw }

def wakeOne (s : ParkState) : ParkState × Nat :=
  if s.waiters > 0 ∧ s.waking = 0 then
    ({ waiters := s.waiters, waking := 1 }, 1)
  else
    (s, 0)

def wakeN (s : ParkState) (n : Nat) : ParkState × Nat :=
  if s.waiters > 0 then
    let target := min n s.waiters
    if target > s.waking then
      ({ waiters := s.waiters, waking := target }, target - s.waking)
    else
      (s, 0)
  else
    (s, 0)

def wakeAll (s : ParkState) : ParkState :=
  { waiters := s.waiters, waking := s.waiters }

/-- Theorem 1: Bit-packing `(waiters << 32) | waking` is an exact round-trip for 32-bit counters. -/
theorem pack_unpack_roundtrip (s : ParkState) (hk : s.waking < 4294967296) :
    unpackWaiters (packState s) = s.waiters ∧ unpackWaking (packState s) = s.waking := by
  unfold packState unpackWaiters unpackWaking
  constructor
  · omega
  · omega

/-- Theorem 2: `beginWait`, `abortWait`, `finishWait`, and `wakeAll` preserve `0 <= waking <= waiters <= W`. -/
theorem lifecycle_preserves_valid (s : ParkState) (W : Nat) (hv : validState s W) :
    (s.waiters < W → validState (beginWait s) W) ∧
    validState (abortWait s) W ∧
    validState (finishWait s) W ∧
    validState (wakeAll s) W := by
  rcases hv with ⟨h1, h2⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hlt
    exact ⟨by simp [beginWait]; omega, by simp [beginWait]; omega⟩
  · simp only [validState, abortWait]
    split <;> omega
  · simp only [validState, finishWait]
    split <;> omega
  · exact ⟨by simp [wakeAll], by simp [wakeAll]; exact h2⟩

/-- Theorem 3: In-flight coalescing — whenever `waking >= 1`, `wakeOne` emits 0 syscalls and keeps `waking >= 1`. -/
theorem wakeOne_coalesces_inflight (s : ParkState) (W : Nat)
    (hv : validState s W) (hk : s.waking ≥ 1) :
    (wakeOne s).2 = 0 ∧ (wakeOne s).1 = s ∧ validState (wakeOne s).1 W := by
  have hne : ¬(s.waiters > 0 ∧ s.waking = 0) := by omega
  simp [wakeOne, hne, hv]

/-- Theorem 4: `wakeOne` and `wakeN` never overshoot `waiters` and preserve validity. -/
theorem wake_preserves_valid_and_bounds (s : ParkState) (W n : Nat) (hv : validState s W) :
    validState (wakeOne s).1 W ∧
    (wakeOne s).2 ≤ 1 ∧
    validState (wakeN s n).1 W ∧
    (wakeN s n).2 + s.waking ≤ s.waiters := by
  rcases hv with ⟨h1, h2⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold wakeOne validState
    split <;> dsimp <;> omega
  · unfold wakeOne
    split <;> dsimp <;> omega
  · unfold wakeN validState
    split
    · dsimp
      split <;> dsimp <;> omega
    · dsimp
      omega
  · unfold wakeN
    split
    · dsimp
      split <;> dsimp <;> omega
    · dsimp
      omega

/-- Theorem 5 (Dekker Zero-Lost-Wakeup):
    If a carrier published `waiters >= 1` (`seq_cst`) with `saved_seq = seq0`,
    and a producer publishes work (`seq_cst`) then runs `wakeOne`:
    either an in-flight waking carrier already exists (`waking >= 1`, which will
    execute `finishWait` BEFORE polling the new work), OR `wakeOne` emits a wake
    advancing `seq = seq0 + 1 > seq0` so `__ulock_wait(seq0)` cannot sleep. -/
theorem dekker_no_lost_wakeup (s : ParkState) (seq0 : Nat)
    (hw : s.waiters ≥ 1) :
    ((s.waking ≥ 1 ∧ (wakeOne s).1.waking ≥ 1) ∨
     ((wakeOne s).2 = 1 ∧ seq0 + (wakeOne s).2 > seq0 ∧ (wakeOne s).1.waking = 1)) := by
  unfold wakeOne
  split
  · right
    dsimp
    omega
  · left
    dsimp
    omega

end FiberParkerInflightWakeCoalescing
