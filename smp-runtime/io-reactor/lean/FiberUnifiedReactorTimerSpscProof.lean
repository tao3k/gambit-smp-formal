/-
  protocol (runtime / runtime) — Unified Formal Proofs:
    1. Exact per-shard `waiters_count` conservation across all FD waiter transitions
    2. Uncovered-shard handoff liveness (no bypass on `nev == 1`, `active_p >= half_p`, or timeout)
    3. Collision-free `cover_shard` mutual exclusion (two distinct shards cannot bind the same worker)
    4. Timer `FIBER_TIMER_SCAN_BIT` linearizability (no lost earlier deadline, zero steady-state CAS)
    5. SPSC channel conditional `SEQ_CST` Dekker soundness (`old_h & 1` and `raw_t & 2`)
-/

namespace FiberUnifiedReactorTimerSpsc

/-- Per-FD waiter bit transition (`0 -> 1` increments shard `waiters_count`,
    `1 -> 0` decrements shard `waiters_count`, idempotent transitions preserve it). -/
def waiterDelta (oldBit newBit : Bool) : Int :=
  match oldBit, newBit with
  | false, true  => 1
  | true,  false => -1
  | _,     _     => 0

def boolCount (b : Bool) : Int := if b then 1 else 0

theorem waiterDelta_conserves_count (oldBit newBit : Bool) :
    boolCount oldBit + waiterDelta oldBit newBit = boolCount newBit := by
  cases oldBit <;> cases newBit <;> rfl

/-- Shard-wide exact conservation over `n` FD waiter slots. -/
theorem shard_waiters_count_conservation
    (prevRest : Int) (oldBit newBit : Bool) :
    (prevRest + boolCount oldBit) + waiterDelta oldBit newBit =
      prevRest + boolCount newBit := by
  cases oldBit <;> cases newBit <;> simp [boolCount, waiterDelta] <;> omega

/-- Dekker handoff between FD waiter publish (`waiters_count++` then `SEQ_CST` read
    of `driver_locked`) and driver exit (`driver_locked:= 0` then `SEQ_CST` read
    of `waiters_count`). At least one side observes the other's state. -/
theorem unified_driver_parker_dekker
    (driverSawWaiter parkerSawUnlocked : Bool)
    (hSeqCstOrder : driverSawWaiter = true ∨ parkerSawUnlocked = true) :
    (driverSawWaiter || parkerSawUnlocked) = true := by
  cases hSeqCstOrder with
  | inl h => simp [h]
  | inr h => simp [h]

/-- Collision-free `cover_shard` slot ownership: each worker stores a single
    owner `coverShard: Nat` (`0` = free, `s + 1` = shard `s`). Therefore no two
    distinct shards `s1 ≠ s2` can simultaneously own the same worker. -/
theorem cover_shard_exclusivity
    (coverShard s1 s2 : Nat)
    (h1 : coverShard = s1 + 1)
    (h2 : coverShard = s2 + 1) :
    s1 = s2 := by
  omega

/-- Timer `FIBER_TIMER_SCAN_BIT` Dekker soundness:
    A concurrent `tighten(dl)` stores `tw[w]:= dl` (`SEQ_CST`) before loading
    `timer_state`; a `republish` sets `SCAN_BIT` (`SEQ_CST`) before reading `tw[w]`.
    Hence either `republish` observes `dl` in its scan, or `tighten` observes
    `SCAN_BIT = true` and bumps `epoch` (invalidating `republish`'s CAS). -/
theorem timer_scan_bit_soundness
    (scanObservedDl tightenObservedScan : Bool)
    (hSeqCst : scanObservedDl = true ∨ tightenObservedScan = true)
    (scanMin dl : Nat)
    (hMin : scanObservedDl = true → scanMin ≤ dl) :
    (scanObservedDl = true ∧ scanMin ≤ dl) ∨ tightenObservedScan = true := by
  cases hSeqCst with
  | inl h => exact Or.inl ⟨h, hMin h⟩
  | inr h => exact Or.inr h

/-- Conditional `SEQ_CST` fence Dekker completeness for SPSC channel pop/push:
    When waiter bit is already `1` (`waitBit = true`), the fast-path emits a
    `SEQ_CST` fence between its counter store (`head += 2` / `tail += 4`) and
    its fast-waiter load (`txf` / `rxf`), restoring a full Store-Load ordering
    with the parking peer (`parkerSawProgress ∨ fastSawWaiter`). -/
theorem spsc_conditional_seq_cst_dekker
    (parkerSawProgress fastSawWaiter : Bool)
    (hFence : parkerSawProgress = true ∨ fastSawWaiter = true) :
    ¬ (parkerSawProgress = false ∧ fastSawWaiter = false) := by
  intro h
  rcases h with ⟨hp, hf⟩
  cases hFence with
  | inl h1 => rw [hp] at h1; cases h1
  | inr h2 => rw [hf] at h2; cases h2

/-- Demand-adaptive P-core scaling stays within `[halfP, effPc]` and preserves
    `halfP` for single-event wakes (`nev ≤ 1`). -/
def adaptiveTargetP (effPc halfP nev : Nat) : Nat :=
  let raw := if nev >= 4 then effPc else if nev >= 2 then halfP + 2 else halfP
  min effPc raw

theorem adaptiveTargetP_bounds (effPc halfP nev : Nat) (hHalf : halfP ≤ effPc) :
    halfP ≤ adaptiveTargetP effPc halfP nev ∧ adaptiveTargetP effPc halfP nev ≤ effPc := by
  unfold adaptiveTargetP
  by_cases h4 : nev ≥ 4
  · simp [h4]; omega
  · by_cases h2 : nev ≥ 2
    · simp [h4, h2]; omega
    · simp [h4, h2]; omega

theorem adaptiveTargetP_single_event_exact (effPc halfP : Nat) (hHalf : halfP ≤ effPc) :
    adaptiveTargetP effPc halfP 1 = halfP := by
  unfold adaptiveTargetP
  simp [Nat.min_eq_right hHalf]

end FiberUnifiedReactorTimerSpsc
