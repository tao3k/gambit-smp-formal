-- Lean 4 Refinement Proof for Multi-Channel
-- fiber-select / fiber-select-ops (Atomic One-Shot Claim CAS, Exact Waiter
-- Accounting, Zero Double-Wake, and Fair Rotating Poll Coverage).

namespace FiberSelectMultiChannel

inductive ClaimState where
  | live
  | claimed
  deriving Repr, DecidableEq

structure SelectEpoch where
  state     : ClaimState
  reg0      : Bool
  reg1      : Bool
  rxw0      : Nat
  rxw1      : Nat
  wakeCount : Nat
  deriving Repr, DecidableEq

def wf (s : SelectEpoch) : Prop :=
  s.wakeCount ≤ 1 ∧
  (s.state = .live → s.wakeCount = 0) ∧
  s.rxw0 = (if s.reg0 then 1 else 0) ∧
  s.rxw1 = (if s.reg1 then 1 else 0)

def wakeFromCh0 (s : SelectEpoch) : SelectEpoch :=
  if s.reg0 then
    match s.state with
    | .live =>
        { s with state := .claimed, reg0 := false, rxw0 := s.rxw0 - 1, wakeCount := s.wakeCount + 1 }
    | .claimed =>
        { s with reg0 := false, rxw0 := s.rxw0 - 1 }
  else s

def wakeFromCh1 (s : SelectEpoch) : SelectEpoch :=
  if s.reg1 then
    match s.state with
    | .live =>
        { s with state := .claimed, reg1 := false, rxw1 := s.rxw1 - 1, wakeCount := s.wakeCount + 1 }
    | .claimed =>
        { s with reg1 := false, rxw1 := s.rxw1 - 1 }
  else s

def dekkerAbort (s : SelectEpoch) : SelectEpoch :=
  match s.state with
  | .live => { s with state := .claimed }
  | .claimed => s

def unregisterAll (s : SelectEpoch) : SelectEpoch :=
  { s with
    reg0 := false
    reg1 := false
    rxw0 := if s.reg0 then s.rxw0 - 1 else s.rxw0
    rxw1 := if s.reg1 then s.rxw1 - 1 else s.rxw1 }

-- Theorem 1: Waking from ch0 preserves exact waiter accounting and wakeCount <= 1.
theorem wake_ch0_preserves_wf
    (s : SelectEpoch)
    (hWf : wf s) :
    wf (wakeFromCh0 s) := by
  rcases hWf with ⟨hW, hLive, h0, h1⟩
  cases hr : s.reg0 <;> cases hs : s.state <;> simp [wf, wakeFromCh0, hr, hs] at * <;> omega

-- Theorem 2: Simultaneous wake attempts from ch0 followed by ch1 wake the parked
-- fiber AT MOST ONCE (atomic one-shot claim CAS prevents double-resume).
theorem dual_channel_race_wakes_at_most_once
    (s : SelectEpoch)
    (hWf : wf s) :
    (wakeFromCh1 (wakeFromCh0 s)).wakeCount ≤ 1 ∧ wf (wakeFromCh1 (wakeFromCh0 s)) := by
  have h1 : wf (wakeFromCh0 s) := wake_ch0_preserves_wf s hWf
  rcases h1 with ⟨hW, hLive, h0, h1eq⟩
  cases hr : (wakeFromCh0 s).reg1 <;> cases hs : (wakeFromCh0 s).state <;>
    simp [wf, wakeFromCh1, hr, hs] at * <;> omega

-- Theorem 3: Once Dekker abort wins LIVE -> CLAIMED, subsequent channel wakes
-- cannot trigger a stray %wake-fk! (wakeCount remains 0).
theorem dekker_abort_blocks_stray_channel_wakes
    (s : SelectEpoch)
    (hWf : wf s)
    (hLive : s.state = .live) :
    (wakeFromCh1 (wakeFromCh0 (dekkerAbort s))).wakeCount = 0 := by
  rcases hWf with ⟨_, hZero, _, _⟩
  have hz : s.wakeCount = 0 := hZero hLive
  cases r0 : s.reg0 <;> cases r1 : s.reg1 <;>
    simp [dekkerAbort, wakeFromCh0, wakeFromCh1, hLive, r0, r1, hz]

-- Theorem 4: Post-wake / post-abort unregisterAll always restores exact zero
-- waiter counts on every watched channel (zero leak and zero double-decrement).
theorem unregister_all_restores_zero_waiters
    (s : SelectEpoch)
    (hWf : wf s) :
    (unregisterAll s).rxw0 = 0 ∧ (unregisterAll s).rxw1 = 0 := by
  rcases hWf with ⟨_, _, h0, h1⟩
  cases r0 : s.reg0 <;> cases r1 : s.reg1 <;> simp [unregisterAll, r0, r1] at * <;> omega

-- Theorem 5: Fair rotating poll offset covers every channel index j < n cleanly
-- (surjective modulo n: picking step = (j + n - start % n) % n visits j).
theorem fair_rotation_covers_every_clause
    (n start j : Nat)
    (hn : n > 0)
    (hj : j < n) :
    (start + ((j + n - start % n) % n)) % n = j := by
  have hs : start % n < n := Nat.mod_lt start hn
  have h1 : (start + ((j + n - start % n) % n)) % n =
            (start % n + (j + n - start % n)) % n := by
    calc
      (start + ((j + n - start % n) % n)) % n
          = (start % n + ((j + n - start % n) % n) % n) % n := by rw [Nat.add_mod]
      _   = (start % n + (j + n - start % n) % n) % n := by rw [Nat.mod_mod]
      _   = ((start % n) % n + (j + n - start % n) % n) % n := by rw [Nat.mod_mod]
      _   = (start % n + (j + n - start % n)) % n := by rw [← Nat.add_mod]
  rw [h1]
  have h2 : start % n + (j + n - start % n) = j + n := by omega
  rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

end FiberSelectMultiChannel
