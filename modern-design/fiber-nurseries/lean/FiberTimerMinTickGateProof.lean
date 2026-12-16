/-
  protocol (runtime / runtime): Machine-Checked Proofs for
  Packed 64-bit Epoch-Guarded Global Timer Min-Deadline (`timer_state`),
  Pure-C Tick-Gate Predicate & Zero-Graft Direct-Switch `fiber-sleep!`

  Zero sorry, zero warnings, pure Lean 4 core (no Mathlib dependency).
-/

namespace FiberTimerMinTickGate

/-- Positive deadline lower-bound ordering where `0` represents "empty / none". -/
def minNonZero (a b : Nat) : Nat :=
  if a = 0 then b
  else if b = 0 then a
  else if a ≤ b then a
  else b

/-- `mdl` is a valid global lower bound for shard deadline `d` (0 means empty). -/
def LowerBoundFor (mdl d : Nat) : Prop :=
  d = 0 ∨ (0 < mdl ∧ mdl ≤ d)

/-- Packed 64-bit `timer_state = (epoch, min_dl)` model. -/
structure TimerState where
  ep : Nat
  dl : Nat
deriving DecidableEq

/-- Single-word atomic CAS `fiber_timer_tighten_global_min`:
    unconditionally increments `ep` and tightens `dl` iff `cur.dl = 0 ∨ new_dl < cur.dl`. -/
def tightenGlobalMin (cur : TimerState) (new_dl : Nat) : TimerState × Bool :=
  if new_dl = 0 then (cur, false)
  else if cur.dl = 0 ∨ new_dl < cur.dl then ({ ep := cur.ep + 1, dl := new_dl }, true)
  else ({ ep := cur.ep + 1, dl := cur.dl }, false)

/-- Single-word atomic CAS `fiber_timer_republish_global_min`:
    commits `{ ep:= old_st.ep, dl:= new_min }` iff `cur = old_st`. -/
def republishGlobalMin (cur old_st : TimerState) (new_min : Nat) : TimerState :=
  if cur = old_st then { ep := old_st.ep, dl := new_min } else cur

/-- O(1) `%timer-earliest-wait-us` clamped to `[25, max_us]` or `0` when expired. -/
def earliestWaitUs (mdl now_us max_us : Nat) : Nat :=
  if mdl = 0 then max_us
  else if mdl ≤ now_us then 0
  else
    let rem := mdl - now_us
    if max_us ≤ rem then max_us
    else if rem < 25 then 25
    else rem

/-- Unified pure-C tick-gate predicate (`fiber_tick_needs_sched`). -/
def tickNeedsSched
    (ticks batch wid persistent caller_done has_timer mdl now_us has_io
     io_armed io_sleeping io_nowait global_pending : Nat)
    (check_batch : Bool) : Bool :=
  let t15 := decide (ticks % 16 = 15)
  let needBatch := t15 && check_batch && decide (0 < batch)
  let needCaller0 := t15 && decide (wid = 0) && decide (persistent ≠ 0) && decide (caller_done ≠ 0)
  let needTimer := t15 && decide (has_timer ≠ 0) && decide (0 < mdl) && decide (mdl ≤ now_us)
  let needIo := decide (ticks % 64 = 63) && decide (has_io ≠ 0) && decide (0 < io_armed)
                && decide (io_sleeping = 0) && decide (io_nowait = 0)
  let needGlobal := decide (ticks % 32 = 31) && decide (0 < global_pending)
  needBatch || needCaller0 || needTimer || needIo || needGlobal

/-- Zero-graft `fiber-sleep!` pre-check before `raw-k` publication. -/
def sleepInlineEligible (stack_ok pool_ok next_ok lock_ok gate_slow : Bool) : Bool :=
  stack_ok && pool_ok && next_ok && lock_ok && (!gate_slow)

-- ============================================================================
-- Theorems (14 theorems, 0 sorry, 0 warnings)
-- ============================================================================

theorem tighten_advances_epoch (cur : TimerState) (dl : Nat) (hpos : 0 < dl) :
    (tightenGlobalMin cur dl).1.ep = cur.ep + 1 := by
  unfold tightenGlobalMin
  have hne : dl ≠ 0 := by omega
  by_cases ht : cur.dl = 0 ∨ dl < cur.dl
  · simp [hne, ht]
  · simp [hne, ht]

theorem tighten_establishes_lower_bound (cur : TimerState) (dl : Nat) (hpos : 0 < dl) :
    LowerBoundFor (tightenGlobalMin cur dl).1.dl dl := by
  unfold tightenGlobalMin LowerBoundFor
  by_cases h0 : dl = 0
  · omega
  · by_cases ht : cur.dl = 0 ∨ dl < cur.dl
    · simp [h0, ht, hpos]
    · simp [h0, ht]
      omega

theorem tighten_preserves_existing_lower_bound (cur : TimerState) (dl other : Nat)
    (hcur : LowerBoundFor cur.dl other) :
    LowerBoundFor (tightenGlobalMin cur dl).1.dl other := by
  unfold tightenGlobalMin LowerBoundFor at *
  by_cases h0 : dl = 0
  · simp [h0, hcur]
  · by_cases ht : cur.dl = 0 ∨ dl < cur.dl
    · simp [h0, ht]
      rcases hcur with ho | ⟨hpos, hle⟩
      · exact Or.inl ho
      · right
        rcases ht with hc0 | hlt
        · omega
        · omega
    · simp [h0, ht, hcur]

theorem tighten_returns_true_iff_strict (cur : TimerState) (dl : Nat) (hpos : 0 < dl) :
    (tightenGlobalMin cur dl).2 = true ↔ (cur.dl = 0 ∨ dl < cur.dl) := by
  unfold tightenGlobalMin
  have h0 : dl ≠ 0 := by omega
  by_cases ht : cur.dl = 0 ∨ dl < cur.dl
  · simp [h0, ht]
  · simp [h0, ht]

theorem republish_aborts_after_any_tighten (old_st : TimerState) (dl new_min : Nat) (hpos : 0 < dl) :
    republishGlobalMin (tightenGlobalMin old_st dl).1 old_st new_min =
      (tightenGlobalMin old_st dl).1 := by
  unfold republishGlobalMin
  have hep : (tightenGlobalMin old_st dl).1.ep = old_st.ep + 1 :=
    tighten_advances_epoch old_st dl hpos
  have hne : (tightenGlobalMin old_st dl).1 ≠ old_st := by
    intro heq
    rw [heq] at hep
    omega
  simp [hne]

theorem republish_preserves_lower_bound (cur old_st : TimerState) (new_min d : Nat)
    (hcur : LowerBoundFor cur.dl d)
    (hscan : cur = old_st → LowerBoundFor new_min d) :
    LowerBoundFor (republishGlobalMin cur old_st new_min).dl d := by
  unfold republishGlobalMin
  by_cases heq : cur = old_st
  · simp [heq, hscan heq]
  · simp [heq, hcur]

theorem minNonZero_le_left (a b : Nat) : LowerBoundFor (minNonZero a b) a := by
  unfold minNonZero LowerBoundFor
  by_cases ha : a = 0
  · exact Or.inl ha
  · by_cases hb : b = 0
    · simp [ha, hb]; omega
    · by_cases hle : a ≤ b
      · simp [ha, hb, hle]; omega
      · simp [ha, hb, hle]; omega

theorem minNonZero_le_right (a b : Nat) : LowerBoundFor (minNonZero a b) b := by
  unfold minNonZero LowerBoundFor
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · exact Or.inl hb
    · simp [ha, hb]; omega
  · by_cases hb : b = 0
    · exact Or.inl hb
    · by_cases hle : a ≤ b
      · simp [ha, hb, hle]; omega
      · simp [ha, hb, hle]; omega

theorem due_timer_forces_tick_gate
    (ticks batch wid persistent caller_done has_timer mdl now_us has_io
     io_armed io_sleeping io_nowait global_pending : Nat)
    (check_batch : Bool)
    (ht15 : ticks % 16 = 15)
    (htimer : has_timer ≠ 0)
    (hpos : 0 < mdl)
    (hdue : mdl ≤ now_us) :
    tickNeedsSched ticks batch wid persistent caller_done has_timer mdl now_us
                   has_io io_armed io_sleeping io_nowait global_pending check_batch = true := by
  unfold tickNeedsSched
  simp [ht15, htimer, hpos, hdue]

theorem uncovered_io_forces_tick_gate
    (ticks batch wid persistent caller_done has_timer mdl now_us has_io
     io_armed io_sleeping io_nowait global_pending : Nat)
    (check_batch : Bool)
    (ht63 : ticks % 64 = 63)
    (hio : has_io ≠ 0)
    (harm : 0 < io_armed)
    (hslp : io_sleeping = 0)
    (hnw : io_nowait = 0) :
    tickNeedsSched ticks batch wid persistent caller_done has_timer mdl now_us
                   has_io io_armed io_sleeping io_nowait global_pending check_batch = true := by
  unfold tickNeedsSched
  simp [ht63, hio, harm, hslp, hnw]

theorem tick_gate_zero_graft_when_quiescent
    (ticks wid has_timer mdl now_us has_io : Nat)
    (hfuture : mdl = 0 ∨ now_us < mdl)
    (hnot63 : ticks % 64 ≠ 63) :
    tickNeedsSched ticks 0 wid 0 0 has_timer mdl now_us
                   has_io 0 0 0 0 true = false := by
  unfold tickNeedsSched
  rcases hfuture with rfl | hlt
  · simp [hnot63]
  · have hnd : ¬ (mdl ≤ now_us) := by omega
    simp [hnot63, hnd]

theorem earliest_wait_zero_when_due (mdl now_us max_us : Nat)
    (hpos : 0 < mdl) (hdue : mdl ≤ now_us) :
    earliestWaitUs mdl now_us max_us = 0 := by
  unfold earliestWaitUs
  have hne : mdl ≠ 0 := by omega
  simp [hne, hdue]

theorem earliest_wait_never_exceeds_max (mdl now_us max_us : Nat) (hmax : 25 ≤ max_us) :
    earliestWaitUs mdl now_us max_us ≤ max_us := by
  unfold earliestWaitUs
  by_cases h0 : mdl = 0
  · simp [h0]
  · by_cases hdue : mdl ≤ now_us
    · simp [h0, hdue]
    · simp [h0, hdue]
      by_cases hge : max_us ≤ mdl - now_us
      · simp [hge]
      · simp [hge]
        by_cases hlt : mdl - now_us < 25
        · simp [hlt, hmax]
        · simp [hlt]; omega

theorem zero_graft_sleep_requires_safe_precheck
    (stack_ok pool_ok next_ok lock_ok gate_slow : Bool)
    (h : sleepInlineEligible stack_ok pool_ok next_ok lock_ok gate_slow = true) :
    stack_ok = true ∧ pool_ok = true ∧ next_ok = true ∧ lock_ok = true ∧ gate_slow = false := by
  unfold sleepInlineEligible at h
  cases stack_ok <;> cases pool_ok <;> cases next_ok <;> cases lock_ok <;> cases gate_slow <;> simp at h ⊢

end FiberTimerMinTickGate
