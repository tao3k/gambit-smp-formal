/-
  protocol (runtime / runtime):
  Machine-Checked Theorems for Unified Elastic Cluster-0 I/O Wakeup &
  Two-Tier (Cluster-1 + E-Core) Steal-Abstention Discipline.
-/

namespace FiberElasticClusterIo

inductive WakeDecision where
  | none
  | wakeP
  | wakeE
  deriving DecidableEq

/-- Unified elastic wakeup rule for live I/O (`ioArmed = true`) vs non-I/O (`ioArmed = false`). -/
def elasticWake (ioArmed : Bool) (halfP activeP backlog parkedP parkedE : Nat) : WakeDecision :=
  if backlog == 0 then .none
  else if !ioArmed then
    if parkedP > 0 then .wakeP else if parkedE > 0 then .wakeE else .none
  else if backlog < 8 ∧ activeP ≥ halfP then
    .none
  else if parkedP > 0 then
    .wakeP
  else if (activeP == 0 ∨ backlog ≥ 16) ∧ parkedE > 0 then
    .wakeE
  else
    .none

/-- Two-tier steal-abstention predicate: returns `(skip, wakeTargetTier)`. -/
def stealSkip (ioArmed : Bool) (wid halfP effPc avail activeP activeC0 parkedP parkedC0 : Nat) : Bool × Bool :=
  if !ioArmed then (false, false)
  else if wid ≥ effPc then
    if avail ≥ 16 then (false, false)
    else if parkedP > 0 then (true, true)
    else (decide (activeP > 0), false)
  else if wid ≥ halfP then
    if avail ≥ 6 then (false, false)
    else if parkedC0 > 0 then (true, true)
    else (decide (activeC0 > 0), false)
  else
    (false, false)

theorem non_io_never_abstains (wid halfP effPc avail activeP activeC0 parkedP parkedC0 : Nat) :
    stealSkip false wid halfP effPc avail activeP activeC0 parkedP parkedC0 = (false, false) := rfl

theorem non_io_wakes_ecore_when_p_busy (halfP activeP backlog parkedE : Nat)
    (hb : backlog > 0) (he : parkedE > 0) :
    elasticWake false halfP activeP backlog 0 parkedE = .wakeE := by
  unfold elasticWake
  have hb0 : (backlog == 0) = false := by
    cases backlog with
    | zero => omega
    | succ _ => rfl
  simp [hb0, he]

theorem live_io_small_backlog_caps_at_cluster0 (halfP activeP backlog parkedP parkedE : Nat)
    (hb_pos : backlog > 0) (hb_lt : backlog < 8) (h_act : activeP ≥ halfP) :
    elasticWake true halfP activeP backlog parkedP parkedE = .none := by
  unfold elasticWake
  have hb0 : (backlog == 0) = false := by
    cases backlog with
    | zero => omega
    | succ _ => rfl
  simp [hb0, hb_lt, h_act]

theorem live_io_underfilled_cluster0_wakes_p (halfP activeP backlog parkedP parkedE : Nat)
    (hb_pos : backlog > 0) (h_under : activeP < halfP) (hp : parkedP > 0) :
    elasticWake true halfP activeP backlog parkedP parkedE = .wakeP := by
  unfold elasticWake
  have hb0 : (backlog == 0) = false := by
    cases backlog with
    | zero => omega
    | succ _ => rfl
  have hnot : ¬ (backlog < 8 ∧ activeP ≥ halfP) := by omega
  simp [hb0, hnot, hp]

theorem live_io_burst_wakes_cluster1 (halfP activeP backlog parkedP parkedE : Nat)
    (hb_ge : backlog ≥ 8) (hp : parkedP > 0) :
    elasticWake true halfP activeP backlog parkedP parkedE = .wakeP := by
  unfold elasticWake
  have hb0 : (backlog == 0) = false := by
    cases backlog with
    | zero => omega
    | succ _ => rfl
  have hnot : ¬ (backlog < 8 ∧ activeP ≥ halfP) := by omega
  simp [hb0, hnot, hp]

theorem live_io_medium_backlog_never_wakes_ecore (halfP activeP backlog parkedE : Nat)
    (hb_pos : backlog > 0) (hb_lt : backlog < 16) (ha : activeP > 0) :
    elasticWake true halfP activeP backlog 0 parkedE = .none := by
  unfold elasticWake
  have hb0 : (backlog == 0) = false := by
    cases backlog with
    | zero => omega
    | succ _ => rfl
  have ha0 : (activeP == 0) = false := by
    cases activeP with
    | zero => omega
    | succ _ => rfl
  have hnot16 : ¬ (backlog ≥ 16) := by omega
  by_cases h8 : backlog < 8 ∧ activeP ≥ halfP
  · simp [hb0, h8]
  · simp [hb0, h8, ha0, hnot16]

theorem live_io_zero_active_p_deadlock_free_wakes_ecore (halfP backlog parkedE : Nat)
    (hb_pos : backlog > 0) (hh : halfP > 0) (he : parkedE > 0) :
    elasticWake true halfP 0 backlog 0 parkedE = .wakeE := by
  unfold elasticWake
  have hb0 : (backlog == 0) = false := by
    cases backlog with
    | zero => omega
    | succ _ => rfl
  have hne : halfP ≠ 0 := by omega
  simp [hb0, hne, he]

theorem cluster0_never_abstains (ioArmed : Bool) (wid halfP effPc avail activeP activeC0 parkedP parkedC0 : Nat)
    (h_c0 : wid < halfP) (h_le : halfP ≤ effPc) :
    stealSkip ioArmed wid halfP effPc avail activeP activeC0 parkedP parkedC0 = (false, false) := by
  unfold stealSkip
  have h1 : ¬ (wid ≥ effPc) := by omega
  have h2 : ¬ (wid ≥ halfP) := by omega
  cases ioArmed <;> simp [h1, h2]

theorem cluster1_deadlock_free_fallback (wid halfP effPc avail activeP parkedP : Nat)
    (h_c1 : halfP ≤ wid) (h_lt : wid < effPc) :
    (stealSkip true wid halfP effPc avail activeP 0 parkedP 0).1 = false := by
  unfold stealSkip
  have h1 : ¬ (wid ≥ effPc) := by omega
  by_cases ha : avail ≥ 6
  · simp [h1, h_c1, ha]
  · simp [h1, h_c1, ha]

theorem ecore_deadlock_free_fallback (wid halfP effPc avail activeC0 parkedC0 : Nat)
    (h_e : wid ≥ effPc) :
    (stealSkip true wid halfP effPc avail 0 activeC0 0 parkedC0).1 = false := by
  unfold stealSkip
  by_cases ha : avail ≥ 16
  · simp [h_e, ha]
  · simp [h_e, ha]

/-- Whenever `stealSkip` abstains (`skip = true`), either a target-tier worker is woken
    or at least one target-tier worker is already actively running (zero starvation). -/
theorem steal_skip_guarantees_progress
    (ioArmed : Bool) (wid halfP effPc avail activeP activeC0 parkedP parkedC0 : Nat)
    (h_skip : (stealSkip ioArmed wid halfP effPc avail activeP activeC0 parkedP parkedC0).1 = true) :
    (stealSkip ioArmed wid halfP effPc avail activeP activeC0 parkedP parkedC0).2 = true
    ∨ activeP > 0 ∨ activeC0 > 0 := by
  unfold stealSkip at h_skip ⊢
  cases ioArmed
  · simp at h_skip
  · by_cases he : wid ≥ effPc
    · simp [he] at h_skip ⊢
      by_cases ha : avail ≥ 16
      · simp [ha] at h_skip
      · simp [ha] at h_skip ⊢
        by_cases hp : parkedP > 0
        · simp [hp]
        · simp [hp] at h_skip ⊢; exact Or.inl h_skip
    · simp [he] at h_skip ⊢
      by_cases hc1 : wid ≥ halfP
      · simp [hc1] at h_skip ⊢
        by_cases ha : avail ≥ 6
        · simp [ha] at h_skip
        · simp [ha] at h_skip ⊢
          by_cases hp0 : parkedC0 > 0
          · simp [hp0]
          · simp [hp0] at h_skip ⊢; exact Or.inr h_skip
      · simp [hc1] at h_skip

end FiberElasticClusterIo
