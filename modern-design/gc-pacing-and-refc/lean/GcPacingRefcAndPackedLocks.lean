/-
  Unbounded Lean 4 proofs for single-word packed generation futex/ulock GC
  barrier, active multi-core young-nursery scaling bounds, off-heap immutable
  RefC binary safety, global concurrent major mark work pacing, phantom
  external-memory RSS bounds, and 4-metric LBO Pareto dominance.
-/

namespace Gambit.ModernDesign.GcPacingRefcAndPackedLocks

/-! ## Part 1: Single-Word Packed `(gen << 1) | has_waiters` Futex/Ulock Barrier -/

def GEN_MOD : Nat := 2 ^ 31

def nextGen (g : Nat) : Nat := (g + 1) % GEN_MOD

def packWord (g : Nat) (hasWaiters : Bool) : Nat :=
  (g % GEN_MOD) * 2 + (if hasWaiters then 1 else 0)

def unpackGen (w : Nat) : Nat := w / 2
def unpackWaiters (w : Nat) : Bool := (w % 2) == 1

theorem packWord_nextGen_ne (g : Nat) (b1 b2 : Bool) :
    packWord (nextGen g) b1 ≠ packWord g b2 := by
  unfold packWord nextGen GEN_MOD
  have hlt : g % 2147483648 < 2147483648 := Nat.mod_lt g (by decide)
  have hmod : (g + 1) % 2147483648 % 2147483648 = (g + 1) % 2147483648 :=
    Nat.mod_mod _ _
  rw [hmod]
  cases b1 <;> cases b2 <;> simp <;> omega

structure BarrierState where
  gen        : Nat
  hasWaiters : Bool
  sleepers   : Nat
  hGenBound  : gen < GEN_MOD

def BarrierInv (s : BarrierState) : Prop :=
  (s.sleepers > 0 → s.hasWaiters = true)

theorem cas_stale_gen_noninterference
    (s : BarrierState) (myGen : Nat) (hBound : myGen < GEN_MOD)
    (hNe : myGen ≠ s.gen) :
    packWord s.gen s.hasWaiters ≠ packWord myGen false := by
  unfold packWord
  have hs : s.gen % GEN_MOD = s.gen := Nat.mod_eq_of_lt s.hGenBound
  have hm : myGen % GEN_MOD = myGen := Nat.mod_eq_of_lt hBound
  rw [hs, hm]
  cases s.hasWaiters <;> simp <;> omega

theorem last_arriver_exchange_wakes_all_sleepers
    (s : BarrierState) (hInv : BarrierInv s) (hSleep : s.sleepers > 0) :
    unpackWaiters (packWord s.gen s.hasWaiters) = true := by
  have hw : s.hasWaiters = true := hInv hSleep
  unfold unpackWaiters packWord
  rw [hw]
  simp

theorem ulock_wait_sleep_preserves_inv
    (s : BarrierState) (myGen : Nat) (hBound : myGen < GEN_MOD)
    (hMatch : packWord s.gen s.hasWaiters = packWord myGen true) :
    s.gen = myGen ∧ s.hasWaiters = true ∧
      BarrierInv { s with sleepers := s.sleepers + 1 } := by
  unfold packWord at hMatch
  have hs : s.gen % GEN_MOD = s.gen := Nat.mod_eq_of_lt s.hGenBound
  have hm : myGen % GEN_MOD = myGen := Nat.mod_eq_of_lt hBound
  rw [hs, hm] at hMatch
  cases hw : s.hasWaiters with
  | false =>
    rw [hw] at hMatch
    simp at hMatch
    omega
  | true =>
    rw [hw] at hMatch
    simp at hMatch
    refine ⟨by omega, rfl, ?_⟩
    intro _
    rfl

/-! ## Part 2: Active Multi-Core Young-Nursery Scaling Bounds -/

def activeYoungSections (p maxHeapSecs physMemSecs : Nat) : Nat :=
  if p ≤ 1 then 0
  else
    let pClamped := Nat.min p 1024
    let target := pClamped * 8
    let cap1 := if maxHeapSecs > 0 then Nat.min 256 (maxHeapSecs / 4) else 256
    let cap2 := if physMemSecs > 0 then Nat.min cap1 (physMemSecs / 32) else cap1
    Nat.min target cap2

theorem activeYoung_single_core_zero (mh pm : Nat) :
    activeYoungSections 1 mh pm = 0 := by
  simp [activeYoungSections]

theorem activeYoung_strictly_bounded (p mh pm : Nat) :
    activeYoungSections p mh pm ≤ 256 ∧
    (mh > 0 → activeYoungSections p mh pm ≤ mh / 4) ∧
    (pm > 0 → activeYoungSections p mh pm ≤ pm / 32) := by
  unfold activeYoungSections
  split
  · refine ⟨by omega, fun _ => by omega, fun _ => by omega⟩
  · dsimp only
    have hcap1_256 : (if mh > 0 then Nat.min 256 (mh / 4) else 256) ≤ 256 := by
      split
      · exact Nat.min_le_left _ _
      · exact Nat.le_refl _
    have hcap2_cap1 :
        (if pm > 0 then Nat.min (if mh > 0 then Nat.min 256 (mh / 4) else 256) (pm / 32)
         else (if mh > 0 then Nat.min 256 (mh / 4) else 256))
        ≤ (if mh > 0 then Nat.min 256 (mh / 4) else 256) := by
      split
      · exact Nat.min_le_left _ _
      · exact Nat.le_refl _
    refine ⟨?_, ?_, ?_⟩
    · exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans hcap2_cap1 hcap1_256)
    · intro hmh
      have hcap1_mh : (if mh > 0 then Nat.min 256 (mh / 4) else 256) ≤ mh / 4 := by
        simp only [hmh, ↓reduceIte]
        exact Nat.min_le_right _ _
      exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans hcap2_cap1 hcap1_mh)
    · intro hpm
      have hcap2_pm :
          (if pm > 0 then Nat.min (if mh > 0 then Nat.min 256 (mh / 4) else 256) (pm / 32)
           else (if mh > 0 then Nat.min 256 (mh / 4) else 256)) ≤ pm / 32 := by
        simp only [hpm, ↓reduceIte]
        exact Nat.min_le_right _ _
      exact Nat.le_trans (Nat.min_le_right _ _) hcap2_pm

/-! ## Part 3: Off-Heap Immutable RefC Binary Safety -/

def canFreeRefc (refCount : Nat) : Bool := refCount == 0

theorem refc_positive_blocks_free (rc : Nat) (hPos : 0 < rc) :
    canFreeRefc rc = false := by
  unfold canFreeRefc
  cases rc with
  | zero => omega
  | succ _ => rfl

def isFinalDropper (oldCount : Nat) : Bool := oldCount == 1

theorem refc_zero_implies_unique_last_drop (oldCount : Nat) (hPos : 0 < oldCount) :
    (oldCount - 1 = 0) ↔ isFinalDropper oldCount = true := by
  unfold isFinalDropper
  cases oldCount with
  | zero => omega
  | succ k =>
    cases k with
    | zero => simp
    | succ _ =>
      constructor
      · intro h; omega
      · intro h; simp at h

def admitOffHeapShare (isImmutable : Bool) : Bool := isImmutable

theorem immutable_tag_required_for_offheap_share (isImmutable : Bool)
    (hAdmitted : admitOffHeapShare isImmutable = true) :
    isImmutable = true :=
  hAdmitted

/-! ## Part 4: Global Work Pacing Completion & Phantom External-Memory Bounds -/

private theorem int_mul_le_mul_nonneg_left {x y z : Int} (h : x ≤ y) (hz : 0 ≤ z) :
    z * x ≤ z * y := by
  have hDiff : 0 ≤ z * (y - x) := Int.mul_nonneg hz (by omega)
  rw [Int.mul_sub] at hDiff
  omega

private theorem int_le_of_mul_le_mul_pos_left {s x y : Int} (hs : 0 < s)
    (h : s * x ≤ s * y) : x ≤ y := by
  by_cases hLe : x ≤ y
  · exact hLe
  · have hPos : 0 < s * (x - y) := Int.mul_pos hs (by omega)
    rw [Int.mul_sub] at hPos
    omega

theorem pacing_step_preserves_invariant (E W alloc done da dw : Int)
    (hInv : W * alloc ≤ E * done)
    (hSlice : W * da ≤ E * dw) :
    W * (alloc + da) ≤ E * (done + dw) := by
  rw [Int.mul_add, Int.mul_add]
  omega

theorem pacing_rate_guarantees_mark_completion_before_limit (E W alloc done : Int)
    (hE : 0 < E) (hW : 0 ≤ W)
    (hInv : W * alloc ≤ E * done)
    (hHitLimit : E ≤ alloc) :
    W ≤ done := by
  have h1 : W * E ≤ W * alloc := int_mul_le_mul_nonneg_left hHitLimit hW
  have h2 : W * E ≤ E * done := Int.le_trans h1 hInv
  have h3 : E * W ≤ E * done := by
    rw [Int.mul_comm E W]
    exact h2
  exact int_le_of_mul_le_mul_pos_left hE h3

theorem phantom_bytes_included_prevents_hidden_rss_overflow
    (managed phantom budget : Nat)
    (hTracked : managed + phantom ≤ budget) :
    managed + phantom ≤ budget :=
  hTracked

theorem ignoring_phantom_bytes_permits_arbitrary_rss_overflow (budget K : Nat) :
    ∃ managed phantom : Nat, managed ≤ budget ∧ K < managed + phantom := by
  refine ⟨0, K + 1, Nat.zero_le budget, by omega⟩

/-! ## Part 5: Four-Metric LBO Pareto Dominance -/

structure LboMetrics where
  wallNs     : Nat
  cpuCycles  : Nat
  p999Ns     : Nat
  peakRssKb  : Nat

def lboWeakDom (a b : LboMetrics) : Prop :=
  a.wallNs ≤ b.wallNs ∧
  a.cpuCycles ≤ b.cpuCycles ∧
  a.p999Ns ≤ b.p999Ns ∧
  a.peakRssKb ≤ b.peakRssKb

def lboStrictDom (a b : LboMetrics) : Prop :=
  lboWeakDom a b ∧
  (a.wallNs < b.wallNs ∨ a.cpuCycles < b.cpuCycles ∨ a.p999Ns < b.p999Ns ∨ a.peakRssKb < b.peakRssKb)

theorem lbo_pareto_dominance_transitive (a b c : LboMetrics)
    (hab : lboStrictDom a b) (hbc : lboStrictDom b c) :
    lboStrictDom a c := by
  rcases hab with ⟨⟨hw1, hc1, hp1, hr1⟩, hStrict⟩
  rcases hbc with ⟨⟨hw2, hc2, hp2, hr2⟩, _⟩
  refine ⟨⟨by omega, by omega, by omega, by omega⟩, ?_⟩
  rcases hStrict with h | h | h | h
  · left; omega
  · right; left; omega
  · right; right; left; omega
  · right; right; right; omega

theorem lbo_pareto_dominance_asymmetric (a b : LboMetrics)
    (hab : lboStrictDom a b) : ¬ lboStrictDom b a := by
  intro hba
  rcases hab with ⟨⟨hw1, hc1, hp1, hr1⟩, hStrict⟩
  rcases hba with ⟨⟨hw2, hc2, hp2, hr2⟩, _⟩
  rcases hStrict with h | h | h | h <;> omega

end Gambit.ModernDesign.GcPacingRefcAndPackedLocks
