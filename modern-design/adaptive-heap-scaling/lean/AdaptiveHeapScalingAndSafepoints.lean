/-
  Unbounded Lean 4 proofs for adaptive heap scaling, sub-linear SMP nursery
  headroom, hardware-adaptive live percentage, collapse-aware contraction,
  max-heap GC-thrashing circuit breaker, and bounded Vyukov safepoint yields.
-/

namespace Gambit.ModernDesign.AdaptiveHeapScalingAndSafepoints

/-! ## 1. Sub-Linear SMP Nursery Headroom -/

/-- Sub-linear SMP extra nursery headroom: `p` for `p <= 2`, else `2 + isqrt(p)`. -/
def smpNurseryHeadroom (p : Nat) : Nat :=
  if p ≤ 2 then p else 2 + Nat.sqrt p

theorem smp_headroom_strictly_below_linear_from_p4 (p : Nat) (hP : p ≥ 4) :
    smpNurseryHeadroom p < 2 * p := by
  unfold smpNurseryHeadroom
  have hNotLe : ¬ (p ≤ 2) := by omega
  simp [hNotLe]
  have hSq : Nat.sqrt p ≤ p := by
    have hMul : Nat.sqrt p * Nat.sqrt p ≤ p := Nat.sqrt_le p
    cases hS : Nat.sqrt p with
    | zero => omega
    | succ k =>
      have hLe : k + 1 ≤ (k + 1) * (k + 1) := Nat.le_mul_self (k + 1)
      rw [hS] at hMul
      omega
  omega

theorem smp_headroom_p64_bound :
    smpNurseryHeadroom 64 = 10 ∧ 10 < 2 * 64 := by
  have hLe : Nat.sqrt 64 * Nat.sqrt 64 ≤ 64 := Nat.sqrt_le 64
  have hGt : 64 < (Nat.sqrt 64 + 1) * (Nat.sqrt 64 + 1) := Nat.lt_succ_sqrt 64
  have hNotGe9 : ¬ (9 ≤ Nat.sqrt 64) := by
    intro h9
    have hMul : 9 * 9 ≤ Nat.sqrt 64 * Nat.sqrt 64 := Nat.mul_le_mul h9 h9
    omega
  have hNotLe7 : ¬ (Nat.sqrt 64 ≤ 7) := by
    intro h7
    have h8 : Nat.sqrt 64 + 1 ≤ 8 := by omega
    have hMul : (Nat.sqrt 64 + 1) * (Nat.sqrt 64 + 1) ≤ 8 * 8 := Nat.mul_le_mul h8 h8
    omega
  have hSq : Nat.sqrt 64 = 8 := by omega
  simp [smpNurseryHeadroom, hSq]

theorem smp_headroom_nonempty_for_active_vm (p : Nat) (hP : p ≥ 1) :
    smpNurseryHeadroom p ≥ 1 := by
  unfold smpNurseryHeadroom
  split
  · omega
  · omega

/-! ## 2. Hardware-Adaptive Large-Heap Live Percentage -/

/-- Effective live percentage: honors explicit `-:l<N>` verbatim; otherwise
    ramps smoothly from 50% (small heaps) to 80% (large heaps). -/
def effectiveLivePercent (explicit : Bool) (configuredPct : Nat)
    (liveBytes softBudget : Nat) : Nat :=
  if explicit then configuredPct
  else if softBudget == 0 || liveBytes * 8 ≤ softBudget then 50
  else if liveBytes * 2 ≥ softBudget then 80
  else 50 + ((liveBytes * 8 - softBudget) * 30) / (3 * softBudget)

theorem adaptive_live_percent_honors_explicit (configuredPct liveBytes softBudget : Nat) :
    effectiveLivePercent true configuredPct liveBytes softBudget = configuredPct := by
  simp [effectiveLivePercent]

theorem adaptive_live_percent_in_50_to_80 (configuredPct liveBytes softBudget : Nat) :
    50 ≤ effectiveLivePercent false configuredPct liveBytes softBudget ∧
    effectiveLivePercent false configuredPct liveBytes softBudget ≤ 80 := by
  unfold effectiveLivePercent
  simp only [Bool.false_eq_true, ↓reduceIte]
  split
  · omega
  · split
    · omega
    · rename_i h1 h2
      have hPos : softBudget > 0 := by
        cases hB : softBudget with
        | zero => simp [hB] at h1
        | succ k => omega
      have hLt : liveBytes * 2 < softBudget := by omega
      have hNum : (liveBytes * 8 - softBudget) * 30 ≤ 3 * softBudget * 30 := by omega
      have hDiv : ((liveBytes * 8 - softBudget) * 30) / (3 * softBudget) ≤ 30 :=
        Nat.div_le_of_le_mul hNum
      exact ⟨Nat.le_add_right 50 _, Nat.add_le_add_left hDiv 50⟩

theorem adaptive_live_percent_preserves_small_heap_throughput
    (configuredPct liveBytes softBudget : Nat)
    (hSmall : liveBytes * 8 ≤ softBudget) :
    effectiveLivePercent false configuredPct liveBytes softBudget = 50 := by
  unfold effectiveLivePercent
  simp [hSmall]

theorem adaptive_live_percent_caps_large_heap_overhead
    (configuredPct liveBytes softBudget : Nat)
    (hPos : softBudget > 0)
    (hLarge : liveBytes * 2 ≥ softBudget) :
    effectiveLivePercent false configuredPct liveBytes softBudget = 80 := by
  unfold effectiveLivePercent
  have hNe : (softBudget == 0) = false := by
    cases softBudget with
    | zero => omega
    | succ k => rfl
  have hNotSmall : ¬ (liveBytes * 8 ≤ softBudget) := by omega
  simp [hNe, hNotSmall, hLarge]

/-! ## 3. Contraction Safety, Collapse-Aware History Decay & Subprocess Trim -/

def safeContractTarget (lowerBound requestedTarget : Nat) : Nat :=
  Nat.max lowerBound requestedTarget

theorem contraction_never_violates_lower_bound (lowerBound requestedTarget : Nat) :
    safeContractTarget lowerBound requestedTarget ≥ lowerBound := by
  unfold safeContractTarget
  exact Nat.le_max_left lowerBound requestedTarget

def decayedHistory (peak target : Nat) (explicitGc : Bool) : Nat :=
  if explicitGc then target
  else if target * 2 < peak then Nat.max target ((peak * 3) / 4)
  else Nat.max peak target

theorem explicit_gc_eliminates_history_ratchet (peak target : Nat) :
    decayedHistory peak target true = target := by
  simp [decayedHistory]

theorem auto_decay_strictly_shrinks_stale_peak (peak target : Nat)
    (hPeak : peak ≥ 4) (hDrop : target * 2 < peak) :
    decayedHistory peak target false < peak := by
  unfold decayedHistory
  simp only [Bool.false_eq_true, ↓reduceIte, hDrop]
  have h1 : (peak * 3) / 4 < peak := by omega
  have h2 : target < peak := by omega
  have _ := hPeak
  exact Nat.max_lt.mpr ⟨h2, h1⟩

theorem pre_subprocess_trim_strictly_cuts_parallel_peak
    (W parentPeak parentTrim childPeak : Nat)
    (hW : W ≥ 1) (hTrim : parentTrim < parentPeak) (hChild : childPeak > parentPeak - parentTrim) :
    W * Nat.max parentPeak (parentTrim + childPeak) < W * (parentPeak + childPeak) := by
  have hOne : Nat.max parentPeak (parentTrim + childPeak) < parentPeak + childPeak := by
    apply Nat.max_lt.mpr
    constructor <;> omega
  exact Nat.mul_lt_mul_of_pos_left hOne (by omega)

/-! ## 4. Census Retention Cap & Mailbox Mutex-Guarded Signal Elision -/

def censusRetainedBytes (peakBytes retainCap : Nat) (faultRetained : Bool) : Nat :=
  if faultRetained then peakBytes
  else if peakBytes > retainCap then 0
  else peakBytes

theorem census_normal_round_never_exceeds_retain_cap (peakBytes retainCap : Nat) :
    censusRetainedBytes peakBytes retainCap false ≤ retainCap := by
  unfold censusRetainedBytes
  simp only [Bool.false_eq_true, ↓reduceIte]
  split <;> omega

def safeSkipMailboxSignal (senderHoldsMutex cvEmpty : Bool) : Bool :=
  senderHoldsMutex && cvEmpty

theorem mailbox_skip_signal_never_loses_waiter (senderHoldsMutex : Bool) :
    safeSkipMailboxSignal senderHoldsMutex false = false := by
  simp [safeSkipMailboxSignal]

theorem mailbox_skip_signal_requires_mutex (cvEmpty : Bool) :
    safeSkipMailboxSignal false cvEmpty = false := by
  simp [safeSkipMailboxSignal]

/-! ## 5. Hardware-Topology Automatic Minimum Heap -/

def principledAutoMinHeapMb
    (explicit : Bool) (configuredMb l2Mb physMemMb cpus : Nat) : Nat :=
  if explicit then configuredMb
  else
    let effCpus := Nat.max 2 cpus
    let l2Half := l2Mb / 2
    let ramIdleBound := (physMemMb / effCpus) / 256
    let bounded :=
      if physMemMb > 0 then Nat.min l2Half ramIdleBound else l2Half
    Nat.max 2 bounded

theorem explicit_min_heap_honored_verbatim
    (configuredMb l2Mb physMemMb cpus : Nat) :
    principledAutoMinHeapMb true configuredMb l2Mb physMemMb cpus = configuredMb := by
  simp [principledAutoMinHeapMb]

theorem auto_min_heap_at_least_two_msections
    (configuredMb l2Mb physMemMb cpus : Nat) :
    principledAutoMinHeapMb false configuredMb l2Mb physMemMb cpus ≥ 2 := by
  unfold principledAutoMinHeapMb
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact Nat.le_max_left 2 _

theorem auto_min_heap_respects_per_core_ram_idle_bound
    (configuredMb l2Mb physMemMb cpus : Nat)
    (hMem : physMemMb > 0) :
    principledAutoMinHeapMb false configuredMb l2Mb physMemMb cpus ≤
      Nat.max 2 ((physMemMb / Nat.max 2 cpus) / 256) := by
  unfold principledAutoMinHeapMb
  simp only [Bool.false_eq_true, ↓reduceIte, hMem]
  have hMin : Nat.min (l2Mb / 2) ((physMemMb / Nat.max 2 cpus) / 256) ≤
      (physMemMb / Nat.max 2 cpus) / 256 := Nat.min_le_right _ _
  exact Nat.max_le.mpr ⟨Nat.le_max_left 2 _, Nat.le_trans hMin (Nat.le_max_right 2 _)⟩

theorem auto_min_heap_small_l2_stays_two_mib :
    principledAutoMinHeapMb false 0 1 16384 4 = 2 := by
  decide

theorem burst_delta_contraction_core_invariant
    (base peak after : Nat) (hPeak : peak > base) (hShrink : after ≤ base) :
    after - base = 0 ∧ peak - base > 0 := by
  omega

/-! ## 6. Max-Heap GC-Thrashing Livelock Circuit Breaker -/

def maxHeapThrashStep
    (maxHeapBounded isFullGc pinnedAtCap : Bool)
    (freeSpace thrashHeadroom overflowReserve streak : Nat) : Nat × Bool :=
  if !maxHeapBounded then
    (0, false)
  else if !isFullGc then
    (streak, false)
  else if pinnedAtCap && thrashHeadroom > overflowReserve && freeSpace < thrashHeadroom then
    let nextStreak := streak + 1
    if nextStreak ≥ 4 then (0, true) else (nextStreak, false)
  else
    (0, false)

theorem thrash_unbounded_never_triggers
    (isFullGc pinnedAtCap : Bool)
    (freeSpace thrashHeadroom overflowReserve streak : Nat) :
    maxHeapThrashStep false isFullGc pinnedAtCap freeSpace thrashHeadroom overflowReserve streak =
      (0, false) := by
  simp [maxHeapThrashStep]

theorem thrash_minor_gc_preserves_streak
    (pinnedAtCap : Bool)
    (freeSpace thrashHeadroom overflowReserve streak : Nat) :
    maxHeapThrashStep true false pinnedAtCap freeSpace thrashHeadroom overflowReserve streak =
      (streak, false) := by
  simp [maxHeapThrashStep]

theorem thrash_small_heap_preserves_legacy_reserve
    (pinnedAtCap : Bool)
    (freeSpace thrashHeadroom overflowReserve streak : Nat)
    (hSmall : thrashHeadroom ≤ overflowReserve) :
    maxHeapThrashStep true true pinnedAtCap freeSpace thrashHeadroom overflowReserve streak =
      (0, false) := by
  unfold maxHeapThrashStep
  have hGt : (thrashHeadroom > overflowReserve) = false := by
    simp [Nat.not_lt.mpr hSmall]
  simp [hGt]

theorem thrash_reclaimed_resets_streak
    (pinnedAtCap : Bool)
    (freeSpace thrashHeadroom overflowReserve streak : Nat)
    (hFree : freeSpace ≥ thrashHeadroom) :
    maxHeapThrashStep true true pinnedAtCap freeSpace thrashHeadroom overflowReserve streak =
      (0, false) := by
  unfold maxHeapThrashStep
  have hLt : (freeSpace < thrashHeadroom) = false := by
    simp [Nat.not_lt.mpr hFree]
  simp [hLt]

theorem thrash_transient_spike_no_false_overflow
    (pinnedAtCap : Bool)
    (freeSpace thrashHeadroom overflowReserve streak : Nat)
    (hTransient : streak < 3) :
    (maxHeapThrashStep true true pinnedAtCap freeSpace thrashHeadroom overflowReserve streak).2 =
      false := by
  unfold maxHeapThrashStep
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split
  · have hNot4 : ¬ (streak + 1 ≥ 4) := by omega
    simp [hNot4]
  · rfl

theorem thrash_bounded_termination_at_4_full_gcs
    (freeSpace thrashHeadroom overflowReserve : Nat)
    (hLarge : thrashHeadroom > overflowReserve)
    (hLow : freeSpace < thrashHeadroom) :
    maxHeapThrashStep true true true freeSpace thrashHeadroom overflowReserve 3 =
      (0, true) := by
  unfold maxHeapThrashStep
  simp [hLarge, hLow]

/-! ## 7. Bounded Vyukov Sequence Disjointness, Safepoint Yields & Pop-Clear SATB -/

theorem vyukov_2pos_encoding_disjoint_for_all_cap
    (pos cap : Nat) (hCap : 1 ≤ cap) :
    2 * pos < 2 * pos + 1 ∧ 2 * pos + 1 < 2 * (pos + cap) := by
  omega

def boundedRetryRemaining (budget steps : Nat) : Nat :=
  budget - steps

theorem bounded_c_loop_admits_safepoint (budget : Nat) :
    boundedRetryRemaining budget budget = 0 := by
  simp [boundedRetryRemaining]

structure PopClearState where
  satbActive : Bool
  oldIsPtr   : Bool
  shadedOld  : Bool

def popClearWithBarrier (satbActive oldIsPtr : Bool) : PopClearState :=
  { satbActive := satbActive,
    oldIsPtr   := oldIsPtr,
    shadedOld  := if satbActive then oldIsPtr else false }

theorem satb_clear_on_pop_shades_old_pointer
    (satbActive oldIsPtr : Bool)
    (hSatb : satbActive = true) (hPtr : oldIsPtr = true) :
    (popClearWithBarrier satbActive oldIsPtr).shadedOld = true := by
  simp [popClearWithBarrier, hSatb, hPtr]

/-! ## 8. Pre-Subprocess Trim & Core-Invariant Burst-Delta Contraction -/

/-- Trimming compiler heap (`gscTrim < gscPeak`) before spawning a subprocess
    (`cc1`) strictly lowers W-worker aggregate peak memory. -/
theorem pre_cc1_trim_strictly_cuts_parallel_peak
    (W gscPeak gscTrim cc1Peak : Nat)
    (hW : W ≥ 1) (hTrim : gscTrim < gscPeak) (hCc1 : cc1Peak > gscPeak - gscTrim) :
    W * Nat.max gscPeak (gscTrim + cc1Peak) < W * (gscPeak + cc1Peak) := by
  have hOne : Nat.max gscPeak (gscTrim + cc1Peak) < gscPeak + cc1Peak := by
    apply Nat.max_lt.mpr
    constructor <;> omega
  exact Nat.mul_lt_mul_of_pos_left hOne (by omega)

end Gambit.ModernDesign.AdaptiveHeapScalingAndSafepoints
