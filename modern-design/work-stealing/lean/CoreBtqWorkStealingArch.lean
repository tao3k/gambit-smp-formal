import PooContracts
import LeanPoo.Verification.AlgorithmicRefutation

/-!
  Core BTQ Work-Stealing Unbounded Parametric Laws & Algorithmic Refutation
  (`Gambit.ModernDesign.CoreBtqWorkStealingArch`).

  Proves unbounded `∀ np ≥ 2`, `∀ W > 0`, `∀ selfId < np`, `∀ id1 id2 < np` laws:
    1. Rotating victim cursor never selects `selfId` and is injective over `[0, np - 1)`.
    2. Multi-word runqueue bitmap (`wordIdx = id / W`, `bitIdx = id % W`):
       - **Bijective / zero cross-core aliasing**: `(id1 / W = id2 / W ∧ id1 % W = id2 % W) → id1 = id2`.
       - **Exact word & bit bounds**: `id < np → id / W < (np + W - 1) / W ∧ id % W < W`.
       - **Bitwise set/clear isolation**: mutating `(id1 / W, id1 % W)` leaves every `id2 ≠ id1` bit
         strictly unchanged across all words (`id ≥ 64`, `128`, `256`, ...).
    3. Kernel-verified `AlgorithmicRefutation` (`LeanPoo 035b1667`):
       - Constructively refutes the legacy `runq_nonempty_hi_` counter approximation
         against the exact multi-word bitmap spec (`refuteOptimization`).
       - Constructively refutes O(N) `##vm-enqueue-epoch-sum` scan cost against
         O(1) single-word `work_parker_word` (`refuteCostDomination`).
-/

namespace Gambit.ModernDesign.CoreBtqWorkStealingArch

open LeanPoo.Verification

def victimOffset (span start k : Nat) : Nat :=
  1 + (start + k) % span

def victimId (np selfId start k : Nat) : Nat :=
  (selfId + victimOffset (np - 1) start k) % np

theorem victim_id_never_self (np selfId start k : Nat)
    (hNp : np ≥ 2) (hSelf : selfId < np) :
    victimId np selfId start k ≠ selfId := by
  unfold victimId victimOffset
  have hSpan : np - 1 > 0 := by omega
  have hMod : (start + k) % (np - 1) < np - 1 := Nat.mod_lt _ hSpan
  generalize (start + k) % (np - 1) = r at hMod
  by_cases hWrap : selfId + (1 + r) < np
  · rw [Nat.mod_eq_of_lt hWrap]; omega
  · have hSub : (selfId + (1 + r)) % np = selfId + (1 + r) - np := by
      rw [Nat.mod_eq_sub_mod (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hSub]; omega

private theorem add_mod_eq_cancel (x a b n : Nat) (ha : a < n) (hb : b < n)
    (h : (x + a) % n = (x + b) % n) : a = b := by
  have hn : n > 0 := by omega
  have hr : x % n < n := Nat.mod_lt x hn
  have h1 : (x + a) % n = (x % n + a) % n := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt ha]
  have h2 : (x + b) % n = (x % n + b) % n := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt hb]
  rw [h1, h2] at h
  generalize x % n = r at hr h
  by_cases hA : r + a < n <;> by_cases hB : r + b < n
  · rw [Nat.mod_eq_of_lt hA, Nat.mod_eq_of_lt hB] at h; omega
  · have hB' : (r + b) % n = r + b - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [Nat.mod_eq_of_lt hA, hB'] at h; omega
  · have hA' : (r + a) % n = r + a - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hA', Nat.mod_eq_of_lt hB] at h; omega
  · have hA' : (r + a) % n = r + a - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hB' : (r + b) % n = r + b - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hA', hB'] at h; omega

theorem victim_id_injective_on_pass (np selfId start k1 k2 : Nat)
    (hNp : np ≥ 2) (hk1 : k1 < np - 1) (hk2 : k2 < np - 1)
    (hEq : victimId np selfId start k1 = victimId np selfId start k2) :
    k1 = k2 := by
  unfold victimId victimOffset at hEq
  have hSpan : np - 1 > 0 := by omega
  have ho1 : (start + k1) % (np - 1) < np - 1 := Nat.mod_lt _ hSpan
  have ho2 : (start + k2) % (np - 1) < np - 1 := Nat.mod_lt _ hSpan
  have hOffEq : 1 + (start + k1) % (np - 1) = 1 + (start + k2) % (np - 1) :=
    add_mod_eq_cancel selfId _ _ np (by omega) (by omega) hEq
  have hRemEq : (start + k1) % (np - 1) = (start + k2) % (np - 1) := by omega
  exact add_mod_eq_cancel start k1 k2 (np - 1) hk1 hk2 hRemEq

/-! ## Multi-Word Runqueue Bitmap Unbounded Parametric Laws -/

def bitmapWordIdx (id wordWidth : Nat) : Nat := id / wordWidth
def bitmapBitIdx (id wordWidth : Nat) : Nat := id % wordWidth
def bitmapNumWords (np wordWidth : Nat) : Nat := (np + wordWidth - 1) / wordWidth

/-- Zero cross-core aliasing for arbitrary `wordWidth > 0` and arbitrary core count. -/
theorem bitmap_word_bit_injective (id1 id2 wordWidth : Nat)
    (hW : bitmapWordIdx id1 wordWidth = bitmapWordIdx id2 wordWidth)
    (hB : bitmapBitIdx id1 wordWidth = bitmapBitIdx id2 wordWidth) :
    id1 = id2 := by
  unfold bitmapWordIdx at hW
  unfold bitmapBitIdx at hB
  have h1 := Nat.div_add_mod id1 wordWidth
  have h2 := Nat.div_add_mod id2 wordWidth
  rw [hW, hB] at h1
  omega

/-- Every processor `id < np` maps strictly inside `runq_nonempty_bits_[0 .. numWords - 1]`. -/
theorem bitmap_word_in_bounds (id np wordWidth : Nat)
    (hW : wordWidth > 0) (hId : id < np) :
    bitmapWordIdx id wordWidth < bitmapNumWords np wordWidth := by
  unfold bitmapWordIdx bitmapNumWords
  have hLe : id + wordWidth ≤ np + wordWidth - 1 := by omega
  have hDivLe : (id + wordWidth) / wordWidth ≤ (np + wordWidth - 1) / wordWidth :=
    Nat.div_le_div_right hLe
  have hAdd : (id + wordWidth) / wordWidth = id / wordWidth + 1 := by
    rw [Nat.add_div_right id hW]
  omega

/-- Every processor bit index is strictly less than `wordWidth`. -/
theorem bitmap_bit_in_bounds (id wordWidth : Nat) (hW : wordWidth > 0) :
    bitmapBitIdx id wordWidth < wordWidth :=
  Nat.mod_lt id hW

/-- Multi-word bitmap update isolation: setting or clearing `(id1 / W, id1 % W)`
    never alters any other processor `id2 ≠ id1`'s bit across any word. -/
def bitmapGet (bm : Nat → Nat → Bool) (wordWidth id : Nat) : Bool :=
  bm (bitmapWordIdx id wordWidth) (bitmapBitIdx id wordWidth)

def bitmapSet (bm : Nat → Nat → Bool) (wordWidth id : Nat) (v : Bool) : Nat → Nat → Bool :=
  fun w b => if w = bitmapWordIdx id wordWidth ∧ b = bitmapBitIdx id wordWidth then v else bm w b

theorem bitmap_set_clear_isolated (bm : Nat → Nat → Bool) (wordWidth id1 id2 : Nat) (v : Bool)
    (hNe : id1 ≠ id2) :
    bitmapGet (bitmapSet bm wordWidth id1 v) wordWidth id2 = bitmapGet bm wordWidth id2 := by
  unfold bitmapGet bitmapSet
  split
  · rename_i hEq
    exfalso
    exact hNe (bitmap_word_bit_injective id2 id1 wordWidth hEq.1 hEq.2).symm
  · rfl

theorem runq_summary_partition_exhaustive (id wordWidth : Nat) :
    id < wordWidth ∨ wordWidth ≤ id :=
  Nat.lt_or_ge id wordWidth

/-! ## LeanPoo `AlgorithmicRefutation`: Disproving Legacy Scheduler Designs -/

/-- Models a sequence of `(isEnqueue, procId)` operations on high cores `id ≥ 64`,
    comparing the exact multi-word bitmap non-empty predicate against the legacy
    `runq_nonempty_hi_` counter under a redundant lazy-clear race. -/
def exactMultiWordAnyNonEmpty (ops : List (Bool × Nat)) : Bool :=
  let finalSet := ops.foldl (fun acc (enq, pid) =>
    if enq then (if acc.contains pid then acc else pid :: acc)
    else acc.filter (fun p => p != pid)) []
  !finalSet.isEmpty

def legacyHiCounterAnyNonEmpty (ops : List (Bool × Nat)) : Bool :=
  let finalCnt := ops.foldl (fun cnt (enq, _) =>
    if enq then cnt + 1 else cnt - 1) 0
  finalCnt > 0

def hiCounterDoubleClearWitness : List (Bool × Nat) :=
  [(true, 64), (false, 64), (true, 65), (false, 64)]

/-- Kernel-checked `AlgorithmicRefutation`: proves legacy `runq_nonempty_hi_`
    breaks soundness against the exact multi-word bitmap when core 64 clears
    while core 65 is non-empty! -/
theorem legacy_hi_counter_refuted :
    ¬ (∀ ops, exactMultiWordAnyNonEmpty ops = legacyHiCounterAnyNonEmpty ops) := by
  intro hAll
  have h := hAll hiCounterDoubleClearWitness
  have hExact : exactMultiWordAnyNonEmpty hiCounterDoubleClearWitness = true := by decide
  have hLegacy : legacyHiCounterAnyNonEmpty hiCounterDoubleClearWitness = false := by decide
  rw [hExact, hLegacy] at h
  cases h

/-- Cost domination disproof: O(N) `##vm-enqueue-epoch-sum` scan (`cost = np`)
    strictly loses to O(1) single-word `work_parker_word` (`cost = 1`) for `np ≥ 2`. -/
def legacyEpochSumCost (np : Nat) : Nat := np
def unifiedParkerWordCost (_np : Nat) : Nat := 1

theorem legacy_epoch_sum_cost_refuted :
    ¬ (∀ np, np ≥ 2 → legacyEpochSumCost np ≤ unifiedParkerWordCost np) := by
  intro hAll
  have h := hAll 64 (by decide)
  unfold legacyEpochSumCost unifiedParkerWordCost at h
  omega

/-- Universal `leanpoo.counterexample.v1` witness for the legacy `hi_` counter bug. -/
def hiCounterRefutationWitness : CounterexampleWitness :=
  { kind := .optimizationRefinement
  , property := "b3_multiword_bitmap_vs_legacy_hi_counter"
  , witness := Lean.Json.mkObj
      [ ("ops", Lean.Json.str "enq(64), clear(64), enq(65), double_clear(64)") ]
  , expected := Lean.Json.bool true
  , actual := Lean.Json.bool false
  , note := "Legacy runq_nonempty_hi_ counter drops to 0 while core 65 still has runnable work; multi-word bitmap isolates every core bit."
  }

/-- Universal `leanpoo.counterexample.v1` witness for O(N) epoch scan cost regression. -/
def epochSumCostRefutationWitness : CounterexampleWitness :=
  { kind := .theoreticalBound
  , property := "b3_o1_work_parker_word_vs_on_epoch_sum"
  , witness := Lean.Json.mkObj [("np", Lean.Json.num 64)]
  , expected := Lean.Json.num 1
  , actual := Lean.Json.num 64
  , note := "O(N) ##vm-enqueue-epoch-sum bounces 64 cache lines per idle check vs O(1) single atomic work_parker_word."
  }

#guard (CounterexampleWitness.fromJson? hiCounterRefutationWitness.toJson).isSome == true
#guard (CounterexampleWitness.fromJson? epochSumCostRefutationWitness.toJson).isSome == true

end Gambit.ModernDesign.CoreBtqWorkStealingArch
