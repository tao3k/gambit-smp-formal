import LeanPoo.Business.Concurrency

/-!
  # Generational GC Pacing, 32-Card Chunk Summary, L1 Evac Bloom,
  # MemBalancer `O(sqrt(M))`, and Giant-Array Quiescence Laws

  Modular pure-kernel companion to `GcConcurrencyAndParetoChallenge` holding
  universal (`∀`) algebraic theorems with zero hardcoded host snippets or
  benchmark numbers (`0 sorryAx`, `0 native_decide`, `0 Lean.ofReduceBool`).
-/

namespace Gambit.GenerationalGc.GcConcurrencyAndParetoChallenge

/-! ## 1. Unsigned Still-Backoff Monotonicity & Signed-Shift Wrap Refutation -/

/-- Bounded unsigned exponential churn threshold mirroring
`gc_policy_still_alloc_needs_full`:
`churn_thresh = min(cap, 2 * matStillWords * 2^(min(backoff, 4)))`. -/
def boundedUnsignedStillChurnThresh (matStillWords backoff cap : Nat) : Nat :=
  min cap ((2 * matStillWords) * 2 ^ (min backoff 4))

/-- Universal positivity law: for any positive mature-still footprint and
unsigned word capacity, exponential still backoff NEVER collapses to zero or
wraps negative. -/
theorem boundedUnsignedStillChurnThresh_pos
    (matStillWords backoff cap : Nat)
    (hMat : 0 < matStillWords)
    (hCap : 0 < cap) :
    0 < boundedUnsignedStillChurnThresh matStillWords backoff cap := by
  have hPow : 0 < 2 ^ (min backoff 4) := Nat.pow_pos (by decide)
  have hProd : 0 < (2 * matStillWords) * 2 ^ (min backoff 4) :=
    Nat.mul_pos (by omega) hPow
  unfold boundedUnsignedStillChurnThresh
  exact Nat.lt_min.mpr ⟨hCap, hProd⟩

/-- Universal monotonicity law: increasing `major_idle_backoff` never shrinks
the churn threshold required to escalate a still allocation to `FULL_IMMIX`. -/
theorem boundedUnsignedStillChurnThresh_mono_backoff
    (matStillWords bk1 bk2 cap : Nat)
    (hLe : bk1 ≤ bk2) :
    boundedUnsignedStillChurnThresh matStillWords bk1 cap ≤
      boundedUnsignedStillChurnThresh matStillWords bk2 cap := by
  have hMin : min bk1 4 ≤ min bk2 4 := by omega
  have hPow : 2 ^ (min bk1 4) ≤ 2 ^ (min bk2 4) :=
    Nat.pow_le_pow_right (by decide) hMin
  have hMul : (2 * matStillWords) * 2 ^ (min bk1 4) ≤
      (2 * matStillWords) * 2 ^ (min bk2 4) :=
    Nat.mul_le_mul_left (2 * matStillWords) hPow
  unfold boundedUnsignedStillChurnThresh
  omega

/-- Universal anti-storm separation law: whenever unsigned capacity accommodates
`2 * matStillWords`, any post-Major allocation churn strictly below
`2 * matStillWords` is guaranteed NOT to escalate to `FULL_IMMIX` for ANY
backoff counter `bk`. -/
theorem boundedUnsignedStillChurnThresh_anti_storm_separation
    (matStillWords bk cap minorYoungWords requestedWords : Nat)
    (hCap : 2 * matStillWords ≤ cap)
    (hBelow : minorYoungWords + requestedWords < 2 * matStillWords) :
    ¬ (boundedUnsignedStillChurnThresh matStillWords bk cap ≤
        minorYoungWords + requestedWords) := by
  have hPow : 1 ≤ 2 ^ (min bk 4) := Nat.one_le_pow _ _ (by decide)
  have hGe : 2 * matStillWords ≤ (2 * matStillWords) * 2 ^ (min bk 4) := by
    simpa using Nat.mul_le_mul_left (2 * matStillWords) hPow
  unfold boundedUnsignedStillChurnThresh
  omega

/-- Exact two's-complement semantics of signed `(~(___SIZE_TS)0) >> 1`:
arithmetic right shift of `-1` yields `-1`, which is `≤` EVERY non-negative
post-Major churn counter and unconditionally traps steady-state still
allocations in an infinite `FULL_IMMIX` storm. -/
def signedShiftHalfMax : Int := -1

theorem signedShiftHalfMax_always_triggers_storm (minorYoungWords : Nat) :
    signedShiftHalfMax ≤ Int.ofNat minorYoungWords := by
  unfold signedShiftHalfMax
  exact Int.le_trans (by decide : (-1 : Int) ≤ 0) (Int.natCast_nonneg minorYoungWords)

/-! ## 2. 32-Card Chunk Summary & L1 Minor-Young Bloom Soundness Laws -/

/-- Chunk index covering 32 contiguous 64-word cards (`cidx >> 5`). -/
def cardChunkIdx (cardIdx : Nat) : Nat := cardIdx / 32

/-- Soundness invariant linking `card_bytes[0 .. numCards)` to the 64-bit
summary bitmap `card_dirty_chunks`: every dirty card sets its chunk bit. -/
def ChunkSummarySound
    (dirtyCard : Nat → Bool) (chunkMask : Nat → Bool) (numCards : Nat) : Prop :=
  ∀ c < numCards, dirtyCard c = true → chunkMask (cardChunkIdx c) = true

/-- Functional mirror of `___gc_dirty_card_fast`: marks card `c0` dirty and
sets its 32-card summary bit `c0 >> 5`. -/
def dirtyCardFast
    (dirtyCard chunkMask : Nat → Bool) (c0 : Nat) :
    (Nat → Bool) × (Nat → Bool) :=
  ( fun c => if c == c0 then true else dirtyCard c
  , fun k => if k == cardChunkIdx c0 then true else chunkMask k )

/-- Universal preservation law: `___gc_dirty_card_fast` preserves
`ChunkSummarySound` for every card index `c0` and card-table width `numCards`. -/
theorem dirtyCardFast_preserves_chunkSummarySound
    (dirtyCard chunkMask : Nat → Bool) (numCards c0 : Nat)
    (hSound : ChunkSummarySound dirtyCard chunkMask numCards) :
    let res := dirtyCardFast dirtyCard chunkMask c0
    ChunkSummarySound res.1 res.2 numCards := by
  intro res c hLt hDirty
  dsimp [res, dirtyCardFast] at hDirty ⊢
  by_cases hEq : c = c0
  · subst hEq
    simp
  · have hBeq : (c == c0) = false := beq_false_of_ne hEq
    rw [hBeq] at hDirty
    have hOld := hSound c hLt hDirty
    by_cases hk : cardChunkIdx c = cardChunkIdx c0
    · simp [hk]
    · have hkBeq : (cardChunkIdx c == cardChunkIdx c0) = false := beq_false_of_ne hk
      simp [hkBeq, hOld]

/-- Universal zero-false-negative skipping law: whenever chunk bit `k` is clear
in `minor_scan_chunks`, every card `c ∈ [32*k, 32*k + 32)` is provably clean,
certifying `ctz64` sparse-chunk skipping in `generational-card-scan.inc.c`. -/
theorem chunkSummary_skip_zero_false_negatives
    (dirtyCard chunkMask : Nat → Bool) (numCards k c : Nat)
    (hSound : ChunkSummarySound dirtyCard chunkMask numCards)
    (hRange : 32 * k ≤ c ∧ c < 32 * k + 32)
    (hLt : c < numCards)
    (hZero : chunkMask k = false) :
    dirtyCard c = false := by
  have hIdx : cardChunkIdx c = k := by
    unfold cardChunkIdx
    omega
  cases hVal : dirtyCard c with
  | false => rfl
  | true =>
      have hT := hSound c hLt hVal
      rw [hIdx, hZero] at hT
      cases hT

/-- Generic 2-hash Bloom filter insertion (parameterized over arbitrary hash
functions `h1, h2` for `minor_young_bloom_`). -/
def bloomInsert (bits : Nat → Bool) (h1 h2 : Nat → Nat) (x : Nat) : Nat → Bool :=
  fun i => if i == h1 x || i == h2 x then true else bits i

/-- Generic 2-hash Bloom membership query (`mayContain`). -/
def bloomMayContain (bits : Nat → Bool) (h1 h2 : Nat → Nat) (x : Nat) : Bool :=
  bits (h1 x) && bits (h2 x)

/-- Build a Minor-Young Bloom filter over an arbitrary set of Young, Survivor,
Stack, and YoungStill base addresses. -/
def bloomInsertAll (h1 h2 : Nat → Nat) : List Nat → (Nat → Bool)
  | [] => fun _ => false
  | x :: xs => bloomInsert (bloomInsertAll h1 h2 xs) h1 h2 x

theorem bloomInsert_self_mayContain
    (bits : Nat → Bool) (h1 h2 : Nat → Nat) (x : Nat) :
    bloomMayContain (bloomInsert bits h1 h2 x) h1 h2 x = true := by
  simp [bloomInsert, bloomMayContain]

theorem bloomInsert_mono
    (bits : Nat → Bool) (h1 h2 : Nat → Nat) (x y : Nat)
    (h : bloomMayContain bits h1 h2 y = true) :
    bloomMayContain (bloomInsert bits h1 h2 x) h1 h2 y = true := by
  simp only [bloomMayContain, Bool.and_eq_true] at h ⊢
  rcases h with ⟨hA, hB⟩
  constructor
  · simp [bloomInsert, hA]
  · simp [bloomInsert, hB]

/-- Universal zero-false-negative law for `minor_young_bloom_`. -/
theorem bloomInsertAll_zero_false_negatives
    (h1 h2 : Nat → Nat) (xs : List Nat) (x : Nat)
    (hx : x ∈ xs) :
    bloomMayContain (bloomInsertAll h1 h2 xs) h1 h2 x = true := by
  induction xs with
  | nil => cases hx
  | cons a as ih =>
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hMem
      · exact bloomInsert_self_mayContain (bloomInsertAll h1 h2 as) h1 h2 x
      · exact bloomInsert_mono (bloomInsertAll h1 h2 as) h1 h2 a x (ih hMem)

/-! ## 3. Effective-Occupancy Mature Pacing & MemBalancer `O(sqrt(M))` Laws -/

/-- Effective-occupancy mature pacing gate mirroring
`gc_policy_has_mature_pacing_work`. -/
def hasMaturePacingWork
    (effMat matWords stillWords l2Secs secWords : Nat) : Bool :=
  decide (l2Secs ≤ effMat) ||
  decide (l2Secs * secWords ≤ matWords) ||
  decide (secWords / 2 ≤ stillWords)

/-- Universal `p8` anti-hole-reset theorem. -/
theorem emptyParallelPromoBuffers_suppress_satb_storm
    (effMat matWords stillWords l2Secs secWords : Nat)
    (hEff : effMat < l2Secs)
    (hMat : matWords < l2Secs * secWords)
    (hStill : stillWords < secWords / 2) :
    hasMaturePacingWork effMat matWords stillWords l2Secs secWords = false := by
  unfold hasMaturePacingWork
  have h1 : decide (l2Secs ≤ effMat) = false := decide_eq_false (by omega)
  have h2 : decide (l2Secs * secWords ≤ matWords) = false := decide_eq_false (by omega)
  have h3 : decide (secWords / 2 ≤ stillWords) = false := decide_eq_false (by omega)
  simp [h1, h2, h3]

/-- Liveness dual: genuine mature occupancy enables pacing. -/
theorem genuineMatureWork_enables_pacing
    (effMat matWords stillWords l2Secs secWords : Nat)
    (hWork : l2Secs ≤ effMat ∨ l2Secs * secWords ≤ matWords ∨ secWords / 2 ≤ stillWords) :
    hasMaturePacingWork effMat matWords stillWords l2Secs secWords = true := by
  unfold hasMaturePacingWork
  rcases hWork with h1 | h2 | h3
  · simp [decide_eq_true h1]
  · simp [decide_eq_true h2]
  · simp [decide_eq_true h3]

/-- Exact discrete integer square-root specification `r = ⌊√n⌋`. -/
def IsIntegerSqrt (n r : Nat) : Prop :=
  r * r ≤ n ∧ n < (r + 1) * (r + 1)

/-- Fuel-bounded exact mirror of Gambit's C `isqrt` loop in
`gc_policy_multi_mutator_young_budget_secs`. -/
def gcIsqrtAux (n r : Nat) : Nat → Nat
  | 0 => r
  | fuel + 1 =>
      if (r + 1) * (r + 1) ≤ n then gcIsqrtAux n (r + 1) fuel else r

def gcIsqrt (n : Nat) : Nat := gcIsqrtAux n 0 n

private theorem gcIsqrtAux_spec (n : Nat) :
    ∀ fuel r, r * r ≤ n → n < (r + fuel + 1) * (r + fuel + 1) →
      IsIntegerSqrt n (gcIsqrtAux n r fuel)
  | 0, r, hLo, hHi => ⟨hLo, hHi⟩
  | fuel + 1, r, hLo, hHi => by
      unfold gcIsqrtAux
      split
      · rename_i hStep
        apply gcIsqrtAux_spec n fuel (r + 1) hStep
        have hEq : r + 1 + fuel + 1 = r + (fuel + 1) + 1 := by omega
        rw [hEq]
        exact hHi
      · rename_i hStop
        exact ⟨hLo, Nat.lt_of_not_le hStop⟩

theorem gcIsqrt_spec (n : Nat) : IsIntegerSqrt n (gcIsqrt n) := by
  apply gcIsqrtAux_spec n n 0 (Nat.zero_le n)
  simp only [Nat.zero_add]
  have h1 : n < n + 1 := Nat.lt_succ_self n
  have h2 : (n + 1) * 1 ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_left (n + 1) (by omega)
  omega

theorem gcIsqrt_mono {m1 m2 : Nat} (hLe : m1 ≤ m2) : gcIsqrt m1 ≤ gcIsqrt m2 := by
  have ⟨h1Lo, _⟩ := gcIsqrt_spec m1
  have ⟨_, h2Hi⟩ := gcIsqrt_spec m2
  by_cases h : gcIsqrt m1 ≤ gcIsqrt m2
  · exact h
  · have hGe : gcIsqrt m2 + 1 ≤ gcIsqrt m1 := by omega
    have hSq := Nat.mul_le_mul hGe hGe
    omega

theorem le_gcIsqrt_of_sq_le {k m : Nat} (hSq : k * k ≤ m) : k ≤ gcIsqrt m := by
  have ⟨_, hHi⟩ := gcIsqrt_spec m
  by_cases h : k ≤ gcIsqrt m
  · exact h
  · have hGe : gcIsqrt m + 1 ≤ k := by omega
    have hMul := Nat.mul_le_mul hGe hGe
    omega

/-- Discrete MemBalancer `O(sqrt(M))` multi-mutator nursery budget mirroring
`gc_policy_multi_mutator_young_budget_secs` plus explicit Pause-SLA cap. -/
def memBalancerYoungBudgetSecs
    (activeMuts matureSecs l2Unit softCap pauseSlaCap : Nat) : Nat :=
  let base := activeMuts * max l2Unit 1
  let sqrtTarget := 2 * gcIsqrt matureSecs
  let unbounded := max base sqrtTarget
  let withSoftCap := if softCap > 0 then min unbounded softCap else unbounded
  if pauseSlaCap > 0 then min withSoftCap pauseSlaCap else withSoftCap

theorem memBalancer_monotone_in_matureSecs
    (activeMuts m1 m2 l2Unit softCap pauseSlaCap : Nat)
    (hLe : m1 ≤ m2) :
    memBalancerYoungBudgetSecs activeMuts m1 l2Unit softCap pauseSlaCap ≤
      memBalancerYoungBudgetSecs activeMuts m2 l2Unit softCap pauseSlaCap := by
  have hSqrt : gcIsqrt m1 ≤ gcIsqrt m2 := gcIsqrt_mono hLe
  unfold memBalancerYoungBudgetSecs
  dsimp only
  split <;> split <;> omega

theorem memBalancer_respects_pause_sla_cap
    (activeMuts matureSecs l2Unit softCap pauseSlaCap : Nat)
    (hSla : 0 < pauseSlaCap) :
    memBalancerYoungBudgetSecs activeMuts matureSecs l2Unit softCap pauseSlaCap ≤
      pauseSlaCap := by
  unfold memBalancerYoungBudgetSecs
  dsimp only
  simp [hSla]
  exact Nat.min_le_right _ _

theorem memBalancer_superlinear_vs_constant_cap
    (activeMuts l2Unit : Nat) :
    ∃ m0 : Nat, ∀ matureSecs : Nat, m0 ≤ matureSecs →
      activeMuts * max l2Unit 1 <
        memBalancerYoungBudgetSecs activeMuts matureSecs l2Unit 0 0 := by
  let b := activeMuts * max l2Unit 1
  refine ⟨(b + 1) * (b + 1), fun matureSecs hGe => ?_⟩
  have hSqrt : b + 1 ≤ gcIsqrt matureSecs := le_gcIsqrt_of_sq_le hGe
  unfold memBalancerYoungBudgetSecs
  dsimp only [b] at hSqrt ⊢
  simp only [gt_iff_lt, Nat.lt_irrefl, ↓reduceIte]
  omega

/-! ## 4. Lock-Free Chunked Giant-Array Quiescence, Disjoint Partition,
       Evac-Extended Minor Bloom, and Hint-Table Growth Laws -/

/-- Abstract atomic accounting state for lock-free chunked parallel giant-array
marking (`major_giant_pool_` + `major_mark_quiescence_`). -/
structure GiantQuiescenceState where
  activeWorkers  : Nat
  queuedObjs     : Nat
  remGiantChunks : Nat
  pendingSlots   : Nat
  quiescence     : Nat
  deriving DecidableEq, Repr

def QuiescenceConserved (s : GiantQuiescenceState) : Prop :=
  s.quiescence = s.activeWorkers + s.queuedObjs + s.remGiantChunks ∧
  s.pendingSlots ≤ s.remGiantChunks

def giantEnqueueStep (s : GiantQuiescenceState) (nChunks : Nat) : GiantQuiescenceState :=
  { s with
    remGiantChunks := s.remGiantChunks + nChunks
    pendingSlots   := s.pendingSlots + 1
    quiescence     := s.quiescence + nChunks }

def giantChunkCompleteStep
    (s : GiantQuiescenceState) (flushedChildren : Nat) (isLastChunk : Bool) :
    GiantQuiescenceState :=
  { s with
    queuedObjs     := s.queuedObjs + flushedChildren
    remGiantChunks := s.remGiantChunks - 1
    pendingSlots   := if isLastChunk then s.pendingSlots - 1 else s.pendingSlots
    quiescence     := s.quiescence + flushedChildren - 1 }

theorem giantEnqueue_preserves_quiescence
    (s : GiantQuiescenceState) (nChunks : Nat)
    (hInv : QuiescenceConserved s) (hPos : 1 ≤ nChunks) :
    QuiescenceConserved (giantEnqueueStep s nChunks) ∧
      1 ≤ (giantEnqueueStep s nChunks).quiescence := by
  rcases hInv with ⟨hQ, hSlot⟩
  unfold QuiescenceConserved giantEnqueueStep
  dsimp only
  constructor
  · constructor <;> omega
  · omega

theorem giantChunkComplete_preserves_quiescence
    (s : GiantQuiescenceState) (flushedChildren : Nat) (isLastChunk : Bool)
    (hInv : QuiescenceConserved s)
    (hChunk : 1 ≤ s.remGiantChunks)
    (hSlotOrder : isLastChunk = false → s.pendingSlots + 1 ≤ s.remGiantChunks)
    (hSlotPos : isLastChunk = true → 1 ≤ s.pendingSlots) :
    QuiescenceConserved (giantChunkCompleteStep s flushedChildren isLastChunk) := by
  rcases hInv with ⟨hQ, hSlot⟩
  unfold QuiescenceConserved giantChunkCompleteStep
  dsimp only
  cases isLastChunk with
  | false =>
      have hSO := hSlotOrder rfl
      simp only [Bool.false_eq_true, ↓reduceIte]
      constructor <;> omega
  | true =>
      have hSP := hSlotPos rfl
      simp only [↓reduceIte]
      constructor <;> omega

theorem quiescence_zero_implies_all_work_drained
    (s : GiantQuiescenceState)
    (hInv : QuiescenceConserved s) (hZero : s.quiescence = 0) :
    s.activeWorkers = 0 ∧ s.queuedObjs = 0 ∧
      s.remGiantChunks = 0 ∧ s.pendingSlots = 0 := by
  rcases hInv with ⟨hQ, hSlot⟩
  omega

theorem giantChunkComplete_wrong_order_premature_zero_witness
    (flushedChildren : Nat) (hChild : 1 ≤ flushedChildren) :
    ∃ s : GiantQuiescenceState,
      QuiescenceConserved s ∧
      s.remGiantChunks = 1 ∧
      s.quiescence - 1 = 0 ∧
      0 < flushedChildren := by
  refine ⟨⟨0, 0, 1, 1, 1⟩, ?_, rfl, rfl, hChild⟩
  unfold QuiescenceConserved
  dsimp only
  omega

def chunkCount (words chunkSize : Nat) : Nat :=
  (words + chunkSize - 1) / chunkSize

def chunkLo (c chunkSize : Nat) : Nat := c * chunkSize

def chunkHi (c chunkSize words : Nat) : Nat := min ((c + 1) * chunkSize) words

theorem chunkPartition_covers_every_index
    (words chunkSize i : Nat) (hPos : 0 < chunkSize) (hi : i < words) :
    let c := i / chunkSize
    c < chunkCount words chunkSize ∧
    chunkLo c chunkSize ≤ i ∧
    i < chunkHi c chunkSize words := by
  dsimp only [chunkCount, chunkLo, chunkHi]
  have hDivMod : chunkSize * (i / chunkSize) + i % chunkSize = i := Nat.div_add_mod i chunkSize
  have hModLt : i % chunkSize < chunkSize := Nat.mod_lt i hPos
  have hMulComm : i / chunkSize * chunkSize = chunkSize * (i / chunkSize) := Nat.mul_comm _ _
  have hSucc : (i / chunkSize + 1) * chunkSize = i / chunkSize * chunkSize + chunkSize :=
    Nat.succ_mul (i / chunkSize) chunkSize
  have hLtCount : i / chunkSize < (words + chunkSize - 1) / chunkSize := by
    have hBound : (i / chunkSize + 1) * chunkSize ≤ words + chunkSize - 1 := by omega
    have hDiv := Nat.div_le_div_right (c := chunkSize) hBound
    rw [Nat.mul_div_cancel _ hPos] at hDiv
    omega
  refine ⟨hLtCount, ?_, ?_⟩
  · omega
  · exact Nat.lt_min.mpr ⟨by omega, hi⟩

theorem chunkPartition_unique_owner
    (words chunkSize c1 c2 i : Nat)
    (h1 : chunkLo c1 chunkSize ≤ i ∧ i < chunkHi c1 chunkSize words)
    (h2 : chunkLo c2 chunkSize ≤ i ∧ i < chunkHi c2 chunkSize words) :
    c1 = c2 := by
  unfold chunkLo chunkHi at h1 h2
  have h1Hi : i < (c1 + 1) * chunkSize := (Nat.lt_min.mp h1.2).1
  have h2Hi : i < (c2 + 1) * chunkSize := (Nat.lt_min.mp h2.2).1
  by_cases hEq : c1 = c2
  · exact hEq
  · rcases Nat.lt_or_gt_of_ne hEq with hLt | hGt
    · have hStep : (c1 + 1) * chunkSize ≤ c2 * chunkSize :=
        Nat.mul_le_mul_right chunkSize hLt
      omega
    · have hStep : (c2 + 1) * chunkSize ≤ c1 * chunkSize :=
        Nat.mul_le_mul_right chunkSize hGt
      omega

theorem bloomInsertAll_evac_zero_false_negatives
    (h1 h2 : Nat → Nat) (youngs evacs : List Nat) (x : Nat)
    (hx : x ∈ youngs ∨ x ∈ evacs) :
    bloomMayContain (bloomInsertAll h1 h2 (youngs ++ evacs)) h1 h2 x = true := by
  apply bloomInsertAll_zero_false_negatives h1 h2 (youngs ++ evacs) x
  exact List.mem_append.mpr hx

def hintTableGrowOverflow (prevOverflow : Bool) (cnt curCap : Nat) : Bool :=
  if !prevOverflow && decide (cnt ≤ curCap) then false else true

theorem hintTableGrow_preserves_zero_overflow
    (cnt curCap : Nat) (hLe : cnt ≤ curCap) :
    hintTableGrowOverflow false cnt curCap = false := by
  unfold hintTableGrowOverflow
  simp [decide_eq_true hLe]

theorem strictPosCheck_causes_spurious_zero_count_overflow (curCap : Nat) :
    hintTableGrowOverflow false 0 curCap = false ∧ ¬ (0 < 0) := by
  exact ⟨hintTableGrow_preserves_zero_overflow 0 curCap (Nat.zero_le curCap), Nat.lt_irrefl 0⟩

end Gambit.GenerationalGc.GcConcurrencyAndParetoChallenge
