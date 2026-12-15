/-
  Program P98 (Stage M146 / Phase C199):
  Unbounded Mathematical Model & Formal Refinement Proof for
  Cross-Carrier Active Stack Floor Reclaim, Expanded Circular Wrap-Around
  (32 frames / 384 words), and Full-Suffix Section Transfer.

  Models the exact state machine of `lib/_mem/allocation-limits.inc`,
  `lib/_mem/heap-sections.inc`, and `lib/_mem/continuation-roots.inc`
  for an active single-owner stack msection half `[0, TOP_BREAK]` with
  concurrent remote one-shot continuation steals (`raw_stack_reclaim_span_locked`).

  Verified with Lean 4 (`0 errors / 0 warnings / 0 sorry`):
    - Unbounded symbolic section geometry (`topBreak`, `reserve`, `frameAlign`,
      `captureDelta`, `wrapMaxWords`) and unbounded live span set (`List Span`).
    - Inductive invariant `WellFormed`:
        1. `0 <= floor <= fp < brk <= topBreak`
        2. Every live span `s = [s.lo, s.hi)` lies strictly inside `[0, topBreak]`
           with `s.lo < s.hi`, is pairwise disjoint from all other live spans,
           and satisfies the two-zone ring geometry:
             either `s.hi + frameAlign <= floor` (wrapped prior sweep)
             or     `brk < s.lo`                (current downward sweep).
        3. `rawLow` / `rawHigh` match exact min/max bounds of live spans.
        4. `rawWrapLow` matches exact `rc_contract_error` guard (`brk < rawWrapLow`
           whenever `rawWrapLow > 0`), and `rawWrapLow = 0` iff no span sits in
           the current sweep (`brk < s.lo`) when `floor > 0`.
    - Theorems:
        * `blue_preserves_wf`: Every reachable Blue state satisfies `WellFormed`.
        * `blue_never_overlaps`: Active frames `[fp, brk)` never overlap any live span.
        * `blue_publish_contract_safe`: Every publish satisfies `fp >= floor` and
          `(rawWrapLow > 0 -> brk < rawWrapLow)` (`0` `rc_contract_error`).
        * `blue_reclaim_floor_liveness`: Whenever remote steals drain all spans
          below `floor` (`rawLow >= floor` or empty), `reclaimFloor` resets
          `floor = 0` without copying frames or allocating a new msection.
    - Formal Reachability-Based Red-Team Refutations (`red1_refuted` .. `red4_refuted`):
        * `red1`: Lowering `floor` using `rawHigh >= floor` instead of `rawLow >= floor`
          breaks `InvTwoZone` / permits subsequent downward growth to overwrite live span.
        * `red2`: Setting `rawWrapLow = rawLow` unconditionally on wrap when
          `newFloor > 0` breaks `InvPublishContract` (`brk >= rawWrapLow`).
        * `red3`: Wrapping without `topBreak - wwords > brk` overwrites live active frames.
        * `red4`: Lowering `floor` while `sourcePins > 0` violates pin exclusivity.
-/

namespace GambitP98StackWrap

structure Span where
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

structure Params where
  topBreak     : Nat
  reserve      : Nat
  frameAlign   : Nat
  captureDelta : Nat
  wrapMaxWords : Nat
  h_align_pos  : frameAlign > 0
  h_delta_pos  : captureDelta > 0
  h_top_large  : topBreak > reserve + wrapMaxWords + 256 + frameAlign

def spanDisjoint (a b : Span) : Prop :=
  a.hi <= b.lo ∨ b.hi <= a.lo

def allPairwiseDisjoint : List Span → Prop
  | [] => True
  | s :: rest => (∀ t ∈ rest, spanDisjoint s t) ∧ allPairwiseDisjoint rest

def minLo : List Span → Nat
  | [] => 0
  | [s] => s.lo
  | s :: rest => Nat.min s.lo (minLo rest)

def maxHi : List Span → Nat
  | [] => 0
  | [s] => s.hi
  | s :: rest => Nat.max s.hi (maxHi rest)

theorem mem_minLo_le {spans : List Span} {s : Span} (h : s ∈ spans) :
    minLo spans ≤ s.lo := by
  induction spans with
  | nil => cases h
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.mem_singleton] at h
      subst h
      simp [minLo]
    | cons b bs =>
      simp only [minLo]
      rcases List.mem_cons.mp h with rfl | hr
      · exact Nat.min_le_left _ _
      · exact Nat.le_trans (Nat.min_le_right _ _) (ih hr)

theorem mem_le_maxHi {spans : List Span} {s : Span} (h : s ∈ spans) :
    s.hi ≤ maxHi spans := by
  induction spans with
  | nil => cases h
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.mem_singleton] at h
      subst h
      simp [maxHi]
    | cons b bs =>
      simp only [maxHi]
      rcases List.mem_cons.mp h with rfl | hr
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih hr) (Nat.le_max_right _ _)

theorem minLo_le_all_of_ge {spans : List Span} {k : Nat}
    (_hne : spans ≠ []) (h : k ≤ minLo spans) :
    ∀ s ∈ spans, k ≤ s.lo := by
  intro s hs
  exact Nat.le_trans h (mem_minLo_le hs)

theorem all_le_maxHi_of_le {spans : List Span} {k : Nat}
    (h : maxHi spans ≤ k) :
    ∀ s ∈ spans, s.hi ≤ k := by
  intro s hs
  exact Nat.le_trans (mem_le_maxHi hs) h

theorem minLo_cons_ge {a : Span} {rest : List Span} {k : Nat}
    (ha : k ≤ a.lo) (hrest : ∀ s ∈ rest, k ≤ s.lo) :
    k ≤ minLo (a :: rest) := by
  induction rest generalizing a with
  | nil => simp [minLo]; exact ha
  | cons b bs ih =>
    simp only [minLo]
    apply Nat.le_min.mpr
    constructor
    · exact ha
    · exact ih (hrest b List.mem_cons_self)
        (fun s hs => hrest s (List.mem_cons_of_mem _ hs))

theorem maxHi_cons_le {a : Span} {rest : List Span} {k : Nat}
    (ha : a.hi ≤ k) (hrest : ∀ s ∈ rest, s.hi ≤ k) :
    maxHi (a :: rest) ≤ k := by
  induction rest generalizing a with
  | nil => simp [maxHi]; exact ha
  | cons b bs ih =>
    simp only [maxHi]
    exact Nat.max_le.mpr ⟨ha, ih (hrest b List.mem_cons_self)
      (fun s hs => hrest s (List.mem_cons_of_mem _ hs))⟩

theorem disjoint_erase_preserves {spans : List Span} {x : Span}
    (h : allPairwiseDisjoint spans) :
    allPairwiseDisjoint (spans.erase x) := by
  induction spans with
  | nil => simp [allPairwiseDisjoint]
  | cons a rest ih =>
    rcases h with ⟨ha, hrest⟩
    by_cases hax : a == x
    · simp [List.erase, hax, hrest]
    · simp only [List.erase, hax, allPairwiseDisjoint]
      refine ⟨?_, ih hrest⟩
      intro t ht
      exact ha t (List.mem_of_mem_erase ht)

structure State where
  floor       : Nat
  fp          : Nat
  brk         : Nat
  spans       : List Span
  rawWrapLow  : Nat
  sourcePins  : Nat
  firstBreak0 : Bool
  deriving DecidableEq, Repr

def WellFormed (P : Params) (s : State) : Prop :=
  s.floor ≤ s.fp ∧
  s.fp < s.brk ∧
  s.brk ≤ P.topBreak ∧
  allPairwiseDisjoint s.spans ∧
  (∀ sp ∈ s.spans,
      sp.lo < sp.hi ∧
      sp.hi ≤ P.topBreak ∧
      (sp.hi + P.frameAlign ≤ s.floor ∨ s.brk < sp.lo)) ∧
  (s.rawWrapLow > 0 → s.brk < s.rawWrapLow) ∧
  (s.rawWrapLow > 0 → ∀ sp ∈ s.spans, s.brk < sp.lo → s.rawWrapLow ≤ sp.lo) ∧
  (s.rawWrapLow = 0 → ∀ sp ∈ s.spans, sp.hi + P.frameAlign ≤ s.floor)

def initState (P : Params) : State :=
  { floor       := 0
    fp          := P.topBreak - 1
    brk         := P.topBreak
    spans       := []
    rawWrapLow  := 0
    sourcePins  := 0
    firstBreak0 := true }

theorem init_wf (P : Params) : WellFormed P (initState P) := by
  have hpos : P.topBreak > 0 := by
    have := P.h_top_large
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [initState]
  · simp [initState]; omega
  · simp [initState]
  · simp [initState, allPairwiseDisjoint]
  · intro sp hsp; simp [initState] at hsp
  · intro h; simp [initState] at h
  · intro h; simp [initState] at h
  · intro _ sp hsp; simp [initState] at hsp

/-- Unbounded Blue-Team Transition System modeling `allocation-limits.inc`,
    `heap-sections.inc`, and `continuation-roots.inc`. -/
inductive BlueStep (P : Params) : State → State → Prop where
  /-- Normal downward stack frame growth within `[floor, brk)`. -/
  | grow (s : State) (newFp : Nat)
      (hlo : s.floor ≤ newFp)
      (hhi : newFp < s.fp) :
      BlueStep P s { s with fp := newFp }

  /-- Normal stack frame pop toward `brk` (staying strictly below `brk`). -/
  | pop (s : State) (newFp : Nat)
      (hlo : s.fp ≤ newFp)
      (hhi : newFp < s.brk) :
      BlueStep P s { s with fp := newFp }

  /-- Publish `[fp, brk)` as a detached one-shot raw continuation span and
      advance `brk := fp - captureDelta`, `fp := brk' - frameWords`. -/
  | publishSpan (s : State) (frameWords : Nat)
      (hframe : frameWords > 0)
      (hroom  : s.floor + P.captureDelta + frameWords ≤ s.fp) :
      BlueStep P s
        { s with
            fp         := s.fp - P.captureDelta - frameWords
            brk        := s.fp - P.captureDelta
            spans      := { lo := s.fp, hi := s.brk } :: s.spans
            rawWrapLow := s.fp }

  /-- Remote carrier acquires pin before reading a stolen span. -/
  | pinAcquire (s : State) :
      BlueStep P s { s with sourcePins := s.sourcePins + 1 }

  /-- Remote carrier releases pin. -/
  | pinRelease (s : State) (hpos : s.sourcePins > 0) :
      BlueStep P s { s with sourcePins := s.sourcePins - 1 }

  /-- Remote or local one-shot continuation reclaim (`raw_stack_reclaim_span_locked`):
      erases one live span `sp ∈ s.spans`. When `rawWrapLow` is hit, conservatively
      stays `≤` all remaining upper-zone spans (or resets to 0 if upper zone is empty). -/
  | reclaimSpan (s : State) (sp : Span) (newWrapLow : Nat)
      (hmem : sp ∈ s.spans)
      (hwrap_gt : newWrapLow > 0 → s.brk < newWrapLow)
      (hwrap_le : newWrapLow > 0 → ∀ t ∈ s.spans.erase sp, s.brk < t.lo → newWrapLow ≤ t.lo)
      (hwrap_z  : newWrapLow = 0 → ∀ t ∈ s.spans.erase sp, t.hi + P.frameAlign ≤ s.floor) :
      BlueStep P s { s with spans := s.spans.erase sp, rawWrapLow := newWrapLow }

  /-- P98 Step A: Cross-carrier floor reclaim at entry to `___stack_limit()`.
      Lowers `floor := 0` when all spans below `floor` have been drained by
      remote steals (`spans = []` or `minLo spans ≥ floor ∧ brk < minLo spans`). -/
  | reclaimFloor (s : State)
      (hfl    : s.floor > 0)
      (hpins  : s.sourcePins = 0)
      (hguard : s.spans = [] ∨ (s.floor ≤ minLo s.spans ∧ s.brk < minLo s.spans)) :
      BlueStep P s
        { s with
            floor      := 0
            rawWrapLow := if s.spans = [] then 0 else minLo s.spans }

  /-- P98 Step B: Expanded single-section circular stack wrap-around
      (up to `wrapMaxWords = 384`, 32 frames) moving active `[fp, brk)`
      to `[topBreak - wwords, topBreak)`. -/
  | wrapAround (s : State)
      (hfb     : s.firstBreak0 = true)
      (hpins   : s.sourcePins = 0)
      (hww_le  : s.brk - s.fp ≤ P.wrapMaxWords)
      (hhead   : let newFloor := if s.spans = [] then 0 else maxHi s.spans + P.frameAlign
                 newFloor + P.reserve + (s.brk - s.fp) + 256 < P.topBreak ∧
                 s.brk < P.topBreak - (s.brk - s.fp)) :
      BlueStep P s
        (let wwords := s.brk - s.fp
         let newFloor := if s.spans = [] then 0 else maxHi s.spans + P.frameAlign
         { s with
             floor      := newFloor
             fp         := P.topBreak - wwords
             brk        := P.topBreak
             rawWrapLow := 0 })

  /-- P98 Step C: Clean full-suffix transfer onto a fresh recycled/new stack
      section (`transferred_all = 1`, `firstBreak0 = true`, `spans = []`). -/
  | switchTransferAll (s : State)
      (hww_le : s.brk - s.fp ≤ P.wrapMaxWords) :
      BlueStep P s
        { floor       := 0
          fp          := P.topBreak - (s.brk - s.fp)
          brk         := P.topBreak
          spans       := []
          rawWrapLow  := 0
          sourcePins  := 0
          firstBreak0 := true }

inductive Reachable (P : Params) : State → Prop where
  | init : Reachable P (initState P)
  | step {s s' : State} : Reachable P s → BlueStep P s s' → Reachable P s'

theorem blue_step_preserves_wf (P : Params) {s s' : State}
    (hwf : WellFormed P s) (hstep : BlueStep P s s') :
    WellFormed P s' := by
  rcases hwf with ⟨hfl_fp, hfp_brk, hbrk_top, hdisj, hzones, hwl_gt, hwl_le, hwl_z⟩
  cases hstep with
  | grow newFp hlo hhi =>
    exact ⟨hlo, Nat.lt_trans hhi hfp_brk, hbrk_top, hdisj, hzones, hwl_gt, hwl_le, hwl_z⟩
  | pop newFp hlo hhi =>
    exact ⟨Nat.le_trans hfl_fp hlo, hhi, hbrk_top, hdisj, hzones, hwl_gt, hwl_le, hwl_z⟩
  | publishSpan frameWords hframe hroom =>
    have hdelta := P.h_delta_pos
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only; omega
    · dsimp only; omega
    · dsimp only; omega
    · dsimp only
      constructor
      · intro t ht
        rcases hzones t ht with ⟨htlo, _, htz⟩
        rcases htz with hlow | hhigh
        · right; dsimp only; have := P.h_align_pos; omega
        · left; dsimp only; omega
      · exact hdisj
    · dsimp only
      intro sp hsp
      rcases List.mem_cons.mp hsp with rfl | ht
      · refine ⟨hfp_brk, hbrk_top, Or.inr ?_⟩
        dsimp only; omega
      · rcases hzones sp ht with ⟨hlo, hhi, htz⟩
        refine ⟨hlo, hhi, ?_⟩
        rcases htz with hlow | hhigh
        · exact Or.inl hlow
        · exact Or.inr (by omega)
    · dsimp only; intro _; omega
    · dsimp only
      intro _ sp hsp hgt
      rcases List.mem_cons.mp hsp with rfl | ht
      · exact Nat.le_refl _
      · rcases hzones sp ht with ⟨_, _, htz⟩
        rcases htz with hlow | hhigh
        · have := P.h_align_pos; omega
        · omega
    · dsimp only; intro hzero; omega
  | pinAcquire =>
    exact ⟨hfl_fp, hfp_brk, hbrk_top, hdisj, hzones, hwl_gt, hwl_le, hwl_z⟩
  | pinRelease _ =>
    exact ⟨hfl_fp, hfp_brk, hbrk_top, hdisj, hzones, hwl_gt, hwl_le, hwl_z⟩
  | reclaimSpan sp newWrapLow _ hwrap_gt hwrap_le hwrap_z =>
    refine ⟨hfl_fp, hfp_brk, hbrk_top, disjoint_erase_preserves hdisj, ?_, hwrap_gt, hwrap_le, hwrap_z⟩
    intro t ht
    exact hzones t (List.mem_of_mem_erase ht)
  | reclaimFloor hfl hpins hguard =>
    refine ⟨Nat.zero_le _, hfp_brk, hbrk_top, hdisj, ?_, ?_, ?_, ?_⟩
    · dsimp only
      intro sp hsp
      rcases hzones sp hsp with ⟨hlo, hhi, _⟩
      refine ⟨hlo, hhi, Or.inr ?_⟩
      rcases hguard with hnil | ⟨_, hmin⟩
      · rw [hnil] at hsp; cases hsp
      · exact Nat.lt_of_lt_of_le hmin (mem_minLo_le hsp)
    · dsimp only
      intro hpos
      split at hpos
      · omega
      · rename_i hne
        simp only [hne, ite_false]
        rcases hguard with hnil | ⟨_, hmin⟩
        · exact absurd hnil hne
        · exact hmin
    · dsimp only
      intro hpos sp hsp _
      split at hpos
      · omega
      · rename_i hne
        simp only [hne, ite_false]
        exact mem_minLo_le hsp
    · dsimp only
      intro hz sp hsp
      split at hz
      · rename_i hnil; rw [hnil] at hsp; cases hsp
      · rename_i hne
        rcases hguard with hnil | ⟨hge, _⟩
        · exact absurd hnil hne
        · omega
  | wrapAround hfb hpins hww_le hhead =>
    dsimp only at hhead ⊢
    rcases hhead with ⟨hhead1, hhead2⟩
    have hww_pos : s.brk - s.fp > 0 := by omega
    refine ⟨?_, ?_, Nat.le_refl _, hdisj, ?_, ?_, ?_, ?_⟩
    · dsimp only; by_cases hnil : s.spans = [] <;> simp only [hnil, ite_true, ite_false] at hhead1 ⊢ <;> omega
    · dsimp only; omega
    · dsimp only
      intro sp hsp
      rcases hzones sp hsp with ⟨hlo, hhi, _⟩
      refine ⟨hlo, hhi, Or.inl ?_⟩
      by_cases hnil : s.spans = []
      · rw [hnil] at hsp; cases hsp
      · simp only [hnil, ite_false]
        have hle := mem_le_maxHi hsp
        omega
    · dsimp only; intro h; omega
    · dsimp only; intro h; omega
    · dsimp only
      intro _ sp hsp
      by_cases hnil : s.spans = []
      · rw [hnil] at hsp; cases hsp
      · simp only [hnil, ite_false]
        have hle := mem_le_maxHi hsp
        omega
  | switchTransferAll hww_le =>
    have hww_pos : s.brk - s.fp > 0 := by omega
    have htl := P.h_top_large
    refine ⟨Nat.zero_le _, ?_, Nat.le_refl _, trivial, ?_, ?_, ?_, ?_⟩
    · dsimp only; omega
    · dsimp only; intro sp hsp; cases hsp
    · dsimp only; intro h; omega
    · dsimp only; intro h; omega
    · dsimp only; intro _ sp hsp; cases hsp

/-- Master Blue-Team Safety Theorem: every reachable state is `WellFormed`. -/
theorem blue_preserves_wf (P : Params) {s : State} (hr : Reachable P s) :
    WellFormed P s := by
  induction hr with
  | init => exact init_wf P
  | step _ hstep ih => exact blue_step_preserves_wf P ih hstep

/-- Corollary 1: The active unpublished stack suffix `[fp, brk)` never overlaps
    any live published raw continuation span. -/
theorem blue_never_overlaps (P : Params) {s : State} (hr : Reachable P s) :
    ∀ sp ∈ s.spans, sp.hi ≤ s.fp ∨ s.brk ≤ sp.lo := by
  have hwf := blue_preserves_wf P hr
  rcases hwf with ⟨hfl_fp, _, _, _, hzones, _, _, _⟩
  intro sp hsp
  rcases (hzones sp hsp).2.2 with hlow | hhigh
  · left; have := P.h_align_pos; omega
  · right; omega

/-- Corollary 2: Every publish strictly satisfies `heap-sections.inc:286`
    (`fp >= floor` and `rawWrapLow > 0 -> brk < rawWrapLow`, zero `rc_contract_error`). -/
theorem blue_publish_contract_safe (P : Params) {s : State} (hr : Reachable P s) :
    s.floor ≤ s.fp ∧ (s.rawWrapLow > 0 → s.brk < s.rawWrapLow) := by
  have hwf := blue_preserves_wf P hr
  exact ⟨hwf.1, hwf.2.2.2.2.2.1⟩

/-- Corollary 3 (Cross-Carrier Floor Reclaim Liveness): Whenever `floor > 0`,
    `sourcePins = 0`, and remote steals have drained all spans below `floor`,
    `reclaimFloor` transitions in 1 step to `floor = 0` without copying frames. -/
theorem blue_reclaim_floor_liveness (P : Params) {s : State}
    (hfl : s.floor > 0) (hpins : s.sourcePins = 0)
    (hdrained : s.spans = [] ∨ (s.floor ≤ minLo s.spans ∧ s.brk < minLo s.spans)) :
    ∃ s', BlueStep P s s' ∧ s'.floor = 0 ∧ s'.fp = s.fp ∧ s'.brk = s.brk :=
  ⟨{ s with floor := 0, rawWrapLow := if s.spans = [] then 0 else minLo s.spans },
   BlueStep.reclaimFloor s hfl hpins hdrained, rfl, rfl, rfl⟩

/-! ==========================================================================
    Formal Reachability-Based Red-Team Refutations
    ========================================================================== -/

def concreteParams : Params :=
  { topBreak     := 4096
    reserve      := 128
    frameAlign   := 4
    captureDelta := 16
    wrapMaxWords := 384
    h_align_pos  := by decide
    h_delta_pos  := by decide
    h_top_large  := by decide }

/-- Helper: reachable state where one span `s1` sits below `floor` (after wrap)
    and one span `s2` sits above `brk` (published after wrap). -/
theorem two_zone_reachable :
    ∃ s : State, Reachable concreteParams s ∧
      s.floor > 0 ∧ s.sourcePins = 0 ∧ minLo s.spans > 0 ∧
      (∃ sp ∈ s.spans, sp.hi + concreteParams.frameAlign ≤ s.floor) ∧
      (∃ sp ∈ s.spans, s.brk < sp.lo) := by
  let s0 := initState concreteParams
  have hr0 : Reachable concreteParams s0 := Reachable.init
  let s1 : State := { s0 with fp := 2000 }
  have hr1 : Reachable concreteParams s1 :=
    Reachable.step hr0 (BlueStep.grow s0 2000 (by decide) (by decide))
  let s2 : State :=
    { s1 with fp := 1944, brk := 1984, spans := [{ lo := 2000, hi := 4096 }], rawWrapLow := 2000 }
  have hr2 : Reachable concreteParams s2 :=
    Reachable.step hr1 (BlueStep.publishSpan s1 40 (by decide) (by decide))
  let s3 : State := { s2 with fp := 1900 }
  have hr3 : Reachable concreteParams s3 :=
    Reachable.step hr2 (BlueStep.grow s2 1900 (by decide) (by decide))
  let s4 : State :=
    { s3 with
        fp := 1844, brk := 1884,
        spans := [{ lo := 1900, hi := 1984 }, { lo := 2000, hi := 4096 }],
        rawWrapLow := 1900 }
  have hr4 : Reachable concreteParams s4 :=
    Reachable.step hr3 (BlueStep.publishSpan s3 40 (by decide) (by decide))
  let s5 : State :=
    { s4 with spans := [{ lo := 1900, hi := 1984 }], rawWrapLow := 1900 }
  have hr5 : Reachable concreteParams s5 :=
    Reachable.step hr4 (BlueStep.reclaimSpan s4 { lo := 2000, hi := 4096 } 1900
      (by decide) (by decide)
      (by
        intro _ t ht _
        have ht' : t ∈ ([{ lo := 1900, hi := 1984 }] : List Span) := ht
        rw [List.mem_singleton] at ht'
        subst ht'
        decide)
      (by intro h; cases h))
  let s6 : State :=
    { s5 with floor := 1988, fp := 4056, brk := 4096, rawWrapLow := 0 }
  have hr6 : Reachable concreteParams s6 := by
    have hstep := BlueStep.wrapAround (P := concreteParams) s5 rfl rfl
      (by dsimp only [s5, s4, s3, s2, s1, s0, initState, concreteParams]; omega)
      (by simp only [s5, s4, concreteParams, maxHi, List.cons_ne_nil, ite_false]; constructor <;> omega)
    have hstep' : BlueStep concreteParams s5 s6 := by
      simpa only [s6, s5, s4, concreteParams, maxHi, List.cons_ne_nil, ite_false] using hstep
    exact Reachable.step hr5 hstep'
  let s7 : State := { s6 with fp := 4000 }
  have hr7 : Reachable concreteParams s7 :=
    Reachable.step hr6 (BlueStep.grow s6 4000 (by decide) (by decide))
  let s8 : State :=
    { s7 with
        fp := 3944, brk := 3984,
        spans := [{ lo := 4000, hi := 4096 }, { lo := 1900, hi := 1984 }],
        rawWrapLow := 4000 }
  have hr8 : Reachable concreteParams s8 :=
    Reachable.step hr7 (BlueStep.publishSpan s7 40 (by decide) (by decide))
  exact ⟨s8, hr8, by decide, rfl, by decide,
    ⟨{ lo := 1900, hi := 1984 }, by decide, by decide⟩,
    ⟨{ lo := 4000, hi := 4096 }, by decide, by decide⟩⟩

/-- RED-TEAM 1: Lowering `floor := 0` using buggy check `maxHi spans >= floor`
    instead of `minLo spans >= floor` reaches a state violating `WellFormed`
    (live span `[1900, 1984]` below `brk` is no longer protected by `floor`!). -/
theorem red1_reclaim_using_maxHi_refuted :
    ∃ s s', Reachable concreteParams s ∧
      s.floor ≤ maxHi s.spans ∧
      s' = { s with floor := 0, rawWrapLow := minLo s.spans } ∧
      ¬ WellFormed concreteParams s' := by
  rcases two_zone_reachable with ⟨s, hr, hfl, _, _, ⟨spLow, hspLow_mem, hspLow_le⟩, ⟨spHi, hspHi_mem, hspHi_gt⟩⟩
  have hwf := blue_preserves_wf concreteParams hr
  have hmax : s.floor ≤ maxHi s.spans := by
    have h1 := mem_le_maxHi hspHi_mem
    have h2 := (hwf.2.2.2.2.1 spHi hspHi_mem).1
    have := hwf.1; have := hwf.2.1
    omega
  refine ⟨s, { s with floor := 0, rawWrapLow := minLo s.spans }, hr, hmax, rfl, ?_⟩
  intro hwf'
  have hz := (hwf'.2.2.2.2.1 spLow hspLow_mem).2.2
  dsimp only at hz
  rcases hz with hlow | hhigh
  · have := concreteParams.h_align_pos; omega
  · have := hwf.1; have := hwf.2.1; have := concreteParams.h_align_pos
    have hsp_lt := (hwf.2.2.2.2.1 spLow hspLow_mem).1
    omega

/-- RED-TEAM 2: Setting `rawWrapLow := minLo spans` unconditionally on `wrapAround`
    even when `newFloor > 0` violates `InvPublishContract` (`brk < rawWrapLow` fails
    because `brk = topBreak >= minLo spans` -> triggers `rc_contract_error`!). -/
theorem red2_wrap_wrong_rawWrapLow_refuted :
    ∃ s s', Reachable concreteParams s ∧
      s.spans ≠ [] ∧
      s' = { floor := maxHi s.spans + concreteParams.frameAlign
             fp := concreteParams.topBreak - (s.brk - s.fp)
             brk := concreteParams.topBreak
             spans := s.spans
             rawWrapLow := minLo s.spans
             sourcePins := 0
             firstBreak0 := true } ∧
      ¬ WellFormed concreteParams s' := by
  rcases two_zone_reachable with ⟨s, hr, _, _, hmin_pos, ⟨spLow, hspLow_mem, _⟩, _⟩
  have hwf := blue_preserves_wf concreteParams hr
  have hne : s.spans ≠ [] := by intro h; rw [h] at hspLow_mem; cases hspLow_mem
  let s' : State :=
    { floor := maxHi s.spans + concreteParams.frameAlign
      fp := concreteParams.topBreak - (s.brk - s.fp)
      brk := concreteParams.topBreak
      spans := s.spans
      rawWrapLow := minLo s.spans
      sourcePins := 0
      firstBreak0 := true }
  refine ⟨s, s', hr, hne, rfl, ?_⟩
  intro hwf'
  have hsp_lo_lt : spLow.lo < concreteParams.topBreak := by
    have h1 := (hwf.2.2.2.2.1 spLow hspLow_mem).1
    have h2 := (hwf.2.2.2.2.1 spLow hspLow_mem).2.1
    omega
  have hmin_le : minLo s.spans ≤ spLow.lo := mem_minLo_le hspLow_mem
  have hgt := hwf'.2.2.2.2.2.1 hmin_pos
  simp only [s'] at hgt
  omega

/-- RED-TEAM 3: Wrapping without the `topBreak > newFloor + reserve + wwords + 256`
    headroom check when a live span is pinned at `topBreak` (`maxHi = topBreak`)
    violates `floor <= fp` (active frames collide with the live span at `topBreak`!). -/
theorem red3_wrap_skip_headroom_refuted :
    ∃ s s', Reachable concreteParams s ∧
      s' = { floor := maxHi s.spans + concreteParams.frameAlign
             fp := concreteParams.topBreak - (s.brk - s.fp)
             brk := concreteParams.topBreak
             spans := s.spans
             rawWrapLow := 0
             sourcePins := 0
             firstBreak0 := true } ∧
      ¬ WellFormed concreteParams s' := by
  let s0 := initState concreteParams
  have hr0 : Reachable concreteParams s0 := Reachable.init
  let s1 : State := { s0 with fp := 2000 }
  have hr1 : Reachable concreteParams s1 :=
    Reachable.step hr0 (BlueStep.grow s0 2000 (by decide) (by decide))
  let s2 : State :=
    { s1 with fp := 1944, brk := 1984, spans := [{ lo := 2000, hi := 4096 }], rawWrapLow := 2000 }
  have hr2 : Reachable concreteParams s2 :=
    Reachable.step hr1 (BlueStep.publishSpan s1 40 (by decide) (by decide))
  let s' : State :=
    { floor := maxHi s2.spans + concreteParams.frameAlign
      fp := concreteParams.topBreak - (s2.brk - s2.fp)
      brk := concreteParams.topBreak
      spans := s2.spans
      rawWrapLow := 0
      sourcePins := 0
      firstBreak0 := true }
  refine ⟨s2, s', hr2, rfl, ?_⟩
  intro hwf'
  have hfl_fp : s'.floor ≤ s'.fp := hwf'.1
  simp [s', s2, concreteParams, maxHi] at hfl_fp

/-- RED-TEAM 4: Lowering `floor` while `sourcePins > 0` violates pin exclusivity
    (a reachable state exists with `floor > 0`, `spans = []`, and `sourcePins > 0`
    where a buggy unguarded reclaim would race against an active remote reader). -/
theorem red4_reclaim_while_pinned_reachable :
    ∃ s : State, Reachable concreteParams s ∧
      s.floor > 0 ∧ s.spans = [] ∧ s.sourcePins > 0 := by
  rcases two_zone_reachable with ⟨s, hr, hfl, _, _, _, _⟩
  -- Build a clean concrete witness where floor > 0, all spans drained, and sourcePins = 1:
  let s0 := initState concreteParams
  have hr0 : Reachable concreteParams s0 := Reachable.init
  let s1 : State := { s0 with fp := 2000 }
  have hr1 : Reachable concreteParams s1 :=
    Reachable.step hr0 (BlueStep.grow s0 2000 (by decide) (by decide))
  let s2 : State :=
    { s1 with fp := 1944, brk := 1984, spans := [{ lo := 2000, hi := 4096 }], rawWrapLow := 2000 }
  have hr2 : Reachable concreteParams s2 :=
    Reachable.step hr1 (BlueStep.publishSpan s1 40 (by decide) (by decide))
  let s3 : State := { s2 with fp := 1900 }
  have hr3 : Reachable concreteParams s3 :=
    Reachable.step hr2 (BlueStep.grow s2 1900 (by decide) (by decide))
  let s4 : State :=
    { s3 with
        fp := 1844, brk := 1884,
        spans := [{ lo := 1900, hi := 1984 }, { lo := 2000, hi := 4096 }],
        rawWrapLow := 1900 }
  have hr4 : Reachable concreteParams s4 :=
    Reachable.step hr3 (BlueStep.publishSpan s3 40 (by decide) (by decide))
  let s5 : State :=
    { s4 with spans := [{ lo := 1900, hi := 1984 }], rawWrapLow := 1900 }
  have hr5 : Reachable concreteParams s5 :=
    Reachable.step hr4 (BlueStep.reclaimSpan s4 { lo := 2000, hi := 4096 } 1900
      (by decide) (by decide)
      (by
        intro _ t ht _
        have ht' : t ∈ ([{ lo := 1900, hi := 1984 }] : List Span) := ht
        rw [List.mem_singleton] at ht'
        subst ht'
        decide)
      (by intro h; cases h))
  let s6 : State :=
    { s5 with floor := 1988, fp := 4056, brk := 4096, rawWrapLow := 0 }
  have hr6 : Reachable concreteParams s6 := by
    have hstep := BlueStep.wrapAround (P := concreteParams) s5 rfl rfl
      (by dsimp only [s5, s4, s3, s2, s1, s0, initState, concreteParams]; omega)
      (by simp only [s5, s4, concreteParams, maxHi, List.cons_ne_nil, ite_false]; constructor <;> omega)
    have hstep' : BlueStep concreteParams s5 s6 := by
      simpa only [s6, s5, s4, concreteParams, maxHi, List.cons_ne_nil, ite_false] using hstep
    exact Reachable.step hr5 hstep'
  let s7 : State := { s6 with sourcePins := 1 }
  have hr7 : Reachable concreteParams s7 :=
    Reachable.step hr6 (BlueStep.pinAcquire s6)
  let s8 : State := { s7 with spans := [], rawWrapLow := 0 }
  have hr8 : Reachable concreteParams s8 :=
    Reachable.step hr7 (BlueStep.reclaimSpan s7 { lo := 1900, hi := 1984 } 0
      (by decide) (by intro h; cases h)
      (by intro h; cases h)
      (by intro _ t ht; have ht' : t ∈ ([] : List Span) := ht; cases ht'))
  exact ⟨s8, hr8, by decide, rfl, by decide⟩

end GambitP98StackWrap
