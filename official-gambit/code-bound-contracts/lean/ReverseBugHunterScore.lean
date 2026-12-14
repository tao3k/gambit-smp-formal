/-!
  Kernel-Checked "Reverse Bug Hunter" 100-Point Scoring Algebra (`LeanPoo`-ready).

  Enforces 5 hard veto redlines (V1–V5) that force `totalScore = 0` (`F (VETOED)`)
  on any theory-only, self-certified, digest-drifted, vacuous, or failing
  verification pipeline, followed by 5 machine-collected quantitative dimensions
  summing to 100 points:
    - D1 (20 pts): Real-Code Binding & Drift Sensitivity
    - D2 (25 pts): Real-Source / Verbatim-C / Runtime Mutant Kill Depth
    - D3 (25 pts): Model ↔ Live-Binary ITF Differential Conformance
    - D4 (20 pts): Zero-Whitelist Whole-Codebase X-Ray & Dynamic Adversary
    - D5 (10 pts): C4 Non-Bypass Composition & Zero-Axiom-Leak CI Integrity
-/

namespace Gambit.Official.ReverseBugHunterScore

/-! ## 1. Machine-Collected Evidence Summary & Scorecard Structure -/

structure HunterEvidenceSummary where
  -- Hard Veto Gates (V1–V5)
  allBoundToRealCode : Bool
  externalReceiptOnly : Bool
  allDigestsFresh : Bool
  zeroMutantsEscaped : Bool
  hasActiveRefutationKill : Bool
  zeroRuntimeFailures : Bool
  -- D1 (20): Real-code binding & drift sensitivity
  d1SingleSourceManifest : Bool
  d1LiveDigestVerified : Bool
  d1TamperRefutationKilled : Bool
  d1CertifiedObjectSlotProved : Bool
  -- D2 (25): Real-source mutation kill depth
  d2CbmcMutantsKilled : Nat
  d2CbmcMutantsTotal : Nat
  d2AstMutantsKilled : Nat
  d2AstMutantsTotal : Nat
  d2RuntimeAdversaryPassed : Bool
  -- D3 (25): Quint ITF <-> Live Binary differential conformance
  d3ItfTracesPassed : Nat
  d3ItfBidirectionalKills : Nat
  d3ItfDomainsCovered : Nat
  -- D4 (20): Whole-codebase zero-whitelist X-ray & dynamic sanitizers
  d4AstLawsCount : Nat
  d4TsanStrictPassed : Bool
  d4AsanStrictPassed : Bool
  d4RealBugsCaught : Nat
  -- D5 (10): C4 composition & axiom/CI hygiene
  d5C4NoBypassVerified : Bool
  d5ZeroSorryZeroNativeDecide : Bool
  deriving DecidableEq, Repr

structure HunterScorecard where
  vetoes : List String
  d1Score : Nat
  d2Score : Nat
  d3Score : Nat
  d4Score : Nat
  d5Score : Nat
  totalScore : Nat
  grade : String
  deriving DecidableEq, Repr

/-! ## 2. Hard Veto Evaluation & Dimension Scoring Functions -/

def collectVetoes (s : HunterEvidenceSummary) : List String :=
  (if s.allBoundToRealCode then [] else ["V1:unbound-mental-model"]) ++
  (if s.externalReceiptOnly then [] else ["V2:self-certified-receipt"]) ++
  (if s.allDigestsFresh then [] else ["V3:digest-drift"]) ++
  (if s.zeroMutantsEscaped && s.hasActiveRefutationKill then [] else ["V4:mutant-escaped-or-vacuous"]) ++
  (if s.zeroRuntimeFailures then [] else ["V5:runtime-or-sanitizer-failure"])

def scoreD1 (s : HunterEvidenceSummary) : Nat :=
  (if s.d1SingleSourceManifest then 5 else 0) +
  (if s.d1LiveDigestVerified then 5 else 0) +
  (if s.d1TamperRefutationKilled then 5 else 0) +
  (if s.d1CertifiedObjectSlotProved then 5 else 0)

def scoreD2 (s : HunterEvidenceSummary) : Nat :=
  let cbmcPts :=
    if s.d2CbmcMutantsTotal > 0 && s.d2CbmcMutantsKilled == s.d2CbmcMutantsTotal then 10
    else if s.d2CbmcMutantsKilled > 0 then 5 else 0
  let astPts :=
    if s.d2AstMutantsTotal > 0 && s.d2AstMutantsKilled == s.d2AstMutantsTotal then 8
    else if s.d2AstMutantsKilled > 0 then 4 else 0
  let rtPts := if s.d2RuntimeAdversaryPassed then 7 else 0
  cbmcPts + astPts + rtPts

def scoreD3 (s : HunterEvidenceSummary) : Nat :=
  let replayPts :=
    if s.d3ItfTracesPassed ≥ 3 then 12
    else if s.d3ItfTracesPassed ≥ 1 then 6 else 0
  let biKillPts :=
    if s.d3ItfBidirectionalKills ≥ 6 then 8
    else if s.d3ItfBidirectionalKills ≥ 2 then 4 else 0
  let domPts :=
    if s.d3ItfDomainsCovered ≥ 3 then 5
    else if s.d3ItfDomainsCovered ≥ 1 then 2 else 0
  replayPts + biKillPts + domPts

def scoreD4 (s : HunterEvidenceSummary) : Nat :=
  let lawPts :=
    if s.d4AstLawsCount ≥ 7 then 8
    else if s.d4AstLawsCount ≥ 5 then 5 else 0
  let sanPts :=
    (if s.d4TsanStrictPassed then 4 else 0) +
    (if s.d4AsanStrictPassed then 3 else 0)
  let bugPts :=
    if s.d4RealBugsCaught ≥ 5 then 5
    else if s.d4RealBugsCaught ≥ 1 then 3 else 0
  lawPts + sanPts + bugPts

def scoreD5 (s : HunterEvidenceSummary) : Nat :=
  (if s.d5C4NoBypassVerified then 5 else 0) +
  (if s.d5ZeroSorryZeroNativeDecide then 5 else 0)

def gradeOf (vetoes : List String) (total : Nat) : String :=
  if !vetoes.isEmpty then "F (VETOED)"
  else if total ≥ 90 then "S"
  else if total ≥ 80 then "A"
  else if total ≥ 65 then "B"
  else "C"

def evaluateHunterScore (s : HunterEvidenceSummary) : HunterScorecard :=
  let vs := collectVetoes s
  let d1 := scoreD1 s
  let d2 := scoreD2 s
  let d3 := scoreD3 s
  let d4 := scoreD4 s
  let d5 := scoreD5 s
  let total := if vs.isEmpty then d1 + d2 + d3 + d4 + d5 else 0
  { vetoes := vs
    d1Score := d1
    d2Score := d2
    d3Score := d3
    d4Score := d4
    d5Score := d5
    totalScore := total
    grade := gradeOf vs total }

/-! ## 3. Kernel Anti-Gaming & Bound Soundness Theorems -/

theorem scoreD1_le_20 (s : HunterEvidenceSummary) : scoreD1 s ≤ 20 := by
  unfold scoreD1
  split <;> split <;> split <;> split <;> omega

private theorem ite2_le {P Q : Prop} [Decidable P] [Decidable Q] {a b c m : Nat}
    (ha : a ≤ m) (hb : b ≤ m) (hc : c ≤ m) :
    (if P then a else if Q then b else c) ≤ m := by
  split
  · exact ha
  · split
    · exact hb
    · exact hc

theorem scoreD2_le_25 (s : HunterEvidenceSummary) : scoreD2 s ≤ 25 := by
  unfold scoreD2
  dsimp only
  have h1 : (if (s.d2CbmcMutantsTotal > 0 && s.d2CbmcMutantsKilled == s.d2CbmcMutantsTotal) = true
      then 10 else if s.d2CbmcMutantsKilled > 0 then 5 else 0) ≤ 10 := ite2_le (by omega) (by omega) (by omega)
  have h2 : (if (s.d2AstMutantsTotal > 0 && s.d2AstMutantsKilled == s.d2AstMutantsTotal) = true
      then 8 else if s.d2AstMutantsKilled > 0 then 4 else 0) ≤ 8 := ite2_le (by omega) (by omega) (by omega)
  have h3 : (if s.d2RuntimeAdversaryPassed = true then 7 else 0) ≤ 7 := by split <;> omega
  omega

theorem scoreD3_le_25 (s : HunterEvidenceSummary) : scoreD3 s ≤ 25 := by
  unfold scoreD3
  dsimp only
  have h1 : (if s.d3ItfTracesPassed ≥ 3 then 12 else if s.d3ItfTracesPassed ≥ 1 then 6 else 0) ≤ 12 :=
    ite2_le (by omega) (by omega) (by omega)
  have h2 : (if s.d3ItfBidirectionalKills ≥ 6 then 8 else if s.d3ItfBidirectionalKills ≥ 2 then 4 else 0) ≤ 8 :=
    ite2_le (by omega) (by omega) (by omega)
  have h3 : (if s.d3ItfDomainsCovered ≥ 3 then 5 else if s.d3ItfDomainsCovered ≥ 1 then 2 else 0) ≤ 5 :=
    ite2_le (by omega) (by omega) (by omega)
  omega

theorem scoreD4_le_20 (s : HunterEvidenceSummary) : scoreD4 s ≤ 20 := by
  unfold scoreD4
  dsimp only
  have h1 : (if s.d4AstLawsCount ≥ 7 then 8 else if s.d4AstLawsCount ≥ 5 then 5 else 0) ≤ 8 :=
    ite2_le (by omega) (by omega) (by omega)
  have h2 : (if s.d4TsanStrictPassed = true then 4 else 0) ≤ 4 := by split <;> omega
  have h3 : (if s.d4AsanStrictPassed = true then 3 else 0) ≤ 3 := by split <;> omega
  have h4 : (if s.d4RealBugsCaught ≥ 5 then 5 else if s.d4RealBugsCaught ≥ 1 then 3 else 0) ≤ 5 :=
    ite2_le (by omega) (by omega) (by omega)
  omega

theorem scoreD5_le_10 (s : HunterEvidenceSummary) : scoreD5 s ≤ 10 := by
  unfold scoreD5
  split <;> split <;> omega

/-- Total Reverse Bug Hunter score is ALWAYS bounded in `[0, 100]`. -/
theorem total_score_le_100 (s : HunterEvidenceSummary) :
    (evaluateHunterScore s).totalScore ≤ 100 := by
  unfold evaluateHunterScore
  dsimp only
  split
  · have h1 := scoreD1_le_20 s
    have h2 := scoreD2_le_25 s
    have h3 := scoreD3_le_25 s
    have h4 := scoreD4_le_20 s
    have h5 := scoreD5_le_10 s
    omega
  · omega

/-- ANY triggered veto forces `totalScore = 0` and `grade = "F (VETOED)"`. -/
theorem veto_forces_zero_score (s : HunterEvidenceSummary)
    (hVeto : collectVetoes s ≠ []) :
    (evaluateHunterScore s).totalScore = 0 ∧ (evaluateHunterScore s).grade = "F (VETOED)" := by
  unfold evaluateHunterScore gradeOf
  cases hEq : collectVetoes s with
  | nil => exact absurd hEq hVeto
  | cons v vs => simp

/-- Self-certified receipts ALWAYS trigger V2 and force score to 0. -/
theorem self_certified_vetoed (s : HunterEvidenceSummary)
    (hSelf : s.externalReceiptOnly = false) :
    "V2:self-certified-receipt" ∈ (evaluateHunterScore s).vetoes ∧
    (evaluateHunterScore s).totalScore = 0 := by
  have hMem : "V2:self-certified-receipt" ∈ collectVetoes s := by
    simp [collectVetoes, hSelf]
  have hNe : collectVetoes s ≠ [] := by
    intro hNil; rw [hNil] at hMem; cases hMem
  exact ⟨hMem, (veto_forces_zero_score s hNe).1⟩

/-- Real-code digest drift ALWAYS triggers V3 and forces score to 0. -/
theorem digest_drift_vetoed (s : HunterEvidenceSummary)
    (hDrift : s.allDigestsFresh = false) :
    "V3:digest-drift" ∈ (evaluateHunterScore s).vetoes ∧
    (evaluateHunterScore s).totalScore = 0 := by
  have hMem : "V3:digest-drift" ∈ collectVetoes s := by
    simp [collectVetoes, hDrift]
  have hNe : collectVetoes s ≠ [] := by
    intro hNil; rw [hNil] at hMem; cases hMem
  exact ⟨hMem, (veto_forces_zero_score s hNe).1⟩

/-- Escaped mutants or vacuous oracles ALWAYS trigger V4 and force score to 0. -/
theorem escaped_mutant_vetoed (s : HunterEvidenceSummary)
    (hEsc : s.zeroMutantsEscaped = false) :
    "V4:mutant-escaped-or-vacuous" ∈ (evaluateHunterScore s).vetoes ∧
    (evaluateHunterScore s).totalScore = 0 := by
  have hMem : "V4:mutant-escaped-or-vacuous" ∈ collectVetoes s := by
    simp [collectVetoes, hEsc]
  have hNe : collectVetoes s ≠ [] := by
    intro hNil; rw [hNil] at hMem; cases hMem
  exact ⟨hMem, (veto_forces_zero_score s hNe).1⟩

/-- Achieving S grade guarantees zero vetoes and total score ≥ 90. -/
theorem s_grade_implies_zero_vetoes_and_90 (s : HunterEvidenceSummary)
    (hS : (evaluateHunterScore s).grade = "S") :
    (evaluateHunterScore s).vetoes = [] ∧ (evaluateHunterScore s).totalScore ≥ 90 := by
  unfold evaluateHunterScore gradeOf at hS ⊢
  cases hEq : collectVetoes s with
  | cons v vs =>
    simp [hEq] at hS
  | nil =>
    simp only [hEq, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hS ⊢
    refine ⟨True.intro, ?_⟩
    by_cases h90 : scoreD1 s + scoreD2 s + scoreD3 s + scoreD4 s + scoreD5 s ≥ 90
    · exact h90
    · simp only [h90, ↓reduceIte] at hS
      split at hS
      · exact absurd hS (by decide)
      · split at hS
        · exact absurd hS (by decide)
        · exact absurd hS (by decide)

end Gambit.Official.ReverseBugHunterScore
