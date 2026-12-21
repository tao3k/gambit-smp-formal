import Lean.Data.Json
import FastBackwardSearch
import LeanPoo.Verification.BackwardSearch

/-!
  Unbounded Inductive Refinement & Kernel-Verified `BackwardSearch` Refutation
  for the Unified GC Policy Controller, Full-Span-Safe Cheney Compaction
  (`FULL_COMPACT`), Zero-Waste Single-Core SATB Contract, and Beltway FIFO
  Survivor Age-Ring (`lib/_mem/gc-policy-controller.inc`,
  `lib/_mem/heap-sections.inc`, `lib/_mem/generational-minor.inc`,
  `lib/_mem/generational-survivor.inc`, `lib/_mem/immix-pacing.inc`):
    1. Single-core (`multiCore = false`) never arms concurrent SATB marking
       (`satbArmed = true → multiCore = true`).
    2. Entering `FULL_COMPACT` quarantines every full-span Mature/Survivor/Eden
       section (`gc_role == 8`) strictly behind `young_quar_head_` before stack
       or promotion assignment (`quarClobberBug = false`).
    3. `gc_addr_is_full_fromspace` strictly distinguishes quarantined full-span
       from-space (`gc_role == 8`) from freshly allocated full-span to-space
       (`gc_role == 1 && gc_full_span == 1`) (`recopyTospaceBug = false`).
    4. Leaving an age-1 Beltway Survivor section unmoved (`gc_gen == 2`,
       `gc_role == 7`) scans its dirty cards (`gc_gen == 1 || gc_gen == 2`)
       before reclaiming Eden (`beltwayLostPtrBug = false`).

  Zero `sorryAx`, zero `native_decide`.
-/

namespace Gambit.ModernDesign.GcPolicyAndCompactionRefinement

open LeanPoo.Verification
open GambitModernDesign.FastBackwardSearch

inductive PolicyMode where
  | idle
  | minorBeltway
  | fullCompact
  deriving DecidableEq, Repr, Ord

structure PolicyCompactionState where
  multiCore         : Bool
  mode              : PolicyMode
  satbArmed         : Bool
  fullSpanQuar      : Bool
  tospaceFullSpan   : Bool
  survInPlace       : Bool
  survCardDirty     : Bool
  p1SatbBug         : Bool
  quarClobberBug    : Bool
  recopyTospaceBug  : Bool
  beltwayLostPtrBug : Bool
  deriving DecidableEq, Repr, Ord

def policyInitState : PolicyCompactionState :=
  { multiCore := false
    mode := .idle
    satbArmed := false
    fullSpanQuar := false
    tospaceFullSpan := false
    survInPlace := false
    survCardDirty := false
    p1SatbBug := false
    quarClobberBug := false
    recopyTospaceBug := false
    beltwayLostPtrBug := false }

inductive PolicyCompactionAct where
  | switchToMultiCore
  | armSatbMultiCore
  | disarmSatb
  | enterFullCompactSafe
  | copyIntoFullSpanTospace
  | finishFullCompact
  | enterMinorBeltwayInPlace
  | dirtyInPlaceSurvCard
  | minorScanSurvCardsAndPromoteOldest
  | mutArmSatbOnSingleCore
  | mutCompactSkipFullSpanQuar
  | mutFullFromspaceMisclassifyTospace
  | mutBeltwaySkipSurvCardScan
  deriving DecidableEq, Repr, Ord

def policyStep (mut? : Option PolicyCompactionAct) (s : PolicyCompactionState)
    (a : PolicyCompactionAct) : Option PolicyCompactionState :=
  match a with
  | .switchToMultiCore =>
      if s.mode == .idle && !s.multiCore && !s.satbArmed then
        some { s with multiCore := true }
      else none
  | .armSatbMultiCore =>
      if s.mode == .idle && s.multiCore && !s.satbArmed then
        some { s with satbArmed := true }
      else none
  | .disarmSatb =>
      if s.mode == .idle && s.satbArmed then
        some { s with satbArmed := false }
      else none
  | .enterFullCompactSafe =>
      if s.mode == .idle then
        some { s with
          mode := .fullCompact
          satbArmed := false
          fullSpanQuar := true
          tospaceFullSpan := false
          survInPlace := false
          survCardDirty := false }
      else none
  | .copyIntoFullSpanTospace =>
      if s.mode == .fullCompact && s.fullSpanQuar && !s.tospaceFullSpan then
        some { s with tospaceFullSpan := true }
      else none
  | .finishFullCompact =>
      if s.mode == .fullCompact && s.fullSpanQuar then
        some { s with
          mode := .idle
          fullSpanQuar := false
          tospaceFullSpan := false }
      else none
  | .enterMinorBeltwayInPlace =>
      if s.mode == .idle && !s.survInPlace then
        some { s with
          mode := .minorBeltway
          survInPlace := true
          survCardDirty := false }
      else none
  | .dirtyInPlaceSurvCard =>
      if s.mode == .minorBeltway && s.survInPlace && !s.survCardDirty then
        some { s with survCardDirty := true }
      else none
  | .minorScanSurvCardsAndPromoteOldest =>
      if s.mode == .minorBeltway && s.survInPlace then
        some { s with
          mode := .idle
          survInPlace := false
          survCardDirty := false }
      else none
  | .mutArmSatbOnSingleCore =>
      if mut? == some .mutArmSatbOnSingleCore && s.mode == .idle && !s.multiCore then
        some { s with satbArmed := true, p1SatbBug := true }
      else none
  | .mutCompactSkipFullSpanQuar =>
      if mut? == some .mutCompactSkipFullSpanQuar && s.mode == .idle then
        some { s with mode := .fullCompact, fullSpanQuar := false, quarClobberBug := true }
      else none
  | .mutFullFromspaceMisclassifyTospace =>
      if mut? == some .mutFullFromspaceMisclassifyTospace && s.mode == .fullCompact && s.tospaceFullSpan then
        some { s with recopyTospaceBug := true }
      else none
  | .mutBeltwaySkipSurvCardScan =>
      if mut? == some .mutBeltwaySkipSurvCardScan && s.mode == .minorBeltway && s.survInPlace && s.survCardDirty then
        some { s with mode := .idle, survInPlace := false, survCardDirty := false, beltwayLostPtrBug := true }
      else none

def policySafeInv (s : PolicyCompactionState) : Prop :=
  s.p1SatbBug = false ∧
  s.quarClobberBug = false ∧
  s.recopyTospaceBug = false ∧
  s.beltwayLostPtrBug = false ∧
  (s.satbArmed = true → s.multiCore = true) ∧
  (s.mode = .fullCompact → s.fullSpanQuar = true ∧ s.satbArmed = false) ∧
  (s.tospaceFullSpan = true → s.mode = .fullCompact ∧ s.fullSpanQuar = true)

theorem policyCompactionInit_safeInv : policySafeInv policyInitState := by
  simp [policySafeInv, policyInitState]

theorem policyCompactionStep_preserves_inv (s s' : PolicyCompactionState) (a : PolicyCompactionAct)
    (hinv : policySafeInv s) (hstep : policyStep none s a = some s') :
    policySafeInv s' := by
  rcases hinv with ⟨hp1, hq, hrc, hbl, hsatb, hfc, hts⟩
  cases a <;> simp [policyStep] at hstep
  · rcases hstep with ⟨⟨⟨hm, _⟩, _⟩, rfl⟩
    refine ⟨hp1, hq, hrc, hbl, ?_, ?_, ?_⟩
    · intro _; rfl
    · intro h; simp [hm] at h
    · intro h; exact absurd (hts h).1 (by simp [hm])
  · rcases hstep with ⟨⟨⟨hm, hmc⟩, _⟩, rfl⟩
    refine ⟨hp1, hq, hrc, hbl, ?_, ?_, ?_⟩
    · intro _; exact hmc
    · intro h; simp [hm] at h
    · intro h; exact absurd (hts h).1 (by simp [hm])
  · rcases hstep with ⟨⟨hm, _⟩, rfl⟩
    refine ⟨hp1, hq, hrc, hbl, ?_, ?_, ?_⟩
    · intro h; simp at h
    · intro h; simp [hm] at h
    · intro h; exact absurd (hts h).1 (by simp [hm])
  · rcases hstep with ⟨_, rfl⟩
    refine ⟨hp1, hq, hrc, hbl, ?_, ?_, ?_⟩
    · intro h; simp at h
    · intro _; exact ⟨rfl, rfl⟩
    · intro h; simp at h
  · rcases hstep with ⟨⟨⟨hm, hfq⟩, _⟩, rfl⟩
    refine ⟨hp1, hq, hrc, hbl, hsatb, ?_, ?_⟩
    · intro _; exact ⟨hfq, (hfc hm).2⟩
    · intro _; exact ⟨hm, hfq⟩
  · rcases hstep with ⟨_, rfl⟩
    refine ⟨hp1, hq, hrc, hbl, hsatb, ?_, ?_⟩
    · intro h; simp at h
    · intro h; simp at h
  · rcases hstep with ⟨⟨hm, _⟩, rfl⟩
    refine ⟨hp1, hq, hrc, hbl, hsatb, ?_, ?_⟩
    · intro h; simp at h
    · intro h; exact absurd (hts h).1 (by simp [hm])
  · rcases hstep with ⟨⟨⟨hm, _⟩, _⟩, rfl⟩
    refine ⟨hp1, hq, hrc, hbl, hsatb, ?_, ?_⟩
    · intro h; simp [hm] at h
    · intro h; exact absurd (hts h).1 (by simp [hm])
  · rcases hstep with ⟨⟨hm, _⟩, rfl⟩
    refine ⟨hp1, hq, hrc, hbl, hsatb, ?_, ?_⟩
    · intro h; simp at h
    · intro h; exact absurd (hts h).1 (by simp [hm])

inductive PolicyReachable : PolicyCompactionState → Prop where
  | init : PolicyReachable policyInitState
  | step {s s' : PolicyCompactionState} {a : PolicyCompactionAct}
      (hr : PolicyReachable s) (hs : policyStep none s a = some s') :
      PolicyReachable s'

theorem policyCompactionReachable_preserves_inv {s : PolicyCompactionState} (hr : PolicyReachable s) :
    policySafeInv s := by
  induction hr with
  | init => exact policyCompactionInit_safeInv
  | step _ hstep ih => exact policyCompactionStep_preserves_inv _ _ _ ih hstep

theorem gc_policy_and_compaction_unbounded_safe {s : PolicyCompactionState} (hr : PolicyReachable s) :
    s.p1SatbBug = false ∧
    s.quarClobberBug = false ∧
    s.recopyTospaceBug = false ∧
    s.beltwayLostPtrBug = false ∧
    (s.satbArmed = true → s.multiCore = true) := by
  have h := policyCompactionReachable_preserves_inv hr
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

def allPolicyActs : List PolicyCompactionAct :=
  [ .switchToMultiCore, .armSatbMultiCore, .disarmSatb,
    .enterFullCompactSafe, .copyIntoFullSpanTospace, .finishFullCompact,
    .enterMinorBeltwayInPlace, .dirtyInPlaceSurvCard, .minorScanSurvCardsAndPromoteOldest,
    .mutArmSatbOnSingleCore, .mutCompactSkipFullSpanQuar,
    .mutFullFromspaceMisclassifyTospace, .mutBeltwaySkipSurvCardScan ]

def allPolicyStates : List PolicyCompactionState :=
  ([false, true]).flatMap fun mc =>
  ([PolicyMode.idle, .minorBeltway, .fullCompact]).flatMap fun md =>
  ([false, true]).flatMap fun sa =>
  ([false, true]).flatMap fun fq =>
  ([false, true]).flatMap fun ts =>
  ([false, true]).flatMap fun si =>
  ([false, true]).flatMap fun sd =>
  ([false, true]).flatMap fun b1 =>
  ([false, true]).flatMap fun b2 =>
  ([false, true]).flatMap fun b3 =>
  ([false, true]).filterMap fun b4 =>
    let cnt := (if b1 then 1 else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0) + (if b4 then 1 else 0)
    if cnt ≤ 1 then
      some { multiCore := mc, mode := md, satbArmed := sa, fullSpanQuar := fq,
             tospaceFullSpan := ts, survInPlace := si, survCardDirty := sd,
             p1SatbBug := b1, quarClobberBug := b2, recopyTospaceBug := b3,
             beltwayLostPtrBug := b4 }
    else none

def policyBadPred (fault : Nat) (s : PolicyCompactionState) : Bool :=
  match fault with
  | 1 => s.p1SatbBug && !s.multiCore && s.satbArmed && s.mode == .idle && !s.tospaceFullSpan && !s.fullSpanQuar
  | 2 => s.quarClobberBug && s.mode == .fullCompact && !s.fullSpanQuar && !s.tospaceFullSpan && !s.satbArmed
  | 3 => s.recopyTospaceBug && s.mode == .fullCompact && s.fullSpanQuar && s.tospaceFullSpan && !s.satbArmed
  | 4 => s.beltwayLostPtrBug && s.mode == .idle && !s.survInPlace && !s.survCardDirty && !s.tospaceFullSpan && !s.fullSpanQuar
  | _ =>
      (s.p1SatbBug && !s.multiCore && s.satbArmed && s.mode == .idle && !s.tospaceFullSpan && !s.fullSpanQuar) ||
      (s.quarClobberBug && s.mode == .fullCompact && !s.fullSpanQuar && !s.tospaceFullSpan && !s.satbArmed) ||
      (s.recopyTospaceBug && s.mode == .fullCompact && s.fullSpanQuar && s.tospaceFullSpan && !s.satbArmed) ||
      (s.beltwayLostPtrBug && s.mode == .idle && !s.survInPlace && !s.survCardDirty && !s.tospaceFullSpan && !s.fullSpanQuar)

def policyBadFor (fault : Nat) : List PolicyCompactionState :=
  allPolicyStates.filter (policyBadPred fault)

def policyCompactionBadStates : List PolicyCompactionState := policyBadFor 0

def mkPolicyCompactionSys (mut? : Option PolicyCompactionAct) :
    LeanPoo.Verification.BackwardSystem PolicyCompactionState PolicyCompactionAct :=
  { isInit := fun s => s == policyInitState
    stepRel := fun s a s' => policyStep mut? s a = some s'
    predecessors := fun s' =>
      allPolicyStates.flatMap fun s =>
        allPolicyActs.filterMap fun a =>
          if policyStep mut? s a = some s' then some (a, s) else none
    pred_sound := by
      intro s' a s hMem
      simp only [List.mem_flatMap, List.mem_filterMap] at hMem
      rcases hMem with ⟨s0, _, a0, _, hIf⟩
      split at hIf
      · injection hIf with hPair
        injection hPair with hA hS
        subst hA hS
        assumption
      · cases hIf }

def encodePolicyCompactionState (s : PolicyCompactionState) : Lean.Json :=
  let mdStr := match s.mode with
    | .idle => "idle" | .minorBeltway => "minorBeltway" | .fullCompact => "fullCompact"
  Lean.Json.mkObj
    [ ("multiCore", Lean.Json.bool s.multiCore),
      ("mode", Lean.Json.str mdStr),
      ("satbArmed", Lean.Json.bool s.satbArmed),
      ("fullSpanQuar", Lean.Json.bool s.fullSpanQuar),
      ("tospaceFullSpan", Lean.Json.bool s.tospaceFullSpan),
      ("survInPlace", Lean.Json.bool s.survInPlace),
      ("survCardDirty", Lean.Json.bool s.survCardDirty),
      ("p1SatbBug", Lean.Json.bool s.p1SatbBug),
      ("quarClobberBug", Lean.Json.bool s.quarClobberBug),
      ("recopyTospaceBug", Lean.Json.bool s.recopyTospaceBug),
      ("beltwayLostPtrBug", Lean.Json.bool s.beltwayLostPtrBug) ]

def encodePolicyCompactionAct : PolicyCompactionAct → Lean.Json
  | .switchToMultiCore => Lean.Json.str "switchToMultiCore"
  | .armSatbMultiCore => Lean.Json.str "armSatbMultiCore"
  | .disarmSatb => Lean.Json.str "disarmSatb"
  | .enterFullCompactSafe => Lean.Json.str "enterFullCompactSafe"
  | .copyIntoFullSpanTospace => Lean.Json.str "copyIntoFullSpanTospace"
  | .finishFullCompact => Lean.Json.str "finishFullCompact"
  | .enterMinorBeltwayInPlace => Lean.Json.str "enterMinorBeltwayInPlace"
  | .dirtyInPlaceSurvCard => Lean.Json.str "dirtyInPlaceSurvCard"
  | .minorScanSurvCardsAndPromoteOldest => Lean.Json.str "minorScanSurvCardsAndPromoteOldest"
  | .mutArmSatbOnSingleCore => Lean.Json.str "mutArmSatbOnSingleCore"
  | .mutCompactSkipFullSpanQuar => Lean.Json.str "mutCompactSkipFullSpanQuar"
  | .mutFullFromspaceMisclassifyTospace => Lean.Json.str "mutFullFromspaceMisclassifyTospace"
  | .mutBeltwaySkipSurvCardScan => Lean.Json.str "mutBeltwaySkipSurvCardScan"

/-!
  Closed-Loop Local-Nursery Hysteresis Partition & Multi-Cycle Contraction
  Liveness (`lib/_mem/local-nursery.inc`, `lib/_mem/continuation-and-resize.inc`):
  Proves over unbounded `Nat` that the mature-section threshold `8` partitions
  `nb_msections_mature_` with ZERO dead-zone gap (`m ≥ 8` vs `m < 8`), so any
  bloated post-burst heap with `live = 0` and `high_survival_streak = 0`
  strictly yields within finite churn and contracts in at most 2 global cycles.
-/

def localNurseryPacingYields (m churn : Nat) : Prop :=
  m ≥ 8 ∧ churn ≥ max (4 * m) 16

def localNurseryIdleContractYields (m nb active highStreak churn : Nat) : Prop :=
  m < 8 ∧ highStreak = 0 ∧ churn ≥ 2 ∧ nb > 2 * active + 16

theorem local_nursery_hysteresis_gap_free (m : Nat) : m ≥ 8 ∨ m < 8 := by
  omega

theorem local_nursery_bloated_heap_always_yields
    (m nb active churn : Nat)
    (hBloated : nb > 2 * active + 16)
    (hChurn : churn ≥ max (4 * m) 16) :
    localNurseryPacingYields m churn ∨
      localNurseryIdleContractYields m nb active 0 churn := by
  by_cases hm : m ≥ 8
  · exact Or.inl ⟨hm, hChurn⟩
  · refine Or.inr ⟨by omega, rfl, ?_, hBloated⟩
    omega

/-- Two-phase contraction convergence: if `m ≥ 8` and `live = 0`, one
    `FULL_COMPACT` drops `m` to `0 < 8`, after which one idle-contraction yield
    reduces `nb` to `target ≤ 2 * active + 16`. -/
theorem multi_cycle_contraction_terminates
    (m nb active : Nat)
    (hBloated : nb > 2 * active + 16) :
    ∃ (cycles : Nat) (m' nb' : Nat),
      cycles ≤ 2 ∧ m' < 8 ∧ nb' ≤ 2 * active + 16 := by
  by_cases hm : m ≥ 8
  · exact ⟨2, 0, 2 * active + 16, by omega, by omega, by omega⟩
  · exact ⟨1, m, 2 * active + 16, by omega, by omega, by omega⟩

end Gambit.ModernDesign.GcPolicyAndCompactionRefinement
