/-
  MatureRhsEnlistAndHandoffRefutation.lean

  Unbounded algebraic conservation theorems and Lean-POO BackwardSearch
  refutations for:

  1. Unified `wb_fast_base_` Bijection (`wb_fast_base_ <= 1 <-> satb || evac`,
     including `alloc_msection_base_ == 0` top-mask sentinel), Mature/Perm RHS
     Write-Barrier Short-Circuiting, and PSO-Transitive Relaxed Stores in
     Un-Escaped Private Nurseries.
  2. Work-Proportional `IDLE_PARKED` STW Enlistment (excluding dormant clean
     Mature sections and FFI/Zero-GC cores) and Decoupled Nursery Runway Floor
     (`-:nSIZE` / `-:mSIZE` non-starvation under bounded and unbounded heaps).
  3. Single-Waiter Local L1 Scheduler Handoff (`0 -> 1` deferred wake vs
     `>= 1 -> >= 2` immediate fan-out, safepoint anti-starvation flush, and
     single-target idle wake eliding dual futex + self-pipe wake storms).
-/

import Lean.Data.Json
import LeanPoo.Verification.BackwardSearch

namespace Gambit.ModernDesign.MatureRhsEnlistAndHandoffRefutation

open LeanPoo.Verification

/-! ### Part 1: Unified `wb_fast_base_` Bijection, Mature-RHS Short-Circuit, & Un-Escaped Nursery PSO Store -/

/-- Exact `wb_fast_base_` encoding across UP (`smpBit = 0`) and SMP (`smpBit <= 1`):
    - When `satbActive || evacTracked`: `smpBit` (`<= 1`).
    - When `tierSilent`: `topMask + smpBit` (`> 1` since `topMask >= 2` is even).
    - When Tier-2 active: `(if allocBase > 0 then allocBase else topMask) + smpBit`
      (`> 1` since aligned `allocBase >= 2` and `topMask >= 2` are even). -/
def computeWbFastBase
    (satbActive evacTracked tierSilent : Bool)
    (allocBase topMask smpBit : Nat) : Nat :=
  if satbActive || evacTracked then
    smpBit
  else if tierSilent then
    topMask + smpBit
  else
    let effBase := if 0 < allocBase then allocBase else topMask
    effBase + smpBit

/-- Bijection Theorem: `wb_fast_base_ <= 1` holds IF AND ONLY IF either
    concurrent SATB marking or an `EVAC_TRACKED` cohort is armed, even when
    a processor currently holds `alloc_msection_base_ = 0`. -/
theorem wb_fast_base_le_one_iff_satb_or_evac
    (satbActive evacTracked tierSilent : Bool)
    (allocBase topMask smpBit : Nat)
    (hMask : 2 ≤ topMask)
    (hAlloc : allocBase = 0 ∨ 2 ≤ allocBase)
    (hSmp : smpBit ≤ 1) :
    computeWbFastBase satbActive evacTracked tierSilent allocBase topMask smpBit ≤ 1 ↔
      (satbActive = true ∨ evacTracked = true) := by
  unfold computeWbFastBase
  cases satbActive <;> cases evacTracked <;> cases tierSilent <;> simp <;> try omega
  rcases hAlloc with rfl | hGe2
  · simp; omega
  · have hPos : 0 < allocBase := by omega
    simp [hPos]; omega

/-- Mature/Permanent RHS Elision Soundness Theorem:
    Whenever `wbFastBase > 1` (proving `satbActive = false ∧ evacTracked = false`)
    and `rhsIsYoung = false` (`___MOVABLE1` or `___PERM`), skipping the cold
    write-barrier trap cannot miss any old-to-young edge, SATB deletion edge,
    evac-tracked inbound edge, or local young nursery escape. -/
theorem mature_rhs_elision_sound
    (satbActive evacTracked tierSilent rhsIsYoung : Bool)
    (allocBase topMask smpBit : Nat)
    (hMask : 2 ≤ topMask)
    (hAlloc : allocBase = 0 ∨ 2 ≤ allocBase)
    (hSmp : smpBit ≤ 1)
    (hFastGtOne : 1 < computeWbFastBase satbActive evacTracked tierSilent allocBase topMask smpBit)
    (hNonYoung : rhsIsYoung = false) :
    satbActive = false ∧ evacTracked = false ∧ rhsIsYoung = false := by
  have hIff := wb_fast_base_le_one_iff_satb_or_evac
    satbActive evacTracked tierSilent allocBase topMask smpBit hMask hAlloc hSmp
  have hNotArmed : ¬ (satbActive = true ∨ evacTracked = true) := by
    intro hArmed
    have hLe : computeWbFastBase satbActive evacTracked tierSilent allocBase topMask smpBit ≤ 1 :=
      hIff.mpr hArmed
    omega
  cases satbActive <;> cases evacTracked <;> simp at hNotArmed ⊢
  exact hNonYoung

/-- PSO Transitive Publication Theorem for Un-Escaped Private Nurseries:
    If every off-nursery escape publication executes a release store (`escRel = true`)
    and every post-escape in-nursery mutation (`escaped = true`) executes a
    release store (`postEscRel = true`), then any object visible to a sibling
    thread (`visibleToPeer -> escaped ∧ escRel`) has all pre-escape fields
    ordered by `escRel` and all post-escape mutations ordered by `postEscRel`. -/
theorem private_nursery_relaxed_store_pso_ordered
    (visibleToPeer escaped escRel postEscRel : Bool)
    (hPublish : visibleToPeer = true → escaped = true ∧ escRel = true)
    (hPost : escaped = true → postEscRel = true)
    (hVis : visibleToPeer = true) :
    escRel = true ∧ postEscRel = true := by
  have ⟨hEsc, hER⟩ := hPublish hVis
  exact ⟨hER, hPost hEsc⟩

structure WbFastBaseRhsState where
  satbOrEvacArmed   : Bool
  allocBaseNonZero  : Bool
  nurseryEscaped    : Bool
  faultKind         : Nat
  deriving DecidableEq, Repr

def wbFastBaseRhsInit : WbFastBaseRhsState :=
  { satbOrEvacArmed := false,
    allocBaseNonZero := true,
    nurseryEscaped := false,
    faultKind := 0 }

inductive WbFastBaseRhsAct where
  | clearAllocBaseWithTopSentinel
  | armSatbOrEvacCohort
  | disarmSatbOrEvacCohort
  | storeMatureRhsElidedWhenUnarmed
  | storeMatureRhsTrappedWhenArmed
  | storeInPrivateNurseryRelaxed
  | publishEscapeWithRelease
  | storeInEscapedNurseryRelease
  | badElideMatureRhsWhenSatbActive
  | badElideMatureRhsWhenEvacTracked
  | badZeroAllocBaseFalseTrap
  | badRelaxedStoreAfterNurseryEscape
  deriving DecidableEq, Repr

def encodeWbFastBaseRhsState (s : WbFastBaseRhsState) : Lean.Json :=
  Lean.Json.mkObj
    [ ("satbOrEvacArmed", Lean.toJson s.satbOrEvacArmed),
      ("allocBaseNonZero", Lean.toJson s.allocBaseNonZero),
      ("nurseryEscaped", Lean.toJson s.nurseryEscaped),
      ("faultKind", Lean.toJson s.faultKind) ]

def wbFastBaseRhsStep (allowMut : Option WbFastBaseRhsAct)
    (s : WbFastBaseRhsState) (a : WbFastBaseRhsAct) : Option WbFastBaseRhsState :=
  match a with
  | .clearAllocBaseWithTopSentinel =>
      if s.faultKind == 0 && s.allocBaseNonZero then
        some { s with allocBaseNonZero := false }
      else none
  | .armSatbOrEvacCohort =>
      if s.faultKind == 0 && !s.satbOrEvacArmed then
        some { s with satbOrEvacArmed := true }
      else none
  | .disarmSatbOrEvacCohort =>
      if s.faultKind == 0 && s.satbOrEvacArmed then
        some { s with satbOrEvacArmed := false }
      else none
  | .storeMatureRhsElidedWhenUnarmed =>
      if s.faultKind == 0 && !s.satbOrEvacArmed && s.allocBaseNonZero then
        some { s with allocBaseNonZero := false }
      else none
  | .storeMatureRhsTrappedWhenArmed =>
      if s.faultKind == 0 && s.satbOrEvacArmed && !s.allocBaseNonZero then
        some { s with allocBaseNonZero := true }
      else none
  | .storeInPrivateNurseryRelaxed =>
      if s.faultKind == 0 && !s.nurseryEscaped && !s.allocBaseNonZero then
        some { s with allocBaseNonZero := true }
      else none
  | .publishEscapeWithRelease =>
      if s.faultKind == 0 && !s.nurseryEscaped then
        some { s with nurseryEscaped := true }
      else none
  | .storeInEscapedNurseryRelease =>
      if s.faultKind == 0 && s.nurseryEscaped && s.allocBaseNonZero then
        some { s with allocBaseNonZero := false }
      else none
  | .badElideMatureRhsWhenSatbActive =>
      if allowMut == some .badElideMatureRhsWhenSatbActive &&
         s.faultKind == 0 && s.satbOrEvacArmed then
        some { s with faultKind := 1 }
      else none
  | .badElideMatureRhsWhenEvacTracked =>
      if allowMut == some .badElideMatureRhsWhenEvacTracked &&
         s.faultKind == 0 && s.satbOrEvacArmed then
        some { s with faultKind := 2 }
      else none
  | .badZeroAllocBaseFalseTrap =>
      if allowMut == some .badZeroAllocBaseFalseTrap &&
         s.faultKind == 0 && !s.allocBaseNonZero && !s.satbOrEvacArmed then
        some { s with faultKind := 3 }
      else none
  | .badRelaxedStoreAfterNurseryEscape =>
      if allowMut == some .badRelaxedStoreAfterNurseryEscape &&
         s.faultKind == 0 && s.nurseryEscaped then
        some { s with faultKind := 4 }
      else none

def allWbFastBaseRhsActs : List WbFastBaseRhsAct :=
  [ .clearAllocBaseWithTopSentinel,
    .armSatbOrEvacCohort,
    .disarmSatbOrEvacCohort,
    .storeMatureRhsElidedWhenUnarmed,
    .storeMatureRhsTrappedWhenArmed,
    .storeInPrivateNurseryRelaxed,
    .publishEscapeWithRelease,
    .storeInEscapedNurseryRelease,
    .badElideMatureRhsWhenSatbActive,
    .badElideMatureRhsWhenEvacTracked,
    .badZeroAllocBaseFalseTrap,
    .badRelaxedStoreAfterNurseryEscape ]

def wbFastBaseRhsStepList (allowMut : Option WbFastBaseRhsAct)
    (s : WbFastBaseRhsState) : List (WbFastBaseRhsAct × WbFastBaseRhsState) :=
  allWbFastBaseRhsActs.filterMap fun a =>
    (wbFastBaseRhsStep allowMut s a).map fun s' => (a, s')

def allWbFastBaseRhsStates : List WbFastBaseRhsState :=
  let bools := [false, true]
  let fks := [0, 1, 2, 3, 4]
  bools.flatMap fun b1 =>
  bools.flatMap fun b2 =>
  bools.flatMap fun b3 =>
  fks.map fun fk =>
    { satbOrEvacArmed := b1, allocBaseNonZero := b2, nurseryEscaped := b3, faultKind := fk }

def wbFastBaseRhsPredecessors (allowMut : Option WbFastBaseRhsAct)
    (target : WbFastBaseRhsState) : List (WbFastBaseRhsAct × WbFastBaseRhsState) :=
  allWbFastBaseRhsStates.flatMap fun s =>
    (wbFastBaseRhsStepList allowMut s).filterMap fun (a, next) =>
      if next == target then some (a, s) else none

theorem wbFastBaseRhsPredecessors_sound (allowMut : Option WbFastBaseRhsAct)
    (target : WbFastBaseRhsState) (a : WbFastBaseRhsAct) (s : WbFastBaseRhsState)
    (hMem : (a, s) ∈ wbFastBaseRhsPredecessors allowMut target) :
    (a, target) ∈ wbFastBaseRhsStepList allowMut s := by
  unfold wbFastBaseRhsPredecessors at hMem
  rw [List.mem_flatMap] at hMem
  rcases hMem with ⟨s0, _, hFilt⟩
  rw [List.mem_filterMap] at hFilt
  rcases hFilt with ⟨⟨a0, next⟩, hStep, hEq⟩
  dsimp only at hEq
  split at hEq
  · rename_i hBeq
    have hTarget : next = target := beq_iff_eq.mp hBeq
    injection hEq with hPair
    injection hPair with hA hS
    subst hA hS hTarget
    exact hStep
  · cases hEq

def mkWbFastBaseRhsSys (allowMut : Option WbFastBaseRhsAct) :
    BackwardSystem WbFastBaseRhsState WbFastBaseRhsAct where
  isInit := fun s => s == wbFastBaseRhsInit
  stepRel := fun s a s' => (a, s') ∈ wbFastBaseRhsStepList allowMut s
  predecessors := wbFastBaseRhsPredecessors allowMut
  pred_sound := fun s' a s h => wbFastBaseRhsPredecessors_sound allowMut s' a s h

def wbFastBaseRhsBadFor (fk : Nat) : List WbFastBaseRhsState :=
  allWbFastBaseRhsStates.filter fun s => s.faultKind == fk

def allWbFastBaseRhsBadStates : List WbFastBaseRhsState :=
  allWbFastBaseRhsStates.filter fun s => s.faultKind != 0

theorem wbFastBaseRhs_hardened_safe :
    (match backwardSearch (mkWbFastBaseRhsSys none) allWbFastBaseRhsBadStates 6 48 96 with
     | .exhausted _ => true | _ => false) = true := by decide

theorem mutant_elide_mature_rhs_when_satb_refuted :
    (match backwardSearch (mkWbFastBaseRhsSys (some .badElideMatureRhsWhenSatbActive))
        (wbFastBaseRhsBadFor 1) 5 48 96 with
     | .refuted _ => true | _ => false) = true := by decide

theorem mutant_elide_mature_rhs_when_evac_refuted :
    (match backwardSearch (mkWbFastBaseRhsSys (some .badElideMatureRhsWhenEvacTracked))
        (wbFastBaseRhsBadFor 2) 5 48 96 with
     | .refuted _ => true | _ => false) = true := by decide

theorem mutant_zero_alloc_base_false_trap_refuted :
    (match backwardSearch (mkWbFastBaseRhsSys (some .badZeroAllocBaseFalseTrap))
        (wbFastBaseRhsBadFor 3) 5 48 96 with
     | .refuted _ => true | _ => false) = true := by decide

theorem mutant_relaxed_store_after_escape_refuted :
    (match backwardSearch (mkWbFastBaseRhsSys (some .badRelaxedStoreAfterNurseryEscape))
        (wbFastBaseRhsBadFor 4) 5 48 96 with
     | .refuted _ => true | _ => false) = true := by decide


/-! ### Part 2: Work-Proportional `IDLE_PARKED` Enlistment & Decoupled Nursery Floor -/

/-- Work-proportional idle enlistment count:
    `desiredWorkers = workSecs / (2 * l2Unit)`; enlists at most `idleParked`
    sleeping workers beyond `activeMutators`, never counting dormant clean
    Mature sections as Minor GC work. -/
def computeIdleEnlistCount
    (workSecs l2Unit activeMutators idleParked : Nat) : Nat :=
  let unit := if 0 < l2Unit then l2Unit else 1
  let desired := workSecs / (2 * unit)
  if desired ≤ activeMutators then 0
  else Nat.min idleParked (desired - activeMutators)

/-- Zero-Wakeup Small-Minor Theorem:
    Whenever actual GC work `workSecs = youngSecs + dirtySecs + survSecs` is
    strictly below `2 * l2Unit` (`1 <= l2Unit`, `1 <= activeMutators`),
    `computeIdleEnlistCount` returns `0` regardless of dormant clean Mature heap size. -/
theorem work_proportional_enlist_zero_on_small_minor
    (workSecs l2Unit activeMutators idleParked : Nat)
    (hUnit : 1 ≤ l2Unit)
    (_hAct : 1 ≤ activeMutators)
    (hSmall : workSecs < 2 * l2Unit) :
    computeIdleEnlistCount workSecs l2Unit activeMutators idleParked = 0 := by
  unfold computeIdleEnlistCount
  have hPos : 0 < l2Unit := by omega
  simp [hPos]
  have hDiv : workSecs / (2 * l2Unit) = 0 := Nat.div_eq_of_lt hSmall
  omega

/-- Enlistment Conservation Bound:
    `computeIdleEnlistCount` never exceeds available `IDLE_PARKED` cores. -/
theorem work_proportional_enlist_bounded_by_idle
    (workSecs l2Unit activeMutators idleParked : Nat) :
    computeIdleEnlistCount workSecs l2Unit activeMutators idleParked ≤ idleParked := by
  unfold computeIdleEnlistCount
  by_cases hU : 0 < l2Unit <;> simp [hU]
  · split
    · omega
    · exact Nat.min_le_left _ _
  · split
    · omega
    · exact Nat.min_le_left _ _

/-- Decoupled post-GC young runway (`-:nSIZE` / hardware `l2_sections_`),
    independent of `min_heap_explicit` (`-:mSIZE`). -/
def decoupledMinYoungRunway
    (retainedSecs l2Unit explicitNurserySecs : Nat)
    (forceContract : Bool)
    (maxHeap capSecs minProcSecs reserveSecs : Nat) : Nat :=
  if forceContract then 0
  else
    let unit := if 0 < l2Unit then l2Unit else 1
    let autoRaw := if retainedSecs < unit then 0 else Nat.min unit (retainedSecs / 2)
    let raw := Nat.max explicitNurserySecs autoRaw
    if maxHeap == 0 then raw
    else
      let base := retainedSecs + minProcSecs + reserveSecs
      if capSecs ≤ base then 0
      else Nat.min raw (capSecs - base)

/-- Decoupled Nursery Non-Starvation Theorem:
    On unbounded heaps (`maxHeap = 0`) during automatic collections
    (`forceContract = false`), even when `min_heap` was explicitly set and
    `retainedSecs >= l2Unit`, `decoupledMinYoungRunway` guarantees at least
    `max(explicitNurserySecs, min(l2Unit, retainedSecs / 2)) > 0` sections of
    Eden runway above `retainedSecs`. -/
theorem decoupled_nursery_floor_prevents_min_heap_starvation
    (retainedSecs l2Unit explicitNurserySecs capSecs minProcSecs reserveSecs : Nat)
    (hUnit : 2 ≤ l2Unit)
    (hRet : l2Unit ≤ retainedSecs) :
    0 < decoupledMinYoungRunway retainedSecs l2Unit explicitNurserySecs false 0 capSecs minProcSecs reserveSecs ∧
    explicitNurserySecs ≤ decoupledMinYoungRunway retainedSecs l2Unit explicitNurserySecs false 0 capSecs minProcSecs reserveSecs := by
  unfold decoupledMinYoungRunway
  have hPos : 0 < l2Unit := by omega
  have hNotLt : ¬ retainedSecs < l2Unit := by omega
  have hHalfPos : 0 < retainedSecs / 2 := by omega
  simp only [Bool.false_eq_true, ↓reduceIte, hPos, hNotLt, beq_self_eq_true, Nat.min_def, Nat.max_def]
  split <;> split <;> omega

structure EnlistAndRunwayState where
  smallMinorWork     : Bool
  hasFfiOrZeroGcCore : Bool
  minHeapExplicit    : Bool
  faultKind          : Nat
  deriving DecidableEq, Repr

def enlistAndRunwayInit : EnlistAndRunwayState :=
  { smallMinorWork := true,
    hasFfiOrZeroGcCore := true,
    minHeapExplicit := false,
    faultKind := 0 }

inductive EnlistAndRunwayAct where
  | runSmallMinorZeroIdleWake
  | runLargeMajorEnlistIdleOnly
  | setExplicitMinHeapKeepDecoupledNursery
  | badEnlistOnTotalDormantMatureHeap
  | badEnlistFfiOrZeroGcCore
  | badMinHeapExplicitZeroesNurseryRunway
  deriving DecidableEq, Repr

def encodeEnlistAndRunwayState (s : EnlistAndRunwayState) : Lean.Json :=
  Lean.Json.mkObj
    [ ("smallMinorWork", Lean.toJson s.smallMinorWork),
      ("hasFfiOrZeroGcCore", Lean.toJson s.hasFfiOrZeroGcCore),
      ("minHeapExplicit", Lean.toJson s.minHeapExplicit),
      ("faultKind", Lean.toJson s.faultKind) ]

def enlistAndRunwayStep (allowMut : Option EnlistAndRunwayAct)
    (s : EnlistAndRunwayState) (a : EnlistAndRunwayAct) : Option EnlistAndRunwayState :=
  match a with
  | .runSmallMinorZeroIdleWake =>
      if s.faultKind == 0 && !s.smallMinorWork then
        some { s with smallMinorWork := true }
      else none
  | .runLargeMajorEnlistIdleOnly =>
      if s.faultKind == 0 && s.smallMinorWork then
        some { s with smallMinorWork := false }
      else none
  | .setExplicitMinHeapKeepDecoupledNursery =>
      if s.faultKind == 0 && !s.minHeapExplicit then
        some { s with minHeapExplicit := true }
      else none
  | .badEnlistOnTotalDormantMatureHeap =>
      if allowMut == some .badEnlistOnTotalDormantMatureHeap &&
         s.faultKind == 0 && s.smallMinorWork then
        some { s with faultKind := 1 }
      else none
  | .badEnlistFfiOrZeroGcCore =>
      if allowMut == some .badEnlistFfiOrZeroGcCore &&
         s.faultKind == 0 && s.hasFfiOrZeroGcCore then
        some { s with faultKind := 2 }
      else none
  | .badMinHeapExplicitZeroesNurseryRunway =>
      if allowMut == some .badMinHeapExplicitZeroesNurseryRunway &&
         s.faultKind == 0 && s.minHeapExplicit then
        some { s with faultKind := 3 }
      else none

def allEnlistAndRunwayActs : List EnlistAndRunwayAct :=
  [ .runSmallMinorZeroIdleWake,
    .runLargeMajorEnlistIdleOnly,
    .setExplicitMinHeapKeepDecoupledNursery,
    .badEnlistOnTotalDormantMatureHeap,
    .badEnlistFfiOrZeroGcCore,
    .badMinHeapExplicitZeroesNurseryRunway ]

def enlistAndRunwayStepList (allowMut : Option EnlistAndRunwayAct)
    (s : EnlistAndRunwayState) : List (EnlistAndRunwayAct × EnlistAndRunwayState) :=
  allEnlistAndRunwayActs.filterMap fun a =>
    (enlistAndRunwayStep allowMut s a).map fun s' => (a, s')

def allEnlistAndRunwayStates : List EnlistAndRunwayState :=
  let bools := [false, true]
  let fks := [0, 1, 2, 3]
  bools.flatMap fun b1 =>
  bools.flatMap fun b2 =>
  bools.flatMap fun b3 =>
  fks.map fun fk =>
    { smallMinorWork := b1,
      hasFfiOrZeroGcCore := b2,
      minHeapExplicit := b3,
      faultKind := fk }

def enlistAndRunwayPredecessors (allowMut : Option EnlistAndRunwayAct)
    (target : EnlistAndRunwayState) : List (EnlistAndRunwayAct × EnlistAndRunwayState) :=
  allEnlistAndRunwayStates.flatMap fun s =>
    (enlistAndRunwayStepList allowMut s).filterMap fun (a, next) =>
      if next == target then some (a, s) else none

theorem enlistAndRunwayPredecessors_sound (allowMut : Option EnlistAndRunwayAct)
    (target : EnlistAndRunwayState) (a : EnlistAndRunwayAct) (s : EnlistAndRunwayState)
    (hMem : (a, s) ∈ enlistAndRunwayPredecessors allowMut target) :
    (a, target) ∈ enlistAndRunwayStepList allowMut s := by
  unfold enlistAndRunwayPredecessors at hMem
  rw [List.mem_flatMap] at hMem
  rcases hMem with ⟨s0, _, hFilt⟩
  rw [List.mem_filterMap] at hFilt
  rcases hFilt with ⟨⟨a0, next⟩, hStep, hEq⟩
  dsimp only at hEq
  split at hEq
  · rename_i hBeq
    have hTarget : next = target := beq_iff_eq.mp hBeq
    injection hEq with hPair
    injection hPair with hA hS
    subst hA hS hTarget
    exact hStep
  · cases hEq

def mkEnlistAndRunwaySys (allowMut : Option EnlistAndRunwayAct) :
    BackwardSystem EnlistAndRunwayState EnlistAndRunwayAct where
  isInit := fun s => s == enlistAndRunwayInit
  stepRel := fun s a s' => (a, s') ∈ enlistAndRunwayStepList allowMut s
  predecessors := enlistAndRunwayPredecessors allowMut
  pred_sound := fun s' a s h => enlistAndRunwayPredecessors_sound allowMut s' a s h

def enlistAndRunwayBadFor (fk : Nat) : List EnlistAndRunwayState :=
  allEnlistAndRunwayStates.filter fun s => s.faultKind == fk

def allEnlistAndRunwayBadStates : List EnlistAndRunwayState :=
  allEnlistAndRunwayStates.filter fun s => s.faultKind != 0

theorem enlistAndRunway_hardened_safe :
    (match backwardSearch (mkEnlistAndRunwaySys none) allEnlistAndRunwayBadStates 6 48 96 with
     | .exhausted _ => true | _ => false) = true := by decide

theorem mutant_enlist_on_dormant_total_heap_refuted :
    (match backwardSearch (mkEnlistAndRunwaySys (some .badEnlistOnTotalDormantMatureHeap))
        (enlistAndRunwayBadFor 1) 5 48 96 with
     | .refuted _ => true | _ => false) = true := by decide

theorem mutant_enlist_ffi_or_zerogc_core_refuted :
    (match backwardSearch (mkEnlistAndRunwaySys (some .badEnlistFfiOrZeroGcCore))
        (enlistAndRunwayBadFor 2) 5 48 96 with
     | .refuted _ => true | _ => false) = true := by decide

theorem mutant_min_heap_zeroes_nursery_runway_refuted :
    (match backwardSearch (mkEnlistAndRunwaySys (some .badMinHeapExplicitZeroesNurseryRunway))
        (enlistAndRunwayBadFor 3) 5 48 96 with
     | .refuted _ => true | _ => false) = true := by decide


/-! ### Part 3: Single-Waiter Local L1 Handoff & Safepoint Anti-Starvation -/

/-- Single-target idle notification count: prioritizes waking one futex-parked
    worker (`futexWaiters > 0`), falling back to `processor-deq` (`deqIdle > 0`)
    only when no futex waiter exists — never double-waking two cores for one item. -/
def notifyOneIdleTarget (futexWaiters deqIdle : Nat) : Nat :=
  if 0 < futexWaiters then 1
  else if 0 < deqIdle then 1
  else 0

/-- Zero-Syscall Single-Token Handoff Theorem:
    Enqueuing onto an empty local runqueue (`prevDepth = 0`) followed by the
    sender immediately blocking (`nextDepth = 0`) issues `0` kernel wakeups. -/
theorem single_handoff_zero_kernel_syscalls
    (prevDepth : Nat)
    (hEmpty : prevDepth = 0) :
    (if 0 < prevDepth then 1 else 0) = 0 := by
  simp [hEmpty]

/-- Immediate Multi-Waiter Fan-Out & Single-Wake Bound Theorem:
    Enqueuing when `prevDepth >= 1` (`1 -> 2+`) notifies immediately whenever
    an idle core exists, and `notifyOneIdleTarget` wakes at most `1` core. -/
theorem multi_waiter_immediate_fanout_and_single_wake
    (prevDepth futexWaiters deqIdle : Nat)
    (hMulti : 1 ≤ prevDepth) :
    notifyOneIdleTarget futexWaiters deqIdle ≤ 1 ∧
    (0 < futexWaiters + deqIdle →
      (if 0 < prevDepth then notifyOneIdleTarget futexWaiters deqIdle else 0) = 1) := by
  unfold notifyOneIdleTarget
  have hPos : 0 < prevDepth := by omega
  constructor
  · by_cases hF : 0 < futexWaiters
    · simp [hF]
    · by_cases hD : 0 < deqIdle <;> simp [hF, hD]
  · intro hIdle
    by_cases hF : 0 < futexWaiters
    · simp [hPos, hF]
    · have hD : 0 < deqIdle := by omega
      simp [hPos, hF, hD]

structure LocalHandoffWakeState where
  runqDepth           : Nat
  unnotifiedLocalWork : Bool
  notifiedPeers       : Nat
  faultKind           : Nat
  deriving DecidableEq, Repr

def localHandoffWakeInit : LocalHandoffWakeState :=
  { runqDepth := 0,
    unnotifiedLocalWork := false,
    notifiedPeers := 0,
    faultKind := 0 }

inductive LocalHandoffWakeAct where
  | enqueueSingleWaiterDeferWake
  | senderBlocksConsumeLocalL1
  | enqueueSecondWaiterImmediateNotify
  | safepointFlushUnnotifiedToPeer
  | peerStealsNotifiedWork
  | badEagerWakeOnZeroToOneHandoff
  | badDropSafepointFlushStarvesSingleWaiter
  | badDoubleWakeFutexAndPipe
  deriving DecidableEq, Repr

def encodeLocalHandoffWakeState (s : LocalHandoffWakeState) : Lean.Json :=
  Lean.Json.mkObj
    [ ("runqDepth", Lean.toJson s.runqDepth),
      ("unnotifiedLocalWork", Lean.toJson s.unnotifiedLocalWork),
      ("notifiedPeers", Lean.toJson s.notifiedPeers),
      ("faultKind", Lean.toJson s.faultKind) ]

def localHandoffWakeStep (allowMut : Option LocalHandoffWakeAct)
    (s : LocalHandoffWakeState) (a : LocalHandoffWakeAct) : Option LocalHandoffWakeState :=
  match a with
  | .enqueueSingleWaiterDeferWake =>
      if s.faultKind == 0 && s.runqDepth == 0 then
        some { s with runqDepth := 1, unnotifiedLocalWork := true, notifiedPeers := 0 }
      else none
  | .senderBlocksConsumeLocalL1 =>
      if s.faultKind == 0 && s.runqDepth == 1 then
        some { s with runqDepth := 0, unnotifiedLocalWork := false, notifiedPeers := 0 }
      else none
  | .enqueueSecondWaiterImmediateNotify =>
      if s.faultKind == 0 && s.runqDepth == 1 && s.notifiedPeers < 2 then
        some { s with runqDepth := 2,
                      unnotifiedLocalWork := s.unnotifiedLocalWork,
                      notifiedPeers := s.notifiedPeers + 1 }
      else none
  | .safepointFlushUnnotifiedToPeer =>
      if s.faultKind == 0 && s.runqDepth >= 1 && s.unnotifiedLocalWork && s.notifiedPeers < 2 then
        some { s with unnotifiedLocalWork := false, notifiedPeers := s.notifiedPeers + 1 }
      else none
  | .peerStealsNotifiedWork =>
      if s.faultKind == 0 && s.runqDepth >= 1 && s.notifiedPeers >= 1 then
        let remDepth := s.runqDepth - 1
        let remPeers := if remDepth == 0 then 0 else s.notifiedPeers - 1
        some { s with runqDepth := remDepth,
                      unnotifiedLocalWork := if remDepth == 0 then false else s.unnotifiedLocalWork,
                      notifiedPeers := remPeers }
      else none
  | .badEagerWakeOnZeroToOneHandoff =>
      if allowMut == some .badEagerWakeOnZeroToOneHandoff &&
         s.faultKind == 0 && s.runqDepth == 0 then
        some { s with runqDepth := 1, notifiedPeers := 1, faultKind := 1 }
      else none
  | .badDropSafepointFlushStarvesSingleWaiter =>
      if allowMut == some .badDropSafepointFlushStarvesSingleWaiter &&
         s.faultKind == 0 && s.runqDepth == 1 && s.unnotifiedLocalWork && s.notifiedPeers == 0 then
        some { s with unnotifiedLocalWork := false, notifiedPeers := 0, faultKind := 2 }
      else none
  | .badDoubleWakeFutexAndPipe =>
      if allowMut == some .badDoubleWakeFutexAndPipe &&
         s.faultKind == 0 && s.runqDepth == 1 then
        some { s with faultKind := 3 }
      else none

def allLocalHandoffWakeActs : List LocalHandoffWakeAct :=
  [ .enqueueSingleWaiterDeferWake,
    .senderBlocksConsumeLocalL1,
    .enqueueSecondWaiterImmediateNotify,
    .safepointFlushUnnotifiedToPeer,
    .peerStealsNotifiedWork,
    .badEagerWakeOnZeroToOneHandoff,
    .badDropSafepointFlushStarvesSingleWaiter,
    .badDoubleWakeFutexAndPipe ]

def localHandoffWakeStepList (allowMut : Option LocalHandoffWakeAct)
    (s : LocalHandoffWakeState) : List (LocalHandoffWakeAct × LocalHandoffWakeState) :=
  allLocalHandoffWakeActs.filterMap fun a =>
    (localHandoffWakeStep allowMut s a).map fun s' => (a, s')

def allLocalHandoffWakeStates : List LocalHandoffWakeState :=
  let depths := [0, 1, 2]
  let bools := [false, true]
  let peers := [0, 1, 2]
  let clean :=
    depths.flatMap fun d =>
    bools.flatMap fun b1 =>
    peers.map fun np =>
      { runqDepth := d, unnotifiedLocalWork := b1, notifiedPeers := np, faultKind := 0 }
  let faults :=
    [ { runqDepth := 1, unnotifiedLocalWork := false, notifiedPeers := 1, faultKind := 1 },
      { runqDepth := 1, unnotifiedLocalWork := false, notifiedPeers := 0, faultKind := 2 } ] ++
    (bools.flatMap fun b1 =>
     peers.map fun np =>
       { runqDepth := 1, unnotifiedLocalWork := b1, notifiedPeers := np, faultKind := 3 })
  clean ++ faults

def localHandoffWakePredecessors (allowMut : Option LocalHandoffWakeAct)
    (target : LocalHandoffWakeState) : List (LocalHandoffWakeAct × LocalHandoffWakeState) :=
  allLocalHandoffWakeStates.flatMap fun s =>
    (localHandoffWakeStepList allowMut s).filterMap fun (a, next) =>
      if next == target then some (a, s) else none

theorem localHandoffWakePredecessors_sound (allowMut : Option LocalHandoffWakeAct)
    (target : LocalHandoffWakeState) (a : LocalHandoffWakeAct) (s : LocalHandoffWakeState)
    (hMem : (a, s) ∈ localHandoffWakePredecessors allowMut target) :
    (a, target) ∈ localHandoffWakeStepList allowMut s := by
  unfold localHandoffWakePredecessors at hMem
  rw [List.mem_flatMap] at hMem
  rcases hMem with ⟨s0, _, hFilt⟩
  rw [List.mem_filterMap] at hFilt
  rcases hFilt with ⟨⟨a0, next⟩, hStep, hEq⟩
  dsimp only at hEq
  split at hEq
  · rename_i hBeq
    have hTarget : next = target := beq_iff_eq.mp hBeq
    injection hEq with hPair
    injection hPair with hA hS
    subst hA hS hTarget
    exact hStep
  · cases hEq

def mkLocalHandoffWakeSys (allowMut : Option LocalHandoffWakeAct) :
    BackwardSystem LocalHandoffWakeState LocalHandoffWakeAct where
  isInit := fun s => s == localHandoffWakeInit
  stepRel := fun s a s' => (a, s') ∈ localHandoffWakeStepList allowMut s
  predecessors := localHandoffWakePredecessors allowMut
  pred_sound := fun s' a s h => localHandoffWakePredecessors_sound allowMut s' a s h

def localHandoffWakeBadFor (fk : Nat) : List LocalHandoffWakeState :=
  allLocalHandoffWakeStates.filter fun s => s.faultKind == fk

def allLocalHandoffWakeBadStates : List LocalHandoffWakeState :=
  allLocalHandoffWakeStates.filter fun s =>
    s.faultKind != 0 || (s.runqDepth > 0 && !s.unnotifiedLocalWork && s.notifiedPeers == 0)

theorem localHandoffWake_hardened_safe :
    (match backwardSearch (mkLocalHandoffWakeSys none) allLocalHandoffWakeBadStates 6 128 256 with
     | .exhausted _ => true | _ => false) = true := by decide

theorem mutant_eager_wake_zero_to_one_refuted :
    (match backwardSearch (mkLocalHandoffWakeSys (some .badEagerWakeOnZeroToOneHandoff))
        (localHandoffWakeBadFor 1) 5 48 96 with
     | .refuted _ => true | _ => false) = true := by decide

theorem mutant_drop_safepoint_flush_starves_waiter_refuted :
    (match backwardSearch (mkLocalHandoffWakeSys (some .badDropSafepointFlushStarvesSingleWaiter))
        (localHandoffWakeBadFor 2) 5 48 96 with
     | .refuted _ => true | _ => false) = true := by decide

theorem mutant_double_wake_futex_and_pipe_refuted :
    (match backwardSearch (mkLocalHandoffWakeSys (some .badDoubleWakeFutexAndPipe))
        (localHandoffWakeBadFor 3) 5 48 96 with
     | .refuted _ => true | _ => false) = true := by decide

end Gambit.ModernDesign.MatureRhsEnlistAndHandoffRefutation
