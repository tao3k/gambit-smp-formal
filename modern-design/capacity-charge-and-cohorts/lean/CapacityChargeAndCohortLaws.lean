import PooContracts

/-! # Capacity Charge Conservation & Cohort Admission/Retirement Laws (Zero-Mirror Lean 4 + LeanPoo)

Unbounded parametric laws for node-pool capacity-charge conservation, universal
class-partition emission completeness for bootstrap cohorts, active-member-gated
cohort retirement, and `LeanPoo` guarded prototype composition (`guardMixin`).
Multi-actor producer/retiree interleavings live strictly in
`cohort_admission_interleaving.qnt` (Zero-Mirror separation). -/

namespace Gambit.ModernDesign.CapacityChargeAndCohorts

open Gambit.PooContracts
open LeanPoo.Functional.Transformation
open LeanPoo.Prototype

/-- Unbounded node-pool capacity & cohort state. -/
structure PoolCohortState where
  budget    : Nat
  issued    : Nat
  closed    : Bool
  active    : Nat
  reclaimed : Bool
  deriving DecidableEq, Repr

/-- Safety invariant across arbitrary unbounded budgets and cohort populations:
    1. Issued capacity charges never exceed the pool budget (`issued ≤ budget`).
    2. Active cohort members never exceed issued charges (`active ≤ issued`).
    3. Cohort storage is reclaimed ONLY when `closed = true` AND `active = 0`. -/
def PoolCohortInv (s : PoolCohortState) : Prop :=
  s.issued ≤ s.budget ∧
  s.active ≤ s.issued ∧
  (s.reclaimed = true → s.closed = true ∧ s.active = 0)

/-- Unbounded capacity conservation law:
    For ANY budget `B` and issued count `i ≤ B`, reserving a unit charge when
    `i < B` and releasing a unit charge when `i > 0` preserve `issued + remaining = B`
    and `issued ≤ B`. -/
theorem capacity_charge_conservation_unbounded (B i : Nat) (hLe : i ≤ B) :
    (i < B → (i + 1) + (B - (i + 1)) = B ∧ i + 1 ≤ B) ∧
    (i > 0 → (i - 1) + (B - (i - 1)) = B ∧ i - 1 ≤ B) := by
  constructor <;> intro h <;> omega

/-- Unbounded class-partition completeness reflection law (bootstrap cohorts):
    If every equivalence class `c` of required items is completely covered by `emitted`,
    then every required item is globally emitted (and conversely). -/
theorem cohort_class_partition_complete
    {Item Class : Type} (required emitted : Item → Prop) (kind : Item → Class) :
    (∀ x, required x → emitted x) ↔
    (∀ c x, kind x = c → required x → emitted x) := by
  constructor
  · intro hAll _ x _ hReq; exact hAll x hReq
  · intro hByClass x hReq; exact hByClass (kind x) x rfl hReq

/-- Emission monotonicity preserves cohort completeness across arbitrary extensions. -/
theorem cohort_emission_extension_preserves
    {Item : Type} (required before after : Item → Prop)
    (hComp : ∀ x, required x → before x)
    (hMono : ∀ x, before x → after x) :
    ∀ x, required x → after x :=
  fun x hReq => hMono x (hComp x hReq)

/-- Actions of the capacity-charged cohort `SmpProtocol`. -/
inductive CohortAct where
  | admit
  | leave
  | close
  | reclaim
  deriving DecidableEq

def cohortStep (s : PoolCohortState) : CohortAct → PoolCohortState
  | .admit   => { s with issued := s.issued + 1, active := s.active + 1 }
  | .leave   => { s with issued := s.issued - 1, active := s.active - 1 }
  | .close   => { s with closed := true }
  | .reclaim => { s with reclaimed := true }

def cohortAuth (s : PoolCohortState) : CohortAct → Prop
  | .admit   => s.closed = false ∧ s.issued < s.budget
  | .leave   => s.active > 0 ∧ s.issued > 0
  | .close   => True
  | .reclaim => s.closed = true ∧ s.active = 0

/-- `LeanPoo` `SmpProtocol` for capacity-charged cohort admission & retirement. -/
@[instance_reducible]
def poolCohortProtocol : SmpProtocol PoolCohortState CohortAct where
  inv := PoolCohortInv
  authorized := cohortAuth
  transition s a s' := s' = cohortStep s a
  step_sound := by
    intro s a s' hInv hAuth hEq
    subst hEq
    rcases hInv with ⟨hBud, hAct, hRec⟩
    cases a with
    | admit =>
      rcases hAuth with ⟨hOpen, hRoom⟩
      have hNR : s.reclaimed = false := by
        cases hr : s.reclaimed with
        | false => rfl
        | true => have := (hRec hr).1; rw [hOpen] at this; contradiction
      refine ⟨by simp [cohortStep]; omega, by simp [cohortStep]; omega, ?_⟩
      simp [cohortStep, hNR]
    | leave =>
      rcases hAuth with ⟨hA, hI⟩
      have hNR : s.reclaimed = false := by
        cases hr : s.reclaimed with
        | false => rfl
        | true => have := (hRec hr).2; omega
      refine ⟨by simp [cohortStep]; omega, by simp [cohortStep]; omega, ?_⟩
      simp [cohortStep, hNR]
    | close =>
      refine ⟨hBud, hAct, fun hR => ⟨rfl, (hRec hR).2⟩⟩
    | reclaim =>
      rcases hAuth with ⟨hCl, hZ⟩
      refine ⟨hBud, hAct, fun _ => ⟨hCl, hZ⟩⟩

/-- `LeanPoo` composed `guardMixin` trace soundness:
    Layering two external admission/retirement guards `g1, g2` onto `poolCohortProtocol`
    via `LeanPoo.Prototype.compose` preserves `PoolCohortInv` across ANY unbounded trace. -/
theorem capacity_cohort_guarded_trace_sound
    (g1 g2 : PoolCohortState → CohortAct → Prop)
    {s0 s1 : PoolCohortState} {tr : List CohortAct}
    (hInit : PoolCohortInv s0)
    (hTr : AuthorizedTrace
      ((compose (guardMixin g2) (guardMixin g1)) poolCohortProtocol poolCohortProtocol).toEffectSystem
      s0 tr s1) :
    PoolCohortInv s1 :=
  guard_mixin_compose_trace_sound poolCohortProtocol g1 g2 hInit hTr

end Gambit.ModernDesign.CapacityChargeAndCohorts
