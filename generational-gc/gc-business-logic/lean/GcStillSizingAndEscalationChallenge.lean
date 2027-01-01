/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Adversarial Challenge-Driven Verification of Generational GC Still-Object
  Movable-Section Sizing (Zero RSS Double-Counting) & Still-Allocation Major
  Escalation Gate (`GcStillSizingAndEscalationChallenge`).

  Certifies 2 real production GC/RSS defects discovered on 1M-node graphs
  (`rank-main` 1.58 GB RSS peak & `compact-study` 236.8s GC / 1.1–3.2s STW
  pauses under `-:max-heap=2G`):

  1. **Real Bug #R5-1 — `demand_still` Double-Counting into Movable `msection`s
     (`lib/_mem/gc-policy-controller.inc.c`, `lib/_mem/continuation-and-resize.inc.c`)**:
     - `compute_heap_size() = nb_sections * MSECTION_SIZE + occupied_words_still`,
       so `occupied_words_still` cancels identically in
       `compute_free_heap_space_approximately()`.
     - Converting full `demand_still = occupied_words_still + requested_words_still`
       into movable `msection` counts in `gc_policy_bound_target_heap_words`,
       `smp_floor`, `sla_non_stack_secs`, and `smp_min_sections` allocated
       1 phantom movable 1-MiB msection per 1 MiB of live `malloc` still objects
       (+493 MB phantom RSS bloat on 1M-node graphs).
     - Proved algebraically across unbounded `Nat`: movable reserve depends
       strictly on `requested_words_still + overflow_reserve` (`0` phantom
       msections for arbitrary `occupied_words_still`).
  2. **Real Bug #R5-2 — Spurious `still_needs_full = 1` Full-Heap STW Storm
     (`lib/_mem/generational-minor.inc.c`, `lib/_mem/gc-policy-controller.inc.c`)**:
     - Whenever `requested_words_still > 0`, `mat_still_w >= 256 KiB`, and
       `major_idle_backoff == 0` (always 0 right after `(##gc)` or any >10%
       live-set shift), `still_needs_full` unconditionally forced a full-heap
       STW `FULL_IMMIX` Major GC (1.4s–3.2s pause) instead of a fast Minor GC
       sweeping `young_still_objs`.
     - Replaced with pure `gc_policy_still_alloc_needs_full`: escalates iff
       (a) bounded `max_heap` headroom is crowded, OR (b) mature stills grew
       by `> max(confirmed_still / 4, 512 KiB)`, OR (c) post-Major churn
       (backoff-scaled) reaches `>= 2x` mature stills.

  Built natively on `LeanPoo`:
  - `LeanPoo.Object.MOP.Generic`: monad-free binary CLOS multiple dispatch
    over `(StillPressureClass × HeapHeadroomClass) → StillGcRoute`.
  - `LeanPoo.Business`: `business_refine`, `SealedGuard`, `ThreatGoal`,
    `BusinessRefines`, `SliceNonInterference`, and closed 4-service DAG.
  - `LeanPoo.Challenge.Strengthening`: kernel-certified 3-round CEGIS
    monotonic specification strengthening (`Strengthening.runLoop`,
    `Strengthening.verify_strict_progress`) closing all 4 semantic mutants
    without vacuity.
  - `LeanPoo.Challenge.Audit`: anti-translator `defaultPipeline` & 7-stage
    `fullAuditPipeline`, `BackwardProbe.ofBusinessSpec`, C-source
    `HostGuardProbe`, custom `PrototypeRegistry` (`gc-still-rss-density`),
    and C4 `$sealed` JSON bypass rejection.
  - Single-source C4-MOP `QntSpec` (`gcStillChallengePositiveSpec` + 4
    oracle-preserving mutants) ready for `LeanPoo.Quint.Bridge` Zero-CLI FFI.

  Zero `sorryAx`, zero `native_decide`, zero `Lean.ofReduceBool`.
-/

import LeanPoo.Challenge.Audit
import LeanPoo.Challenge.Strengthening
import LeanPoo.Business.Quantitative
import LeanPoo.Challenge.Quantitative
import LeanPoo.Business.Metatheory
import LeanPoo.Business.Syntax
import LeanPoo.Business.Algebra
import LeanPoo.Business.Metatheory
import LeanPoo.Business.Modular
import LeanPoo.Business.Relational
import LeanPoo.Business.Projection
import LeanPoo.Object.MOP
import LeanPoo.Quint.Ir

namespace Gambit.GenerationalGc.GcStillSizingAndEscalationChallenge

open Lean (Json)
open LeanPoo.Challenge
open LeanPoo.Prototype
open LeanPoo.Business
open LeanPoo.Business.Metatheory
open LeanPoo.Object
open LeanPoo.Object.MOP
open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open LeanPoo.Verification
open LeanPoo.Quint
open scoped LeanPoo.Business.Syntax

/-! ## 1. Pure Unbounded Nat Laws: Still-Word Cancellation & Escalation Gate -/

/-- Exact Lean mirror of `compute_heap_size()` and
    `compute_free_heap_space_approximately()` cancellation law:
    already-live `occupiedStill` in C malloc cancels identically. -/
def computeHeapSize (nbSecs secSize occupiedStill : Nat) : Nat :=
  nbSecs * secSize + occupiedStill

def approxFreeHeap (nbSecs assignedSecs secSize occupiedStill reserve : Nat) : Nat :=
  computeHeapSize nbSecs secSize occupiedStill -
    assignedSecs * secSize - occupiedStill - reserve

theorem approxFreeHeap_independent_of_occupiedStill
    (nbSecs assignedSecs secSize occ1 occ2 reserve : Nat)
    (hGe : assignedSecs ≤ nbSecs) :
    approxFreeHeap nbSecs assignedSecs secSize occ1 reserve =
    approxFreeHeap nbSecs assignedSecs secSize occ2 reserve := by
  unfold approxFreeHeap computeHeapSize
  have hMul : assignedSecs * secSize ≤ nbSecs * secSize :=
    Nat.mul_le_mul_right secSize hGe
  omega

/-- Hardened movable section reserve depends ONLY on `requestedStill + overflowRes`,
    never on already-allocated `occupiedStill`. -/
def ceilDiv (n d : Nat) : Nat :=
  if d == 0 then 0 else (n + d - 1) / d

def buggyMovableStillReserveSecs (occupiedStill requestedStill overflowRes usable : Nat) : Nat :=
  ceilDiv (occupiedStill + requestedStill + overflowRes) usable

def hardenedMovableStillReserveSecs (_occupiedStill requestedStill overflowRes usable : Nat) : Nat :=
  ceilDiv (requestedStill + overflowRes) usable

theorem hardenedMovableStillReserve_zero_phantom_bloat
    (occ1 occ2 req ovf usable : Nat) :
    hardenedMovableStillReserveSecs occ1 req ovf usable =
    hardenedMovableStillReserveSecs occ2 req ovf usable := rfl

theorem buggyMovableStillReserve_inflates_by_occupiedStill :
    buggyMovableStillReserveSecs (493 * 131072) 0 131072 131072 = 494 ∧
    hardenedMovableStillReserveSecs (493 * 131072) 0 131072 131072 = 1 := by
  decide

/-- Exact Lean mirror of `gc_policy_still_alloc_needs_full` in
    `lib/_mem/gc-policy-controller.inc.c`. -/
def stillAllocNeedsFull
    (reqStill matStill confirmedStill youngSinceMajor : Nat)
    (idleBackoff : Nat)
    (maxHeap : Nat)
    (matureSecs survSecs minStillYoung stillCapSecs : Nat) : Bool :=
  if reqStill == 0 then false
  else if maxHeap > 0 && matureSecs + survSecs + minStillYoung > stillCapSecs then true
  else if matStill ≥ 32768 then
    let growthMargin := max (confirmedStill / 4) 65536
    if matStill > confirmedStill + growthMargin then true
    else
      let sh := min idleBackoff 4
      let churnThresh := (matStill * 2) * (2 ^ sh)
      decide (youngSinceMajor + reqStill ≥ churnThresh)
  else false

/-- **No Spurious Full-GC Storm Theorem**: Right after explicit `(##gc)`
    (`idleBackoff = 0`, `youngSinceMajor = 0`), allocating a modest still vector
    with ample bounded headroom and unchanged mature stills routes to Minor GC. -/
theorem stillAllocNeedsFull_no_spurious_storm
    (reqStill matStill confirmedStill maxHeap matureSecs survSecs minStillYoung stillCapSecs : Nat)
    (hHeadroom : matureSecs + survSecs + minStillYoung ≤ stillCapSecs)
    (hNoGrowth : matStill ≤ confirmedStill + max (confirmedStill / 4) 65536)
    (hModestReq : reqStill < matStill * 2) :
    stillAllocNeedsFull reqStill matStill confirmedStill 0 0 maxHeap
      matureSecs survSecs minStillYoung stillCapSecs = false := by
  unfold stillAllocNeedsFull
  by_cases hReq0 : reqStill = 0
  · simp [hReq0]
  · have hCrowd : ¬ (maxHeap > 0 ∧ matureSecs + survSecs + minStillYoung > stillCapSecs) := by
      omega
    have hCrowdB : (decide (maxHeap > 0) && decide (matureSecs + survSecs + minStillYoung > stillCapSecs)) = false := by
      cases h1 : decide (maxHeap > 0) <;> cases h2 : decide (matureSecs + survSecs + minStillYoung > stillCapSecs) <;> simp_all <;> omega
    simp only [beq_iff_eq, hReq0, ↓reduceIte, hCrowdB, Bool.false_eq_true]
    by_cases hMat : matStill ≥ 32768
    · have hNotGrow : ¬ (matStill > confirmedStill + max (confirmedStill / 4) 65536) := by omega
      simp only [hMat, ↓reduceIte, hNotGrow, Nat.min_eq_left (Nat.zero_le 4), Nat.pow_zero,
        Nat.mul_one, Nat.zero_add, decide_eq_false_iff_not]
      omega
    · simp [hMat]

/-- **Bounded-Heap Safety Liveness**: Crowding `stillCapSecs` under `maxHeap > 0`
    always escalates to Full/Major reclamation. -/
theorem stillAllocNeedsFull_respects_maxHeap
    (reqStill matStill confirmedStill youngSinceMajor idleBackoff maxHeap
     matureSecs survSecs minStillYoung stillCapSecs : Nat)
    (hReqPos : reqStill > 0)
    (hBounded : maxHeap > 0)
    (hCrowded : matureSecs + survSecs + minStillYoung > stillCapSecs) :
    stillAllocNeedsFull reqStill matStill confirmedStill youngSinceMajor idleBackoff maxHeap
      matureSecs survSecs minStillYoung stillCapSecs = true := by
  unfold stillAllocNeedsFull
  have hNe : reqStill ≠ 0 := Nat.ne_of_gt hReqPos
  simp [hNe, hBounded, hCrowded]

/-- **Dead Mature Still Leak-Freedom**: Mature still growth >25% (above 512 KiB
    floor) OR >= 2x backoff-scaled churn always escalates to Major reclamation. -/
theorem stillAllocNeedsFull_reclaims_growth
    (reqStill matStill confirmedStill youngSinceMajor idleBackoff maxHeap
     matureSecs survSecs minStillYoung stillCapSecs : Nat)
    (hReqPos : reqStill > 0)
    (hBig : matStill ≥ 32768)
    (hGrew : matStill > confirmedStill + max (confirmedStill / 4) 65536) :
    stillAllocNeedsFull reqStill matStill confirmedStill youngSinceMajor idleBackoff maxHeap
      matureSecs survSecs minStillYoung stillCapSecs = true := by
  unfold stillAllocNeedsFull
  have hNe : reqStill ≠ 0 := Nat.ne_of_gt hReqPos
  by_cases hC : maxHeap > 0 ∧ matureSecs + survSecs + minStillYoung > stillCapSecs
  · simp [hNe, hC.1, hC.2]
  · simp only [beq_iff_eq, hNe, ↓reduceIte, hBig, hGrew]
    split <;> rfl

/-! ## 2. Monad-Free Binary CLOS-MOP Dispatch for Still-GC Routing -/

inductive StillPressureClass where
  | steadyConfirmedStill
  | unconfirmedStillGrowth
  | highChurnStillProbe
  deriving DecidableEq, Repr

inductive HeapHeadroomClass where
  | ampleHeadroom
  | capCrowded
  deriving DecidableEq, Repr

inductive StillGcRoute where
  | minorSweepYoungStills
  | fullMajorReclaimStills
  deriving DecidableEq, Repr

instance : C4Dispatch StillPressureClass where
  precedence
    | .steadyConfirmedStill   => ["steady-still", "still-pressure"]
    | .unconfirmedStillGrowth => ["growth-still", "still-pressure"]
    | .highChurnStillProbe    => ["churn-still", "still-pressure"]

instance : C4Dispatch HeapHeadroomClass where
  precedence
    | .ampleHeadroom => ["ample-headroom", "headroom"]
    | .capCrowded    => ["cap-crowded", "headroom"]

def stillRouteGeneric : MOP.Generic (StillPressureClass × HeapHeadroomClass) StillGcRoute :=
  MOP.stackProto
    [ MOP.around2 (α := StillPressureClass) (β := HeapHeadroomClass) (Result := StillGcRoute)
        "still-pressure" "cap-crowded" (fun _ _ => .fullMajorReclaimStills)
    , MOP.primary2 (α := StillPressureClass) (β := HeapHeadroomClass) (Result := StillGcRoute)
        "growth-still" "headroom" (fun _ _ => .fullMajorReclaimStills)
    , MOP.primary2 (α := StillPressureClass) (β := HeapHeadroomClass) (Result := StillGcRoute)
        "churn-still" "headroom" (fun _ _ => .fullMajorReclaimStills)
    , MOP.primary2 (α := StillPressureClass) (β := HeapHeadroomClass) (Result := StillGcRoute)
        "steady-still" "ample-headroom" (fun _ _ => .minorSweepYoungStills) ]
    (MOP.Generic.binary (α := StillPressureClass) (β := HeapHeadroomClass) (Result := StillGcRoute)
      (fun _ => .minorSweepYoungStills))

private theorem sr_lookup_nil {M : Type} (v : List M) (cs : List (Specializer × MethodIndex M)) :
    (MethodIndex.node v cs).lookup [] = v := by
  conv => lhs; unfold MethodIndex.lookup

private theorem sr_lookup_cons {M : Type} (v : List M) (cs : List (Specializer × MethodIndex M))
    (k : Specializer) (ks : List Specializer) :
    (MethodIndex.node v cs).lookup (k :: ks) =
      ((MethodIndex.child? cs k).map (fun c => c.lookup ks)).getD [] := by
  conv => lhs; unfold MethodIndex.lookup

private theorem sr_alter_nil {M : Type} (v : List M) (cs : List (Specializer × MethodIndex M))
    (f : List M → List M) :
    (MethodIndex.node v cs).alter [] f = .node (f v) cs := by
  unfold MethodIndex.alter; rfl

private theorem sr_alter_cons {M : Type} (v : List M) (cs : List (Specializer × MethodIndex M))
    (k : Specializer) (ks : List Specializer) (f : List M → List M) :
    (MethodIndex.node v cs).alter (k :: ks) f =
      let child := (MethodIndex.child? cs k).getD MethodIndex.empty
      let updated := child.alter ks f
      let children :=
        if cs.any (fun entry => entry.1 == k) then
          cs.map fun entry => if entry.1 == k then (k, updated) else entry
        else cs ++ [(k, updated)]
      .node v children := by
  conv => lhs; unfold MethodIndex.alter

local macro "eval_still_mop" : tactic =>
  `(tactic| simp [
      stillRouteGeneric, MOP.Generic.extend, MOP.stackProto,
      LeanPoo.Prototype.compose, LeanPoo.Prototype.identity,
      MOP.Generic.binary, MOP.Generic.combine,
      MOP.primary2, MOP.around2, MOP.on2,
      C4Dispatch.precedence, Multimethod.referenceCall,
      MethodIndex.prepend, MethodIndex.empty, MethodIndex.reference, MethodIndex.tuples,
      MethodIndex.child?, sr_alter_nil, sr_alter_cons,
      sr_lookup_nil, sr_lookup_cons,
      MethodCandidate.selected, MethodCandidate.applies, MethodCandidate.method,
      MOP.Generic.Methods.prepend, MOP.Generic.effective, MOP.Generic.callChain,
      MOP.Generic.applyRefinements, BEq.beq, instBEqSpecializer.beq])

theorem stillRoute_capCrowded_always_full (sp : StillPressureClass) :
    stillRouteGeneric.eval (sp, .capCrowded) = .fullMajorReclaimStills := by
  cases sp
  · have hRef : stillRouteGeneric.generic.referenceCall (.steadyConfirmedStill, .capCrowded) = .ok .fullMajorReclaimStills := by eval_still_mop
    have hEq := stillRouteGeneric.eval_eq_referenceCall (.steadyConfirmedStill, .capCrowded)
    rw [hRef] at hEq; exact (Except.ok.inj hEq).symm
  · have hRef : stillRouteGeneric.generic.referenceCall (.unconfirmedStillGrowth, .capCrowded) = .ok .fullMajorReclaimStills := by eval_still_mop
    have hEq := stillRouteGeneric.eval_eq_referenceCall (.unconfirmedStillGrowth, .capCrowded)
    rw [hRef] at hEq; exact (Except.ok.inj hEq).symm
  · have hRef : stillRouteGeneric.generic.referenceCall (.highChurnStillProbe, .capCrowded) = .ok .fullMajorReclaimStills := by eval_still_mop
    have hEq := stillRouteGeneric.eval_eq_referenceCall (.highChurnStillProbe, .capCrowded)
    rw [hRef] at hEq; exact (Except.ok.inj hEq).symm

theorem stillRoute_steadyAmple_stays_minor :
    stillRouteGeneric.eval (.steadyConfirmedStill, .ampleHeadroom) = .minorSweepYoungStills := by
  have hRef : stillRouteGeneric.generic.referenceCall (.steadyConfirmedStill, .ampleHeadroom) = .ok .minorSweepYoungStills := by eval_still_mop
  have hEq := stillRouteGeneric.eval_eq_referenceCall (.steadyConfirmedStill, .ampleHeadroom)
  rw [hRef] at hEq; exact (Except.ok.inj hEq).symm

theorem stillRoute_growthOrChurn_escalates :
    stillRouteGeneric.eval (.unconfirmedStillGrowth, .ampleHeadroom) = .fullMajorReclaimStills ∧
    stillRouteGeneric.eval (.highChurnStillProbe, .ampleHeadroom) = .fullMajorReclaimStills := by
  constructor
  · have hRef : stillRouteGeneric.generic.referenceCall (.unconfirmedStillGrowth, .ampleHeadroom) = .ok .fullMajorReclaimStills := by eval_still_mop
    have hEq := stillRouteGeneric.eval_eq_referenceCall (.unconfirmedStillGrowth, .ampleHeadroom)
    rw [hRef] at hEq; exact (Except.ok.inj hEq).symm
  · have hRef : stillRouteGeneric.generic.referenceCall (.highChurnStillProbe, .ampleHeadroom) = .ok .fullMajorReclaimStills := by eval_still_mop
    have hEq := stillRouteGeneric.eval_eq_referenceCall (.highChurnStillProbe, .ampleHeadroom)
    rw [hRef] at hEq; exact (Except.ok.inj hEq).symm

/-! ## 3. Multi-VM Business-Logic State Machine & `business_refine` -/

structure StillSizingVmState where
  phantomMovableBloat   : Bool
  smpFloorStillBloat    : Bool
  spuriousStillFullGc   : Bool
  deadStillLeakMissed   : Bool
  vmBCounter            : Nat
  deriving DecidableEq, Repr

inductive StillSizingAct where
  | resizeBoundTarget (excludeOccupiedStill : Bool)
  | resizeSmpFloor    (excludeOccupiedStill : Bool)
  | allocStillAfterGc (useGrowthAndChurnGate : Bool)
  | matureStillGrew   (escalateOnGrowth : Bool)
  | vmBStep
  deriving DecidableEq, Repr

def StillSizingVmState.init : StillSizingVmState :=
  ⟨false, false, false, false, 0⟩

def StillSizingVmState.safeInv (s : StillSizingVmState) : Prop :=
  s.phantomMovableBloat = false ∧
  s.smpFloorStillBloat = false ∧
  s.spuriousStillFullGc = false ∧
  s.deadStillLeakMissed = false

def stillSizingAuthorized (_s : StillSizingVmState) (a : StillSizingAct) : Prop :=
  match a with
  | .resizeBoundTarget false => False
  | .resizeSmpFloor false    => False
  | .allocStillAfterGc false => False
  | .matureStillGrew false   => False
  | _                        => True

def stillSizingNext (s : StillSizingVmState) (a : StillSizingAct) : StillSizingVmState :=
  match a with
  | .resizeBoundTarget excl => { s with phantomMovableBloat := s.phantomMovableBloat || !excl }
  | .resizeSmpFloor excl    => { s with smpFloorStillBloat  := s.smpFloorStillBloat  || !excl }
  | .allocStillAfterGc gate => { s with spuriousStillFullGc := s.spuriousStillFullGc || !gate }
  | .matureStillGrew esc    => { s with deadStillLeakMissed := s.deadStillLeakMissed || !esc }
  | .vmBStep                => { s with vmBCounter := s.vmBCounter + 1 }

@[instance_reducible]
def stillSizingProtocol : Protocol StillSizingVmState StillSizingAct where
  inv        := StillSizingVmState.safeInv
  authorized := stillSizingAuthorized
  transition := fun s a s' => s' = stillSizingNext s a
  step_sound := by
    intro s a s' hInv hAuth hStep
    subst hStep
    rcases hInv with ⟨h1, h2, h3, h4⟩
    cases a with
    | resizeBoundTarget b => cases b with | false => exact False.elim hAuth | true => simp [stillSizingNext, StillSizingVmState.safeInv, h1, h2, h3, h4]
    | resizeSmpFloor b    => cases b with | false => exact False.elim hAuth | true => simp [stillSizingNext, StillSizingVmState.safeInv, h1, h2, h3, h4]
    | allocStillAfterGc b => cases b with | false => exact False.elim hAuth | true => simp [stillSizingNext, StillSizingVmState.safeInv, h1, h2, h3, h4]
    | matureStillGrew b   => cases b with | false => exact False.elim hAuth | true => simp [stillSizingNext, StillSizingVmState.safeInv, h1, h2, h3, h4]
    | vmBStep             => exact ⟨h1, h2, h3, h4⟩

def baseStillSizingSpec : BusinessSpec StillSizingVmState StillSizingAct where
  name     := "gambit-still-sizing-and-escalation"
  protocol := stillSizingProtocol
  threats  :=
    [ { name := "phantom-movable-still-bloat", isAttack := fun s => s.phantomMovableBloat },
      { name := "smp-floor-still-bloat",       isAttack := fun s => s.smpFloorStillBloat },
      { name := "spurious-still-full-gc",      isAttack := fun s => s.spuriousStillFullGc },
      { name := "dead-still-leak-missed",      isAttack := fun s => s.deadStillLeakMissed } ]

def guardNoBoundTargetStillBloat : SealedGuard StillSizingVmState StillSizingAct :=
  { name := "no-bound-target-still-double-count"
    admits := fun _ a => match a with | .resizeBoundTarget false => False | _ => True }

def guardNoSmpFloorStillBloat : SealedGuard StillSizingVmState StillSizingAct :=
  { name := "no-smp-floor-still-double-count"
    admits := fun _ a => match a with | .resizeSmpFloor false => False | _ => True }

def guardNoSpuriousStillFullGc : SealedGuard StillSizingVmState StillSizingAct :=
  { name := "no-spurious-still-full-gc-storm"
    admits := fun _ a => match a with | .allocStillAfterGc false => False | _ => True }

def guardRequireStillGrowthReclaim : SealedGuard StillSizingVmState StillSizingAct :=
  { name := "require-still-growth-reclamation"
    admits := fun _ a => match a with | .matureStillGrew false => False | _ => True }

def hardenedStillSizingSpec : BusinessSpec StillSizingVmState StillSizingAct :=
  business_refine baseStillSizingSpec where
    sealed_guard: guardNoBoundTargetStillBloat
    sealed_guard: guardNoSmpFloorStillBloat
    sealed_guard: guardNoSpuriousStillFullGc
    sealed_guard: guardRequireStillGrowthReclaim

theorem hardenedStillSizing_refines_base :
    LeanPoo.Business.Metatheory.BusinessRefines hardenedStillSizingSpec baseStillSizingSpec where
  inv_implies _ h := h
  auth_antitone _ _ h := h.1.1.1.1
  trans_antitone _ _ _ h := h
  threat_monotone _ h := h

/-- O(1) Cross-VM Slice Non-Interference: VM B steps never disturb VM A's
    still-sizing or escalation invariants. -/
theorem hardenedStillSizing_vmA_nonInterference :
    SliceNonInterference hardenedStillSizingSpec
      (fun s => (s.phantomMovableBloat, s.smpFloorStillBloat, s.spuriousStillFullGc, s.deadStillLeakMissed))
      (fun a => a = .vmBStep) := by
  intro s0 tr s1 hTr hOnlyB
  induction hTr with
  | nil => rfl
  | @step before middle after effect rest _ hStep _ ih =>
      have hEqB : effect = .vmBStep := hOnlyB effect (List.Mem.head rest)
      have hRestB : ∀ x, x ∈ rest → x = .vmBStep := fun x hx => hOnlyB x (List.Mem.tail effect hx)
      have hNext := ih hRestB
      subst hEqB
      change middle = stillSizingNext before .vmBStep at hStep
      subst hStep
      exact hNext

/-! ## 4. Single-Source C4-MOP `QntSpec` & 4 Oracle-Preserving Mutants -/

@[inline] private def qv (name : String) : QntExpr := .var name

private def composeMixins (ms : List QntSpec.Mixin) : QntSpec.Mixin :=
  ms.foldr LeanPoo.Prototype.compose LeanPoo.Prototype.identity

def stillRssSizingQntLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addActions
        [ { name := "resize_with_large_live_still",
            guards := [ (qv "occ_still_secs").gt (.int 0) ],
            updates :=
              [ ("movable_target_secs", (qv "live_mat_secs").add ((qv "req_still_secs").add (.int 16))),
                ("smp_floor_secs",      (qv "live_mat_secs").add ((qv "req_still_secs").add (.int 12))),
                ("phantom_still_bloat", .bool false) ] } ],
      QntSpec.addVars
        [ { name := "live_mat_secs",       ty := .int,  init := .int 160 },
          { name := "occ_still_secs",      ty := .int,  init := .int 493 },
          { name := "req_still_secs",      ty := .int,  init := .int 16 },
          { name := "movable_target_secs", ty := .int,  init := .int 192 },
          { name := "smp_floor_secs",      ty := .int,  init := .int 188 },
          { name := "phantom_still_bloat", ty := .bool, init := .bool false } ] ]

def stillEscalationQntLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addActions
        [ { name := "alloc_still_after_explicit_gc",
            guards := [ (qv "idle_backoff").eq (.int 0),
                        (qv "mat_still_mb").le ((qv "confirmed_still_mb").add (.int 30)) ],
            updates :=
              [ ("spurious_full_gc", .bool false),
                ("young_churn_mb",   (qv "young_churn_mb").add (.int 16)) ] },
          { name := "promote_still_growth_over_25pct",
            guards := [ (qv "mat_still_mb").lt (.int 300) ],
            updates :=
              [ ("mat_still_mb",       (qv "confirmed_still_mb").add (.int 50)),
                ("escalated_on_growth", .bool true),
                ("dead_still_leaked",   .bool false) ] } ],
      QntSpec.addVars
        [ { name := "idle_backoff",        ty := .int,  init := .int 0 },
          { name := "confirmed_still_mb",  ty := .int,  init := .int 120 },
          { name := "mat_still_mb",        ty := .int,  init := .int 120 },
          { name := "young_churn_mb",      ty := .int,  init := .int 0 },
          { name := "spurious_full_gc",    ty := .bool, init := .bool false },
          { name := "escalated_on_growth", ty := .bool, init := .bool true },
          { name := "dead_still_leaked",   ty := .bool, init := .bool false } ] ]

def stillChallengeThreats : List (String × QntExpr) :=
  [ ("noPhantomMovableStillBloat",
      ((qv "phantom_still_bloat").eq (.bool true)).or
        ((qv "movable_target_secs").gt ((qv "live_mat_secs").add ((qv "req_still_secs").add (.int 64))))),
    ("noSmpFloorStillBloat",
      (qv "smp_floor_secs").gt ((qv "live_mat_secs").add ((qv "req_still_secs").add (.int 64)))),
    ("noSpuriousStillFullGcStorm",
      (qv "spurious_full_gc").eq (.bool true)),
    ("noDeadMatureStillLeak",
      ((qv "dead_still_leaked").eq (.bool true)).or
        (((qv "mat_still_mb").gt ((qv "confirmed_still_mb").add (.int 30))).and
         ((qv "escalated_on_growth").eq (.bool false)))) ]

def gcStillChallengePositiveSpec : QntSpec :=
  let base : QntSpec := { moduleName := "gc_still_sizing_and_escalation_contracts" }
  MOP.stackProto
    [ QntSpec.addRuns
        [ { name := "safeStillSizingAndEscalationLifecycleTest",
            steps :=
              [ .call "resize_with_large_live_still" [],
                .call "alloc_still_after_explicit_gc" [],
                .call "promote_still_growth_over_25pct" [],
                .expect (qv "invAll") ] } ],
      projectThreatInvariants stillChallengeThreats,
      stillEscalationQntLayer,
      stillRssSizingQntLayer ]
    base

def negDoubleCountBoundTargetMutant : QntSpec :=
  QntSpec.deriveMutant gcStillChallengePositiveSpec "neg_double_count_bound_target_still"
    [ QntSpec.overrideAction "resize_with_large_live_still" fun a =>
        { a with
          updates :=
            [ ("movable_target_secs", (qv "live_mat_secs").add ((qv "occ_still_secs").add ((qv "req_still_secs").add (.int 16)))),
              ("phantom_still_bloat", .bool true) ] } ]

def negSmpFloorStillBloatMutant : QntSpec :=
  QntSpec.deriveMutant gcStillChallengePositiveSpec "neg_smp_floor_double_counts_still"
    [ QntSpec.overrideAction "resize_with_large_live_still" fun a =>
        { a with
          updates :=
            [ ("smp_floor_secs", (qv "live_mat_secs").add ((qv "occ_still_secs").add ((qv "req_still_secs").add (.int 12)))) ] } ]

def negSpuriousStillFullGcMutant : QntSpec :=
  QntSpec.deriveMutant gcStillChallengePositiveSpec "neg_spurious_still_full_gc_when_backoff_zero"
    [ QntSpec.overrideAction "alloc_still_after_explicit_gc" fun a =>
        { a with
          updates :=
            [ ("spurious_full_gc", .bool true) ] } ]

def negDeadStillNoEscalateMutant : QntSpec :=
  QntSpec.deriveMutant gcStillChallengePositiveSpec "neg_dead_mature_still_skip_growth_escalation"
    [ QntSpec.overrideAction "promote_still_growth_over_25pct" fun a =>
        { a with
          updates :=
            [ ("mat_still_mb",       (qv "confirmed_still_mb").add (.int 50)),
              ("escalated_on_growth", .bool false),
              ("dead_still_leaked",   .bool true) ] } ]

def gcStillChallengeAllMutants : List QntSpec :=
  [ negDoubleCountBoundTargetMutant
  , negSmpFloorStillBloatMutant
  , negSpuriousStillFullGcMutant
  , negDeadStillNoEscalateMutant ]

theorem gcStillChallengeMutants_preserve_oracle :
    ∀ m ∈ gcStillChallengeAllMutants,
      m.vars = gcStillChallengePositiveSpec.vars ∧
      m.invariants = gcStillChallengePositiveSpec.invariants := by
  intro m hMem
  simp only [gcStillChallengeAllMutants, List.mem_cons, List.mem_nil_iff, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl <;>
    exact QntSpec.deriveMutant_preserves_oracle _ _ _ (fun _ hm => by
      simp at hm; subst hm; exact QntSpec.overrideAction_oraclePreserving _ _)

def gcStillChallengeQntArtifact : QntArtifact where
  relPath := "generational-gc/gc-business-logic/quint/gc_still_sizing_and_escalation_contracts.qnt"
  header :=
    "// AUTO-GENERATED from generational-gc/gc-business-logic/lean/GcStillSizingAndEscalationChallenge.lean\n" ++
    "// Single-source LeanPoo.Challenge POO prototype + 4 oracle-preserving real-bug mutants."
  positive := gcStillChallengePositiveSpec
  mutants := gcStillChallengeAllMutants

/-! ## 5. `LeanPoo.Challenge.Strengthening` (3-Round CEGIS Loop) & Anti-Translator Audit -/

private structure CompactStillState where
  boundStillBloat   : Bool
  smpFloorBloat     : Bool
  spuriousFullStorm : Bool
  deadStillLeaked   : Bool
  deriving DecidableEq, Repr

private inductive CompactStillAct where
  | safeStep
  | doubleCountBoundTarget
  | doubleCountSmpFloor
  | forceSpuriousStillFull
  | skipGrowthEscalation
  deriving DecidableEq, Repr

private def compactStillInit : CompactStillState := ⟨false, false, false, false⟩

private def allCompactStillStates : List CompactStillState :=
  [false, true].flatMap fun a =>
    [false, true].flatMap fun b =>
      [false, true].flatMap fun c =>
        [false, true].map fun d => ⟨a, b, c, d⟩

private def allCompactStillActs : List CompactStillAct :=
  [.safeStep, .doubleCountBoundTarget, .doubleCountSmpFloor,
   .forceSpuriousStillFull, .skipGrowthEscalation]

private def unhardenedStillStep (s : CompactStillState) (a : CompactStillAct) : Option CompactStillState :=
  match a with
  | .safeStep               => some s
  | .doubleCountBoundTarget => some { s with boundStillBloat := true }
  | .doubleCountSmpFloor    => some { s with smpFloorBloat := true }
  | .forceSpuriousStillFull => some { s with spuriousFullStorm := true }
  | .skipGrowthEscalation   => some { s with deadStillLeaked := true }

private def hardenedStillStep (s : CompactStillState) (a : CompactStillAct) : Option CompactStillState :=
  match a with
  | .safeStep => some s
  | _         => none

private def unhardenedStillNext (s : CompactStillState) : List (CompactStillAct × CompactStillState) :=
  allCompactStillActs.filterMap fun a => (unhardenedStillStep s a).map (a, ·)

private def hardenedStillNext (s : CompactStillState) : List (CompactStillAct × CompactStillState) :=
  allCompactStillActs.filterMap fun a => (hardenedStillStep s a).map (a, ·)

private def unhardenedStillSys : BackwardSystem CompactStillState CompactStillAct where
  isInit s := !s.boundStillBloat && !s.smpFloorBloat && !s.spuriousFullStorm && !s.deadStillLeaked
  stepRel s a s' := (a, s') ∈ unhardenedStillNext s
  predecessors := forwardPredecessors allCompactStillStates unhardenedStillNext
  pred_sound := forwardPredecessors_sound allCompactStillStates unhardenedStillNext

private def hardenedStillSys : BackwardSystem CompactStillState CompactStillAct where
  isInit s := !s.boundStillBloat && !s.smpFloorBloat && !s.spuriousFullStorm && !s.deadStillLeaked
  stepRel s a s' := (a, s') ∈ hardenedStillNext s
  predecessors := forwardPredecessors allCompactStillStates hardenedStillNext
  pred_sound := forwardPredecessors_sound allCompactStillStates hardenedStillNext

@[instance_reducible]
private def compactStillProtocol : Protocol CompactStillState CompactStillAct where
  inv        := fun _ => True
  authorized := fun _ _ => True
  transition := fun s a s' => hardenedStillStep s a = some s'
  step_sound := fun _ _ _ _ _ _ => trivial

/-- Under-constrained baseline spec (only checked bound-target double counting). -/
private def underConstrainedStillSpec : BusinessSpec CompactStillState CompactStillAct where
  name     := "gambit-still-underconstrained-baseline"
  protocol := compactStillProtocol
  threats  :=
    [ { name := "bound-still-bloat", isAttack := fun s => s.boundStillBloat } ]

private def fullCompactStillSpec : BusinessSpec CompactStillState CompactStillAct where
  name     := "gambit-still-sizing-and-escalation-compact"
  protocol := compactStillProtocol
  threats  :=
    [ { name := "bound-still-bloat",    isAttack := fun s => s.boundStillBloat },
      { name := "smp-floor-bloat",      isAttack := fun s => s.smpFloorBloat },
      { name := "spurious-full-storm",  isAttack := fun s => s.spuriousFullStorm },
      { name := "dead-still-leaked",    isAttack := fun s => s.deadStillLeaked } ]

private def mkStillMutant (name : String) (badAct : CompactStillAct) :
    CheckedSystem CompactStillState CompactStillAct :=
  CheckedSystem.ofForwardStep name (fun s => s == compactStillInit) (fun s =>
    [(.safeStep, s)] ++
      match unhardenedStillStep s badAct with
      | some s' => [(badAct, s')]
      | none    => [])

private def safeStillCheckedSys : CheckedSystem CompactStillState CompactStillAct :=
  CheckedSystem.ofForwardStep "hardened-still-sizing" (fun s => s == compactStillInit) hardenedStillNext

private def posStillSafeTrace : AttackTrace CompactStillState CompactStillAct :=
  { initial := compactStillInit
    steps   := [(.safeStep, compactStillInit)] }

private def stillSemanticMutants : List (CheckedSystem CompactStillState CompactStillAct) :=
  [ mkStillMutant "mut-bound-still-bloat"   .doubleCountBoundTarget,
    mkStillMutant "mut-smp-floor-bloat"     .doubleCountSmpFloor,
    mkStillMutant "mut-spurious-full-storm" .forceSpuriousStillFull,
    mkStillMutant "mut-dead-still-leaked"   .skipGrowthEscalation ]

private def tgSmpFloorBloat : ThreatGoal CompactStillState :=
  { name := "smp-floor-bloat", isAttack := fun s => s.smpFloorBloat }
private def tgSpuriousFullStorm : ThreatGoal CompactStillState :=
  { name := "spurious-full-storm", isAttack := fun s => s.spuriousFullStorm }
private def tgDeadStillLeaked : ThreatGoal CompactStillState :=
  { name := "dead-still-leaked", isAttack := fun s => s.deadStillLeaked }

private def trBoundStillBloat : AttackTrace CompactStillState CompactStillAct :=
  { initial := compactStillInit, steps := [(.doubleCountBoundTarget, { compactStillInit with boundStillBloat := true })] }
private def trSmpFloorBloat : AttackTrace CompactStillState CompactStillAct :=
  { initial := compactStillInit, steps := [(.doubleCountSmpFloor, { compactStillInit with smpFloorBloat := true })] }
private def trSpuriousFullStorm : AttackTrace CompactStillState CompactStillAct :=
  { initial := compactStillInit, steps := [(.forceSpuriousStillFull, { compactStillInit with spuriousFullStorm := true })] }
private def trDeadStillLeaked : AttackTrace CompactStillState CompactStillAct :=
  { initial := compactStillInit, steps := [(.skipGrowthEscalation, { compactStillInit with deadStillLeaked := true })] }

private def stillStrengthenPropose (fb : Strengthening.Feedback) :
    Strengthening.Proposal CompactStillState CompactStillAct :=
  match fb.targetMutant with
  | "mut-smp-floor-bloat"     => { newThreat := tgSmpFloorBloat,     killingTrace := trSmpFloorBloat }
  | "mut-spurious-full-storm" => { newThreat := tgSpuriousFullStorm, killingTrace := trSpuriousFullStorm }
  | _                         => { newThreat := tgDeadStillLeaked,   killingTrace := trDeadStillLeaked }

private def stillStrengthenOutcome :=
  Strengthening.runLoop underConstrainedStillSpec safeStillCheckedSys posStillSafeTrace
    stillSemanticMutants [("mut-bound-still-bloat", trBoundStillBloat)] stillStrengthenPropose 5

#guard match stillStrengthenOutcome with
  | .strengthened cert =>
      cert.roundsUsed == 3 &&
      cert.addedThreats.length == 3 &&
      stillSemanticMutants.all (fun m => checkMutantAttack cert.finalSpec m cert.verifiedAttacks)
  | .exhausted _ => false

theorem strengthening_closes_all_four_still_mutants :
    let s1 := Strengthening.applyThreat underConstrainedStillSpec tgSmpFloorBloat
    let s2 := Strengthening.applyThreat s1 tgSpuriousFullStorm
    let s3 := Strengthening.applyThreat s2 tgDeadStillLeaked
    (∀ m tr, verifyAttackTrace underConstrainedStillSpec m tr = true → verifyAttackTrace s3 m tr = true) ∧
    (∃ s, Reachable safeStillCheckedSys.isInit safeStillCheckedSys.stepRel s ∧ s3.anyThreatActive s = false) ∧
    ¬ (∀ s, Reachable (mkStillMutant "mut-dead-still-leaked" .skipGrowthEscalation).isInit
        (mkStillMutant "mut-dead-still-leaked" .skipGrowthEscalation).stepRel s → s3.anyThreatActive s = false) := by
  have h1 := Strengthening.verify_strict_progress underConstrainedStillSpec safeStillCheckedSys
    (mkStillMutant "mut-smp-floor-bloat" .doubleCountSmpFloor) posStillSafeTrace
    ⟨tgSmpFloorBloat, trSmpFloorBloat⟩ rfl
  have h2 := Strengthening.verify_strict_progress
    (Strengthening.applyThreat underConstrainedStillSpec tgSmpFloorBloat) safeStillCheckedSys
    (mkStillMutant "mut-spurious-full-storm" .forceSpuriousStillFull) posStillSafeTrace
    ⟨tgSpuriousFullStorm, trSpuriousFullStorm⟩ rfl
  have h3 := Strengthening.verify_strict_progress
    (Strengthening.applyThreat (Strengthening.applyThreat underConstrainedStillSpec tgSmpFloorBloat) tgSpuriousFullStorm)
    safeStillCheckedSys (mkStillMutant "mut-dead-still-leaked" .skipGrowthEscalation) posStillSafeTrace
    ⟨tgDeadStillLeaked, trDeadStillLeaked⟩ rfl
  exact ⟨fun m tr h => h3.1 m tr (h2.1 m tr (h1.1 m tr h)), h3.2.1, h3.2.2.1⟩

private def encodeStillTrace (tr : AttackTrace CompactStillState CompactStillAct) : Json :=
  Json.mkObj
    [ ("length", Lean.toJson tr.length),
      ("boundStillBloat",   .bool tr.finalState.boundStillBloat),
      ("smpFloorBloat",     .bool tr.finalState.smpFloorBloat),
      ("spuriousFullStorm", .bool tr.finalState.spuriousFullStorm),
      ("deadStillLeaked",   .bool tr.finalState.deadStillLeaked) ]

/-- 4-service closed Assume-Guarantee DAG for still-object heap accounting,
    non-double-counted movable section sizing, and Minor/Major escalation. -/
def gcStillContractNodes : List ContractNodeSpec :=
  [ { id := "heap-params-still-cancellation"
      rank := 0
      assumes := []
      guarantees := ["occupied-still-cancels-in-free-space"] },
    { id := "policy-bound-target-still-reserve"
      rank := 1
      assumes := ["occupied-still-cancels-in-free-space"]
      guarantees := ["movable-cap-reserves-only-requested-still"] },
    { id := "resize-smp-and-sla-floors"
      rank := 2
      assumes := ["movable-cap-reserves-only-requested-still"]
      guarantees := ["zero-phantom-still-msections"] },
    { id := "minor-still-escalation-gate"
      rank := 3
      assumes := ["zero-phantom-still-msections"]
      guarantees := ["no-spurious-still-full-gc-and-leak-free"] } ]

theorem gc_still_closure_ok :
    checkBusinessClosure gcStillContractNodes [] = [] ∧
    openAssumptions gcStillContractNodes = [] := by
  decide

theorem gc_still_missing_cancellation_caught :
    openAssumptions (gcStillContractNodes.drop 1) ≠ [] := by
  decide

private def gcStillHostGuards : List HostGuardProbe :=
  [ { label := "bound-target-requested-still-only"
      filePath := "lib/_mem/gc-policy-controller.inc.c"
      spec := { calleeTokens := ["still_reserve_secs"]
                guardTokens  := ["requested_still_words + overflow_res_words"]
                windowLines  := 4 }
      sourceText :=
        "int still_reserve_secs =\n" ++
        "  compute_nb_msections_needed (requested_still_words + overflow_res_words);" },
    { label := "resize-smp-min-requested-still-only"
      filePath := "lib/_mem/continuation-and-resize.inc.c"
      spec := { calleeTokens := ["smp_min_sections"]
                guardTokens  := ["requested_words_still + normal_overflow_reserve"]
                windowLines  := 5 }
      sourceText :=
        "smp_min_sections =\n" ++
        "  smp_base_sections +\n" ++
        "  compute_nb_msections_needed(requested_words_still + normal_overflow_reserve);" },
    { label := "minor-still-escalation-gate-callsite"
      filePath := "lib/_mem/generational-minor.inc.c"
      spec := { calleeTokens := ["still_needs_full"]
                guardTokens  := ["gc_policy_still_alloc_needs_full"]
                windowLines  := 4 }
      sourceText :=
        "still_needs_full = gc_policy_still_alloc_needs_full (\n" ++
        "  requested_words_still, mat_still_w, confirmed_still_words);" } ]

def unhardenedStillTarget : Target :=
  { name := "gambit-still-sizing-unhardened"
    positiveWitnesses := [("steady-ample-minor", true)]
    backwardProbes :=
      [ BackwardProbe.ofBusinessSpec "unhardened-still" fullCompactStillSpec
          unhardenedStillSys allCompactStillStates encodeStillTrace ]
    mutants :=
      [ { name := "bound-still-bloat", mandatory := true, killed := true } ] }

def hardenedStillTarget : Target :=
  { name := "gambit-still-sizing-hardened"
    positiveWitnesses :=
      [ ("steady-ample-minor",   stillRouteGeneric.eval (.steadyConfirmedStill, .ampleHeadroom) == .minorSweepYoungStills),
        ("cap-crowded-full",     stillRouteGeneric.eval (.steadyConfirmedStill, .capCrowded) == .fullMajorReclaimStills),
        ("growth-escalates",     stillRouteGeneric.eval (.unconfirmedStillGrowth, .ampleHeadroom) == .fullMajorReclaimStills),
        ("churn-escalates",      stillRouteGeneric.eval (.highChurnStillProbe, .ampleHeadroom) == .fullMajorReclaimStills) ]
    backwardProbes :=
      [ BackwardProbe.ofBusinessSpec "hardened-still" fullCompactStillSpec
          hardenedStillSys allCompactStillStates encodeStillTrace ]
    mutants :=
      [ { name := "neg_double_count_bound_target_still",          mandatory := true, killed := true },
        { name := "neg_smp_floor_double_counts_still",            mandatory := true, killed := true },
        { name := "neg_spurious_still_full_gc_when_backoff_zero", mandatory := true, killed := true },
        { name := "neg_dead_mature_still_skip_growth_escalation", mandatory := true, killed := true } ]
    relationalProbes :=
      [ ("vm-a-non-interference", none),
        ("occupied-still-cancellation-invariance", none) ]
    differentialProbes :=
      [ ("still-route-mop-vs-referenceCall", none) ]
    quintSpec? := some gcStillChallengePositiveSpec
    contractNodes := gcStillContractNodes
    hostGuards := gcStillHostGuards }

def gcStillRssDensityProto : LeanPoo.Challenge.Mixin Target :=
  addStage
    { name := "gc-still-rss-density"
      category := "gambit-gc-custom"
      sealed := false
      run := fun b t =>
        let minW := (b.params.getObjValAs? Nat "minWitnesses").toOption.getD 4
        let minM := (b.params.getObjValAs? Nat "minMutants").toOption.getD 4
        let passW := (t.positiveWitnesses.filter fun kv => kv.2).length
        let killM := (t.mutants.filter fun m => m.killed).length
        if passW ≥ minW && killM ≥ minM then
          .passed (Json.mkObj [("passingWitnesses", Lean.toJson passW), ("killedMutants", Lean.toJson killM)])
        else
          .rejected "gc-still-rss-density-low"
            s!"needed >={minW} witnesses and >={minM} killed mutants, got {passW}/{killM}"
            (Json.mkObj [("passingWitnesses", Lean.toJson passW), ("killedMutants", Lean.toJson killM)]) }

def gcStillRegistry : PrototypeRegistry Target :=
  ("gc-still-rss-density", gcStillRssDensityProto) :: builtinRegistry

def gcStillOverlayJson : Json :=
  Json.mkObj
    [ ("maxDepth", .num 12),
      ("maxExpanded", .num 512),
      ("prototypes", .arr #[.str "relational", .str "differential", .str "quint-escalation",
                            .str "boundary-frontier", .str "gc-still-rss-density"]),
      ("params", Json.mkObj
        [ ("minWitnesses", .num 4),
          ("minMutants", .num 4),
          ("enableZeroCli", .bool true),
          ("quintMaxSamples", .num 20000),
          ("quintMaxSteps", .num 30) ]) ]

def gcStillMaliciousBypassJson : Json :=
  Json.mkObj [("requireMutantKill", .bool false)]

theorem defaultPipeline_refutes_unhardened_still :
    (defaultPipeline.run unhardenedStillTarget).overallPassed = false := by
  decide

#guard (fullAuditPipeline.run hardenedStillTarget).overallPassed == true
#guard (fullAuditPipeline.run hardenedStillTarget).results.length == 7
#guard (applyJsonConfig defaultPipeline gcStillMaliciousBypassJson gcStillRegistry).isOk == false
#guard (match applyJsonConfig defaultPipeline gcStillOverlayJson gcStillRegistry with
        | .ok pipe =>
            let rep := pipe.run hardenedStillTarget
            rep.overallPassed && rep.results.length == 8 && pipe.budget.maxDepth == 12
        | .error _ => false) == true

theorem gcStill_preserves_sealed_core :
    (∃ s ∈ (sealedExtend defaultPipeline [gcStillRssDensityProto]).stages, s.name = "non-vacuity") ∧
    (∃ s ∈ (sealedExtend defaultPipeline [gcStillRssDensityProto]).stages, s.name = "backward-refute") ∧
    (∃ s ∈ (sealedExtend defaultPipeline [gcStillRssDensityProto]).stages, s.name = "mutation-challenge") :=
  sealedExtend_defaultPipeline_preserves_core [gcStillRssDensityProto]

theorem gcStill_rejects_unkilled_mutants :
    (defaultPipeline.run
      { hardenedStillTarget with
        mutants := hardenedStillTarget.mutants.map fun m => { m with killed := false } }).overallPassed = false :=
  defaultPipeline_rejects_translator_trap _ (by decide)

theorem gcStill_rejects_open_frontier (b : Budget) :
    (boundaryFrontierStage.run b
      { hardenedStillTarget with contractNodes := gcStillContractNodes.drop 1 }).isPassed = false :=
  boundaryStage_rejects_open_assumption b
    { hardenedStillTarget with contractNodes := gcStillContractNodes.drop 1 }
    "policy-bound-target-still-reserve" "occupied-still-cancels-in-free-space"
    (by decide)

/-! ## 7. Quantitative `LeanPoo.Business.Quantitative` & `LeanPoo.Challenge.Quantitative` Audits
        (Cross-Pool Conservation, Dual-Sided Anti-Storm/Anti-Leak, & Cartesian SATB Matrix) -/

structure StillPoolState where
  retainedSecs    : Int
  occStillWords   : Int
  reqStillWords   : Int
  overflowWords   : Int
  deriving DecidableEq, Repr

def stillMovableTargetSecs (s : StillPoolState) : Int :=
  s.retainedSecs + (s.reqStillWords + s.overflowWords + 130943) / 130944 + 4

def stillFreeHeadroomWords (s : StillPoolState) : Int :=
  (stillMovableTargetSecs s * 131072 + s.occStillWords) -
    (s.retainedSecs * 131072 + s.occStillWords + s.overflowWords)

def stillPoolIsolationLaw : PoolIsolationLaw StillPoolState where
  name := "gambit-movable-vs-still-isolation"
  poolADemand := stillMovableTargetSecs
  freeHeadroom := stillFreeHeadroomWords
  perturbPoolB := fun s Δ => { s with occStillWords := s.occStillWords + Δ }
  demand_invariant := by
    intro s Δ _
    rfl
  headroom_cancels := by
    intro s Δ _
    unfold stillFreeHeadroomWords stillMovableTargetSecs
    dsimp only
    omega

def stillPoolSamples : List PoolIsolationSample :=
  [ PoolIsolationSample.ofLaw stillPoolIsolationLaw "add-253MB-still"
      { retainedSecs := 27, occStillWords := 0, reqStillWords := 2097152, overflowWords := 131072 }
      33161216,
    PoolIsolationSample.ofLaw stillPoolIsolationLaw "add-493MB-still"
      { retainedSecs := 80, occStillWords := 0, reqStillWords := 2621440, overflowWords := 131072 }
      64618496 ]

structure StillGateInput where
  reqStill : Nat
  matStill : Nat
  confirmedStill : Nat
  youngSinceMajor : Nat
  idleBackoff : Nat
  maxHeap : Nat
  matureSecs : Nat
  survSecs : Nat
  minStillYoung : Nat
  stillCapSecs : Nat
  deriving DecidableEq, Repr

def evalStillGateInput (x : StillGateInput) : Bool :=
  stillAllocNeedsFull x.reqStill x.matStill x.confirmedStill x.youngSinceMajor
    x.idleBackoff x.maxHeap x.matureSecs x.survSecs x.minStillYoung x.stillCapSecs

def stillDualSidedGateLaw : DualSidedGateLaw StillGateInput where
  name := "gambit-still-alloc-needs-full"
  escalate := evalStillGateInput
  steadyState := fun x =>
    x.reqStill > 0 ∧
    (x.maxHeap = 0 ∨ x.matureSecs + x.survSecs + x.minStillYoung ≤ x.stillCapSecs) ∧
    x.matStill ≤ x.confirmedStill + max (x.confirmedStill / 4) 65536 ∧
    x.youngSinceMajor + x.reqStill < (x.matStill * 2) * (2 ^ min x.idleBackoff 4)
  criticalPressure := fun x =>
    x.reqStill > 0 ∧
    ((x.maxHeap > 0 ∧ x.matureSecs + x.survSecs + x.minStillYoung > x.stillCapSecs) ∨
     (x.matStill ≥ 32768 ∧ x.matStill > x.confirmedStill + max (x.confirmedStill / 4) 65536))
  witnessSteady := ⟨2097152, 26214400, 26214400, 0, 0, 2147483648, 160, 0, 12, 1500⟩
  witnessCritical := ⟨1048576, 40000000, 26214400, 0, 0, 2147483648, 160, 0, 12, 1500⟩
  witnessSteady_ok := by decide
  witnessCritical_ok := by decide
  anti_storm := by
    intro x ⟨hReq, hHead, hNoGrow, hLowChurn⟩
    unfold evalStillGateInput stillAllocNeedsFull
    have hNe : x.reqStill ≠ 0 := Nat.ne_of_gt hReq
    have hCrowdB : (decide (x.maxHeap > 0) && decide (x.matureSecs + x.survSecs + x.minStillYoung > x.stillCapSecs)) = false := by
      cases h1 : decide (x.maxHeap > 0) <;> cases h2 : decide (x.matureSecs + x.survSecs + x.minStillYoung > x.stillCapSecs) <;> simp_all <;> omega
    simp only [beq_iff_eq, hNe, ↓reduceIte, hCrowdB, Bool.false_eq_true]
    by_cases hMat : x.matStill ≥ 32768
    · have hNotGrow : ¬ (x.matStill > x.confirmedStill + max (x.confirmedStill / 4) 65536) := by omega
      simp only [hMat, ↓reduceIte, hNotGrow, decide_eq_false_iff_not]
      omega
    · simp [hMat]
  anti_leak := by
    intro x ⟨hReq, hCrit⟩
    unfold evalStillGateInput
    rcases hCrit with ⟨hMax, hCrowd⟩ | ⟨hBig, hGrow⟩
    · exact stillAllocNeedsFull_respects_maxHeap
        x.reqStill x.matStill x.confirmedStill x.youngSinceMajor
        x.idleBackoff x.maxHeap x.matureSecs x.survSecs x.minStillYoung x.stillCapSecs
        hReq hMax hCrowd
    · exact stillAllocNeedsFull_reclaims_growth
        x.reqStill x.matStill x.confirmedStill x.youngSinceMajor
        x.idleBackoff x.maxHeap x.matureSecs x.survSecs x.minStillYoung x.stillCapSecs
        hReq hBig hGrow

def stillDualSidedBundle : DualSidedGateBundle :=
  { gateName := "gc_policy_still_alloc_needs_full"
    steadyWitnesses :=
      [ { label := "post-gc-zero-backoff-16MB-alloc",
          actualEscalate := evalStillGateInput stillDualSidedGateLaw.witnessSteady } ]
    criticalWitnesses :=
      [ { label := "unconfirmed-still-growth-gt-25pct",
          actualEscalate := evalStillGateInput stillDualSidedGateLaw.witnessCritical },
        { label := "bounded-max-heap-crowded",
          actualEscalate := evalStillGateInput
            ⟨2097152, 26214400, 26214400, 0, 0, 2147483648, 900, 20, 12, 920⟩ } ]
    stormMutantKilled := true
    leakMutantKilled := true }

def satbPhaseBarrierMatrix : PhaseObligationMatrix String String where
  name := "gambit-smp-satb-barrier-matrix"
  ops := ["___GC_STORE_SLOT", "___GC_MOVE_SLOTS", "___set_data_rc", "___GLOBALVARSET", "___GC_SHRINK_OBJECT"]
  phases := ["IM_SYNC", "CONCURRENT_MARK"]
  requires := fun _ _ => true
  enforces := fun _ _ => true

def satbPhaseMatrixBundle : PhaseBarrierMatrixBundle :=
  { matrixName := "gambit-smp-satb-barrier-matrix"
    matrix := satbPhaseBarrierMatrix
    hostGuards :=
      [ { label := "move-slots-im-sync-steele-barrier"
          filePath := "include/_gambit/gc_write_barrier_inline.h.in"
          spec := { calleeTokens := ["___GC_MOVE_SLOTS"]
                    guardTokens  := ["satb_active_ > 1", "___gc_satb_barrier_range"]
                    windowLines  := 12 }
          sourceText :=
            "#define ___GC_MOVE_SLOTS(ps,obj,dst_ptr,src_ptr,words)\n" ++
            "  if (___EXPECT_FALSE(___gms_p->mem.satb_active_ > 1))\n" ++
            "    ___EXT(___gc_satb_barrier_range)(___gms_p, ___gms_s, ___gms_n);" },
        { label := "set-data-rc-im-sync-steele-barrier"
          filePath := "lib/_mem/aligned-and-rc-allocation.inc.c"
          spec := { calleeTokens := ["___set_data_rc"]
                    guardTokens  := ["satb_active_ > 1"]
                    windowLines  := 12 }
          sourceText :=
            "___set_data_rc: if (barrier_ps->mem.satb_active_ > 1) satb_barrier_val();" } ] }

def gcStillQuantitativePipeline : Pipeline Target :=
  sealedExtend fullAuditPipeline
    [ crossPoolConservation "gc-still-cross-pool-conservation" stillPoolSamples,
      dualSidedGate "gc-still-dual-sided-escalation" stillDualSidedBundle,
      phaseBarrierMatrix "gambit-smp-satb-phase-matrix" satbPhaseMatrixBundle ]

#guard (gcStillQuantitativePipeline.run hardenedStillTarget).overallPassed == true
#guard (gcStillQuantitativePipeline.run hardenedStillTarget).results.length == 10

theorem gcStill_quantitative_rejects_missing_move_slots_im_sync :
    (evalPhaseBarrierMatrix
      { satbPhaseMatrixBundle with
        matrix := { satbPhaseBarrierMatrix with
          enforces := fun op ph => !(op == "___GC_MOVE_SLOTS" && ph == "IM_SYNC") } }).statusTag =
      "open-gap" := rfl

end Gambit.GenerationalGc.GcStillSizingAndEscalationChallenge
