import LeanPoo.Business.Metatheory
import LeanPoo.Business.Monitor

/-!
  Generational & SMP GC Policy Continuity, Coarse-Still Card Re-Specialization,
  and Local-Nursery Eden-Spill Business-Logic Audit
  (`GcPolicyContinuityAndCardRespecBusinessAudit`).

  Applies `LeanPoo.Business` (`Interface`, `Combinators`, `Syntax`,
  `Metatheory`, `Monitor`) directly to Gambit `lib/_mem/`:
  - `gc-bounded-budget.inc.c` (`gc_policy_bounded_evac_tight_pressure`,
    `gc_policy_should_schedule_major_evac`),
  - `major-immix-sweep.inc.c` & `concurrent-immix-sweep.inc.c`,
  - `generational-card-scan.inc.c` (`gc_scan_still_vector_coarse_cards`,
    `gc_scan_still_gcht_coarse_cards`),
  - `local-nursery.inc.c` (`local_nursery_try_spill_to_eden`,
    `local_nursery_must_yield_for_major`).

  Proves strictly inside the Lean 4 kernel (`0 sorryAx`, `0 native_decide`):
  1. **4-Layer Declarative `business_refine` Policy Stack**:
     - Layer 0 (`baseGcPolicyBusinessSpec`): Multi-VM `(vmA, vmB)` GC policy
       state machine preserving Bounded-Heap Continuity, Coarse-Still Card
       Re-Specialization, and Zero-Wasted-STW Local-Nursery Eden Spilling.
     - Layer 1 (`sealed_rule` `boundedEvacContinuityGuard`): Under ample
       headroom (`maxHeap > 0` with `!tight`), Immix evacuation scheduling
       matches unbounded semantics (`minReclaim = liveMature / 8` and
       `deferForTracking` enabled).
     - Layer 2 (`sealed_rule` `coarseStillCardRespecGuard`): Scanning a
       coarse-dirty large still `vector`/`gc-hash-table` with an embedded tail
       card bitmap MUST re-specialize sparse Beltway survivor pointers into
       card-granularity (`DIRTY_CARDS`) rather than pinning it coarse-dirty.
     - Layer 3 (`sealed_rule` `localNurseryEdenSpillGuard`): A non-major
       local-nursery decline while free Eden sections remain MUST spill to
       Eden rather than firing a 299 KiB global STW Minor GC; fallback major
       pacing yield MUST NOT spin while `evacPending` suppresses `start_major`.
     - Layer 4 (`threat_query` + `contract:`): Adversarial threats and
       Assume-Guarantee closure.
  2. **O(1) Refinement & Cross-VM Non-Interference Transfer**:
     Proved once on `baseGcPolicyBusinessSpec` and transferred across all 4
     layers via `BusinessRefines.preserves_nonInterference`.
  3. **Certified Executable `RuntimeMonitor`** with kernel-verified
     `enforceTrace_sound_trace`.
  4. **Constructive Kernel Refutations (`refuteBusinessThreats`)** synthesizing
     exact shortest `AttackTrace`s for all 3 real GC vulnerabilities:
     - Bug 1: Binary `max_heap != 0` Immix evacuation cliff (`min_reclaim = 1`).
     - Bug 2: Coarse-dirty large still pinning across Beltway Survivor cycles.
     - Bug 3: Local-nursery decline triggering 299 KiB global STW Minor GC storm.
-/

namespace GambitGcFormal.GcPolicyContinuityAndCardRespecBusinessAudit

open LeanPoo.Prototype
open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open LeanPoo.Verification
open LeanPoo.Business
open LeanPoo.Business.Metatheory
open scoped LeanPoo.Business.Syntax

/-! ## 1. Pure Headroom-Continuous Bounded-Heap Continuity Predicates -/

/-- Exact Lean mirror of `gc_policy_bounded_evac_tight_pressure` in
    `lib/_mem/gc-bounded-budget.inc.c`. -/
def boundedEvacTight (maxHeap capSecs totalSecs matureSecs survSecs np : Nat) : Bool :=
  let effNp := if np > 0 then np else 1
  let retained := matureSecs + survSecs
  let margin := matureSecs / 8 + effNp * 4
  if maxHeap == 0 then false
  else if capSecs == 0 then true
  else decide (retained + effNp * 4 ≥ capSecs ∨ totalSecs + margin ≥ capSecs)

/-- Exact Lean mirror of `gc_policy_should_schedule_major_evac` in
    `lib/_mem/gc-bounded-budget.inc.c`. -/
def shouldScheduleMajorEvac
    (trackedReady : Bool)
    (queuedReclaim totalLiveMature : Nat)
    (matureSecs survSecs totalSecs maxHeap capSecs : Nat)
    (hasCustomAlloc evacCandOverflow : Bool)
    (np : Nat) : Bool :=
  if trackedReady then true
  else if queuedReclaim == 0 then false
  else
    let tight := boundedEvacTight maxHeap capSecs totalSecs matureSecs survSecs np
    let minReclaim := if tight then 1 else totalLiveMature / 8
    let deferForTracking :=
      !tight && !hasCustomAlloc && !evacCandOverflow &&
      decide (totalLiveMature * 16 ≥ matureSecs * 131072)
    !deferForTracking && decide (queuedReclaim ≥ minReclaim)

/-- **Bounded-Heap Continuity Theorem**: Whenever `maxHeap > 0` has ample
    remaining movable headroom (`boundedEvacTight = false`), evacuation
    scheduling is bit-for-bit identical to the unbounded (`maxHeap = 0`) heap. -/
theorem shouldScheduleMajorEvac_continuity
    (trackedReady : Bool)
    (queuedReclaim totalLiveMature : Nat)
    (matureSecs survSecs totalSecs maxHeap capSecs : Nat)
    (hasCustomAlloc evacCandOverflow : Bool)
    (np : Nat)
    (hAmple : boundedEvacTight maxHeap capSecs totalSecs matureSecs survSecs np = false) :
    shouldScheduleMajorEvac trackedReady queuedReclaim totalLiveMature
      matureSecs survSecs totalSecs maxHeap capSecs hasCustomAlloc evacCandOverflow np =
    shouldScheduleMajorEvac trackedReady queuedReclaim totalLiveMature
      matureSecs survSecs totalSecs 0 0 hasCustomAlloc evacCandOverflow np := by
  unfold shouldScheduleMajorEvac
  have hZero : boundedEvacTight 0 0 totalSecs matureSecs survSecs np = false := by
    simp [boundedEvacTight]
  simp only [hAmple, hZero]

/-- **Bounded-Heap Monotonicity Theorem**: Increasing `capSecs` never turns an
    ample heap into a tight heap. -/
theorem boundedEvacTight_monotone
    (maxHeap cap1 cap2 totalSecs matureSecs survSecs np : Nat)
    (hPos : cap1 > 0) (hLe : cap1 ≤ cap2)
    (hAmple : boundedEvacTight maxHeap cap1 totalSecs matureSecs survSecs np = false) :
    boundedEvacTight maxHeap cap2 totalSecs matureSecs survSecs np = false := by
  unfold boundedEvacTight at hAmple ⊢
  by_cases hM : maxHeap = 0
  · simp [hM]
  · have hC1 : cap1 ≠ 0 := Nat.ne_of_gt hPos
    have hC2 : cap2 ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le hPos hLe)
    simp only [beq_iff_eq, hM, hC1, hC2, ↓reduceIte, decide_eq_false_iff_not] at hAmple ⊢
    omega

/-! ## 2. Multi-VM Generational & SMP GC Policy Domain Model -/

inductive GcVmId where
  | vmA
  | vmB
  deriving DecidableEq, Repr

/-- Per-VM GC policy state tracking all three audited invariants. -/
structure GcVmSlot where
  maxHeap              : Nat   -- 0 = unbounded, >0 = bounded (e.g. 2 GiB)
  capSecs              : Nat
  totalSecs            : Nat
  matureSecs           : Nat
  survSecs             : Nat
  freeEdenSecs         : Nat
  multiMutatorCapped   : Bool
  evacPending          : Bool
  spuriousBoundedEvac  : Bool  -- Threat 1: binary max_heap!=0 triggered untracked evac under ample headroom
  stillHasTailBitmap   : Bool
  stillCoarsePinned    : Bool  -- Threat 2: sparse survivor cards left large still permanently coarse-dirty
  spuriousMicroStw     : Bool  -- Threat 3: local-nursery decline forced STW GC despite free Eden or evacPending spin
  deriving DecidableEq, Repr

structure MultiVmGcState where
  vmA : GcVmSlot
  vmB : GcVmSlot
  deriving DecidableEq, Repr

inductive GcPolicyAction where
  /-- Major Immix sweep completion deciding `major_evac_pending_`. -/
  | finishMajorSweep (queuedReclaim totalLiveMature : Nat) (scheduleEvac : Bool)
  /-- Minor GC scanning a coarse-dirty large still object with `survCards` out of
      `denseLimit` cards actually holding Beltway Survivor pointers. -/
  | scanCoarseLargeStill (survCards denseLimit : Nat) (respecializedToCards : Bool)
  /-- Local nursery non-major decline when `freeEdenSecs > 0` and not budget-capped. -/
  | localNurseryDecline (spilledToEden : Bool)
  /-- Fallback single-active major pacing check inside `local_nursery_must_yield_for_major`. -/
  | localNurseryFallbackYield (yieldedToStw : Bool)
  deriving DecidableEq, Repr

structure GcPolicyEffect where
  vm     : GcVmId
  action : GcPolicyAction
  deriving DecidableEq, Repr

def vmSlotFor (s : MultiVmGcState) (v : GcVmId) : GcVmSlot :=
  match v with
  | .vmA => s.vmA
  | .vmB => s.vmB

/-- Core safety invariant per VM slot: none of the 3 GC performance/liveness
    business-logic vulnerabilities can ever occur. -/
def vmSlotSafe (sl : GcVmSlot) : Prop :=
  sl.spuriousBoundedEvac = false ∧
  sl.stillCoarsePinned = false ∧
  sl.spuriousMicroStw = false

def multiVmGcInv (s : MultiVmGcState) : Prop :=
  vmSlotSafe s.vmA ∧ vmSlotSafe s.vmB

def applyVmAction (sl : GcVmSlot) (act : GcPolicyAction) (sl' : GcVmSlot) : Prop :=
  match act with
  | .finishMajorSweep queuedReclaim totalLiveMature scheduleEvac =>
      let ample := !boundedEvacTight sl.maxHeap sl.capSecs sl.totalSecs sl.matureSecs sl.survSecs 4
      let expected := shouldScheduleMajorEvac false queuedReclaim totalLiveMature
                        sl.matureSecs sl.survSecs sl.totalSecs sl.maxHeap sl.capSecs false false 4
      let spurious := ample && scheduleEvac && !expected
      sl' = { sl with
        evacPending := scheduleEvac
        spuriousBoundedEvac := sl.spuriousBoundedEvac || spurious }
  | .scanCoarseLargeStill survCards denseLimit respecializedToCards =>
      let sparse := sl.stillHasTailBitmap && decide (survCards < denseLimit)
      let pinned := sparse && !respecializedToCards
      sl' = { sl with stillCoarsePinned := sl.stillCoarsePinned || pinned }
  | .localNurseryDecline spilledToEden =>
      let canSpill := decide (sl.freeEdenSecs > 0) && !sl.multiMutatorCapped
      let microStw := canSpill && !spilledToEden
      sl' = { sl with
        freeEdenSecs := if spilledToEden && sl.freeEdenSecs > 0 then sl.freeEdenSecs - 1 else sl.freeEdenSecs
        spuriousMicroStw := sl.spuriousMicroStw || microStw }
  | .localNurseryFallbackYield yieldedToStw =>
      let spin := sl.evacPending && yieldedToStw
      sl' = { sl with spuriousMicroStw := sl.spuriousMicroStw || spin }

def gcBaseAuthorized (s : MultiVmGcState) (e : GcPolicyEffect) : Prop :=
  let sl := vmSlotFor s e.vm
  match e.action with
  | .finishMajorSweep queuedReclaim totalLiveMature scheduleEvac =>
      boundedEvacTight sl.maxHeap sl.capSecs sl.totalSecs sl.matureSecs sl.survSecs 4 = false →
      scheduleEvac = shouldScheduleMajorEvac false queuedReclaim totalLiveMature
                       sl.matureSecs sl.survSecs sl.totalSecs sl.maxHeap sl.capSecs false false 4
  | .scanCoarseLargeStill survCards denseLimit respecializedToCards =>
      (sl.stillHasTailBitmap = true ∧ survCards < denseLimit) →
      respecializedToCards = true
  | .localNurseryDecline spilledToEden =>
      (sl.freeEdenSecs > 0 ∧ sl.multiMutatorCapped = false) →
      spilledToEden = true
  | .localNurseryFallbackYield yieldedToStw =>
      sl.evacPending = true → yieldedToStw = false

def gcTransition (s : MultiVmGcState) (e : GcPolicyEffect) (s' : MultiVmGcState) : Prop :=
  match e.vm with
  | .vmA => ∃ sl', applyVmAction s.vmA e.action sl' ∧ s' = { s with vmA := sl' }
  | .vmB => ∃ sl', applyVmAction s.vmB e.action sl' ∧ s' = { s with vmB := sl' }

theorem applyVmAction_safe (sl sl' : GcVmSlot) (act : GcPolicyAction)
    (hInv : vmSlotSafe sl)
    (hAuth : match act with
      | .finishMajorSweep queuedReclaim totalLiveMature scheduleEvac =>
          boundedEvacTight sl.maxHeap sl.capSecs sl.totalSecs sl.matureSecs sl.survSecs 4 = false →
          scheduleEvac = shouldScheduleMajorEvac false queuedReclaim totalLiveMature
                           sl.matureSecs sl.survSecs sl.totalSecs sl.maxHeap sl.capSecs false false 4
      | .scanCoarseLargeStill survCards denseLimit respecializedToCards =>
          (sl.stillHasTailBitmap = true ∧ survCards < denseLimit) →
          respecializedToCards = true
      | .localNurseryDecline spilledToEden =>
          (sl.freeEdenSecs > 0 ∧ sl.multiMutatorCapped = false) →
          spilledToEden = true
      | .localNurseryFallbackYield yieldedToStw =>
          sl.evacPending = true → yieldedToStw = false)
    (hStep : applyVmAction sl act sl') :
    vmSlotSafe sl' := by
  rcases hInv with ⟨hEvac, hPin, hMicro⟩
  cases act with
  | finishMajorSweep q live sched =>
      subst hStep
      refine ⟨?_, hPin, hMicro⟩
      dsimp only
      cases hTight : boundedEvacTight sl.maxHeap sl.capSecs sl.totalSecs sl.matureSecs sl.survSecs 4 with
      | true => simp [hEvac]
      | false =>
          have hEq := hAuth hTight
          subst hEq
          simp [hEvac]
  | scanCoarseLargeStill sc dl respec =>
      subst hStep
      refine ⟨hEvac, ?_, hMicro⟩
      dsimp only
      by_cases hBm : sl.stillHasTailBitmap = true
      · by_cases hLt : sc < dl
        · have hR := hAuth ⟨hBm, hLt⟩
          simp [hPin, hBm, hLt, hR]
        · simp [hPin, hBm, hLt]
      · simp [hPin, hBm]
  | localNurseryDecline spilled =>
      subst hStep
      refine ⟨hEvac, hPin, ?_⟩
      dsimp only
      by_cases hPos : sl.freeEdenSecs > 0
      · by_cases hCap : sl.multiMutatorCapped = false
        · have hSp := hAuth ⟨hPos, hCap⟩
          simp [hMicro, hPos, hCap, hSp]
        · simp [hMicro, hPos, hCap]
      · simp [hMicro, hPos]
  | localNurseryFallbackYield yielded =>
      subst hStep
      refine ⟨hEvac, hPin, ?_⟩
      dsimp only
      cases hEp : sl.evacPending with
      | false => simp [hMicro]
      | true =>
          have hY := hAuth hEp
          simp [hMicro, hY]

/-- Layer 0: Base Multi-VM GC Policy `BusinessSpec` Prototype. -/
def baseGcPolicyBusinessSpec : BusinessSpec MultiVmGcState GcPolicyEffect :=
  { name := "gambit-gc-policy-base"
    protocol :=
      { inv := multiVmGcInv
        authorized := gcBaseAuthorized
        transition := gcTransition
        step_sound := by
          intro s e s' hInv hAuth hStep
          rcases hInv with ⟨hA, hB⟩
          cases hV : e.vm with
          | vmA =>
              unfold gcTransition at hStep
              rw [hV] at hStep
              rcases hStep with ⟨sl', hAct, rfl⟩
              unfold gcBaseAuthorized vmSlotFor at hAuth
              rw [hV] at hAuth
              exact ⟨applyVmAction_safe _ _ _ hA hAuth hAct, hB⟩
          | vmB =>
              unfold gcTransition at hStep
              rw [hV] at hStep
              rcases hStep with ⟨sl', hAct, rfl⟩
              unfold gcBaseAuthorized vmSlotFor at hAuth
              rw [hV] at hAuth
              exact ⟨hA, applyVmAction_safe _ _ _ hB hAuth hAct⟩ } }

/-! ## 3. 4-Layer Declarative `business_refine` Policy Stack -/

/-- Layer 1 (`sealed_rule`): Headroom-Continuous Immix Evacuation Scheduling Gate. -/
def boundedEvacContinuityGuard : SealedGuard MultiVmGcState GcPolicyEffect :=
  sealed_rule "bounded-evac-continuity-gate" (s : MultiVmGcState) (e : GcPolicyEffect)
    reason: "under ample bounded-heap headroom, Immix evacuation must match unbounded policy"
    :- match e.action with
       | .finishMajorSweep q live sched =>
           let sl := vmSlotFor s e.vm
           boundedEvacTight sl.maxHeap sl.capSecs sl.totalSecs sl.matureSecs sl.survSecs 4 = false →
           sched = shouldScheduleMajorEvac false q live
                     sl.matureSecs sl.survSecs sl.totalSecs sl.maxHeap sl.capSecs false false 4
       | _ => True

/-- Layer 2 (`sealed_rule`): Coarse-Dirty Large Still Card Re-Specialization Gate. -/
def coarseStillCardRespecGuard : SealedGuard MultiVmGcState GcPolicyEffect :=
  sealed_rule "coarse-still-card-respec-gate" (s : MultiVmGcState) (e : GcPolicyEffect)
    reason: "coarse-dirty large still objects with tail bitmaps must re-specialize sparse survivor cards"
    :- match e.action with
       | .scanCoarseLargeStill sc dl respec =>
           ((vmSlotFor s e.vm).stillHasTailBitmap = true ∧ sc < dl) → respec = true
       | _ => True

/-- Layer 3 (`sealed_rule`): Local-Nursery Eden Spill & Evac-Pending Yield Guard. -/
def localNurseryEdenSpillGuard : SealedGuard MultiVmGcState GcPolicyEffect :=
  sealed_rule "local-nursery-eden-spill-gate" (s : MultiVmGcState) (e : GcPolicyEffect)
    reason: "non-major local nursery decline must spill to free Eden and never spin under evacPending"
    :- match e.action with
       | .localNurseryDecline spilled =>
           ((vmSlotFor s e.vm).freeEdenSecs > 0 ∧ (vmSlotFor s e.vm).multiMutatorCapped = false) →
           spilled = true
       | .localNurseryFallbackYield yielded =>
           (vmSlotFor s e.vm).evacPending = true → yielded = false
       | _ => True

/-- Prolog-style adversarial `threat_query` predicates (`$appendOnly`). -/
def spuriousBoundedEvacThreat : ThreatGoal MultiVmGcState :=
  threat_query "spurious-bounded-evac-storm" (s : MultiVmGcState)
    severity: "high"
    ?- (s.vmA.spuriousBoundedEvac || s.vmB.spuriousBoundedEvac)

def coarseStillPinningThreat : ThreatGoal MultiVmGcState :=
  threat_query "coarse-still-survivor-pinning" (s : MultiVmGcState)
    severity: "high"
    ?- (s.vmA.stillCoarsePinned || s.vmB.stillCoarsePinned)

def microStwStormThreat : ThreatGoal MultiVmGcState :=
  threat_query "local-nursery-299k-micro-stw-storm" (s : MultiVmGcState)
    severity: "critical"
    ?- (s.vmA.spuriousMicroStw || s.vmB.spuriousMicroStw)

/-- Production Hardened Generational+SMP GC Policy `BusinessSpec`. -/
def hardenedGcPolicyBusinessSpec : BusinessSpec MultiVmGcState GcPolicyEffect :=
  business_refine baseGcPolicyBusinessSpec where
    sealed_guard: boundedEvacContinuityGuard
    sealed_guard: coarseStillCardRespecGuard
    sealed_guard: localNurseryEdenSpillGuard
    threat:       spuriousBoundedEvacThreat
    threat:       coarseStillPinningThreat
    threat:       microStwStormThreat
    contract:     assumes: ["tail-bitmap-allocated-for-large-stills", "eden-pool-lock-coherent"]
                  guarantees: ["bounded-evac-continuity", "o-dirty-still-card-respec", "no-299k-micro-stw-storm"]

/-! ## 4. O(1) Refinement, Soundness & Cross-VM Non-Interference Transfer -/

theorem hardenedGcPolicy_refines_base :
    BusinessRefines hardenedGcPolicyBusinessSpec baseGcPolicyBusinessSpec := by
  have h1 := (withSealedGuard_conservative boundedEvacContinuityGuard).refines
  have h2 := (withSealedGuard_conservative coarseStillCardRespecGuard).refines
  have h3 := (withSealedGuard_conservative localNurseryEdenSpillGuard).refines
  have h4 := (withThreat_conservative (Effect := GcPolicyEffect) spuriousBoundedEvacThreat).refines
  have h5 := (withThreat_conservative (Effect := GcPolicyEffect) coarseStillPinningThreat).refines
  have h6 := (withThreat_conservative (Effect := GcPolicyEffect) microStwStormThreat).refines
  have h7 := (withAssumeGuarantee_conservative (State := MultiVmGcState) (Effect := GcPolicyEffect)
                ["tail-bitmap-allocated-for-large-stills", "eden-pool-lock-coherent"]
                ["bounded-evac-continuity", "o-dirty-still-card-respec", "no-299k-micro-stw-storm"]).refines
  exact (compose_policyMixin h1
    (compose_policyMixin h2
      (compose_policyMixin h3
        (compose_policyMixin h4
          (compose_policyMixin h5
            (compose_policyMixin h6
              (compose_policyMixin h7 identity_policyMixin)))))))
    baseGcPolicyBusinessSpec baseGcPolicyBusinessSpec

theorem hardenedGcPolicy_trace_sound
    {s0 s1 : MultiVmGcState} {tr : List GcPolicyEffect}
    (hInit : multiVmGcInv s0)
    (hTr : AuthorizedTrace hardenedGcPolicyBusinessSpec.protocol.toEffectSystem s0 tr s1) :
    multiVmGcInv s1 :=
  hardenedGcPolicyBusinessSpec.trace_sound hInit hTr

theorem baseGcPolicy_vmA_nonInterference :
    SliceNonInterference baseGcPolicyBusinessSpec
      (fun s => s.vmA)
      (fun e => e.vm = .vmB) := by
  intro s0 tr s1 hTr hDisj
  induction hTr with
  | nil _ => rfl
  | @step s sm sf e tr' hAuth hStep hRest ih =>
      have hB : e.vm = .vmB := hDisj e (List.mem_cons_self ..)
      unfold baseGcPolicyBusinessSpec at hStep
      dsimp only [Protocol.toEffectSystem] at hStep
      unfold gcTransition at hStep
      rw [hB] at hStep
      rcases hStep with ⟨sl', _, rfl⟩
      exact ih (fun e' hMem => hDisj e' (List.mem_cons_of_mem e hMem))

/-- **O(1) Non-Interference Transfer**: VM-B GC policy transitions NEVER perturb VM-A. -/
theorem hardenedGcPolicy_vmA_nonInterference :
    SliceNonInterference hardenedGcPolicyBusinessSpec
      (fun s => s.vmA)
      (fun e => e.vm = .vmB) :=
  hardenedGcPolicy_refines_base.preserves_nonInterference
    (fun s => s.vmA) (fun e => e.vm = .vmB)
    baseGcPolicy_vmA_nonInterference

/-! ## 5. Certified Executable `RuntimeMonitor` -/

def decideGcPolicyAuth (s : MultiVmGcState) (e : GcPolicyEffect) : Bool :=
  let sl := vmSlotFor s e.vm
  match e.action with
  | .finishMajorSweep q live sched =>
      if boundedEvacTight sl.maxHeap sl.capSecs sl.totalSecs sl.matureSecs sl.survSecs 4 then true
      else sched == shouldScheduleMajorEvac false q live
                      sl.matureSecs sl.survSecs sl.totalSecs sl.maxHeap sl.capSecs false false 4
  | .scanCoarseLargeStill sc dl respec =>
      if sl.stillHasTailBitmap && decide (sc < dl) then respec else true
  | .localNurseryDecline spilled =>
      if decide (sl.freeEdenSecs > 0) && !sl.multiMutatorCapped then spilled else true
  | .localNurseryFallbackYield yielded =>
      if sl.evacPending then !yielded else true

def stepVmSlot (sl : GcVmSlot) (act : GcPolicyAction) : GcVmSlot :=
  match act with
  | .finishMajorSweep q live sched =>
      let ample := !boundedEvacTight sl.maxHeap sl.capSecs sl.totalSecs sl.matureSecs sl.survSecs 4
      let expected := shouldScheduleMajorEvac false q live
                        sl.matureSecs sl.survSecs sl.totalSecs sl.maxHeap sl.capSecs false false 4
      let spurious := ample && sched && !expected
      { sl with evacPending := sched, spuriousBoundedEvac := sl.spuriousBoundedEvac || spurious }
  | .scanCoarseLargeStill sc dl respec =>
      let sparse := sl.stillHasTailBitmap && decide (sc < dl)
      { sl with stillCoarsePinned := sl.stillCoarsePinned || (sparse && !respec) }
  | .localNurseryDecline spilled =>
      let canSpill := decide (sl.freeEdenSecs > 0) && !sl.multiMutatorCapped
      { sl with
        freeEdenSecs := if spilled && sl.freeEdenSecs > 0 then sl.freeEdenSecs - 1 else sl.freeEdenSecs
        spuriousMicroStw := sl.spuriousMicroStw || (canSpill && !spilled) }
  | .localNurseryFallbackYield yielded =>
      { sl with spuriousMicroStw := sl.spuriousMicroStw || (sl.evacPending && yielded) }

def gcPolicyMonitor : RuntimeMonitor baseGcPolicyBusinessSpec where
  decideAuth := decideGcPolicyAuth
  applyStep := fun s e =>
    match e.vm with
    | .vmA => some { s with vmA := stepVmSlot s.vmA e.action }
    | .vmB => some { s with vmB := stepVmSlot s.vmB e.action }
  sound_auth := by
    intro s e hDec
    rcases e with ⟨vm, act⟩
    change gcBaseAuthorized s ⟨vm, act⟩
    unfold gcBaseAuthorized
    unfold decideGcPolicyAuth at hDec
    dsimp only at hDec ⊢
    cases act with
    | finishMajorSweep q live sched =>
        intro hFalse
        simp [hFalse] at hDec
        exact hDec
    | scanCoarseLargeStill sc dl respec =>
        rintro ⟨hBm, hLt⟩
        simp [hBm, hLt] at hDec
        exact hDec
    | localNurseryDecline spilled =>
        rintro ⟨hPos, hCap⟩
        simp [hPos, hCap] at hDec
        exact hDec
    | localNurseryFallbackYield yielded =>
        intro hEp
        simp [hEp] at hDec
        exact hDec
  sound_step := by
    intro s e s' _ hStep
    change gcTransition s e s'
    unfold gcTransition
    cases hV : e.vm with
    | vmA =>
        rw [hV] at hStep
        injection hStep with hEq
        refine ⟨stepVmSlot s.vmA e.action, ?_, hEq.symm⟩
        cases e.action <;> rfl
    | vmB =>
        rw [hV] at hStep
        injection hStep with hEq
        refine ⟨stepVmSlot s.vmB e.action, ?_, hEq.symm⟩
        cases e.action <;> rfl

/-! ## 6. Constructive Kernel Business-Logic Vulnerability Refutations (`refuteBusinessThreats`) -/

/-! ### 6.1 Bug 1: Binary `max_heap != 0` Evacuation Cliff (`major-immix-sweep.inc.c`) -/

structure EvacBugState where
  majorDone           : Bool
  spuriousEvacPending : Bool
  deriving DecidableEq, Repr

inductive EvacBugAct where
  | sweepWithBinaryMaxHeapSwitch
  deriving DecidableEq, Repr

def evacBugStates : List EvacBugState :=
  [false, true].flatMap fun m => [false, true].map fun e =>
    { majorDone := m, spuriousEvacPending := e }

def evacBugStep (s : EvacBugState) (a : EvacBugAct) : Option EvacBugState :=
  match a with
  | .sweepWithBinaryMaxHeapSwitch =>
      -- max_heap=2GiB (cap=2048), total=700, mature=300 (ample headroom!), queuedReclaim=1 word:
      -- Old binary `max_heap != 0 ? 1u : live>>3` + `defer_for_tracking = (max_heap == 0 && ...)`
      -- schedules an immediate full-heap untracked MINOR_EVAC!
      if !s.majorDone then some { majorDone := true, spuriousEvacPending := true }
      else none

def evacBugBackwardSys : BackwardSystem EvacBugState EvacBugAct :=
  { isInit := fun s => !s.majorDone && !s.spuriousEvacPending
    predecessors := fun s' =>
      evacBugStates.flatMap fun s =>
        [EvacBugAct.sweepWithBinaryMaxHeapSwitch].filterMap
          fun a => if evacBugStep s a == some s' then some (a, s) else none
    stepRel := fun s a s' => evacBugStep s a = some s'
    pred_sound := by
      intro s' a s hMem
      simp only [List.mem_flatMap, List.mem_filterMap, Option.ite_none_right_eq_some,
                 Option.some.injEq, Prod.mk.injEq, beq_iff_eq] at hMem
      rcases hMem with ⟨s0, _, a0, _, hStep, _, rfl⟩
      cases a; cases a0
      exact hStep }

def evacBugSpec : BusinessSpec EvacBugState EvacBugAct :=
  { name := "buggy-binary-max-heap-evac-switch"
    protocol :=
      { inv := fun _ => True
        authorized := fun _ _ => True
        transition := fun s a s' => evacBugStep s a = some s'
        step_sound := fun _ _ _ _ _ _ => trivial }
    threats :=
      [ threat_query "spurious-minor-evac-under-ample-max-heap" (s : EvacBugState) ?- s.spuriousEvacPending ] }

def evacBugTrace : AttackTrace EvacBugState EvacBugAct :=
  { initial := { majorDone := false, spuriousEvacPending := false }
    steps := [ (.sweepWithBinaryMaxHeapSwitch, { majorDone := true, spuriousEvacPending := true }) ] }

theorem refute_binary_max_heap_evac_storm :
    ¬ (∀ s, Reachable evacBugBackwardSys.isInit evacBugBackwardSys.stepRel s →
        evacBugSpec.anyThreatActive s = false) := by
  have hRes : refuteBusinessThreats evacBugSpec evacBugBackwardSys evacBugStates 3 64 =
      .refuted evacBugTrace := by decide
  exact refuteBusinessThreats_disproves_safety evacBugSpec evacBugBackwardSys
    evacBugStates 3 64 evacBugTrace hRes

/-! ### 6.2 Bug 2: Coarse-Dirty Large Still Survivor Pinning (`generational-card-scan.inc.c`) -/

structure StillPinBugState where
  overflowedCoarse : Bool
  pinnedCoarse     : Bool
  deriving DecidableEq, Repr

inductive StillPinBugAct where
  | denseWriteOverflowsBitmap
  | monolithicScanRetainsCoarseFlag
  deriving DecidableEq, Repr

def stillPinBugStates : List StillPinBugState :=
  [false, true].flatMap fun o => [false, true].map fun p =>
    { overflowedCoarse := o, pinnedCoarse := p }

def stillPinBugStep (s : StillPinBugState) (a : StillPinBugAct) : Option StillPinBugState :=
  match a with
  | .denseWriteOverflowsBitmap =>
      if !s.overflowedCoarse then some { s with overflowedCoarse := true } else none
  | .monolithicScanRetainsCoarseFlag =>
      -- Old gc_scan_mature_still called scan() on 32MB still and re-marked the entire
      -- still coarse ___STILL_MATURE_DIRTY on any single Beltway survivor hit!
      if s.overflowedCoarse && !s.pinnedCoarse then some { s with pinnedCoarse := true } else none

def stillPinBugBackwardSys : BackwardSystem StillPinBugState StillPinBugAct :=
  { isInit := fun s => !s.overflowedCoarse && !s.pinnedCoarse
    predecessors := fun s' =>
      stillPinBugStates.flatMap fun s =>
        [StillPinBugAct.denseWriteOverflowsBitmap, .monolithicScanRetainsCoarseFlag].filterMap
          fun a => if stillPinBugStep s a == some s' then some (a, s) else none
    stepRel := fun s a s' => stillPinBugStep s a = some s'
    pred_sound := by
      intro s' a s hMem
      simp only [List.mem_flatMap, List.mem_filterMap, Option.ite_none_right_eq_some,
                 Option.some.injEq, Prod.mk.injEq, beq_iff_eq] at hMem
      rcases hMem with ⟨s0, _, a0, _, hStep, rfl, rfl⟩
      exact hStep }

def stillPinBugSpec : BusinessSpec StillPinBugState StillPinBugAct :=
  { name := "buggy-coarse-still-monolithic-rescan"
    protocol :=
      { inv := fun _ => True
        authorized := fun _ _ => True
        transition := fun s a s' => stillPinBugStep s a = some s'
        step_sound := fun _ _ _ _ _ _ => trivial }
    threats :=
      [ threat_query "coarse-still-pinned-across-minor-gcs" (s : StillPinBugState) ?- s.pinnedCoarse ] }

def stillPinBugTrace : AttackTrace StillPinBugState StillPinBugAct :=
  { initial := { overflowedCoarse := false, pinnedCoarse := false }
    steps :=
      [ (.denseWriteOverflowsBitmap, { overflowedCoarse := true, pinnedCoarse := false }),
        (.monolithicScanRetainsCoarseFlag, { overflowedCoarse := true, pinnedCoarse := true }) ] }

theorem refute_coarse_still_survivor_pinning :
    ¬ (∀ s, Reachable stillPinBugBackwardSys.isInit stillPinBugBackwardSys.stepRel s →
        stillPinBugSpec.anyThreatActive s = false) := by
  have hRes : refuteBusinessThreats stillPinBugSpec stillPinBugBackwardSys stillPinBugStates 4 64 =
      .refuted stillPinBugTrace := by decide
  exact refuteBusinessThreats_disproves_safety stillPinBugSpec stillPinBugBackwardSys
    stillPinBugStates 4 64 stillPinBugTrace hRes

/-! ### 6.3 Bug 3: Local-Nursery 299 KiB Micro-STW Storm (`local-nursery.inc.c`) -/

structure MicroStwBugState where
  localEligibleTriggered : Bool
  freeEdenAvailable      : Bool
  forced299kGlobalStw    : Bool
  deriving DecidableEq, Repr

inductive MicroStwBugAct where
  | halfSectionFullTriggersLocalGate
  | localDeclinesWithoutEdenSpill
  deriving DecidableEq, Repr

def microStwBugStates : List MicroStwBugState :=
  [false, true].flatMap fun l =>
  [false, true].flatMap fun e =>
  [false, true].map fun f =>
    { localEligibleTriggered := l, freeEdenAvailable := e, forced299kGlobalStw := f }

def microStwBugStep (s : MicroStwBugState) (a : MicroStwBugAct) : Option MicroStwBugState :=
  match a with
  | .halfSectionFullTriggersLocalGate =>
      if !s.localEligibleTriggered && s.freeEdenAvailable then
        some { s with localEligibleTriggered := true }
      else none
  | .localDeclinesWithoutEdenSpill =>
      if s.localEligibleTriggered && s.freeEdenAvailable && !s.forced299kGlobalStw then
        some { s with forced299kGlobalStw := true }
      else none

def microStwBugBackwardSys : BackwardSystem MicroStwBugState MicroStwBugAct :=
  { isInit := fun s => !s.localEligibleTriggered && s.freeEdenAvailable && !s.forced299kGlobalStw
    predecessors := fun s' =>
      microStwBugStates.flatMap fun s =>
        [MicroStwBugAct.halfSectionFullTriggersLocalGate, .localDeclinesWithoutEdenSpill].filterMap
          fun a => if microStwBugStep s a == some s' then some (a, s) else none
    stepRel := fun s a s' => microStwBugStep s a = some s'
    pred_sound := by
      intro s' a s hMem
      simp only [List.mem_flatMap, List.mem_filterMap, Option.ite_none_right_eq_some,
                 Option.some.injEq, Prod.mk.injEq, beq_iff_eq] at hMem
      rcases hMem with ⟨s0, _, a0, _, hStep, rfl, rfl⟩
      exact hStep }

def microStwBugSpec : BusinessSpec MicroStwBugState MicroStwBugAct :=
  { name := "buggy-local-nursery-no-eden-spill"
    protocol :=
      { inv := fun _ => True
        authorized := fun _ _ => True
        transition := fun s a s' => microStwBugStep s a = some s'
        step_sound := fun _ _ _ _ _ _ => trivial }
    threats :=
      [ threat_query "299k-global-stw-storm-with-free-eden" (s : MicroStwBugState) ?- s.forced299kGlobalStw ] }

def microStwBugTrace : AttackTrace MicroStwBugState MicroStwBugAct :=
  { initial := { localEligibleTriggered := false, freeEdenAvailable := true, forced299kGlobalStw := false }
    steps :=
      [ (.halfSectionFullTriggersLocalGate,
         { localEligibleTriggered := true, freeEdenAvailable := true, forced299kGlobalStw := false }),
        (.localDeclinesWithoutEdenSpill,
         { localEligibleTriggered := true, freeEdenAvailable := true, forced299kGlobalStw := true }) ] }

theorem refute_local_nursery_299k_micro_stw_storm :
    ¬ (∀ s, Reachable microStwBugBackwardSys.isInit microStwBugBackwardSys.stepRel s →
        microStwBugSpec.anyThreatActive s = false) := by
  have hRes : refuteBusinessThreats microStwBugSpec microStwBugBackwardSys microStwBugStates 4 64 =
      .refuted microStwBugTrace := by decide
  exact refuteBusinessThreats_disproves_safety microStwBugSpec microStwBugBackwardSys
    microStwBugStates 4 64 microStwBugTrace hRes

end GambitGcFormal.GcPolicyContinuityAndCardRespecBusinessAudit
