import LeanPoo.Verification.BackwardSearch
import FastBackwardSearch

/-!
  Runtime Layer Cross-Layer Seam Unbounded Theorems & Kernel-Verified
  `BackwardSearch` Refutations (`Gambit.Common.RuntimeLayerSeamRefutation`).

  Extends `Gambit.Common.CrossLayerSeamRefutation` (Seams 1-5) across the
  GC/Continuation/Fiber runtime layers (Seams 6-7), enforcing purely
  structural invariants (zero synthetic `*_bug : Bool` flags):

  6. L3 Concurrent Major SATB / Immix Evacuation <-> L4 Shadow Mark Stack &
     Circular Stack Wrap (no slab reclaim while wrapped continuation chunk is
     live or unmarked).
  7. L4 SRFI-226 One-Shot Continuation <-> L5 Unified 5-State Waiter Kernel &
     Fiber Channel/Nursery Cancel (at most one active carrier executes a parked
     one-shot fiber continuation across concurrent wake vs cancel/timeout).
-/

namespace Gambit.Common.RuntimeLayerSeamRefutation

open LeanPoo.Verification
open GambitProductionDesign.FastBackwardSearch

/-! ## Seam 6: L3 SATB / Immix Evacuation <-> L4 Shadow Mark Stack & Stack Wrap -/

structure SatbShadowStackState where
  satbActive   : Bool
  chunkWrapped : Bool
  shadowMarked : Bool
  slabPinned   : Bool
  slabSwept    : Bool
  contResumed  : Bool
  deriving DecidableEq, Repr, Ord

/-- Purely structural joint invariant (zero `*_bug` flags):
    a live wrapped continuation chunk (or resumed continuation) MUST NOT
    reside on a swept Immix slab. -/
def satbShadowStackSafe (s : SatbShadowStackState) : Prop :=
  (s.chunkWrapped = true → s.slabSwept = false) ∧
  (s.contResumed = true → s.slabSwept = false ∧ s.chunkWrapped = true)

def satbShadowStackInit : SatbShadowStackState :=
  { satbActive := false, chunkWrapped := false, shadowMarked := false,
    slabPinned := false, slabSwept := false, contResumed := false }

inductive SatbShadowStackAct where
  | satbStart
  | wrapChunk
  | drainShadowMarkStack
  | sweepUnmarkedSlab
  | resumeCont
  | exitCont
  deriving DecidableEq, Repr

def encodeSatbShadowStackState (s : SatbShadowStackState) : Lean.Json :=
  Lean.Json.mkObj
    [ ("satbActive", Lean.Json.bool s.satbActive),
      ("chunkWrapped", Lean.Json.bool s.chunkWrapped),
      ("shadowMarked", Lean.Json.bool s.shadowMarked),
      ("slabPinned", Lean.Json.bool s.slabPinned),
      ("slabSwept", Lean.Json.bool s.slabSwept),
      ("contResumed", Lean.Json.bool s.contResumed) ]

def encodeSatbShadowStackAct : SatbShadowStackAct → Lean.Json
  | .satbStart => Lean.Json.str "satbStart"
  | .wrapChunk => Lean.Json.str "wrapChunk"
  | .drainShadowMarkStack => Lean.Json.str "drainShadowMarkStack"
  | .sweepUnmarkedSlab => Lean.Json.str "sweepUnmarkedSlab"
  | .resumeCont => Lean.Json.str "resumeCont"
  | .exitCont => Lean.Json.str "exitCont"

def satbShadowStackStep (guardShadowPin : Bool) (s : SatbShadowStackState) :
    List (SatbShadowStackAct × SatbShadowStackState) :=
  let startSatb :=
    if !s.satbActive then
      [(.satbStart, { s with satbActive := true })]
    else []
  let wrap :=
    if !s.chunkWrapped && !s.slabSwept then
      [(.wrapChunk, { s with
          chunkWrapped := true,
          slabPinned := guardShadowPin,
          shadowMarked := !s.satbActive })]
    else []
  let drain :=
    if s.chunkWrapped && !s.shadowMarked then
      [(.drainShadowMarkStack, { s with shadowMarked := true })]
    else []
  let sweep :=
    if !s.slabSwept &&
       ((!guardShadowPin && !s.shadowMarked) || (guardShadowPin && !s.slabPinned && !s.chunkWrapped)) then
      [(.sweepUnmarkedSlab, { s with slabSwept := true })]
    else []
  let resume :=
    if s.chunkWrapped && !s.contResumed then
      [(.resumeCont, { s with contResumed := true })]
    else []
  let exitC :=
    if s.chunkWrapped then
      [(.exitCont, { s with chunkWrapped := false, contResumed := false, slabPinned := false })]
    else []
  startSatb ++ wrap ++ drain ++ sweep ++ resume ++ exitC

/-- Unbounded structural safety theorem for Seam 6: every guarded transition
    preserves `satbShadowStackSafe` across arbitrary executions. -/
theorem satbShadowStack_step_preserves_safe (s s' : SatbShadowStackState) (a : SatbShadowStackAct)
    (hSafe : satbShadowStackSafe s)
    (hStep : (a, s') ∈ satbShadowStackStep true s) :
    satbShadowStackSafe s' := by
  unfold satbShadowStackStep at hStep
  simp only [List.mem_append] at hStep
  rcases hStep with ((((hS | hW) | hD) | hSw) | hR) | hE
  · split at hS
    · simp only [List.mem_singleton, Prod.mk.injEq] at hS
      rcases hS with ⟨_, rfl⟩
      exact hSafe
    · cases hS
  · split at hW
    · rename_i hCond
      simp only [List.mem_singleton, Prod.mk.injEq] at hW
      rcases hW with ⟨_, rfl⟩
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hCond
      exact ⟨fun _ => hCond.2, fun _ => ⟨hCond.2, rfl⟩⟩
    · cases hW
  · split at hD
    · simp only [List.mem_singleton, Prod.mk.injEq] at hD
      rcases hD with ⟨_, rfl⟩
      exact hSafe
    · cases hD
  · split at hSw
    · rename_i hCond
      simp only [Bool.not_true, Bool.false_and, Bool.false_or, Bool.true_and,
                 Bool.and_eq_true, Bool.not_eq_true'] at hCond
      simp only [List.mem_singleton, Prod.mk.injEq] at hSw
      rcases hSw with ⟨_, rfl⟩
      refine ⟨fun hCw => ?_, fun hRes => ?_⟩
      · rw [hCond.2.2] at hCw; cases hCw
      · have hCw := (hSafe.2 hRes).2
        rw [hCond.2.2] at hCw; cases hCw
    · cases hSw
  · split at hR
    · rename_i hCond
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hCond
      simp only [List.mem_singleton, Prod.mk.injEq] at hR
      rcases hR with ⟨_, rfl⟩
      exact ⟨hSafe.1, fun _ => ⟨hSafe.1 hCond.1, hCond.1⟩⟩
    · cases hR
  · split at hE
    · simp only [List.mem_singleton, Prod.mk.injEq] at hE
      rcases hE with ⟨_, rfl⟩
      exact ⟨fun h => by simp at h, fun h => by simp at h⟩
    · cases hE

def satbShadowStackUniverse : List SatbShadowStackState :=
  (List.flatMap (fun sa =>
   List.flatMap (fun cw =>
   List.flatMap (fun sm =>
   List.flatMap (fun sp =>
   List.flatMap (fun ss =>
   List.map (fun cr =>
     { satbActive := sa, chunkWrapped := cw, shadowMarked := sm,
       slabPinned := sp, slabSwept := ss, contResumed := cr })
     [false, true]) [false, true]) [false, true]) [false, true]) [false, true]) [false, true])

def satbShadowStackBadStates : List SatbShadowStackState :=
  satbShadowStackUniverse.filter fun s =>
    (s.chunkWrapped && s.slabSwept) || (s.contResumed && (s.slabSwept || !s.chunkWrapped))

theorem satbShadowStackBadStates_violate_safe :
    ∀ s ∈ satbShadowStackBadStates, ¬ satbShadowStackSafe s := by
  intro s hs hSafe
  unfold satbShadowStackBadStates at hs
  simp only [List.mem_filter, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hs
  rcases hs.2 with ⟨hCw, hSw⟩ | ⟨hRes, hSw | hNcw⟩
  · have h := hSafe.1 hCw; rw [hSw] at h; cases h
  · have h := (hSafe.2 hRes).1; rw [hSw] at h; cases h
  · have h := (hSafe.2 hRes).2; rw [hNcw] at h; cases h

def safeSatbShadowStackSys : BackwardSystem SatbShadowStackState SatbShadowStackAct :=
  BackwardSystem.ofForwardStep (· == satbShadowStackInit) satbShadowStackUniverse (satbShadowStackStep true)

def mutantSatbDropShadowPinSys : BackwardSystem SatbShadowStackState SatbShadowStackAct :=
  BackwardSystem.ofForwardStep (· == satbShadowStackInit) satbShadowStackUniverse (satbShadowStackStep false)

def safeSatbShadowStackSearch : BackwardRefuteResult SatbShadowStackState SatbShadowStackAct :=
  fastBackwardSearchBounded safeSatbShadowStackSys satbShadowStackBadStates 8 64 256

def mutantSatbDropShadowPinSearch : BackwardRefuteResult SatbShadowStackState SatbShadowStackAct :=
  fastBackwardSearchBounded mutantSatbDropShadowPinSys satbShadowStackBadStates 8 64 256

theorem seam6_satb_shadow_stack_safe_exhausted :
    safeSatbShadowStackSearch.isRefuted = false ∧
    (safeSatbShadowStackSearch.toProbeObservation "seam6" "d" false).satisfied "d" = true :=
  ⟨by decide, by decide⟩

theorem seam6_satb_shadow_stack_mutant_refuted :
    ∃ tr, mutantSatbDropShadowPinSearch = .refuted tr ∧
      ¬ (∀ s, Reachable mutantSatbDropShadowPinSys.isInit mutantSatbDropShadowPinSys.stepRel s →
            satbShadowStackSafe s) := by
  cases h : mutantSatbDropShadowPinSearch with
  | refuted tr =>
      exact ⟨tr, rfl, fastBackwardSearchBounded_refutes_reachable mutantSatbDropShadowPinSys
        satbShadowStackBadStates satbShadowStackSafe 8 64 256 tr satbShadowStackBadStates_violate_safe h⟩
  | exhausted _ =>
      have : mutantSatbDropShadowPinSearch.isRefuted = true := by decide
      simp [h, BackwardRefuteResult.isRefuted] at this
  | budgetExceeded _ =>
      have : mutantSatbDropShadowPinSearch.isRefuted = true := by decide
      simp [h, BackwardRefuteResult.isRefuted] at this

/-! ## Seam 7: L4 SRFI-226 One-Shot Continuation <-> L5 Waiter Kernel & Cancel -/

inductive CarrierRunCount where
  | zero
  | one
  | two
  deriving DecidableEq, Repr, Ord

private def incCarriers : CarrierRunCount → CarrierRunCount
  | .zero => .one
  | .one => .two
  | .two => .two

private def decCarriers : CarrierRunCount → CarrierRunCount
  | .two => .one
  | _ => .zero

structure Srfi226WaiterSeamState where
  waiterParked    : Bool
  oneShotConsumed : Bool
  activeCarriers  : CarrierRunCount
  channelReady    : Bool
  cancelPending   : Bool
  deriving DecidableEq, Repr, Ord

/-- Purely structural joint invariant (zero `*_bug` flags):
    at most one carrier executes the one-shot fiber continuation at any time,
    and a parked waiter is never simultaneously running on any carrier. -/
def srfi226WaiterSeamSafe (s : Srfi226WaiterSeamState) : Prop :=
  s.activeCarriers ≠ .two ∧ (s.waiterParked = true → s.activeCarriers = .zero)

def srfi226WaiterSeamInit : Srfi226WaiterSeamState :=
  { waiterParked := false, oneShotConsumed := false, activeCarriers := .one,
    channelReady := false, cancelPending := false }

inductive Srfi226WaiterSeamAct where
  | parkFiber
  | signalChannelWake
  | signalNurseryCancel
  | wakeByChannel
  | wakeByCancel
  | finishCarrier
  deriving DecidableEq, Repr

def encodeSrfi226WaiterState (s : Srfi226WaiterSeamState) : Lean.Json :=
  let ac := match s.activeCarriers with
    | .zero => 0 | .one => 1 | .two => 2
  Lean.Json.mkObj
    [ ("waiterParked", Lean.Json.bool s.waiterParked),
      ("oneShotConsumed", Lean.Json.bool s.oneShotConsumed),
      ("activeCarriers", Lean.Json.num ac),
      ("channelReady", Lean.Json.bool s.channelReady),
      ("cancelPending", Lean.Json.bool s.cancelPending) ]

def encodeSrfi226WaiterAct : Srfi226WaiterSeamAct → Lean.Json
  | .parkFiber => Lean.Json.str "parkFiber"
  | .signalChannelWake => Lean.Json.str "signalChannelWake"
  | .signalNurseryCancel => Lean.Json.str "signalNurseryCancel"
  | .wakeByChannel => Lean.Json.str "wakeByChannel"
  | .wakeByCancel => Lean.Json.str "wakeByCancel"
  | .finishCarrier => Lean.Json.str "finishCarrier"

def srfi226WaiterSeamStep (guardOneShotCas : Bool) (s : Srfi226WaiterSeamState) :
    List (Srfi226WaiterSeamAct × Srfi226WaiterSeamState) :=
  let park :=
    if !s.waiterParked && s.activeCarriers == .one then
      [(.parkFiber, { s with
          waiterParked := true,
          oneShotConsumed := false,
          activeCarriers := .zero })]
    else []
  let sigCh :=
    if s.waiterParked && !s.channelReady then
      [(.signalChannelWake, { s with channelReady := true })]
    else []
  let sigCan :=
    if s.waiterParked && !s.cancelPending then
      [(.signalNurseryCancel, { s with cancelPending := true })]
    else []
  let wakeCh :=
    if s.channelReady && s.activeCarriers != .two &&
       (!guardOneShotCas || (s.waiterParked && !s.oneShotConsumed)) then
      [(.wakeByChannel, { s with
          waiterParked := false,
          oneShotConsumed := true,
          channelReady := false,
          activeCarriers := incCarriers s.activeCarriers })]
    else []
  let wakeCan :=
    if s.cancelPending && s.activeCarriers != .two &&
       (!guardOneShotCas || (s.waiterParked && !s.oneShotConsumed)) then
      [(.wakeByCancel, { s with
          waiterParked := false,
          oneShotConsumed := true,
          cancelPending := false,
          activeCarriers := incCarriers s.activeCarriers })]
    else []
  let fin :=
    if !s.waiterParked && s.activeCarriers != .zero then
      [(.finishCarrier, { s with activeCarriers := decCarriers s.activeCarriers })]
    else []
  park ++ sigCh ++ sigCan ++ wakeCh ++ wakeCan ++ fin

/-- Unbounded structural safety theorem for Seam 7: atomic one-shot CAS on the
    waiter kernel guarantees `activeCarriers ≠ .two` and parked quiescence
    across arbitrary executions. -/
theorem srfi226WaiterSeam_step_preserves_safe (s s' : Srfi226WaiterSeamState) (a : Srfi226WaiterSeamAct)
    (hSafe : srfi226WaiterSeamSafe s)
    (hStep : (a, s') ∈ srfi226WaiterSeamStep true s) :
    srfi226WaiterSeamSafe s' := by
  unfold srfi226WaiterSeamStep at hStep
  simp only [List.mem_append] at hStep
  rcases hStep with ((((hP | hSc) | hSn) | hWc) | hWn) | hFc
  · split at hP
    · simp only [List.mem_singleton, Prod.mk.injEq] at hP
      rcases hP with ⟨_, rfl⟩
      exact ⟨by simp, fun _ => rfl⟩
    · cases hP
  · split at hSc
    · simp only [List.mem_singleton, Prod.mk.injEq] at hSc
      rcases hSc with ⟨_, rfl⟩
      exact hSafe
    · cases hSc
  · split at hSn
    · simp only [List.mem_singleton, Prod.mk.injEq] at hSn
      rcases hSn with ⟨_, rfl⟩
      exact hSafe
    · cases hSn
  · split at hWc
    · rename_i hCond
      simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hCond
      simp only [List.mem_singleton, Prod.mk.injEq] at hWc
      rcases hWc with ⟨_, rfl⟩
      have hZero : s.activeCarriers = .zero := hSafe.2 hCond.2.1
      refine ⟨?_, fun h => by simp at h⟩
      simp [incCarriers, hZero]
    · cases hWc
  · split at hWn
    · rename_i hCond
      simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hCond
      simp only [List.mem_singleton, Prod.mk.injEq] at hWn
      rcases hWn with ⟨_, rfl⟩
      have hZero : s.activeCarriers = .zero := hSafe.2 hCond.2.1
      refine ⟨?_, fun h => by simp at h⟩
      simp [incCarriers, hZero]
    · cases hWn
  · split at hFc
    · rename_i hCond
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hCond
      simp only [List.mem_singleton, Prod.mk.injEq] at hFc
      rcases hFc with ⟨_, rfl⟩
      refine ⟨?_, fun h => by rw [hCond.1] at h; cases h⟩
      cases s.activeCarriers <;> simp [decCarriers]
    · cases hFc

def srfi226WaiterUniverse : List Srfi226WaiterSeamState :=
  (List.flatMap (fun wp =>
   List.flatMap (fun oc =>
   List.flatMap (fun ac =>
   List.flatMap (fun cr =>
   List.map (fun cp =>
     { waiterParked := wp, oneShotConsumed := oc, activeCarriers := ac,
       channelReady := cr, cancelPending := cp })
     [false, true]) [false, true]) [.zero, .one, .two]) [false, true]) [false, true])

def srfi226WaiterBadStates : List Srfi226WaiterSeamState :=
  srfi226WaiterUniverse.filter fun s =>
    (s.activeCarriers == .two) || (s.waiterParked && (s.activeCarriers != .zero))

theorem srfi226WaiterBadStates_violate_safe :
    ∀ s ∈ srfi226WaiterBadStates, ¬ srfi226WaiterSeamSafe s := by
  intro s hs hSafe
  unfold srfi226WaiterBadStates at hs
  simp only [List.mem_filter, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hs
  rcases hs.2 with hTwo | ⟨hParked, hNeZero⟩
  · exact hSafe.1 hTwo
  · exact hNeZero (hSafe.2 hParked)

def safeSrfi226WaiterSys : BackwardSystem Srfi226WaiterSeamState Srfi226WaiterSeamAct :=
  BackwardSystem.ofForwardStep (· == srfi226WaiterSeamInit) srfi226WaiterUniverse (srfi226WaiterSeamStep true)

def mutantSrfi226DropOneShotCasSys : BackwardSystem Srfi226WaiterSeamState Srfi226WaiterSeamAct :=
  BackwardSystem.ofForwardStep (· == srfi226WaiterSeamInit) srfi226WaiterUniverse (srfi226WaiterSeamStep false)

def safeSrfi226WaiterSearch : BackwardRefuteResult Srfi226WaiterSeamState Srfi226WaiterSeamAct :=
  fastBackwardSearchBounded safeSrfi226WaiterSys srfi226WaiterBadStates 6 64 256

def mutantSrfi226DropOneShotCasSearch : BackwardRefuteResult Srfi226WaiterSeamState Srfi226WaiterSeamAct :=
  fastBackwardSearchBounded mutantSrfi226DropOneShotCasSys srfi226WaiterBadStates 6 64 256

theorem seam7_srfi226_waiter_safe_exhausted :
    safeSrfi226WaiterSearch.isRefuted = false ∧
    (safeSrfi226WaiterSearch.toProbeObservation "seam7" "d" false).satisfied "d" = true :=
  ⟨by decide, by decide⟩

theorem seam7_srfi226_waiter_mutant_refuted :
    ∃ tr, mutantSrfi226DropOneShotCasSearch = .refuted tr ∧
      ¬ (∀ s, Reachable mutantSrfi226DropOneShotCasSys.isInit mutantSrfi226DropOneShotCasSys.stepRel s →
            srfi226WaiterSeamSafe s) := by
  cases h : mutantSrfi226DropOneShotCasSearch with
  | refuted tr =>
      exact ⟨tr, rfl, fastBackwardSearchBounded_refutes_reachable mutantSrfi226DropOneShotCasSys
        srfi226WaiterBadStates srfi226WaiterSeamSafe 6 64 256 tr srfi226WaiterBadStates_violate_safe h⟩
  | exhausted _ =>
      have : mutantSrfi226DropOneShotCasSearch.isRefuted = true := by decide
      simp [h, BackwardRefuteResult.isRefuted] at this
  | budgetExceeded _ =>
      have : mutantSrfi226DropOneShotCasSearch.isRefuted = true := by decide
      simp [h, BackwardRefuteResult.isRefuted] at this

/-- Combined kernel witness certifying both L3-L4 and L4-L5 runtime seams pass
    exhaustive safe `BackwardSearch` with zero synthetic `*_bug` flags. -/
theorem runtime_layer_seams_certified :
    safeSatbShadowStackSearch.isRefuted = false ∧
    safeSrfi226WaiterSearch.isRefuted = false :=
  ⟨seam6_satb_shadow_stack_safe_exhausted.1,
   seam7_srfi226_waiter_safe_exhausted.1⟩

end Gambit.Common.RuntimeLayerSeamRefutation
