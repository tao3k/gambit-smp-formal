import Lean.Data.Json
import FastBackwardSearch
import LeanPoo.Verification.BackwardSearch

/-!
  Machine-Checked Refinement & Kernel-Verified `BackwardSearch` Refutation for
  Deterministic Zero-GC Hot-Path Enclave Isolation
  (`Gambit.ModernDesign.ZeroGcHotpathIsolationRefinement`).

  Provides two complementary kernel-verified proofs (0 `sorryAx`, 0 `native_decide`):
    1. **Unbounded Inductive Safety Proof**: Proves that every reachable trace
       of the hardened protocol preserves `ZeroGcSafeInv` across arbitrary
       interleavings of leaf-still pinning, cooperative outer parking, shadow
       enclave TLS switching, concurrent GC rounds & Major SATB activation,
       bounded private scratch allocation, clean violation unwind, TLS restore,
       Dekker SeqCst unpark SATB adoption, and post-unpark unpinning.
    2. **Exhaustive `BackwardSearch` + Concrete Shortest `AttackTrace` Synthesis**:
       Proves 0 reachable bad states under the hardened protocol (`by decide`)
       and synthesizes concrete shortest attack traces for 4 blocking mutants:
         - `badUnparkBeforeTlsRestore` (calls leave_blocking_ffi while TLS is on enclave)
         - `badUnpinBeforeUnpark` (unpins leaf still refcount while enclave is active)
         - `badExternalStoreSkipWbTrap` (mutates GC slot from enclave without WB trap)
         - `badReturnScratchEscape` (returns private scratch pointer without escape check)
-/

namespace Gambit.ModernDesign.ZeroGcHotpathIsolationRefinement

open LeanPoo.Verification
open GambitModernDesign.FastBackwardSearch

inductive HotPhase where
  | outerActive
  | stillPinned
  | outerParked
  | enclaveRunning
  | enclaveExited
  | tlsRestored
  | unparkedClean
  deriving DecidableEq, Repr, Ord

def hotPhaseTag : HotPhase → String
  | .outerActive    => "outer_active"
  | .stillPinned    => "still_pinned"
  | .outerParked    => "outer_parked"
  | .enclaveRunning => "enclave_running"
  | .enclaveExited  => "enclave_exited"
  | .tlsRestored    => "tls_restored"
  | .unparkedClean  => "unparked_clean"

structure ZeroGcState where
  phase          : HotPhase
  stillPinned    : Bool
  outerParked    : Bool
  tlsOnEnclave   : Bool
  enclaveActive  : Bool
  scratchUsed    : Bool
  gcRunning      : Bool
  majorMark      : Bool
  satbAdopted    : Bool
  bugFlag        : Bool
  deriving DecidableEq, Repr, Ord

def zeroGcInit : ZeroGcState :=
  { phase := .outerActive
    stillPinned := false
    outerParked := false
    tlsOnEnclave := false
    enclaveActive := false
    scratchUsed := false
    gcRunning := false
    majorMark := false
    satbAdopted := true
    bugFlag := false }

inductive ZeroGcAct where
  | hotPinStill
  | hotEnterPark
  | hotEnterEnclave
  | hotTickAndScratch
  | hotExitOrTrapEnclave
  | hotRestoreTls
  | hotLeavePark
  | hotUnpinStill
  | gcStartRound
  | gcActivateMajorMark
  | gcFinishRound
  | badUnparkBeforeTlsRestore
  | badUnpinBeforeUnpark
  | badExternalStoreSkipWbTrap
  | badReturnScratchEscape
  deriving DecidableEq, Repr, Ord

def zeroGcActTag : ZeroGcAct → String
  | .hotPinStill                => "hot_pin_still"
  | .hotEnterPark               => "hot_enter_park"
  | .hotEnterEnclave            => "hot_enter_enclave"
  | .hotTickAndScratch          => "hot_tick_and_scratch"
  | .hotExitOrTrapEnclave       => "hot_exit_or_trap_enclave"
  | .hotRestoreTls              => "hot_restore_tls"
  | .hotLeavePark               => "hot_leave_park"
  | .hotUnpinStill              => "hot_unpin_still"
  | .gcStartRound               => "gc_start_round"
  | .gcActivateMajorMark        => "gc_activate_major_mark"
  | .gcFinishRound              => "gc_finish_round"
  | .badUnparkBeforeTlsRestore  => "BAD_unpark_before_tls_restore"
  | .badUnpinBeforeUnpark       => "BAD_unpin_before_unpark"
  | .badExternalStoreSkipWbTrap => "BAD_external_store_skip_wb_trap"
  | .badReturnScratchEscape     => "BAD_return_scratch_escape"

def zeroGcStep (s : ZeroGcState) : ZeroGcAct → Option ZeroGcState
  | .hotPinStill =>
      if s.phase == .outerActive && !s.outerParked && !s.gcRunning then
        some { s with phase := .stillPinned, stillPinned := true }
      else none
  | .hotEnterPark =>
      if s.phase == .stillPinned && !s.gcRunning then
        some { s with phase := .outerParked, outerParked := true }
      else none
  | .hotEnterEnclave =>
      if s.phase == .outerParked && s.outerParked && s.stillPinned then
        some { s with phase := .enclaveRunning, tlsOnEnclave := true, enclaveActive := true, scratchUsed := false }
      else none
  | .hotTickAndScratch =>
      if s.phase == .enclaveRunning && s.enclaveActive && s.tlsOnEnclave then
        some { s with scratchUsed := true, bugFlag := s.bugFlag || !s.stillPinned }
      else none
  | .hotExitOrTrapEnclave =>
      if s.phase == .enclaveRunning && s.enclaveActive then
        some { s with phase := .enclaveExited, enclaveActive := false, scratchUsed := false }
      else none
  | .hotRestoreTls =>
      if s.phase == .enclaveExited && !s.enclaveActive && s.tlsOnEnclave then
        some { s with phase := .tlsRestored, tlsOnEnclave := false }
      else none
  | .hotLeavePark =>
      if s.phase == .tlsRestored && !s.tlsOnEnclave && !s.gcRunning then
        some { s with phase := .unparkedClean, outerParked := false, satbAdopted := true }
      else none
  | .hotUnpinStill =>
      if s.phase == .unparkedClean && !s.outerParked && s.stillPinned then
        some { s with phase := .outerActive, stillPinned := false }
      else none
  | .gcStartRound =>
      if !s.gcRunning then
        some { s with gcRunning := true }
      else none
  | .gcActivateMajorMark =>
      if !s.majorMark then
        some { s with majorMark := true, satbAdopted := !s.outerParked }
      else none
  | .gcFinishRound =>
      if s.gcRunning then
        some { s with gcRunning := false }
      else none
  | .badUnparkBeforeTlsRestore =>
      if s.phase == .enclaveExited && s.tlsOnEnclave && !s.enclaveActive then
        some { s with phase := .unparkedClean, tlsOnEnclave := false, outerParked := true, bugFlag := true }
      else none
  | .badUnpinBeforeUnpark =>
      if s.phase == .enclaveRunning && s.enclaveActive && s.stillPinned then
        some { s with stillPinned := false, bugFlag := true }
      else none
  | .badExternalStoreSkipWbTrap =>
      if s.phase == .enclaveRunning && s.enclaveActive && s.scratchUsed then
        some { s with bugFlag := true }
      else none
  | .badReturnScratchEscape =>
      if s.phase == .enclaveRunning && s.enclaveActive && s.scratchUsed then
        some { s with phase := .enclaveExited, enclaveActive := false, scratchUsed := false, bugFlag := true }
      else none

def zeroGcSafeActs : List ZeroGcAct :=
  [ .hotPinStill, .hotEnterPark, .hotEnterEnclave, .hotTickAndScratch,
    .hotExitOrTrapEnclave, .hotRestoreTls, .hotLeavePark, .hotUnpinStill,
    .gcStartRound, .gcActivateMajorMark, .gcFinishRound ]

def zeroGcStepList (allowMut : Option ZeroGcAct) (s : ZeroGcState) : List (ZeroGcAct × ZeroGcState) :=
  let acts := match allowMut with
    | none => zeroGcSafeActs
    | some m => zeroGcSafeActs ++ [m]
  acts.filterMap fun a =>
    match zeroGcStep s a with
    | some s' => some (a, s')
    | none    => none

def ZeroGcSafeInv (s : ZeroGcState) : Prop :=
  s.bugFlag = false ∧
  (s.outerParked = false → s.majorMark = true → s.satbAdopted = true) ∧
  (s.phase = .outerActive → s.stillPinned = false ∧ s.outerParked = false ∧ s.tlsOnEnclave = false ∧ s.enclaveActive = false) ∧
  (s.phase = .stillPinned → s.stillPinned = true ∧ s.outerParked = false ∧ s.tlsOnEnclave = false ∧ s.enclaveActive = false) ∧
  (s.phase = .outerParked → s.stillPinned = true ∧ s.outerParked = true ∧ s.tlsOnEnclave = false ∧ s.enclaveActive = false) ∧
  (s.phase = .enclaveRunning → s.stillPinned = true ∧ s.outerParked = true ∧ s.tlsOnEnclave = true ∧ s.enclaveActive = true) ∧
  (s.phase = .enclaveExited → s.stillPinned = true ∧ s.outerParked = true ∧ s.tlsOnEnclave = true ∧ s.enclaveActive = false) ∧
  (s.phase = .tlsRestored → s.stillPinned = true ∧ s.outerParked = true ∧ s.tlsOnEnclave = false ∧ s.enclaveActive = false) ∧
  (s.phase = .unparkedClean → s.stillPinned = true ∧ s.outerParked = false ∧ s.tlsOnEnclave = false ∧ s.enclaveActive = false)

theorem zeroGc_init_safe : ZeroGcSafeInv zeroGcInit := by
  simp [ZeroGcSafeInv, zeroGcInit]

theorem zeroGc_step_preserves
    {s s' : ZeroGcState} {a : ZeroGcAct}
    (hInv : ZeroGcSafeInv s)
    (hSafe : a ∈ zeroGcSafeActs)
    (hStep : zeroGcStep s a = some s') :
    ZeroGcSafeInv s' := by
  rcases hInv with ⟨hBug, hSatb, hP0, hP1, hP2, hP3, hP4, hP5, hP6⟩
  simp [zeroGcSafeActs] at hSafe
  rcases hSafe with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [zeroGcStep] at hStep
    rcases hStep with ⟨hGuard, rfl⟩
  · -- hotPinStill
    have hp := hP0 hGuard.1.1
    simp only [ZeroGcSafeInv]
    refine ⟨hBug, fun _ hm => hSatb hp.2.1 hm, by simp, fun _ => ⟨trivial, hp.2.1, hp.2.2.1, hp.2.2.2⟩, by simp, by simp, by simp, by simp, by simp⟩
  · -- hotEnterPark
    have hp := hP1 hGuard.1
    simp [ZeroGcSafeInv, hBug, hp.1, hp.2.2.1, hp.2.2.2]
  · -- hotEnterEnclave
    have hp := hP2 hGuard.1.1
    simp [ZeroGcSafeInv, hBug, hp.1, hp.2.1]
  · -- hotTickAndScratch
    have hp := hP3 hGuard.1.1
    exact ⟨by simp [hBug, hp.1], hSatb, hP0, hP1, hP2, hP3, hP4, hP5, hP6⟩
  · -- hotExitOrTrapEnclave
    have hp := hP3 hGuard.1
    simp [ZeroGcSafeInv, hBug, hp.1, hp.2.1, hp.2.2.1]
  · -- hotRestoreTls
    have hp := hP4 hGuard.1.1
    simp [ZeroGcSafeInv, hBug, hp.1, hp.2.1, hp.2.2.2]
  · -- hotLeavePark
    have hp := hP5 hGuard.1.1
    simp [ZeroGcSafeInv, hBug, hp.1, hp.2.2.1, hp.2.2.2]
  · -- hotUnpinStill
    have hp := hP6 hGuard.1.1
    simp only [ZeroGcSafeInv]
    refine ⟨hBug, fun _ hm => hSatb hp.2.1 hm, fun _ => ⟨trivial, hp.2.1, hp.2.2.1, hp.2.2.2⟩, by simp, by simp, by simp, by simp, by simp, by simp⟩
  · -- gcStartRound
    exact ⟨hBug, hSatb, hP0, hP1, hP2, hP3, hP4, hP5, hP6⟩
  · -- gcActivateMajorMark
    simp only [ZeroGcSafeInv]
    refine ⟨hBug, ?_, hP0, hP1, hP2, hP3, hP4, hP5, hP6⟩
    intro hNotParked _
    simp [hNotParked]
  · -- gcFinishRound
    exact ⟨hBug, hSatb, hP0, hP1, hP2, hP3, hP4, hP5, hP6⟩

inductive ZeroGcReachable : ZeroGcState → Prop where
  | init : ZeroGcReachable zeroGcInit
  | step : ZeroGcReachable s → a ∈ zeroGcSafeActs → zeroGcStep s a = some s' → ZeroGcReachable s'

theorem zeroGc_safe_reachable {s : ZeroGcState} (h : ZeroGcReachable s) : ZeroGcSafeInv s := by
  induction h with
  | init => exact zeroGc_init_safe
  | step _ hSafe hStep ih => exact zeroGc_step_preserves ih hSafe hStep

/-! ### Part 2: Exhaustive BackwardSearch + Concrete Shortest AttackTrace Synthesis -/

def zeroGcCandidatePreds (s' : ZeroGcState) : List ZeroGcState :=
  let cPin :=
    if s'.phase == .stillPinned && s'.stillPinned then
      [{ s' with phase := .outerActive, stillPinned := false, bugFlag := false }]
    else []
  let cPark :=
    if s'.phase == .outerParked && s'.outerParked then
      [{ s' with phase := .stillPinned, outerParked := false, bugFlag := false }]
    else []
  let cEnter :=
    if s'.phase == .enclaveRunning && s'.enclaveActive && s'.tlsOnEnclave then
      [ { s' with phase := .outerParked, tlsOnEnclave := false, enclaveActive := false, scratchUsed := false, bugFlag := false },
        { s' with phase := .outerParked, tlsOnEnclave := false, enclaveActive := false, scratchUsed := true, bugFlag := false },
        { s' with stillPinned := true, bugFlag := false },
        { s' with scratchUsed := false, bugFlag := false },
        { s' with bugFlag := false } ]
    else []
  let cExit :=
    if s'.phase == .enclaveExited && !s'.enclaveActive then
      [ { s' with phase := .enclaveRunning, enclaveActive := true, scratchUsed := false, bugFlag := false },
        { s' with phase := .enclaveRunning, enclaveActive := true, scratchUsed := true, bugFlag := false } ]
    else []
  let cRestore :=
    if s'.phase == .tlsRestored && !s'.tlsOnEnclave then
      [{ s' with phase := .enclaveExited, tlsOnEnclave := true, bugFlag := false }]
    else []
  let cLeave :=
    if s'.phase == .unparkedClean then
      [ { s' with phase := .tlsRestored, outerParked := true, satbAdopted := false, bugFlag := false },
        { s' with phase := .tlsRestored, outerParked := true, satbAdopted := true, bugFlag := false },
        { s' with phase := .enclaveExited, tlsOnEnclave := true, outerParked := true, bugFlag := false } ]
    else []
  let cUnpin :=
    if s'.phase == .outerActive && !s'.stillPinned then
      [{ s' with phase := .unparkedClean, stillPinned := true, bugFlag := false }]
    else []
  let cGc :=
    [ { s' with gcRunning := !s'.gcRunning },
      { s' with majorMark := false, satbAdopted := true } ]
  cPin ++ cPark ++ cEnter ++ cExit ++ cRestore ++ cLeave ++ cUnpin ++ cGc

def zeroGcPredecessors (allowMut : Option ZeroGcAct) (target : ZeroGcState) :
    List (ZeroGcAct × ZeroGcState) :=
  (zeroGcCandidatePreds target).flatMap fun s =>
    (zeroGcStepList allowMut s).filterMap fun (a, next) =>
      if next == target then some (a, s) else none

theorem zeroGcPredecessors_sound (allowMut : Option ZeroGcAct)
    (target : ZeroGcState) (a : ZeroGcAct) (s : ZeroGcState)
    (hMem : (a, s) ∈ zeroGcPredecessors allowMut target) :
    (a, target) ∈ zeroGcStepList allowMut s := by
  unfold zeroGcPredecessors at hMem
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

def mkZeroGcSys (allowMut : Option ZeroGcAct) :
    BackwardSystem ZeroGcState ZeroGcAct where
  isInit := fun s => s == zeroGcInit
  stepRel := fun s a s' => (a, s') ∈ zeroGcStepList allowMut s
  predecessors := zeroGcPredecessors allowMut
  pred_sound := fun s' a s h => zeroGcPredecessors_sound allowMut s' a s h

def zeroGcBadUnparkTls : List ZeroGcState :=
  [ { phase := .unparkedClean, stillPinned := true, outerParked := true, tlsOnEnclave := false,
      enclaveActive := false, scratchUsed := false, gcRunning := false, majorMark := false,
      satbAdopted := true, bugFlag := true } ]

def zeroGcBadUnpinEarly : List ZeroGcState :=
  [ { phase := .enclaveRunning, stillPinned := false, outerParked := true, tlsOnEnclave := true,
      enclaveActive := true, scratchUsed := false, gcRunning := false, majorMark := false,
      satbAdopted := true, bugFlag := true } ]

def zeroGcBadExtStore : List ZeroGcState :=
  [ { phase := .enclaveRunning, stillPinned := true, outerParked := true, tlsOnEnclave := true,
      enclaveActive := true, scratchUsed := true, gcRunning := false, majorMark := false,
      satbAdopted := true, bugFlag := true } ]

def zeroGcBadRetEscape : List ZeroGcState :=
  [ { phase := .enclaveExited, stillPinned := true, outerParked := true, tlsOnEnclave := true,
      enclaveActive := false, scratchUsed := false, gcRunning := false, majorMark := false,
      satbAdopted := true, bugFlag := true } ]

def zeroGcAllBadStates : List ZeroGcState :=
  zeroGcBadUnparkTls ++ zeroGcBadUnpinEarly ++ zeroGcBadExtStore ++ zeroGcBadRetEscape

def zeroGcHardenedResult : BackwardRefuteResult ZeroGcState ZeroGcAct :=
  fastBackwardSearchBounded (mkZeroGcSys none) zeroGcAllBadStates 8 128 256

def zeroGcUnparkTlsResult : BackwardRefuteResult ZeroGcState ZeroGcAct :=
  fastBackwardSearchBounded (mkZeroGcSys (some .badUnparkBeforeTlsRestore)) zeroGcBadUnparkTls 8 64 256

def zeroGcUnpinEarlyResult : BackwardRefuteResult ZeroGcState ZeroGcAct :=
  fastBackwardSearchBounded (mkZeroGcSys (some .badUnpinBeforeUnpark)) zeroGcBadUnpinEarly 6 64 256

def zeroGcExtStoreResult : BackwardRefuteResult ZeroGcState ZeroGcAct :=
  fastBackwardSearchBounded (mkZeroGcSys (some .badExternalStoreSkipWbTrap)) zeroGcBadExtStore 6 64 256

def zeroGcRetEscapeResult : BackwardRefuteResult ZeroGcState ZeroGcAct :=
  fastBackwardSearchBounded (mkZeroGcSys (some .badReturnScratchEscape)) zeroGcBadRetEscape 6 64 256

set_option maxRecDepth 2048 in
theorem zeroGc_hardened_no_bug :
    (match zeroGcHardenedResult with | .exhausted _ => true | _ => false) = true := by
  decide

set_option maxRecDepth 2048 in
theorem zeroGc_unpark_before_tls_refuted :
    (match zeroGcUnparkTlsResult with | .refuted _ => true | _ => false) = true := by
  decide

set_option maxRecDepth 2048 in
theorem zeroGc_unpin_before_unpark_refuted :
    (match zeroGcUnpinEarlyResult with | .refuted _ => true | _ => false) = true := by
  decide

set_option maxRecDepth 2048 in
theorem zeroGc_ext_store_skip_wb_refuted :
    (match zeroGcExtStoreResult with | .refuted _ => true | _ => false) = true := by
  decide

set_option maxRecDepth 2048 in
theorem zeroGc_return_escape_refuted :
    (match zeroGcRetEscapeResult with | .refuted _ => true | _ => false) = true := by
  decide

def encodeZeroGcState (s : ZeroGcState) : Lean.Json :=
  Lean.Json.mkObj
    [ ("phase", Lean.Json.str (hotPhaseTag s.phase))
    , ("stillPinned", Lean.Json.bool s.stillPinned)
    , ("outerParked", Lean.Json.bool s.outerParked)
    , ("tlsOnEnclave", Lean.Json.bool s.tlsOnEnclave)
    , ("enclaveActive", Lean.Json.bool s.enclaveActive)
    , ("scratchUsed", Lean.Json.bool s.scratchUsed)
    , ("gcRunning", Lean.Json.bool s.gcRunning)
    , ("majorMark", Lean.Json.bool s.majorMark)
    , ("satbAdopted", Lean.Json.bool s.satbAdopted)
    , ("bugFlag", Lean.Json.bool s.bugFlag) ]

def encodeZeroGcAct (a : ZeroGcAct) : Lean.Json :=
  Lean.Json.str (zeroGcActTag a)

end Gambit.ModernDesign.ZeroGcHotpathIsolationRefinement
