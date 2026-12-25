import Lean.Data.Json
import LeanPoo.Verification.BackwardSearch

/-!
  Kernel-Verified BackwardSearch Refutations for SRFI 226 Dual-Mode
  (Compiled + Interpreted) One-Shot Continuation Atomicity & Bi-Weak Thread
  Closure Reclamation (`Gambit.ModernDesign.Srfi226DualModeAndBiWeakRefutation`).

  Decomposes the two orthogonal SRFI 226 invariants into minimal exact
  backward-search systems (`by decide` at default `maxRecDepth`, 0 `sorryAx`,
  0 `native_decide`):
    1. `DualOneshotSys` (`lib/srfi/226/impl-state-cells.scm`):
       Compiled inline `___srfi226_cas_word` + interpreted/mixed
       `##unchecked-structure-cas!` (`___gc_slot_cas_barrier`) + Yuasa
       SATB-safe atomic slot clearing. Proves hardened `.exhausted` and
       refutes `badInterpNonAtomicCas`, `badDisjointMutexVsHwCas`, and
       `badClearDropSatb`.
    2. `BiWeakThreadSys` (`lib/srfi/226/impl-threads.scm`, `impl-state-types.scm`):
       Bi-weak (`weak-keys: #t weak-values: #t`) `%gthread->srfi-table` +
       `%tc-state` live-carrier anchor (`%st-srfi-thread`) + exit-time
       `%finalize-srfi-thread-exit!` edge severing. Proves hardened
       `.exhausted` and refutes `badWeakKeysOnlyTable`, `badSkipExitSever`,
       and `badBiWeakWithoutTcAnchor`.
-/

namespace Gambit.ModernDesign.Srfi226DualModeAndBiWeakRefutation

open LeanPoo.Verification

/-! ### Part 1: Dual-Mode (Compiled + Interpreted) One-Shot Cell Linearizability & SATB Clear -/

structure DualOneshotState where
  captured       : Bool
  consumed       : Bool
  satbActive     : Bool
  doubleResume   : Bool
  satbMissedEdge : Bool
  deriving DecidableEq, Repr

def oneshotInit : DualOneshotState :=
  { captured := false, consumed := false, satbActive := false,
    doubleResume := false, satbMissedEdge := false }

inductive DualOneshotAct where
  | captureCell
  | enableSatb
  | claimCompiledHwCas
  | claimInterpHwCas
  | badInterpNonAtomicCas
  | badDisjointMutexVsHwCas
  | badClearDropSatb
  deriving DecidableEq, Repr

def encodeOneshotState (s : DualOneshotState) : Lean.Json :=
  Lean.Json.mkObj
    [ ("captured", Lean.toJson s.captured),
      ("consumed", Lean.toJson s.consumed),
      ("satbActive", Lean.toJson s.satbActive),
      ("doubleResume", Lean.toJson s.doubleResume),
      ("satbMissedEdge", Lean.toJson s.satbMissedEdge) ]

def oneshotStep (allowMut : Option DualOneshotAct) (s : DualOneshotState) (a : DualOneshotAct) :
    Option DualOneshotState :=
  match a with
  | .captureCell =>
      if !s.captured then some { s with captured := true } else none
  | .enableSatb =>
      if !s.satbActive then some { s with satbActive := true } else none
  | .claimCompiledHwCas =>
      if s.captured && !s.consumed then some { s with consumed := true } else none
  | .claimInterpHwCas =>
      if s.captured && !s.consumed then some { s with consumed := true } else none
  | .badInterpNonAtomicCas =>
      if allowMut == some .badInterpNonAtomicCas && s.captured && s.consumed && !s.doubleResume then
        some { s with doubleResume := true }
      else none
  | .badDisjointMutexVsHwCas =>
      if allowMut == some .badDisjointMutexVsHwCas && s.captured && s.consumed && !s.doubleResume then
        some { s with doubleResume := true }
      else none
  | .badClearDropSatb =>
      if allowMut == some .badClearDropSatb && s.captured && s.consumed && s.satbActive && !s.satbMissedEdge then
        some { s with satbMissedEdge := true }
      else none

def oneshotStepList (allowMut : Option DualOneshotAct) (s : DualOneshotState) :
    List (DualOneshotAct × DualOneshotState) :=
  let acts : List DualOneshotAct :=
    [ .captureCell, .enableSatb, .claimCompiledHwCas, .claimInterpHwCas,
      .badInterpNonAtomicCas, .badDisjointMutexVsHwCas, .badClearDropSatb ]
  acts.filterMap fun a => (oneshotStep allowMut s a).map fun s' => (a, s')

private def oneshotCandidatePreds (s' : DualOneshotState) : List DualOneshotState :=
  let pCap := if s'.captured then [{ s' with captured := false }] else []
  let pSatb := if s'.satbActive then [{ s' with satbActive := false }] else []
  let pCons := if s'.consumed then [{ s' with consumed := false }] else []
  let pDup := if s'.doubleResume then [{ s' with doubleResume := false }] else []
  let pMiss := if s'.satbMissedEdge then [{ s' with satbMissedEdge := false }] else []
  pCap ++ pSatb ++ pCons ++ pDup ++ pMiss

def srfi226DualPredecessors (allowMut : Option DualOneshotAct) (target : DualOneshotState) :
    List (DualOneshotAct × DualOneshotState) :=
  (oneshotCandidatePreds target).flatMap fun s =>
    (oneshotStepList allowMut s).filterMap fun (a, next) =>
      if next == target then some (a, s) else none

theorem srfi226DualPredecessors_sound (allowMut : Option DualOneshotAct)
    (target : DualOneshotState) (a : DualOneshotAct) (s : DualOneshotState)
    (hMem : (a, s) ∈ srfi226DualPredecessors allowMut target) :
    (a, target) ∈ oneshotStepList allowMut s := by
  unfold srfi226DualPredecessors at hMem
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

def mkDualOneshotSys (allowMut : Option DualOneshotAct) :
    BackwardSystem DualOneshotState DualOneshotAct where
  isInit := fun s => s == oneshotInit
  stepRel := fun s a s' => (a, s') ∈ oneshotStepList allowMut s
  predecessors := srfi226DualPredecessors allowMut
  pred_sound := fun s' a s h => srfi226DualPredecessors_sound allowMut s' a s h

def badOneshotDoubleStates : List DualOneshotState :=
  [ { captured := true, consumed := true, satbActive := false,
      doubleResume := true, satbMissedEdge := false },
    { captured := true, consumed := true, satbActive := true,
      doubleResume := true, satbMissedEdge := false } ]

def badOneshotSatbStates : List DualOneshotState :=
  [ { captured := true, consumed := true, satbActive := true,
      doubleResume := false, satbMissedEdge := true } ]

def allOneshotBadStates : List DualOneshotState :=
  badOneshotDoubleStates ++ badOneshotSatbStates

def oneshotHardenedResult : BackwardRefuteResult DualOneshotState DualOneshotAct :=
  backwardSearch (mkDualOneshotSys none) allOneshotBadStates 5 32 96

def dualInterpNonAtomicResult : BackwardRefuteResult DualOneshotState DualOneshotAct :=
  backwardSearch (mkDualOneshotSys (some .badInterpNonAtomicCas)) badOneshotDoubleStates 5 32 96

def dualDisjointMutexResult : BackwardRefuteResult DualOneshotState DualOneshotAct :=
  backwardSearch (mkDualOneshotSys (some .badDisjointMutexVsHwCas)) badOneshotDoubleStates 5 32 96

def dualClearDropSatbResult : BackwardRefuteResult DualOneshotState DualOneshotAct :=
  backwardSearch (mkDualOneshotSys (some .badClearDropSatb)) badOneshotSatbStates 5 32 96

/-! ### Part 2: Bi-Weak Thread Table + `%tc-state` Anchor + Exit Severing -/

structure BiWeakThreadState where
  gthrLive             : Bool
  callerHoldsSthr      : Bool
  implHoldsGthr        : Bool
  zombieClosureLeaked  : Bool
  prematureSthrCollect : Bool
  deriving DecidableEq, Repr

def biweakInit : BiWeakThreadState :=
  { gthrLive := false, callerHoldsSthr := false, implHoldsGthr := false,
    zombieClosureLeaked := false, prematureSthrCollect := false }

inductive BiWeakThreadAct where
  | spawnSrfiThread
  | dropCallerHandle
  | exitThreadSevered
  | abruptKillThread
  | gcReclaimBiWeakCycle
  | badWeakKeysOnlyTable
  | badSkipExitSever
  | badBiWeakWithoutTcAnchor
  deriving DecidableEq, Repr

def biweakStep (allowMut : Option BiWeakThreadAct) (s : BiWeakThreadState) (a : BiWeakThreadAct) :
    Option BiWeakThreadState :=
  match a with
  | .spawnSrfiThread =>
      if !s.gthrLive && !s.implHoldsGthr && !s.callerHoldsSthr then
        some { s with gthrLive := true, implHoldsGthr := true, callerHoldsSthr := true }
      else none
  | .dropCallerHandle =>
      if s.callerHoldsSthr then some { s with callerHoldsSthr := false } else none
  | .exitThreadSevered =>
      if s.gthrLive && s.implHoldsGthr then
        some { s with gthrLive := false, implHoldsGthr := false }
      else none
  | .abruptKillThread =>
      if s.gthrLive && s.implHoldsGthr then
        some { s with gthrLive := false }
      else none
  | .gcReclaimBiWeakCycle =>
      if !s.gthrLive && !s.callerHoldsSthr && s.implHoldsGthr then
        some { s with implHoldsGthr := false }
      else none
  | .badWeakKeysOnlyTable =>
      if allowMut == some .badWeakKeysOnlyTable && !s.gthrLive && !s.callerHoldsSthr && s.implHoldsGthr && !s.zombieClosureLeaked then
        some { s with zombieClosureLeaked := true }
      else none
  | .badSkipExitSever =>
      if allowMut == some .badSkipExitSever && s.gthrLive && s.implHoldsGthr && s.callerHoldsSthr && !s.zombieClosureLeaked then
        some { s with gthrLive := false, zombieClosureLeaked := true }
      else none
  | .badBiWeakWithoutTcAnchor =>
      if allowMut == some .badBiWeakWithoutTcAnchor && s.gthrLive && !s.callerHoldsSthr && !s.prematureSthrCollect then
        some { s with prematureSthrCollect := true }
      else none

def biweakStepList (allowMut : Option BiWeakThreadAct) (s : BiWeakThreadState) :
    List (BiWeakThreadAct × BiWeakThreadState) :=
  let acts : List BiWeakThreadAct :=
    [ .spawnSrfiThread, .dropCallerHandle, .exitThreadSevered,
      .abruptKillThread, .gcReclaimBiWeakCycle,
      .badWeakKeysOnlyTable, .badSkipExitSever, .badBiWeakWithoutTcAnchor ]
  acts.filterMap fun a => (biweakStep allowMut s a).map fun s' => (a, s')

private def biweakCandidatePreds (s' : BiWeakThreadState) : List BiWeakThreadState :=
  let pSpawn :=
    if s'.gthrLive && s'.implHoldsGthr && s'.callerHoldsSthr then
      [{ s' with gthrLive := false, implHoldsGthr := false, callerHoldsSthr := false }]
    else []
  let pDrop := if !s'.callerHoldsSthr then [{ s' with callerHoldsSthr := true }] else []
  let pExit :=
    if !s'.gthrLive then
      [ { s' with gthrLive := true }
      , { s' with gthrLive := true, implHoldsGthr := true }
      , { s' with gthrLive := true, zombieClosureLeaked := false } ]
    else []
  let pGcCyc := if !s'.implHoldsGthr then [{ s' with implHoldsGthr := true }] else []
  let pZomb := if s'.zombieClosureLeaked then [{ s' with zombieClosureLeaked := false }] else []
  let pPrem := if s'.prematureSthrCollect then [{ s' with prematureSthrCollect := false }] else []
  pSpawn ++ pDrop ++ pExit ++ pGcCyc ++ pZomb ++ pPrem

def biweakPredecessors (allowMut : Option BiWeakThreadAct) (target : BiWeakThreadState) :
    List (BiWeakThreadAct × BiWeakThreadState) :=
  (biweakCandidatePreds target).flatMap fun s =>
    (biweakStepList allowMut s).filterMap fun (a, next) =>
      if next == target then some (a, s) else none

theorem biweakPredecessors_sound (allowMut : Option BiWeakThreadAct)
    (target : BiWeakThreadState) (a : BiWeakThreadAct) (s : BiWeakThreadState)
    (hMem : (a, s) ∈ biweakPredecessors allowMut target) :
    (a, target) ∈ biweakStepList allowMut s := by
  unfold biweakPredecessors at hMem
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

def mkBiWeakThreadSys (allowMut : Option BiWeakThreadAct) :
    BackwardSystem BiWeakThreadState BiWeakThreadAct where
  isInit := fun s => s == biweakInit
  stepRel := fun s a s' => (a, s') ∈ biweakStepList allowMut s
  predecessors := biweakPredecessors allowMut
  pred_sound := fun s' a s h => biweakPredecessors_sound allowMut s' a s h

def badWeakKeysCycleStates : List BiWeakThreadState :=
  [ { gthrLive := false, callerHoldsSthr := false, implHoldsGthr := true,
      zombieClosureLeaked := true, prematureSthrCollect := false } ]

def badSkipExitSeverStates : List BiWeakThreadState :=
  [ { gthrLive := false, callerHoldsSthr := true, implHoldsGthr := true,
      zombieClosureLeaked := true, prematureSthrCollect := false } ]

def badPrematureCollectStates : List BiWeakThreadState :=
  [ { gthrLive := true, callerHoldsSthr := false, implHoldsGthr := true,
      zombieClosureLeaked := false, prematureSthrCollect := true } ]

def allBiWeakBadStates : List BiWeakThreadState :=
  badWeakKeysCycleStates ++ badSkipExitSeverStates ++ badPrematureCollectStates

def biweakHardenedResult : BackwardRefuteResult BiWeakThreadState BiWeakThreadAct :=
  backwardSearch (mkBiWeakThreadSys none) allBiWeakBadStates 5 32 96

def dualWeakKeysOnlyResult : BackwardRefuteResult BiWeakThreadState BiWeakThreadAct :=
  backwardSearch (mkBiWeakThreadSys (some .badWeakKeysOnlyTable)) badWeakKeysCycleStates 5 32 96

def dualSkipExitSeverResult : BackwardRefuteResult BiWeakThreadState BiWeakThreadAct :=
  backwardSearch (mkBiWeakThreadSys (some .badSkipExitSever)) badSkipExitSeverStates 5 32 96

def dualNoTcAnchorResult : BackwardRefuteResult BiWeakThreadState BiWeakThreadAct :=
  backwardSearch (mkBiWeakThreadSys (some .badBiWeakWithoutTcAnchor)) badPrematureCollectStates 5 32 96

/-! ### Kernel-Verified Exhaustion & Mutant Refutation Theorems -/

theorem srfi226_dual_hardened_no_bad_state :
    ((match oneshotHardenedResult with | .exhausted _ => true | _ => false) &&
     (match biweakHardenedResult with | .exhausted _ => true | _ => false)) = true := by
  decide

theorem srfi226_interp_nonatomic_cas_refuted :
    (match dualInterpNonAtomicResult with
     | .refuted tr => tr.steps.any (fun st => st.1 == .badInterpNonAtomicCas)
     | _ => false) = true := by
  decide

theorem srfi226_disjoint_mutex_vs_hw_cas_refuted :
    (match dualDisjointMutexResult with
     | .refuted tr => tr.steps.any (fun st => st.1 == .badDisjointMutexVsHwCas)
     | _ => false) = true := by
  decide

theorem srfi226_clear_drop_satb_refuted :
    (match dualClearDropSatbResult with
     | .refuted tr => tr.steps.any (fun st => st.1 == .badClearDropSatb)
     | _ => false) = true := by
  decide

theorem srfi226_weak_keys_only_cycle_leak_refuted :
    (match dualWeakKeysOnlyResult with
     | .refuted tr => tr.steps.any (fun st => st.1 == .badWeakKeysOnlyTable)
     | _ => false) = true := by
  decide

theorem srfi226_retained_handle_unsevered_leak_refuted :
    (match dualSkipExitSeverResult with
     | .refuted tr => tr.steps.any (fun st => st.1 == .badSkipExitSever)
     | _ => false) = true := by
  decide

theorem srfi226_biweak_without_tc_anchor_refuted :
    (match dualNoTcAnchorResult with
     | .refuted tr => tr.steps.any (fun st => st.1 == .badBiWeakWithoutTcAnchor)
     | _ => false) = true := by
  decide

end Gambit.ModernDesign.Srfi226DualModeAndBiWeakRefutation
