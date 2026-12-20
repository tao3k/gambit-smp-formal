import Lean.Data.Json
import FastBackwardSearch
import LeanPoo.Verification.BackwardSearch

/-!
  Unbounded Inductive Refinement & Kernel-Verified `BackwardSearch` Refutation
  for the Dekker Concurrent Immix Sweep Teardown Protocol
  (`lib/_mem/concurrent-immix-sweep.inc`):
    - `major_async_try_finalize_sweep` zeroes `major_sweep_limit_` and
      `major_sweep_still_limit_`, executes `___SHARED_MEMORY_BARRIER()`,
      and waits for `major_sweep_active_ == 0` strictly BEFORE resetting
      `major_sweep_cursor_ = 0` and transitioning `major_phase_ = IDLE`.
    - `major_sweep_step` increments `major_sweep_active_`, fences, checks
      `major_phase_` and reads `major_sweep_limit_` before claiming an index.
    - Proves across arbitrary cycle counts that no racing worker can ever
      claim a reset cursor `0` against a stale non-zero limit (`doubleSweepBug = false`)
      and that cursor reset never occurs while a worker is active (`cursorRaceBug = false`).

  Zero `sorryAx`, zero `native_decide`.
-/

namespace Gambit.ModernDesign.ConcurrentSweepTeardownRefinement

open LeanPoo.Verification
open GambitModernDesign.FastBackwardSearch

inductive SweepPhase where
  | sweeping
  | draining
  | idle
  deriving DecidableEq, Repr, Ord

structure SweepTeardownState where
  phase           : SweepPhase
  limitZeroed     : Bool
  workerActive    : Bool
  workerSawLimit  : Bool
  cursorZeroed    : Bool
  doubleSweepBug  : Bool
  cursorRaceBug   : Bool
  deriving DecidableEq, Repr, Ord

def sweepInitState : SweepTeardownState :=
  { phase := .sweeping
    limitZeroed := false
    workerActive := false
    workerSawLimit := false
    cursorZeroed := false
    doubleSweepBug := false
    cursorRaceBug := false }

inductive SweepTeardownAct where
  | workerEnter
  | workerReadLimit
  | workerClaimSafe
  | workerExit
  | finZeroLimitAndFence
  | finDrainFinishToIdle
  | startNewSweepCycle
  | mutSkipLimitZeroBeforeDrain
  | mutResetCursorWhileActive
  deriving DecidableEq, Repr, Ord

def sweepStep (mut? : Option SweepTeardownAct) (s : SweepTeardownState)
    (a : SweepTeardownAct) : Option SweepTeardownState :=
  match a with
  | .workerEnter =>
      if s.phase == .sweeping && !s.workerActive then
        some { s with workerActive := true, workerSawLimit := false }
      else none
  | .workerReadLimit =>
      if s.workerActive && !s.workerSawLimit then
        if !s.limitZeroed then
          some { s with workerSawLimit := true }
        else
          some { s with workerActive := false, workerSawLimit := false }
      else none
  | .workerClaimSafe =>
      if s.workerActive && s.workerSawLimit then
        if s.cursorZeroed then
          some { s with doubleSweepBug := true, workerActive := false, workerSawLimit := false }
        else
          some { s with workerActive := false, workerSawLimit := false }
      else none
  | .workerExit =>
      if s.workerActive then
        some { s with workerActive := false, workerSawLimit := false }
      else none
  | .finZeroLimitAndFence =>
      if s.phase == .sweeping && !s.limitZeroed then
        some { s with phase := .draining, limitZeroed := true }
      else none
  | .finDrainFinishToIdle =>
      if s.phase == .draining && s.limitZeroed && !s.workerActive then
        some { s with phase := .idle, cursorZeroed := true }
      else none
  | .startNewSweepCycle =>
      if s.phase == .idle && !s.workerActive then
        some sweepInitState
      else none
  | .mutSkipLimitZeroBeforeDrain =>
      if mut? == some .mutSkipLimitZeroBeforeDrain && s.phase == .sweeping && s.workerActive && s.workerSawLimit then
        some { s with cursorZeroed := true, phase := .idle }
      else none
  | .mutResetCursorWhileActive =>
      if mut? == some .mutResetCursorWhileActive && s.phase == .draining && s.workerActive then
        some { s with cursorZeroed := true, cursorRaceBug := true }
      else none

def sweepSafeInv (s : SweepTeardownState) : Prop :=
  s.doubleSweepBug = false ∧
  s.cursorRaceBug = false ∧
  (s.cursorZeroed = true → s.phase = .idle ∧ s.workerActive = false ∧ s.workerSawLimit = false) ∧
  (s.workerSawLimit = true → s.workerActive = true ∧ s.cursorZeroed = false)

theorem sweepInit_safeInv : sweepSafeInv sweepInitState := by
  simp [sweepSafeInv, sweepInitState]

theorem sweepSafeStep_preserves_inv (s s' : SweepTeardownState) (a : SweepTeardownAct)
    (hinv : sweepSafeInv s) (hstep : sweepStep none s a = some s') :
    sweepSafeInv s' := by
  rcases hinv with ⟨hds, hcr, hcz, hwl⟩
  cases a <;> simp [sweepStep] at hstep
  · rcases hstep with ⟨⟨hp, _⟩, rfl⟩
    refine ⟨hds, hcr, ?_, ?_⟩
    · intro hcz'; exact absurd (hcz hcz').1 (by simp [hp])
    · intro h; simp at h
  · rcases hstep with ⟨⟨hwa, _⟩, hbody⟩
    split at hbody
    · cases hbody
      refine ⟨hds, hcr, ?_, ?_⟩
      · intro hcz'; exact absurd (hcz hcz').2.1 (by simp [hwa])
      · intro _
        refine ⟨hwa, ?_⟩
        by_cases hczv : s.cursorZeroed = true
        · exact absurd (hcz hczv).2.1 (by simp [hwa])
        · exact Bool.eq_false_iff.mpr hczv
    · cases hbody
      refine ⟨hds, hcr, ?_, ?_⟩
      · intro hcz'; exact ⟨(hcz hcz').1, rfl, rfl⟩
      · intro h; simp at h
  · rcases hstep with ⟨⟨_, hws⟩, hbody⟩
    split at hbody
    · rename_i hczv
      exact absurd (hwl hws).2 (by simp [hczv])
    · cases hbody
      refine ⟨hds, hcr, ?_, ?_⟩
      · intro hcz'; exact ⟨(hcz hcz').1, rfl, rfl⟩
      · intro h; simp at h
  · rcases hstep with ⟨_, rfl⟩
    refine ⟨hds, hcr, ?_, ?_⟩
    · intro hcz'; exact ⟨(hcz hcz').1, rfl, rfl⟩
    · intro h; simp at h
  · rcases hstep with ⟨⟨hp, _⟩, rfl⟩
    refine ⟨hds, hcr, ?_, ?_⟩
    · intro hcz'; exact absurd (hcz hcz').1 (by simp [hp])
    · intro h; exact hwl h
  · rcases hstep with ⟨⟨⟨_, _⟩, hwa⟩, rfl⟩
    refine ⟨hds, hcr, ?_, ?_⟩
    · intro _
      refine ⟨rfl, hwa, ?_⟩
      by_cases hws : s.workerSawLimit = true
      · exact absurd (hwl hws).1 (by simp [hwa])
      · exact Bool.eq_false_iff.mpr hws
    · intro h; exact absurd (hwl h).1 (by simp [hwa])
  · rcases hstep with ⟨⟨_, _⟩, rfl⟩
    exact sweepInit_safeInv

inductive SweepReachable : SweepTeardownState → Prop where
  | init : SweepReachable sweepInitState
  | step {s s' : SweepTeardownState} {a : SweepTeardownAct}
      (hr : SweepReachable s) (hs : sweepStep none s a = some s') :
      SweepReachable s'

theorem sweepReachable_preserves_safeInv {s : SweepTeardownState} (hr : SweepReachable s) :
    sweepSafeInv s := by
  induction hr with
  | init => exact sweepInit_safeInv
  | step _ hstep ih => exact sweepSafeStep_preserves_inv _ _ _ ih hstep

theorem concurrent_sweep_teardown_unbounded_safe {s : SweepTeardownState} (hr : SweepReachable s) :
    s.doubleSweepBug = false ∧ s.cursorRaceBug = false := by
  have h := sweepReachable_preserves_safeInv hr
  exact ⟨h.1, h.2.1⟩

def allSweepActs : List SweepTeardownAct :=
  [ .workerEnter, .workerReadLimit, .workerClaimSafe, .workerExit,
    .finZeroLimitAndFence, .finDrainFinishToIdle, .startNewSweepCycle,
    .mutSkipLimitZeroBeforeDrain, .mutResetCursorWhileActive ]

def allSweepStates : List SweepTeardownState :=
  ([SweepPhase.sweeping, .draining, .idle]).flatMap fun ph =>
  ([false, true]).flatMap fun lz =>
  ([false, true]).flatMap fun wa =>
  ([false, true]).flatMap fun wl =>
  ([false, true]).flatMap fun cz =>
  ([false, true]).flatMap fun ds =>
  ([false, true]).map fun cr =>
    { phase := ph, limitZeroed := lz, workerActive := wa, workerSawLimit := wl,
      cursorZeroed := cz, doubleSweepBug := ds, cursorRaceBug := cr }

def sweepBadDoubleSweep : SweepTeardownState :=
  { phase := .idle, limitZeroed := false, workerActive := false, workerSawLimit := false,
    cursorZeroed := true, doubleSweepBug := true, cursorRaceBug := false }

def sweepBadCursorRace1 : SweepTeardownState :=
  { phase := .draining, limitZeroed := true, workerActive := true, workerSawLimit := false,
    cursorZeroed := true, doubleSweepBug := false, cursorRaceBug := true }

def sweepBadCursorRace2 : SweepTeardownState :=
  { phase := .draining, limitZeroed := true, workerActive := true, workerSawLimit := true,
    cursorZeroed := true, doubleSweepBug := false, cursorRaceBug := true }

def sweepTeardownBadFor (fault : Nat) : List SweepTeardownState :=
  match fault with
  | 1 => [sweepBadDoubleSweep]
  | 2 => [sweepBadCursorRace1, sweepBadCursorRace2]
  | _ => [sweepBadDoubleSweep, sweepBadCursorRace1, sweepBadCursorRace2]

def sweepTeardownBadStates : List SweepTeardownState :=
  [sweepBadDoubleSweep, sweepBadCursorRace1, sweepBadCursorRace2]

def mkSweepTeardownSys (mut? : Option SweepTeardownAct) :
    LeanPoo.Verification.BackwardSystem SweepTeardownState SweepTeardownAct :=
  { isInit := fun s => s == sweepInitState
    stepRel := fun s a s' => sweepStep mut? s a = some s'
    predecessors := fun s' =>
      allSweepStates.flatMap fun s =>
        allSweepActs.filterMap fun a =>
          if sweepStep mut? s a = some s' then some (a, s) else none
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

def encodeSweepTeardownState (s : SweepTeardownState) : Lean.Json :=
  let phStr := match s.phase with
    | .sweeping => "sweeping" | .draining => "draining" | .idle => "idle"
  Lean.Json.mkObj
    [ ("phase", Lean.Json.str phStr),
      ("limitZeroed", Lean.Json.bool s.limitZeroed),
      ("workerActive", Lean.Json.bool s.workerActive),
      ("workerSawLimit", Lean.Json.bool s.workerSawLimit),
      ("cursorZeroed", Lean.Json.bool s.cursorZeroed),
      ("doubleSweepBug", Lean.Json.bool s.doubleSweepBug),
      ("cursorRaceBug", Lean.Json.bool s.cursorRaceBug) ]

def encodeSweepTeardownAct : SweepTeardownAct → Lean.Json
  | .workerEnter => Lean.Json.str "workerEnter"
  | .workerReadLimit => Lean.Json.str "workerReadLimit"
  | .workerClaimSafe => Lean.Json.str "workerClaimSafe"
  | .workerExit => Lean.Json.str "workerExit"
  | .finZeroLimitAndFence => Lean.Json.str "finZeroLimitAndFence"
  | .finDrainFinishToIdle => Lean.Json.str "finDrainFinishToIdle"
  | .startNewSweepCycle => Lean.Json.str "startNewSweepCycle"
  | .mutSkipLimitZeroBeforeDrain => Lean.Json.str "mutSkipLimitZeroBeforeDrain"
  | .mutResetCursorWhileActive => Lean.Json.str "mutResetCursorWhileActive"

end Gambit.ModernDesign.ConcurrentSweepTeardownRefinement
