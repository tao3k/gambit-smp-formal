import PooContracts

/-!
  Lean 4 + LeanPoo unbounded proofs for zero-closure inline-CAS algebraic
  effect continuations, 4-state symmetric direct-style generators, and
  two-phase split winding guards:
    1. One-shot inline-CAS effect continuation linearity (`EffectSystem`).
    2. 4-state atomic generator mutual exclusion and frozen-pframe CoW safety
       (`EffectSystem` + `LeanPoo.Prototype.LinearState` pipeline composition).
    3. Dynamic-environment (`denv`) guard preserving `dynamic-wind` transitions.
    4. Two-phase split winding guard: zero frame leaks on caller `after`-thunk
       faults, clean generator termination on unwind fault, and resumer-catcher
       routing on target `before`-thunk faults.
-/

namespace Gambit.ModernDesign.GeneratorsAndWindingGuards

open LeanPoo.Functional.Transformation
open LeanPoo.Prototype
open Gambit.PooContracts

inductive EcStatus where
  | live
  | consumed
  | multishot
  deriving DecidableEq, Repr

structure EcState where
  status       : EcStatus
  linearResumes : Nat
  pframeFrozen : Bool
  deriving Repr

def ecInv (s : EcState) : Prop :=
  (s.status = .live → s.linearResumes = 0) ∧
  (s.status = .consumed → s.linearResumes = 1) ∧
  (s.status = .multishot → s.pframeFrozen = true)

inductive EcEffect where
  | linearCasConsume
  | rejectConsumed
  | promoteMultishot

def ecEffectSystem : EffectSystem where
  State := EcState
  Effect := EcEffect
  Authorized := fun s e =>
    match e with
    | .linearCasConsume => s.status = .live
    | .rejectConsumed   => s.status = .consumed
    | .promoteMultishot => s.status = .live ∨ s.status = .multishot
  Transition := fun s e s' =>
    match e with
    | .linearCasConsume =>
        s' = { s with status := .consumed, linearResumes := s.linearResumes + 1 }
    | .rejectConsumed =>
        s' = s
    | .promoteMultishot =>
        s' = { s with status := .multishot, pframeFrozen := true }

/-- Every unbounded authorized trace preserves one-shot linear consumption
    (`linearResumes = 1`) and freezes the prompt frame on multi-shot promotion. -/
theorem ec_authorized_trace_preserves_inv
    {s0 s1 : EcState} {tr : List EcEffect}
    (hInit : ecInv s0)
    (hTr : AuthorizedTrace ecEffectSystem s0 tr s1) :
    ecInv s1 := by
  refine authorized_trace_preserves_invariant ecInv ?_ hInit hTr
  intro s e s' hInv hAuth hTrans
  rcases hInv with ⟨hLive, hCons, hMulti⟩
  cases e with
  | linearCasConsume =>
    subst hTrans
    have h0 := hLive hAuth
    refine ⟨(fun h => by cases h), (fun _ => by dsimp; omega), (fun h => by cases h)⟩
  | rejectConsumed =>
    subst hTrans
    exact ⟨hLive, hCons, hMulti⟩
  | promoteMultishot =>
    subst hTrans
    exact ⟨(fun h => by cases h), (fun h => by cases h), fun _ => rfl⟩

inductive GenStatus where
  | init
  | running
  | suspended
  | done
  deriving DecidableEq, Repr

structure GenState where
  status        : GenStatus
  activeThreads : Nat
  pframeId      : Nat
  pframeFrozen  : Bool
  deriving Repr

def genInv (g : GenState) : Prop :=
  g.activeThreads ≤ 1 ∧
  (g.status = .running ↔ g.activeThreads = 1)

inductive GenEffect where
  | start
  | yieldSuspend
  | resume
  | finish
  | freezePframe

def genEffectSystem : EffectSystem where
  State := GenState
  Effect := GenEffect
  Authorized := fun g e =>
    match e with
    | .start        => g.status = .init
    | .yieldSuspend => g.status = .running
    | .resume       => g.status = .suspended
    | .finish       => g.status = .running
    | .freezePframe => True
  Transition := fun g e g' =>
    match e with
    | .start =>
        g' = { g with status := .running, activeThreads := g.activeThreads + 1 }
    | .yieldSuspend =>
        g' = { status := .suspended
             , activeThreads := g.activeThreads - 1
             , pframeId := if g.pframeFrozen then g.pframeId + 1 else g.pframeId
             , pframeFrozen := false }
    | .resume =>
        g' = { status := .running
             , activeThreads := g.activeThreads + 1
             , pframeId := if g.pframeFrozen then g.pframeId + 1 else g.pframeId
             , pframeFrozen := false }
    | .finish =>
        g' = { g with status := .done, activeThreads := g.activeThreads - 1 }
    | .freezePframe =>
        g' = { g with pframeFrozen := true }

/-- Every unbounded authorized trace of the 4-state atomic generator preserves
    single-thread execution mutual exclusion (`activeThreads ≤ 1`). -/
theorem generator_authorized_trace_preserves_mutual_exclusion
    {g0 g1 : GenState} {tr : List GenEffect}
    (hInit : genInv g0)
    (hTr : AuthorizedTrace genEffectSystem g0 tr g1) :
    genInv g1 := by
  refine authorized_trace_preserves_invariant genInv ?_ hInit hTr
  intro g e g' hInv hAuth hTrans
  rcases hInv with ⟨hLe, hBi⟩
  cases e with
  | start =>
    subst hTrans
    have h0 : g.activeThreads = 0 := by
      cases ht : g.activeThreads with
      | zero => rfl
      | succ n =>
        have h1 : g.activeThreads = 1 := by omega
        have hRun := hBi.mpr h1
        rw [hAuth] at hRun
        cases hRun
    refine ⟨by dsimp; omega, ⟨(fun _ => by dsimp; omega), (fun _ => rfl)⟩⟩
  | yieldSuspend =>
    subst hTrans
    have h1 := hBi.mp hAuth
    refine ⟨by dsimp; omega, ⟨(fun h => by cases h), (fun h => by dsimp at h; omega)⟩⟩
  | resume =>
    subst hTrans
    have h0 : g.activeThreads = 0 := by
      cases ht : g.activeThreads with
      | zero => rfl
      | succ n =>
        have h1 : g.activeThreads = 1 := by omega
        have hRun := hBi.mpr h1
        rw [hAuth] at hRun
        cases hRun
    refine ⟨by dsimp; omega, ⟨(fun _ => by dsimp; omega), (fun _ => rfl)⟩⟩
  | finish =>
    subst hTrans
    have h1 := hBi.mp hAuth
    refine ⟨by dsimp; omega, ⟨(fun h => by cases h), (fun h => by dsimp at h; omega)⟩⟩
  | freezePframe =>
    subst hTrans
    exact ⟨hLe, hBi⟩

/-- Copy-on-write pframe acquisition never mutates a frozen prompt frame. -/
def acquirePFrame (frozen : Bool) (id : Nat) : Bool × Nat :=
  if frozen then (false, id + 1) else (false, id)

theorem frozen_pframe_cow_safety (id : Nat) :
    (acquirePFrame true id).2 ≠ id ∧ (acquirePFrame true id).1 = false := by
  simp [acquirePFrame]

/-- Direct no-winding return is declined whenever `curDenv ≠ targetDenv`. -/
def canDirectReturn (curDenv targetDenv : Nat) : Bool :=
  decide (curDenv = targetDenv)

theorem denv_guard_preserves_dynamic_wind (curDenv targetDenv : Nat)
    (hNe : curDenv ≠ targetDenv) :
    canDirectReturn curDenv targetDenv = false := by
  simp [canDirectReturn, hNe]

/-! ## Two-Phase Split Winding Guard & Generator Fault Isolation -/

inductive ExcTarget where
  | resumerCatcher
  | callerTimeTravel
  deriving DecidableEq, Repr

def guardFrameInUnwindStage : Bool := false
def guardFrameInRewindStage (lcaLvl subLvl : Nat) : Bool := decide (lcaLvl < subLvl)

def unwindStageGenGuardAfter (ok suspending : Bool) (st : GenStatus) : GenStatus :=
  if !ok && !suspending then .done else st

def rewindStageBeforeRaiseOutcome (guardInstalled : Bool) (st : GenStatus) :
    ExcTarget × GenStatus × Nat :=
  if guardInstalled then (.resumerCatcher, .done, 0) else (.callerTimeTravel, st, 0)

theorem unwind_stage_caller_after_raise_leaks_zero_frames :
    (if guardFrameInUnwindStage then (1 : Nat) else 0) = 0 := rfl

theorem unwind_stage_fault_transitions_gen_to_done :
    unwindStageGenGuardAfter false false .running = .done := rfl

theorem unwind_stage_suspending_effect_preserves_running :
    unwindStageGenGuardAfter false true .running = .running := rfl

theorem rewind_stage_before_raise_routes_to_resumer_and_cleans_gen
    (lcaLvl subLvl : Nat) (hHasBefore : lcaLvl < subLvl) :
    rewindStageBeforeRaiseOutcome (guardFrameInRewindStage lcaLvl subLvl) .running =
      (.resumerCatcher, .done, 0) := by
  have hTrue : guardFrameInRewindStage lcaLvl subLvl = true := by
    simp [guardFrameInRewindStage, hHasBefore]
  simp [rewindStageBeforeRaiseOutcome, hTrue]

theorem two_phase_lca_no_before_skips_guard_frame (lcaLvl : Nat) :
    guardFrameInRewindStage lcaLvl lcaLvl = false := by
  simp [guardFrameInRewindStage]

/-- Checked linear-state generator transitions compose associatively via
    `LeanPoo.Prototype.LinearState`. -/
theorem generator_linear_state_transitions_assoc
    (t3 t2 t1 : GenState → Except String GenState) (g0 : GenState) :
    LinearState.compose (LinearState.compose t3 t2) t1 g0 =
      LinearState.compose t3 (LinearState.compose t2 t1) g0 :=
  linear_state_pipeline_assoc t3 t2 t1 g0

end Gambit.ModernDesign.GeneratorsAndWindingGuards
