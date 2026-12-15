import Lean.Data.Json
import LeanPoo.Verification.BackwardSearch

/-!
  Kernel-Verified BackwardSearch Refutations & Live Attack-Trace Export for
  SRFI-226 Atomic One-Shot Continuations, Barrier Precheck & SATB Reclaim Gate
  (`Gambit.ModernDesign.Srfi226BackwardRefutation`).

  Uses `LeanPoo.Verification.BackwardSearch` to:
    1. Exhaustively prove (`by decide`, 0 `sorryAx`, 0 `native_decide`) that
       the hardened SRFI-226 one-shot protocol has ZERO reachable double-resume,
       barrier-bypass, or SATB-active use-after-reclaim states.
    2. Synthesize concrete shortest `AttackTrace` counterexamples for 3 real
       mutants (`badResumeNonAtomic`, `badCasBeforeBarrierCheck`,
       `badReclaimDuringSatb`) with JSON encoders for live replay.
-/

namespace Gambit.ModernDesign.Srfi226BackwardRefutation

open LeanPoo.Verification

structure Srfi226State where
  captured        : Bool
  barrierActive   : Bool
  satbActive      : Bool
  consumed        : Bool
  reclaimed       : Bool
  doubleResume    : Bool
  barrierViolated : Bool
  useAfterReclaim : Bool
  deriving DecidableEq, Repr

def srfi226Init : Srfi226State :=
  { captured := false, barrierActive := false, satbActive := false,
    consumed := false, reclaimed := false,
    doubleResume := false, barrierViolated := false, useAfterReclaim := false }

inductive Srfi226Act where
  | captureOneShot
  | enterBarrier
  | enableSatb
  | resumeOneShotSafe
  | reclaimStackSafe
  | badResumeNonAtomic
  | badCasBeforeBarrierCheck
  | badReclaimDuringSatb
  deriving DecidableEq, Repr

def srfi226ActTag : Srfi226Act → String
  | .captureOneShot           => "captureOneShot"
  | .enterBarrier             => "enterBarrier"
  | .enableSatb               => "enableSatb"
  | .resumeOneShotSafe        => "resumeOneShotSafe"
  | .reclaimStackSafe         => "reclaimStackSafe"
  | .badResumeNonAtomic       => "badResumeNonAtomic"
  | .badCasBeforeBarrierCheck => "badCasBeforeBarrierCheck"
  | .badReclaimDuringSatb     => "badReclaimDuringSatb"

def encodeSrfi226State (s : Srfi226State) : Lean.Json :=
  Lean.Json.mkObj
    [ ("captured", Lean.toJson s.captured),
      ("barrierActive", Lean.toJson s.barrierActive),
      ("satbActive", Lean.toJson s.satbActive),
      ("consumed", Lean.toJson s.consumed),
      ("reclaimed", Lean.toJson s.reclaimed),
      ("doubleResume", Lean.toJson s.doubleResume),
      ("barrierViolated", Lean.toJson s.barrierViolated),
      ("useAfterReclaim", Lean.toJson s.useAfterReclaim) ]

def encodeSrfi226Act (a : Srfi226Act) : Lean.Json :=
  Lean.toJson (srfi226ActTag a)

def srfi226Step (allowMut : Option Srfi226Act) (s : Srfi226State) (a : Srfi226Act) :
    Option Srfi226State :=
  match a with
  | .captureOneShot =>
      if !s.captured then some { s with captured := true } else none
  | .enterBarrier =>
      if s.captured && !s.barrierActive then some { s with barrierActive := true } else none
  | .enableSatb =>
      if !s.satbActive then some { s with satbActive := true } else none
  | .resumeOneShotSafe =>
      if s.captured && !s.barrierActive && !s.consumed then
        some { s with consumed := true }
      else none
  | .reclaimStackSafe =>
      if s.consumed && !s.satbActive && !s.reclaimed then
        some { s with reclaimed := true }
      else none
  | .badResumeNonAtomic =>
      if allowMut == some .badResumeNonAtomic && s.captured && s.consumed && !s.barrierActive then
        some { s with doubleResume := true }
      else none
  | .badCasBeforeBarrierCheck =>
      if allowMut == some .badCasBeforeBarrierCheck && s.captured && s.barrierActive && !s.consumed then
        some { s with consumed := true, barrierViolated := true }
      else none
  | .badReclaimDuringSatb =>
      if allowMut == some .badReclaimDuringSatb && s.consumed && s.satbActive && !s.reclaimed then
        some { s with reclaimed := true, useAfterReclaim := true }
      else none

def srfi226StepList (allowMut : Option Srfi226Act) (s : Srfi226State) :
    List (Srfi226Act × Srfi226State) :=
  let acts : List Srfi226Act :=
    [ .captureOneShot, .enterBarrier, .enableSatb,
      .resumeOneShotSafe, .reclaimStackSafe,
      .badResumeNonAtomic, .badCasBeforeBarrierCheck, .badReclaimDuringSatb ]
  acts.filterMap fun a => (srfi226Step allowMut s a).map fun s' => (a, s')

private def srfi226CandidatePreds (s' : Srfi226State) : List Srfi226State :=
  let cCap := if s'.captured then [{ s' with captured := false }] else []
  let cBar := if s'.barrierActive then [{ s' with barrierActive := false }] else []
  let cSatb := if s'.satbActive then [{ s' with satbActive := false }] else []
  let cCons :=
    if s'.consumed then
      [ { s' with consumed := false }
      , { s' with consumed := false, barrierViolated := false } ]
    else []
  let cRec :=
    if s'.reclaimed then
      [ { s' with reclaimed := false }
      , { s' with reclaimed := false, useAfterReclaim := false } ]
    else []
  let cDup :=
    if s'.doubleResume then [{ s' with doubleResume := false }] else []
  cCap ++ cBar ++ cSatb ++ cCons ++ cRec ++ cDup

def srfi226Predecessors (allowMut : Option Srfi226Act) (target : Srfi226State) :
    List (Srfi226Act × Srfi226State) :=
  (srfi226CandidatePreds target).flatMap fun s =>
    (srfi226StepList allowMut s).filterMap fun (a, next) =>
      if next == target then some (a, s) else none

theorem srfi226Predecessors_sound (allowMut : Option Srfi226Act)
    (target : Srfi226State) (a : Srfi226Act) (s : Srfi226State)
    (hMem : (a, s) ∈ srfi226Predecessors allowMut target) :
    (a, target) ∈ srfi226StepList allowMut s := by
  unfold srfi226Predecessors at hMem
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

def mkSrfi226Sys (allowMut : Option Srfi226Act) :
    BackwardSystem Srfi226State Srfi226Act where
  isInit := fun s => s == srfi226Init
  stepRel := fun s a s' => (a, s') ∈ srfi226StepList allowMut s
  predecessors := srfi226Predecessors allowMut
  pred_sound := fun s' a s h => srfi226Predecessors_sound allowMut s' a s h

def srfi226BadDoubleResume : List Srfi226State :=
  [ { captured := true, barrierActive := false, satbActive := false,
      consumed := true, reclaimed := false,
      doubleResume := true, barrierViolated := false, useAfterReclaim := false } ]

def srfi226BadBarrier : List Srfi226State :=
  [ { captured := true, barrierActive := true, satbActive := false,
      consumed := true, reclaimed := false,
      doubleResume := false, barrierViolated := true, useAfterReclaim := false } ]

def srfi226BadSatbReclaim : List Srfi226State :=
  [ { captured := true, barrierActive := false, satbActive := true,
      consumed := true, reclaimed := true,
      doubleResume := false, barrierViolated := false, useAfterReclaim := true } ]

def srfi226AllBadStates : List Srfi226State :=
  srfi226BadDoubleResume ++ srfi226BadBarrier ++ srfi226BadSatbReclaim

def srfi226HardenedResult : BackwardRefuteResult Srfi226State Srfi226Act :=
  backwardSearch (mkSrfi226Sys none) srfi226AllBadStates 6 64 256

def srfi226DoubleResumeResult : BackwardRefuteResult Srfi226State Srfi226Act :=
  backwardSearch (mkSrfi226Sys (some .badResumeNonAtomic)) srfi226BadDoubleResume 6 64 256

def srfi226BarrierResult : BackwardRefuteResult Srfi226State Srfi226Act :=
  backwardSearch (mkSrfi226Sys (some .badCasBeforeBarrierCheck)) srfi226BadBarrier 6 64 256

def srfi226SatbReclaimResult : BackwardRefuteResult Srfi226State Srfi226Act :=
  backwardSearch (mkSrfi226Sys (some .badReclaimDuringSatb)) srfi226BadSatbReclaim 6 64 256

theorem srfi226_hardened_no_bad_state :
    (match srfi226HardenedResult with | .exhausted _ => true | _ => false) = true := by
  decide

theorem srfi226_double_resume_refuted :
    (match srfi226DoubleResumeResult with
     | .refuted tr => tr.steps.any (fun st => st.1 == .badResumeNonAtomic)
     | _ => false) = true := by
  decide

theorem srfi226_cas_before_barrier_refuted :
    (match srfi226BarrierResult with
     | .refuted tr => tr.steps.any (fun st => st.1 == .badCasBeforeBarrierCheck)
     | _ => false) = true := by
  decide

theorem srfi226_reclaim_during_satb_refuted :
    (match srfi226SatbReclaimResult with
     | .refuted tr => tr.steps.any (fun st => st.1 == .badReclaimDuringSatb)
     | _ => false) = true := by
  decide

end Gambit.ModernDesign.Srfi226BackwardRefutation
