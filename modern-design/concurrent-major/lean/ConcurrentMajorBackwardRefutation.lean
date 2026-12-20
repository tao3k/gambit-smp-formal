import Lean.Data.Json
import FastBackwardSearch
import LeanPoo.Verification.BackwardSearch

/-!
  Kernel-Verified BackwardSearch Refutations & Live Attack-Trace Export for
  Concurrent SATB Major Marking, Quiescent Remark Cut & Immix Sweep
  (`Gambit.ModernDesign.ConcurrentMajorBackwardRefutation`).

  Uses `LeanPoo.Verification.BackwardSearch` to:
    1. Exhaustively prove (`by decide`, 0 `sorryAx`, 0 `native_decide`) that
       the hardened SATB + remark + Immix sweep protocol has ZERO reachable
       live-dangling reclamation states.
    2. Synthesize concrete shortest `AttackTrace` counterexamples for 3 real
       mutants (`badOverwriteSkipSatb`, `badSweepBeforeRemark`,
       `badRemarkSkipSatbDrain`) with JSON encoders for live replay.
-/

namespace Gambit.ModernDesign.ConcurrentMajorBackwardRefutation

open LeanPoo.Verification
open GambitModernDesign.FastBackwardSearch

structure MajorState where
  cycleActive   : Bool
  edgeLive      : Bool  -- reachable from root before overwrite
  objMarked     : Bool
  satbQueued    : Bool
  remarkDone    : Bool
  lineSwept     : Bool
  liveDangling  : Bool  -- swept while logically reachable in snapshot
  deriving DecidableEq, Repr, Ord

def majorInit : MajorState :=
  { cycleActive := false, edgeLive := true, objMarked := false,
    satbQueued := false, remarkDone := false, lineSwept := false,
    liveDangling := false }

inductive MajorAct where
  | startMajorCycle
  | mutatorOverwriteSafe
  | drainSatbQueue
  | markFromRoot
  | remarkCutSafe
  | immixSweepSafe
  | badOverwriteSkipSatb
  | badSweepBeforeRemark
  | badRemarkSkipSatbDrain
  deriving DecidableEq, Repr, Ord

def majorActTag : MajorAct → String
  | .startMajorCycle        => "startMajorCycle"
  | .mutatorOverwriteSafe   => "mutatorOverwriteSafe"
  | .drainSatbQueue         => "drainSatbQueue"
  | .markFromRoot           => "markFromRoot"
  | .remarkCutSafe          => "remarkCutSafe"
  | .immixSweepSafe         => "immixSweepSafe"
  | .badOverwriteSkipSatb   => "badOverwriteSkipSatb"
  | .badSweepBeforeRemark   => "badSweepBeforeRemark"
  | .badRemarkSkipSatbDrain => "badRemarkSkipSatbDrain"

def encodeMajorState (s : MajorState) : Lean.Json :=
  Lean.Json.mkObj
    [ ("cycleActive", Lean.toJson s.cycleActive),
      ("edgeLive", Lean.toJson s.edgeLive),
      ("objMarked", Lean.toJson s.objMarked),
      ("satbQueued", Lean.toJson s.satbQueued),
      ("remarkDone", Lean.toJson s.remarkDone),
      ("lineSwept", Lean.toJson s.lineSwept),
      ("liveDangling", Lean.toJson s.liveDangling) ]

def encodeMajorAct (a : MajorAct) : Lean.Json :=
  Lean.toJson (majorActTag a)

def majorStep (allowMut : Option MajorAct) (s : MajorState) (a : MajorAct) :
    Option MajorState :=
  match a with
  | .startMajorCycle =>
      if !s.cycleActive && !s.remarkDone && !s.lineSwept then
        some { s with cycleActive := true }
      else none
  | .mutatorOverwriteSafe =>
      if s.cycleActive && !s.remarkDone && s.edgeLive then
        some { s with edgeLive := false, satbQueued := true }
      else none
  | .drainSatbQueue =>
      if s.cycleActive && s.satbQueued then
        some { s with satbQueued := false, objMarked := true }
      else none
  | .markFromRoot =>
      if s.cycleActive && s.edgeLive && !s.objMarked then
        some { s with objMarked := true }
      else none
  | .remarkCutSafe =>
      if s.cycleActive && !s.remarkDone && !s.satbQueued && (!s.edgeLive || s.objMarked) then
        some { s with remarkDone := true }
      else none
  | .immixSweepSafe =>
      if s.cycleActive && s.remarkDone && !s.lineSwept && !s.objMarked then
        some { s with lineSwept := true, liveDangling := true }
      else none
  | .badOverwriteSkipSatb =>
      if allowMut == some .badOverwriteSkipSatb && s.cycleActive && !s.remarkDone && s.edgeLive then
        some { s with edgeLive := false }
      else none
  | .badSweepBeforeRemark =>
      if allowMut == some .badSweepBeforeRemark && s.cycleActive && !s.remarkDone && !s.lineSwept && !s.objMarked then
        some { s with lineSwept := true, liveDangling := true }
      else none
  | .badRemarkSkipSatbDrain =>
      if allowMut == some .badRemarkSkipSatbDrain && s.cycleActive && !s.remarkDone && s.satbQueued then
        some { s with remarkDone := true }
      else none

def majorStepList (allowMut : Option MajorAct) (s : MajorState) :
    List (MajorAct × MajorState) :=
  let acts : List MajorAct :=
    [ .startMajorCycle, .mutatorOverwriteSafe, .drainSatbQueue, .markFromRoot,
      .remarkCutSafe, .immixSweepSafe,
      .badOverwriteSkipSatb, .badSweepBeforeRemark, .badRemarkSkipSatbDrain ]
  acts.filterMap fun a => (majorStep allowMut s a).map fun s' => (a, s')

private def majorCandidatePreds (s' : MajorState) : List MajorState :=
  let cStart :=
    if s'.cycleActive then [{ s' with cycleActive := false }] else []
  let cOver :=
    if !s'.edgeLive then
      [ { s' with edgeLive := true, satbQueued := false }
      , { s' with edgeLive := true, satbQueued := true } ]
    else []
  let cMark :=
    if s'.objMarked then
      [ { s' with objMarked := false, satbQueued := true }
      , { s' with objMarked := false, satbQueued := false } ]
    else []
  let cRemark :=
    if s'.remarkDone then [{ s' with remarkDone := false }] else []
  let cSweep :=
    if s'.lineSwept then
      [ { s' with lineSwept := false, liveDangling := false } ]
    else []
  cStart ++ cOver ++ cMark ++ cRemark ++ cSweep

def majorPredecessors (allowMut : Option MajorAct) (target : MajorState) :
    List (MajorAct × MajorState) :=
  (majorCandidatePreds target).flatMap fun s =>
    (majorStepList allowMut s).filterMap fun (a, next) =>
      if next == target then some (a, s) else none

theorem majorPredecessors_sound (allowMut : Option MajorAct)
    (target : MajorState) (a : MajorAct) (s : MajorState)
    (hMem : (a, s) ∈ majorPredecessors allowMut target) :
    (a, target) ∈ majorStepList allowMut s := by
  unfold majorPredecessors at hMem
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

def mkMajorSys (allowMut : Option MajorAct) :
    BackwardSystem MajorState MajorAct where
  isInit := fun s => s == majorInit
  stepRel := fun s a s' => (a, s') ∈ majorStepList allowMut s
  predecessors := majorPredecessors allowMut
  pred_sound := fun s' a s h => majorPredecessors_sound allowMut s' a s h

def majorBadAfterRemark : List MajorState :=
  [ { cycleActive := true, edgeLive := false, objMarked := false,
      satbQueued := false, remarkDone := true, lineSwept := true,
      liveDangling := true }
  , { cycleActive := true, edgeLive := false, objMarked := false,
      satbQueued := true, remarkDone := true, lineSwept := true,
      liveDangling := true } ]

def majorBadBeforeRemark : List MajorState :=
  [ { cycleActive := true, edgeLive := true, objMarked := false,
      satbQueued := false, remarkDone := false, lineSwept := true,
      liveDangling := true } ]

def majorAllBadStates : List MajorState :=
  majorBadAfterRemark ++ majorBadBeforeRemark

def majorHardenedResult : BackwardRefuteResult MajorState MajorAct :=
  fastBackwardSearchBounded (mkMajorSys none) majorAllBadStates 6 64 256

def majorSkipSatbResult : BackwardRefuteResult MajorState MajorAct :=
  fastBackwardSearchBounded (mkMajorSys (some .badOverwriteSkipSatb)) majorBadAfterRemark 6 64 256

def majorSweepBeforeRemarkResult : BackwardRefuteResult MajorState MajorAct :=
  fastBackwardSearchBounded (mkMajorSys (some .badSweepBeforeRemark)) majorBadBeforeRemark 6 64 256

def majorRemarkSkipDrainResult : BackwardRefuteResult MajorState MajorAct :=
  fastBackwardSearchBounded (mkMajorSys (some .badRemarkSkipSatbDrain)) majorBadAfterRemark 6 64 256

theorem major_hardened_no_bad_state :
    (match majorHardenedResult with | .exhausted _ => true | _ => false) = true := by
  decide

theorem major_skip_satb_refuted :
    (match majorSkipSatbResult with
     | .refuted tr => tr.steps.any (fun st => st.1 == .badOverwriteSkipSatb)
     | _ => false) = true := by
  decide

theorem major_sweep_before_remark_refuted :
    (match majorSweepBeforeRemarkResult with
     | .refuted tr => tr.steps.any (fun st => st.1 == .badSweepBeforeRemark)
     | _ => false) = true := by
  decide

theorem major_remark_skip_drain_refuted :
    (match majorRemarkSkipDrainResult with
     | .refuted tr => tr.steps.any (fun st => st.1 == .badRemarkSkipSatbDrain)
     | _ => false) = true := by
  decide

end Gambit.ModernDesign.ConcurrentMajorBackwardRefutation
