import Lean.Data.Json
import LeanPoo.Verification.BackwardSearch

/-!
  Kernel-Verified BackwardSearch Refutations & Live Attack-Trace Export for
  Fiber Channels (`tx-fast`/`rx-fast` Dekker Cancel, FIFO Ring & 4-Channel Select)
  (`Gambit.ModernDesign.FiberChannelBackwardRefutation`).

  Uses `LeanPoo.Verification.BackwardSearch` to:
    1. Exhaustively prove (`by decide`, 0 `sorryAx`, 0 `native_decide`) that
       the hardened channel + select protocol has ZERO reachable FIFO-bypass,
       Dekker cancel-ABA, or dual-claim select states.
    2. Synthesize concrete shortest `AttackTrace` counterexamples for 3 real
       mutants (`badSlowRecvBypassRing`, `badCancelCasAbaRecycle`,
       `badSelectDualClaim`) with JSON encoders for live replay.
-/

namespace Gambit.ModernDesign.FiberChannelBackwardRefutation

open LeanPoo.Verification

structure ChanState where
  ringCount     : Nat   -- 0..1 items in bounded FIFO ring
  rxFastArmed   : Bool  -- single-waiter fast receiver parked
  selectArmed   : Bool  -- 4-ch select fentry armed (est = 1)
  selectClaimed : Bool  -- select fentry already claimed (est = 2)
  fifoBypassed  : Bool
  abaRecycle    : Bool
  dualClaim     : Bool
  deriving DecidableEq, Repr

def chanInit : ChanState :=
  { ringCount := 0, rxFastArmed := false, selectArmed := false, selectClaimed := false,
    fifoBypassed := false, abaRecycle := false, dualClaim := false }

inductive ChanAct where
  | pushRingSafe
  | popRingSafe
  | armRxFastSafe
  | wakeRxFastExchangeSafe
  | armSelectSafe
  | claimSelectSafe
  | resetSelectFreshSafe
  | badSlowRecvBypassRing
  | badCancelCasAbaRecycle
  | badSelectDualClaim
  deriving DecidableEq, Repr

def chanActTag : ChanAct → String
  | .pushRingSafe           => "pushRingSafe"
  | .popRingSafe            => "popRingSafe"
  | .armRxFastSafe          => "armRxFastSafe"
  | .wakeRxFastExchangeSafe => "wakeRxFastExchangeSafe"
  | .armSelectSafe          => "armSelectSafe"
  | .claimSelectSafe        => "claimSelectSafe"
  | .resetSelectFreshSafe   => "resetSelectFreshSafe"
  | .badSlowRecvBypassRing  => "badSlowRecvBypassRing"
  | .badCancelCasAbaRecycle => "badCancelCasAbaRecycle"
  | .badSelectDualClaim     => "badSelectDualClaim"

def encodeChanState (s : ChanState) : Lean.Json :=
  Lean.Json.mkObj
    [ ("ringCount", Lean.toJson s.ringCount),
      ("rxFastArmed", Lean.toJson s.rxFastArmed),
      ("selectArmed", Lean.toJson s.selectArmed),
      ("selectClaimed", Lean.toJson s.selectClaimed),
      ("fifoBypassed", Lean.toJson s.fifoBypassed),
      ("abaRecycle", Lean.toJson s.abaRecycle),
      ("dualClaim", Lean.toJson s.dualClaim) ]

def encodeChanAct (a : ChanAct) : Lean.Json :=
  Lean.toJson (chanActTag a)

def chanStep (allowMut : Option ChanAct) (s : ChanState) (a : ChanAct) : Option ChanState :=
  match a with
  | .pushRingSafe =>
      if s.ringCount == 0 && !s.rxFastArmed then
        some { s with ringCount := 1 }
      else none
  | .popRingSafe =>
      if s.ringCount == 1 then
        some { s with ringCount := 0 }
      else none
  | .armRxFastSafe =>
      if s.ringCount == 0 && !s.rxFastArmed then
        some { s with rxFastArmed := true }
      else none
  | .wakeRxFastExchangeSafe =>
      if s.rxFastArmed then
        some { s with rxFastArmed := false }
      else none
  | .armSelectSafe =>
      if !s.selectArmed && !s.selectClaimed then
        some { s with selectArmed := true }
      else none
  | .claimSelectSafe =>
      if s.selectArmed && !s.selectClaimed then
        some { s with selectArmed := false, selectClaimed := true }
      else none
  | .resetSelectFreshSafe =>
      if s.selectClaimed then
        some { s with selectClaimed := false }
      else none
  | .badSlowRecvBypassRing =>
      if allowMut == some .badSlowRecvBypassRing && s.ringCount == 1 then
        some { s with fifoBypassed := true }
      else none
  | .badCancelCasAbaRecycle =>
      if allowMut == some .badCancelCasAbaRecycle && s.rxFastArmed then
        some { s with rxFastArmed := false, abaRecycle := true }
      else none
  | .badSelectDualClaim =>
      if allowMut == some .badSelectDualClaim && s.selectClaimed then
        some { s with dualClaim := true }
      else none

def chanStepList (allowMut : Option ChanAct) (s : ChanState) : List (ChanAct × ChanState) :=
  let acts : List ChanAct :=
    [ .pushRingSafe, .popRingSafe, .armRxFastSafe, .wakeRxFastExchangeSafe,
      .armSelectSafe, .claimSelectSafe, .resetSelectFreshSafe,
      .badSlowRecvBypassRing, .badCancelCasAbaRecycle, .badSelectDualClaim ]
  acts.filterMap fun a => (chanStep allowMut s a).map fun s' => (a, s')

private def chanCandidatePreds (s' : ChanState) : List ChanState :=
  let cRing :=
    (if s'.ringCount == 1 then [{ s' with ringCount := 0 }] else []) ++
    (if s'.ringCount == 0 then [{ s' with ringCount := 1 }] else [])
  let cRx :=
    (if s'.rxFastArmed then [{ s' with rxFastArmed := false }] else [{ s' with rxFastArmed := true }])
  let cSel :=
    (if s'.selectArmed then [{ s' with selectArmed := false }] else []) ++
    (if s'.selectClaimed then [{ s' with selectArmed := true, selectClaimed := false }] else []) ++
    (if !s'.selectClaimed then [{ s' with selectClaimed := true }] else [])
  let cMut :=
    (if s'.fifoBypassed then [{ s' with fifoBypassed := false }] else []) ++
    (if s'.abaRecycle then [{ s' with rxFastArmed := true, abaRecycle := false }] else []) ++
    (if s'.dualClaim then [{ s' with dualClaim := false }] else [])
  cRing ++ cRx ++ cSel ++ cMut

def chanPredecessors (allowMut : Option ChanAct) (target : ChanState) :
    List (ChanAct × ChanState) :=
  (chanCandidatePreds target).flatMap fun s =>
    (chanStepList allowMut s).filterMap fun (a, next) =>
      if next == target then some (a, s) else none

theorem chanPredecessors_sound (allowMut : Option ChanAct)
    (target : ChanState) (a : ChanAct) (s : ChanState)
    (hMem : (a, s) ∈ chanPredecessors allowMut target) :
    (a, target) ∈ chanStepList allowMut s := by
  unfold chanPredecessors at hMem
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

def mkChanSys (allowMut : Option ChanAct) : BackwardSystem ChanState ChanAct where
  isInit := fun s => s == chanInit
  stepRel := fun s a s' => (a, s') ∈ chanStepList allowMut s
  predecessors := chanPredecessors allowMut
  pred_sound := fun s' a s h => chanPredecessors_sound allowMut s' a s h

def chanBadFifo : List ChanState :=
  [ { ringCount := 1, rxFastArmed := false, selectArmed := false, selectClaimed := false,
      fifoBypassed := true, abaRecycle := false, dualClaim := false } ]

def chanBadAba : List ChanState :=
  [ { ringCount := 0, rxFastArmed := false, selectArmed := false, selectClaimed := false,
      fifoBypassed := false, abaRecycle := true, dualClaim := false } ]

def chanBadDualClaim : List ChanState :=
  [ { ringCount := 0, rxFastArmed := false, selectArmed := false, selectClaimed := true,
      fifoBypassed := false, abaRecycle := false, dualClaim := true } ]

def chanAllBad : List ChanState :=
  chanBadFifo ++ chanBadAba ++ chanBadDualClaim

def chanHardenedResult : BackwardRefuteResult ChanState ChanAct :=
  backwardSearch (mkChanSys none) chanAllBad 6 64 256

def chanFifoBypassResult : BackwardRefuteResult ChanState ChanAct :=
  backwardSearch (mkChanSys (some .badSlowRecvBypassRing)) chanBadFifo 6 64 256

def chanCancelAbaResult : BackwardRefuteResult ChanState ChanAct :=
  backwardSearch (mkChanSys (some .badCancelCasAbaRecycle)) chanBadAba 6 64 256

def chanSelectDualClaimResult : BackwardRefuteResult ChanState ChanAct :=
  backwardSearch (mkChanSys (some .badSelectDualClaim)) chanBadDualClaim 6 64 256

theorem chan_hardened_no_bad_state :
    (match chanHardenedResult with | .exhausted _ => true | _ => false) = true := by
  decide

theorem chan_fifo_bypass_refuted :
    (match chanFifoBypassResult with
     | .refuted tr => tr.steps.any (fun st => st.1 == .badSlowRecvBypassRing)
     | _ => false) = true := by
  decide

theorem chan_cancel_aba_refuted :
    (match chanCancelAbaResult with
     | .refuted tr => tr.steps.any (fun st => st.1 == .badCancelCasAbaRecycle)
     | _ => false) = true := by
  decide

theorem chan_select_dual_claim_refuted :
    (match chanSelectDualClaimResult with
     | .refuted tr => tr.steps.any (fun st => st.1 == .badSelectDualClaim)
     | _ => false) = true := by
  decide

end Gambit.ModernDesign.FiberChannelBackwardRefutation
