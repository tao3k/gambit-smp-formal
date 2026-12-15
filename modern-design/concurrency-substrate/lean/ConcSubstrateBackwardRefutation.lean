import LeanPoo.Verification.BackwardSearch

/-!
  C4 Concurrency Substrate (`lib/_conc/futex.h` + `lib/_conc/os_futex.h`)
  Kernel-Verified Backward Search & Counterexample Synthesis
  (`Gambit.ModernDesign.ConcSubstrateBackwardRefutation`).
-/

namespace Gambit.ModernDesign.ConcSubstrateBackwardRefutation

open LeanPoo.Verification

structure C4State where
  epoch             : Nat   -- 0..2
  snapEpoch         : Nat   -- 0..2
  waiters           : Bool
  sleeping          : Bool
  wakeSent          : Bool
  mtxState          : Nat   -- 0=free, 1=locked, 2=contended
  mtxWaiter         : Bool
  lostWakeupBug     : Bool
  strandedWaiterBug : Bool
  deriving DecidableEq, Repr

inductive C4Act where
  | parkPrepare
  | notifyEpochAndWake
  | parkCommitSleep
  | parkWakeAndUnregister
  | mtxLockAcquire
  | mtxContendSleep
  | mtxUnlockWake
  | badDropDekkerSeqCst
  | badDropContendedWake
  deriving DecidableEq, Repr

def c4Init : C4State :=
  { epoch := 0, snapEpoch := 0, waiters := false, sleeping := false, wakeSent := false,
    mtxState := 0, mtxWaiter := false, lostWakeupBug := false, strandedWaiterBug := false }

def encodeC4State (s : C4State) : Lean.Json :=
  Lean.Json.mkObj
    [ ("epoch", Lean.Json.num s.epoch)
    , ("snapEpoch", Lean.Json.num s.snapEpoch)
    , ("waiters", Lean.Json.bool s.waiters)
    , ("sleeping", Lean.Json.bool s.sleeping)
    , ("wakeSent", Lean.Json.bool s.wakeSent)
    , ("mtxState", Lean.Json.num s.mtxState)
    , ("mtxWaiter", Lean.Json.bool s.mtxWaiter)
    , ("lostWakeupBug", Lean.Json.bool s.lostWakeupBug)
    , ("strandedWaiterBug", Lean.Json.bool s.strandedWaiterBug) ]

def encodeC4Act : C4Act → Lean.Json
  | .parkPrepare           => Lean.Json.str "parkPrepare"
  | .notifyEpochAndWake    => Lean.Json.str "notifyEpochAndWake"
  | .parkCommitSleep       => Lean.Json.str "parkCommitSleep"
  | .parkWakeAndUnregister => Lean.Json.str "parkWakeAndUnregister"
  | .mtxLockAcquire        => Lean.Json.str "mtxLockAcquire"
  | .mtxContendSleep       => Lean.Json.str "mtxContendSleep"
  | .mtxUnlockWake         => Lean.Json.str "mtxUnlockWake"
  | .badDropDekkerSeqCst   => Lean.Json.str "badDropDekkerSeqCst"
  | .badDropContendedWake  => Lean.Json.str "badDropContendedWake"

def c4Step (allowMut : Option C4Act) (s : C4State) (a : C4Act) : Option C4State :=
  match a with
  | .parkPrepare =>
      if !s.waiters && !s.sleeping then
        some { s with waiters := true, snapEpoch := s.epoch }
      else none
  | .notifyEpochAndWake =>
      if s.epoch < 2 then
        some { s with epoch := s.epoch + 1, wakeSent := s.wakeSent || s.waiters }
      else none
  | .parkCommitSleep =>
      if s.waiters && !s.sleeping && s.epoch == s.snapEpoch then
        some { s with sleeping := true }
      else none
  | .parkWakeAndUnregister =>
      if s.sleeping && (s.wakeSent || s.epoch != s.snapEpoch) then
        some { s with sleeping := false, waiters := false, wakeSent := false }
      else none
  | .mtxLockAcquire =>
      if s.mtxState == 0 && !s.mtxWaiter then
        some { s with mtxState := 1 }
      else none
  | .mtxContendSleep =>
      if s.mtxState == 1 && !s.mtxWaiter then
        some { s with mtxState := 2, mtxWaiter := true }
      else none
  | .mtxUnlockWake =>
      if s.mtxState == 2 && s.mtxWaiter then
        some { s with mtxState := 0, mtxWaiter := false }
      else none
  | .badDropDekkerSeqCst =>
      if allowMut == some .badDropDekkerSeqCst &&
         s.waiters && !s.sleeping && s.epoch < 2 && !s.wakeSent then
        some { s with epoch := s.epoch + 1, sleeping := true, lostWakeupBug := true }
      else none
  | .badDropContendedWake =>
      if allowMut == some .badDropContendedWake &&
         s.mtxState == 2 && s.mtxWaiter then
        some { s with mtxState := 0, mtxWaiter := true, strandedWaiterBug := true }
      else none

def c4RawPreds (allowMut : Option C4Act) (s' : C4State) : List (C4Act × C4State) :=
  let c1 :=
    if s'.waiters && !s'.sleeping then
      [(.parkPrepare, { s' with waiters := false, snapEpoch := 0 }),
       (.parkPrepare, { s' with waiters := false, snapEpoch := 1 })]
    else []
  let c2 :=
    if s'.epoch > 0 then
      [(.notifyEpochAndWake, { s' with epoch := s'.epoch - 1, wakeSent := false }),
       (.notifyEpochAndWake, { s' with epoch := s'.epoch - 1, wakeSent := true })]
    else []
  let c3 :=
    if s'.sleeping then
      [(.parkCommitSleep, { s' with sleeping := false })]
    else []
  let c4 :=
    if !s'.sleeping && !s'.waiters && !s'.wakeSent then
      [(.parkWakeAndUnregister, { s' with sleeping := true, waiters := true, wakeSent := true }),
       (.parkWakeAndUnregister, { s' with sleeping := true, waiters := true, wakeSent := false })]
    else []
  let c5 :=
    if s'.mtxState == 1 && !s'.mtxWaiter then
      [(.mtxLockAcquire, { s' with mtxState := 0 })]
    else []
  let c6 :=
    if s'.mtxState == 2 && s'.mtxWaiter then
      [(.mtxContendSleep, { s' with mtxState := 1, mtxWaiter := false })]
    else []
  let c7 :=
    if s'.mtxState == 0 && !s'.mtxWaiter then
      [(.mtxUnlockWake, { s' with mtxState := 2, mtxWaiter := true })]
    else []
  let c8 :=
    if s'.lostWakeupBug && s'.sleeping && s'.epoch > 0 then
      [(.badDropDekkerSeqCst,
        { s' with epoch := s'.epoch - 1, sleeping := false, lostWakeupBug := false })]
    else []
  let c9 :=
    if s'.strandedWaiterBug && s'.mtxState == 0 && s'.mtxWaiter then
      [(.badDropContendedWake,
        { s' with mtxState := 2, strandedWaiterBug := false })]
    else []
  (c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9).filter fun (a, p) =>
    c4Step allowMut p a == some s'

def mkC4System (allowMut : Option C4Act) : BackwardSystem C4State C4Act where
  isInit s := s == c4Init
  stepRel s a s' := c4Step allowMut s a = some s'
  predecessors s' := c4RawPreds allowMut s'
  pred_sound := by
    intro s' a p hMem
    unfold c4RawPreds at hMem
    rw [List.mem_filter] at hMem
    exact beq_iff_eq.mp hMem.2

def badC4LostWakeup : C4State :=
  { epoch := 1, snapEpoch := 0, waiters := true, sleeping := true, wakeSent := false,
    mtxState := 0, mtxWaiter := false, lostWakeupBug := true, strandedWaiterBug := false }

def badC4StrandedWaiter : C4State :=
  { epoch := 0, snapEpoch := 0, waiters := false, sleeping := false, wakeSent := false,
    mtxState := 0, mtxWaiter := true, lostWakeupBug := false, strandedWaiterBug := true }

def allC4BadStates : List C4State := [badC4LostWakeup, badC4StrandedWaiter]

def c4HardenedResult : BackwardRefuteResult C4State C4Act :=
  backwardSearch (mkC4System none) allC4BadStates 8 256

theorem c4_hardened_no_bad_state :
    (match c4HardenedResult with | .exhausted _ => true | _ => false) = true := by
  decide

def c4DropDekkerResult : BackwardRefuteResult C4State C4Act :=
  backwardSearch (mkC4System (some .badDropDekkerSeqCst)) [badC4LostWakeup] 8 256

theorem c4_drop_dekker_refuted :
    (match c4DropDekkerResult with
     | .refuted tr => tr.steps.any (fun st => st.1 == .badDropDekkerSeqCst)
     | _ => false) = true := by
  decide

def c4DropContendedWakeResult : BackwardRefuteResult C4State C4Act :=
  backwardSearch (mkC4System (some .badDropContendedWake)) [badC4StrandedWaiter] 8 256

theorem c4_drop_contended_wake_refuted :
    (match c4DropContendedWakeResult with
     | .refuted tr => tr.steps.any (fun st => st.1 == .badDropContendedWake)
     | _ => false) = true := by
  decide

end Gambit.ModernDesign.ConcSubstrateBackwardRefutation
