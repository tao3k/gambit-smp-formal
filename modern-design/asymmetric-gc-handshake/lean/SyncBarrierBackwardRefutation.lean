import LeanPoo.Verification.BackwardSearch
import FastBackwardSearch

/-!
  Sync Barrier & Atomic GCHT Rehash
  (`lib/_setup/interrupts-and-sync.inc` + `lib/_mem/hash-tables.inc`)
  Kernel-Verified Backward Search & Counterexample Synthesis
  (`Gambit.ModernDesign.SyncBarrierBackwardRefutation`).
-/

namespace Gambit.ModernDesign.SyncBarrierBackwardRefutation

open LeanPoo.Verification
open GambitModernDesign.FastBackwardSearch

structure C5State where
  cvGen              : Nat   -- 0..2
  waiterBit          : Bool
  workerParked       : Bool
  wakeAllSent        : Bool
  gchtRehashNeeded   : Bool
  gchtReaderActive   : Bool
  lostBarrierWakeBug : Bool
  gchtTornClearBug   : Bool
  deriving DecidableEq, Repr, Ord

inductive C5Act where
  | workerSetWaiterAndPark
  | coordBumpAndWakeAll
  | workerWakeFromBarrier
  | gchtMarkRehash
  | gchtReaderBegin
  | gchtAtomicClearAfterRehash
  | badSkipWaiterBit
  | badPlainGchtClear
  deriving DecidableEq, Repr, Ord

def c5Init : C5State :=
  { cvGen := 0, waiterBit := false, workerParked := false, wakeAllSent := false,
    gchtRehashNeeded := false, gchtReaderActive := false,
    lostBarrierWakeBug := false, gchtTornClearBug := false }

def encodeC5State (s : C5State) : Lean.Json :=
  Lean.Json.mkObj
    [ ("cvGen", Lean.Json.num s.cvGen)
    , ("waiterBit", Lean.Json.bool s.waiterBit)
    , ("workerParked", Lean.Json.bool s.workerParked)
    , ("wakeAllSent", Lean.Json.bool s.wakeAllSent)
    , ("gchtRehashNeeded", Lean.Json.bool s.gchtRehashNeeded)
    , ("gchtReaderActive", Lean.Json.bool s.gchtReaderActive)
    , ("lostBarrierWakeBug", Lean.Json.bool s.lostBarrierWakeBug)
    , ("gchtTornClearBug", Lean.Json.bool s.gchtTornClearBug) ]

def encodeC5Act : C5Act → Lean.Json
  | .workerSetWaiterAndPark     => Lean.Json.str "workerSetWaiterAndPark"
  | .coordBumpAndWakeAll        => Lean.Json.str "coordBumpAndWakeAll"
  | .workerWakeFromBarrier      => Lean.Json.str "workerWakeFromBarrier"
  | .gchtMarkRehash             => Lean.Json.str "gchtMarkRehash"
  | .gchtReaderBegin            => Lean.Json.str "gchtReaderBegin"
  | .gchtAtomicClearAfterRehash => Lean.Json.str "gchtAtomicClearAfterRehash"
  | .badSkipWaiterBit           => Lean.Json.str "badSkipWaiterBit"
  | .badPlainGchtClear          => Lean.Json.str "badPlainGchtClear"

def c5Step (allowMut : Option C5Act) (s : C5State) (a : C5Act) : Option C5State :=
  match a with
  | .workerSetWaiterAndPark =>
      if !s.workerParked then
        some { s with waiterBit := true, workerParked := true }
      else none
  | .coordBumpAndWakeAll =>
      if s.cvGen < 2 then
        some { s with cvGen := s.cvGen + 1, waiterBit := false,
                      wakeAllSent := s.wakeAllSent || s.waiterBit }
      else none
  | .workerWakeFromBarrier =>
      if s.workerParked && s.wakeAllSent then
        some { s with workerParked := false, wakeAllSent := false }
      else none
  | .gchtMarkRehash =>
      if !s.gchtRehashNeeded then
        some { s with gchtRehashNeeded := true }
      else none
  | .gchtReaderBegin =>
      if s.gchtRehashNeeded && !s.gchtReaderActive then
        some { s with gchtReaderActive := true }
      else none
  | .gchtAtomicClearAfterRehash =>
      if s.gchtRehashNeeded && !s.gchtReaderActive then
        some { s with gchtRehashNeeded := false }
      else none
  | .badSkipWaiterBit =>
      if allowMut == some .badSkipWaiterBit && !s.workerParked && s.cvGen < 2 then
        some { s with cvGen := s.cvGen + 1, workerParked := true,
                      wakeAllSent := false, lostBarrierWakeBug := true }
      else none
  | .badPlainGchtClear =>
      if allowMut == some .badPlainGchtClear && s.gchtRehashNeeded && s.gchtReaderActive then
        some { s with gchtRehashNeeded := false, gchtTornClearBug := true }
      else none

def c5RawPreds (allowMut : Option C5Act) (s' : C5State) : List (C5Act × C5State) :=
  let c1 :=
    if s'.workerParked && s'.waiterBit then
      [(.workerSetWaiterAndPark, { s' with workerParked := false, waiterBit := false }),
       (.workerSetWaiterAndPark, { s' with workerParked := false, waiterBit := true })]
    else []
  let c2 :=
    if s'.cvGen > 0 && !s'.waiterBit then
      [(.coordBumpAndWakeAll, { s' with cvGen := s'.cvGen - 1, waiterBit := false, wakeAllSent := false }),
       (.coordBumpAndWakeAll, { s' with cvGen := s'.cvGen - 1, waiterBit := true, wakeAllSent := false }),
       (.coordBumpAndWakeAll, { s' with cvGen := s'.cvGen - 1, waiterBit := false, wakeAllSent := true })]
    else []
  let c3 :=
    if !s'.workerParked && !s'.wakeAllSent then
      [(.workerWakeFromBarrier, { s' with workerParked := true, wakeAllSent := true })]
    else []
  let c4 :=
    if s'.gchtRehashNeeded then
      [(.gchtMarkRehash, { s' with gchtRehashNeeded := false })]
    else []
  let c5 :=
    if s'.gchtReaderActive then
      [(.gchtReaderBegin, { s' with gchtReaderActive := false })]
    else []
  let c6 :=
    if !s'.gchtRehashNeeded && !s'.gchtReaderActive then
      [(.gchtAtomicClearAfterRehash, { s' with gchtRehashNeeded := true })]
    else []
  let c7 :=
    if s'.lostBarrierWakeBug && s'.workerParked && s'.cvGen > 0 then
      [(.badSkipWaiterBit,
        { s' with cvGen := s'.cvGen - 1, workerParked := false, lostBarrierWakeBug := false })]
    else []
  let c8 :=
    if s'.gchtTornClearBug && !s'.gchtRehashNeeded && s'.gchtReaderActive then
      [(.badPlainGchtClear,
        { s' with gchtRehashNeeded := true, gchtTornClearBug := false })]
    else []
  (c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8).filter fun (a, p) =>
    c5Step allowMut p a == some s'

def mkC5System (allowMut : Option C5Act) : BackwardSystem C5State C5Act where
  isInit s := s == c5Init
  stepRel s a s' := c5Step allowMut s a = some s'
  predecessors s' := c5RawPreds allowMut s'
  pred_sound := by
    intro s' a p hMem
    unfold c5RawPreds at hMem
    rw [List.mem_filter] at hMem
    exact beq_iff_eq.mp hMem.2

def badC5LostBarrierWake : C5State :=
  { cvGen := 1, waiterBit := false, workerParked := true, wakeAllSent := false,
    gchtRehashNeeded := false, gchtReaderActive := false,
    lostBarrierWakeBug := true, gchtTornClearBug := false }

def badC5GchtTornClear : C5State :=
  { cvGen := 0, waiterBit := false, workerParked := false, wakeAllSent := false,
    gchtRehashNeeded := false, gchtReaderActive := true,
    lostBarrierWakeBug := false, gchtTornClearBug := true }

def allC5BadStates : List C5State := [badC5LostBarrierWake, badC5GchtTornClear]

def c5HardenedResult : BackwardRefuteResult C5State C5Act :=
  fastBackwardSearchBounded (mkC5System none) allC5BadStates 8 64 256

theorem c5_hardened_no_bad_state :
    (match c5HardenedResult with | .exhausted _ => true | _ => false) = true := by
  decide

def c5SkipWaiterBitResult : BackwardRefuteResult C5State C5Act :=
  fastBackwardSearchBounded (mkC5System (some .badSkipWaiterBit)) [badC5LostBarrierWake] 8 64 256

theorem c5_skip_waiter_bit_refuted :
    (match c5SkipWaiterBitResult with
     | .refuted tr => tr.steps.any (fun st => st.1 == .badSkipWaiterBit)
     | _ => false) = true := by
  decide

def c5PlainGchtClearResult : BackwardRefuteResult C5State C5Act :=
  fastBackwardSearchBounded (mkC5System (some .badPlainGchtClear)) [badC5GchtTornClear] 8 64 256

theorem c5_plain_gcht_clear_refuted :
    (match c5PlainGchtClearResult with
     | .refuted tr => tr.steps.any (fun st => st.1 == .badPlainGchtClear)
     | _ => false) = true := by
  decide

end Gambit.ModernDesign.SyncBarrierBackwardRefutation
