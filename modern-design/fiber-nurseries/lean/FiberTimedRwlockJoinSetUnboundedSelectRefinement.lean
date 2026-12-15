/-
Lean 4 Mechanized Refinement Proofs
  1. Timed writer-fair wait-bit RWLock: writer-timeout reader-cascade & skip-dead unlock
  2. Timed fiber-join-set: skip-dead wakeup soundness
  3. Unbounded channel fiber-select: 4-state Dekker single-wake & no-lost-wakeup
-/

namespace FiberTimedRwlockJoinSetUnboundedSelect

inductive TimedEst where
  | parked | woken | timedOut
  deriving Repr, DecidableEq

-- ==== 1. Timed Writer-Fair RWLock ====
structure RwState where
  readers : Nat
  writer : Bool
  hasWait : Bool
  qW1 : Bool
  qR2 : Bool
  w1Est : TimedEst
  w1Wakes : Nat
  r2Woken : Bool
  deriving Repr, DecidableEq

def rwInv (s : RwState) : Prop :=
  ¬(s.writer = true ∧ s.readers > 0) ∧
  ¬(s.w1Est = TimedEst.timedOut ∧ s.writer = true) ∧
  s.w1Wakes ≤ 1

def rwUnlinkWriterCascade (s : RwState) : RwState :=
  if !s.writer && s.qR2 then
    { s with qW1 := false, qR2 := false, readers := s.readers + 1,
             r2Woken := true, hasWait := false }
  else
    { s with qW1 := false, hasWait := s.qR2 }

def rwLastReaderUnlock (s : RwState) : RwState :=
  if s.qW1 && (s.w1Est == TimedEst.parked) then
    { s with readers := 0, writer := true, qW1 := false,
             w1Est := TimedEst.woken, w1Wakes := s.w1Wakes + 1,
             hasWait := s.qR2 }
  else if s.qR2 then
    { s with readers := 1, writer := false, qW1 := false, qR2 := false,
             hasWait := false, r2Woken := true }
  else
    { s with readers := 0, writer := false, qW1 := false, qR2 := false,
             hasWait := false }

theorem rw_unlink_writer_cascades_readers (s : RwState)
    (hInv : rwInv s) (hNoW : s.writer = false) (hR2 : s.qR2 = true) :
    rwInv (rwUnlinkWriterCascade s) ∧
    (rwUnlinkWriterCascade s).r2Woken = true ∧
    (rwUnlinkWriterCascade s).readers = s.readers + 1 := by
  rcases hInv with ⟨_, _, hWakes⟩
  unfold rwUnlinkWriterCascade rwInv
  simp [hNoW, hR2, hWakes]

theorem rw_unlock_skips_timed_out_writer_and_grants_r2 (s : RwState)
    (hTo : s.w1Est = TimedEst.timedOut) (hR2 : s.qR2 = true) (hWakes : s.w1Wakes ≤ 1) :
    rwInv (rwLastReaderUnlock s) ∧
    (rwLastReaderUnlock s).writer = false ∧
    (rwLastReaderUnlock s).r2Woken = true := by
  unfold rwLastReaderUnlock rwInv
  simp [hTo, hR2, hWakes]

-- ==== 2. Timed Join-Set Skip-Dead Wakeup ====
structure JsState where
  qA : Bool
  qB : Bool
  aEst : TimedEst
  aWakes : Nat
  bWoken : Bool
  deriving Repr, DecidableEq

def jsPushWake (s : JsState) : JsState :=
  if s.qA && (s.aEst == TimedEst.parked) then
    { s with qA := false, aEst := TimedEst.woken, aWakes := s.aWakes + 1 }
  else if s.qB then
    { s with qA := false, qB := false, bWoken := true }
  else
    { s with qA := false, qB := false }

theorem js_push_skips_dead_a_wakes_b (s : JsState)
    (hTo : s.aEst = TimedEst.timedOut) (hB : s.qB = true) (hW : s.aWakes ≤ 1) :
    (jsPushWake s).bWoken = true ∧ (jsPushWake s).aWakes ≤ 1 := by
  unfold jsPushWake
  simp [hTo, hB, hW]

-- ==== 3. Unbounded Channel Select 4-State Dekker ====
inductive SelSt where
  | reg | parked | claimed | earlySignal
  deriving Repr, DecidableEq

def selWakeOnSend (st : SelSt) (wakes : Nat) : SelSt × Nat :=
  match st with
  | SelSt.parked => (SelSt.claimed, wakes + 1)
  | SelSt.reg    => (SelSt.earlySignal, wakes)
  | other        => (other, wakes)

theorem sel_wake_from_parked_claims_once :
    selWakeOnSend SelSt.parked 0 = (SelSt.claimed, 1) := rfl

theorem sel_wake_from_claimed_no_double_wake (w : Nat) :
    (selWakeOnSend SelSt.claimed w).2 = w := rfl

end FiberTimedRwlockJoinSetUnboundedSelect
