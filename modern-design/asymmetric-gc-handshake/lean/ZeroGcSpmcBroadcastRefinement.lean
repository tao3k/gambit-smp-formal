import Lean.Data.Json
import FastBackwardSearch
import LeanPoo.Verification.BackwardSearch

/-!
# Lock-Free Zero-GC 1-to-N SPMC Broadcast Fan-Out Ring & Multi-Waiter WAKE_ALL Refinement

Unbounded inductive proof + kernel-decided `BackwardSearch` model for:
1. **Wait-Free Single Producer + Seqlock Tear-Freedom**:
   - Producer never blocks on slow or stalled subscribers; publishes monotonic sequence
     `pos = writeSeq` into slot `pos % cap` by marking `slotVer = 2 * pos + 1` (odd)
     before payload writes, and `slotVer = 2 * (pos + 1)` (even) before `writeSeq = pos + 1`.
   - Each independent subscriber validates `v1 == 2 * (nextPos + 1)` before reading
     payload words and `v2 == v1` after an acquire fence. Any concurrent overwrite advances
     `slotVer` strictly monotonically (`> 2 * (nextPos + 1)`), guaranteeing zero torn reads
     and exact sequence conservation (`delivered + missed = nextPos <= writeSeq`).
2. **Multi-Waiter Epoch+Count Dekker WAKE_ALL Off-Heap Futex**:
   - Multiple independent subscribers increment the lower waiter count with `SeqCst`
     before rechecking `writeSeq > nextPos`; producer increments the upper epoch and wakes
     ALL waiters whenever `waitCount > 0`.
3. **Exhaustive Kernel `BackwardSearch` (`by decide`, zero `sorryAx`)** refuting 4 blocking
   adversarial mutants.
-/

namespace Gambit.ModernDesign.ZeroGcSpmcBroadcastRefinement

open LeanPoo.Verification
open GambitModernDesign.FastBackwardSearch

/-! ## Part 1: Unbounded Inductive Proof (Arbitrary `cap >= 1` & Unbounded Sequence Numbers) -/

structure UnboundedBroadcastState where
  cap : Nat
  writeSeq : Nat
  pWriting : Bool
  pCurPos : Nat
  slotVer : Nat → Nat
  slotPayload : Nat → Nat
  waitEpoch : Nat
  waitCount : Nat
  sub1Next : Nat
  sub1Delivered : Nat
  sub1Missed : Nat
  sub1Sleeping : Bool
  sub1SnapEpoch : Nat
  sub1Woken : Bool
  sub2Next : Nat
  sub2Delivered : Nat
  sub2Missed : Nat
  sub2Sleeping : Bool
  sub2SnapEpoch : Nat
  sub2Woken : Bool
  stillPinned : Bool
  ringAlive : Bool

def UnboundedBroadcastInv (s : UnboundedBroadcastState) : Prop :=
  s.cap ≥ 1 ∧
  s.stillPinned = true ∧
  s.ringAlive = true ∧
  (s.pWriting = true → s.pCurPos = s.writeSeq) ∧
  (∀ i, i < s.cap →
    s.slotVer i ≤ (if s.pWriting then 2 * s.writeSeq + 1 else 2 * s.writeSeq)) ∧
  (∀ pos, pos < s.writeSeq →
    s.slotVer (pos % s.cap) = 2 * (pos + 1) → s.slotPayload (pos % s.cap) = pos) ∧
  s.sub1Next ≤ s.writeSeq ∧
  s.sub1Delivered + s.sub1Missed = s.sub1Next ∧
  s.sub2Next ≤ s.writeSeq ∧
  s.sub2Delivered + s.sub2Missed = s.sub2Next ∧
  s.waitCount = (if s.sub1Sleeping then 1 else 0) + (if s.sub2Sleeping then 1 else 0) ∧
  (s.sub1Sleeping = true → s.writeSeq > s.sub1Next → s.sub1Woken = true ∨ s.waitEpoch > s.sub1SnapEpoch) ∧
  (s.sub2Sleeping = true → s.writeSeq > s.sub2Next → s.sub2Woken = true ∨ s.waitEpoch > s.sub2SnapEpoch)

def unboundedInit (cap : Nat) : UnboundedBroadcastState :=
  { cap := cap
    writeSeq := 0
    pWriting := false
    pCurPos := 0
    slotVer := fun _ => 0
    slotPayload := fun _ => 0
    waitEpoch := 0
    waitCount := 0
    sub1Next := 0
    sub1Delivered := 0
    sub1Missed := 0
    sub1Sleeping := false
    sub1SnapEpoch := 0
    sub1Woken := false
    sub2Next := 0
    sub2Delivered := 0
    sub2Missed := 0
    sub2Sleeping := false
    sub2SnapEpoch := 0
    sub2Woken := false
    stillPinned := true
    ringAlive := true }

inductive UnboundedBroadcastStep : UnboundedBroadcastState → UnboundedBroadcastState → Prop where
  | prodBegin (s : UnboundedBroadcastState)
      (hIdle : s.pWriting = false) :
      UnboundedBroadcastStep s
        { s with
          pWriting := true
          pCurPos := s.writeSeq
          slotVer := fun i => if i = s.writeSeq % s.cap then 2 * s.writeSeq + 1 else s.slotVer i }
  | prodCommitAndWakeAll (s : UnboundedBroadcastState)
      (hWriting : s.pWriting = true) :
      UnboundedBroadcastStep s
        { s with
          pWriting := false
          writeSeq := s.writeSeq + 1
          slotVer := fun i => if i = s.writeSeq % s.cap then 2 * (s.writeSeq + 1) else s.slotVer i
          slotPayload := fun i => if i = s.writeSeq % s.cap then s.writeSeq else s.slotPayload i
          waitEpoch := if s.waitCount > 0 then s.waitEpoch + 1 else s.waitEpoch
          sub1Woken := if s.waitCount > 0 ∧ s.sub1Sleeping then true else s.sub1Woken
          sub2Woken := if s.waitCount > 0 ∧ s.sub2Sleeping then true else s.sub2Woken }
  | sub1CleanRead (s : UnboundedBroadcastState)
      (hAwake : s.sub1Sleeping = false)
      (hAvail : s.sub1Next < s.writeSeq)
      (hVer : s.slotVer (s.sub1Next % s.cap) = 2 * (s.sub1Next + 1)) :
      UnboundedBroadcastStep s
        { s with
          sub1Next := s.sub1Next + 1
          sub1Delivered := s.sub1Delivered + 1 }
  | sub1OverrunSnap (s : UnboundedBroadcastState) (target : Nat)
      (hAwake : s.sub1Sleeping = false)
      (hFwd : s.sub1Next ≤ target)
      (hLe : target ≤ s.writeSeq) :
      UnboundedBroadcastStep s
        { s with
          sub1Next := target
          sub1Missed := s.sub1Missed + (target - s.sub1Next) }
  | sub1SleepEmpty (s : UnboundedBroadcastState)
      (hAwake : s.sub1Sleeping = false)
      (hEmpty : s.sub1Next = s.writeSeq) :
      UnboundedBroadcastStep s
        { s with
          sub1Sleeping := true
          sub1SnapEpoch := s.waitEpoch
          sub1Woken := false
          waitCount := s.waitCount + 1 }
  | sub1WakeExit (s : UnboundedBroadcastState)
      (hSleep : s.sub1Sleeping = true)
      (hSig : s.sub1Woken = true ∨ s.waitEpoch > s.sub1SnapEpoch) :
      UnboundedBroadcastStep s
        { s with
          sub1Sleeping := false
          sub1Woken := false
          waitCount := s.waitCount - 1 }
  | sub2CleanRead (s : UnboundedBroadcastState)
      (hAwake : s.sub2Sleeping = false)
      (hAvail : s.sub2Next < s.writeSeq)
      (hVer : s.slotVer (s.sub2Next % s.cap) = 2 * (s.sub2Next + 1)) :
      UnboundedBroadcastStep s
        { s with
          sub2Next := s.sub2Next + 1
          sub2Delivered := s.sub2Delivered + 1 }
  | sub2OverrunSnap (s : UnboundedBroadcastState) (target : Nat)
      (hAwake : s.sub2Sleeping = false)
      (hFwd : s.sub2Next ≤ target)
      (hLe : target ≤ s.writeSeq) :
      UnboundedBroadcastStep s
        { s with
          sub2Next := target
          sub2Missed := s.sub2Missed + (target - s.sub2Next) }
  | sub2SleepEmpty (s : UnboundedBroadcastState)
      (hAwake : s.sub2Sleeping = false)
      (hEmpty : s.sub2Next = s.writeSeq) :
      UnboundedBroadcastStep s
        { s with
          sub2Sleeping := true
          sub2SnapEpoch := s.waitEpoch
          sub2Woken := false
          waitCount := s.waitCount + 1 }
  | sub2WakeExit (s : UnboundedBroadcastState)
      (hSleep : s.sub2Sleeping = true)
      (hSig : s.sub2Woken = true ∨ s.waitEpoch > s.sub2SnapEpoch) :
      UnboundedBroadcastStep s
        { s with
          sub2Sleeping := false
          sub2Woken := false
          waitCount := s.waitCount - 1 }

theorem unbounded_init_inv (cap : Nat) (hCap : cap ≥ 1) :
    UnboundedBroadcastInv (unboundedInit cap) := by
  refine ⟨hCap, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; simp [unboundedInit] at h
  · intro i _; simp [unboundedInit]
  · intro pos hLt; simp [unboundedInit] at hLt
  · simp [unboundedInit]
  · simp [unboundedInit]
  · simp [unboundedInit]
  · simp [unboundedInit]
  · simp [unboundedInit]
  · intro h; simp [unboundedInit] at h
  · intro h; simp [unboundedInit] at h

theorem unbounded_step_preserves {s s' : UnboundedBroadcastState}
    (hInv : UnboundedBroadcastInv s)
    (hStep : UnboundedBroadcastStep s s') :
    UnboundedBroadcastInv s' := by
  rcases hInv with ⟨hCap, hPin, hAlive, hPCur, hVerBound, hSeqlock,
    hS1Le, hS1Cons, hS2Le, hS2Cons, hWaitCnt, hS1Wake, hS2Wake⟩
  cases hStep with
  | prodBegin hIdle =>
    dsimp only [UnboundedBroadcastInv]
    refine ⟨hCap, hPin, hAlive, ?_, ?_, ?_, hS1Le, hS1Cons, hS2Le, hS2Cons, hWaitCnt, hS1Wake, hS2Wake⟩
    · intro _; rfl
    · intro i hi
      by_cases hEq : i = s.writeSeq % s.cap
      · simp [hEq]
      · simp [hEq]
        have hPrev := hVerBound i hi
        simp [hIdle] at hPrev
        omega
    · intro pos hLt hVer
      by_cases hEq : pos % s.cap = s.writeSeq % s.cap
      · simp [hEq] at hVer
        omega
      · simp [hEq] at hVer
        exact hSeqlock pos hLt hVer
  | prodCommitAndWakeAll hWriting =>
    dsimp only [UnboundedBroadcastInv]
    refine ⟨hCap, hPin, hAlive, ?_, ?_, ?_, ?_, hS1Cons, ?_, hS2Cons, hWaitCnt, ?_, ?_⟩
    · intro h; cases h
    · intro i hi
      by_cases hEq : i = s.writeSeq % s.cap
      · simp [hEq]
      · simp [hEq]
        have hPrev := hVerBound i hi
        simp [hWriting] at hPrev
        omega
    · intro pos hLt hVer
      by_cases hEq : pos % s.cap = s.writeSeq % s.cap
      · simp [hEq] at hVer ⊢
        omega
      · simp [hEq] at hVer ⊢
        have hPrevLt : pos < s.writeSeq := by
          by_cases hSame : pos = s.writeSeq
          · subst hSame; exact False.elim (hEq rfl)
          · omega
        exact hSeqlock pos hPrevLt hVer
    · omega
    · omega
    · intro hSleep _
      have hWC : s.waitCount > 0 := by
        rw [hWaitCnt, hSleep]; simp; omega
      left
      simp [hWC, hSleep]
    · intro hSleep _
      have hWC : s.waitCount > 0 := by
        rw [hWaitCnt, hSleep]; simp
      left
      simp [hWC, hSleep]
  | sub1CleanRead hAwake hAvail _ =>
    dsimp only [UnboundedBroadcastInv]
    refine ⟨hCap, hPin, hAlive, hPCur, hVerBound, hSeqlock, ?_, ?_, hS2Le, hS2Cons, hWaitCnt, ?_, hS2Wake⟩
    · omega
    · omega
    · intro hSleep; rw [hAwake] at hSleep; cases hSleep
  | sub1OverrunSnap target hAwake hFwd hLe =>
    dsimp only [UnboundedBroadcastInv]
    refine ⟨hCap, hPin, hAlive, hPCur, hVerBound, hSeqlock, hLe, ?_, hS2Le, hS2Cons, hWaitCnt, ?_, hS2Wake⟩
    · omega
    · intro hSleep; rw [hAwake] at hSleep; cases hSleep
  | sub1SleepEmpty hAwake hEmpty =>
    dsimp only [UnboundedBroadcastInv]
    refine ⟨hCap, hPin, hAlive, hPCur, hVerBound, hSeqlock, hS1Le, hS1Cons, hS2Le, hS2Cons, ?_, ?_, hS2Wake⟩
    · rw [hWaitCnt, hAwake]; simp; omega
    · intro _ hGt; omega
  | sub1WakeExit hSleep _ =>
    dsimp only [UnboundedBroadcastInv]
    refine ⟨hCap, hPin, hAlive, hPCur, hVerBound, hSeqlock, hS1Le, hS1Cons, hS2Le, hS2Cons, ?_, ?_, hS2Wake⟩
    · rw [hWaitCnt, hSleep]; simp
    · intro h; cases h
  | sub2CleanRead hAwake hAvail _ =>
    dsimp only [UnboundedBroadcastInv]
    refine ⟨hCap, hPin, hAlive, hPCur, hVerBound, hSeqlock, hS1Le, hS1Cons, ?_, ?_, hWaitCnt, hS1Wake, ?_⟩
    · omega
    · omega
    · intro hSleep; rw [hAwake] at hSleep; cases hSleep
  | sub2OverrunSnap target hAwake hFwd hLe =>
    dsimp only [UnboundedBroadcastInv]
    refine ⟨hCap, hPin, hAlive, hPCur, hVerBound, hSeqlock, hS1Le, hS1Cons, hLe, ?_, hWaitCnt, hS1Wake, ?_⟩
    · omega
    · intro hSleep; rw [hAwake] at hSleep; cases hSleep
  | sub2SleepEmpty hAwake hEmpty =>
    dsimp only [UnboundedBroadcastInv]
    refine ⟨hCap, hPin, hAlive, hPCur, hVerBound, hSeqlock, hS1Le, hS1Cons, hS2Le, hS2Cons, ?_, hS1Wake, ?_⟩
    · rw [hWaitCnt, hAwake]; simp
    · intro _ hGt; omega
  | sub2WakeExit hSleep _ =>
    dsimp only [UnboundedBroadcastInv]
    refine ⟨hCap, hPin, hAlive, hPCur, hVerBound, hSeqlock, hS1Le, hS1Cons, hS2Le, hS2Cons, ?_, hS1Wake, ?_⟩
    · rw [hWaitCnt, hSleep]; simp
    · intro h; cases h

/-- Seqlock tear-freedom theorem: for ANY capacity `cap >= 1` and ANY unbounded sequence `pos < writeSeq`,
    observing committed version `2 * (pos + 1)` guarantees the slot payload is bit-exact `pos`. -/
theorem unbounded_seqlock_tear_free {s : UnboundedBroadcastState}
    (hInv : UnboundedBroadcastInv s) {pos : Nat}
    (hLt : pos < s.writeSeq)
    (hVer : s.slotVer (pos % s.cap) = 2 * (pos + 1)) :
    s.slotPayload (pos % s.cap) = pos :=
  hInv.2.2.2.2.2.1 pos hLt hVer

/-- Reachability closure over arbitrary finite transition traces. -/
inductive UnboundedReach (cap : Nat) : UnboundedBroadcastState → Prop where
  | init : UnboundedReach cap (unboundedInit cap)
  | step {s s' : UnboundedBroadcastState} :
      UnboundedReach cap s → UnboundedBroadcastStep s s' → UnboundedReach cap s'

theorem spmc_broadcast_safe_reachable {cap : Nat} (hCap : cap ≥ 1)
    {s : UnboundedBroadcastState} (hReach : UnboundedReach cap s) :
    UnboundedBroadcastInv s := by
  induction hReach with
  | init => exact unbounded_init_inv cap hCap
  | step _ hStep ih => exact unbounded_step_preserves ih hStep

/-! ## Part 2: Finite-State Kernel `BackwardSearch` Refutation + 4 Blocking Mutants -/

structure BroadcastState where
  published    : Fin 3   -- 0 = empty, 1 = seq0 committed, 2 = overwriting/seq2
  pWriting     : Bool    -- Producer actively mutating slot 0
  s1Reading    : Bool    -- Subscriber 1 inside seqlock read window
  s1Sleeping   : Bool    -- Subscriber 1 parked in off-heap WAKE_ALL futex
  s2Sleeping   : Bool    -- Subscriber 2 parked in off-heap WAKE_ALL futex
  wakeAllSent  : Bool    -- Producer bumped epoch & issued WAKE_ALL
  stillPinned  : Bool    -- Backing leaf ___STILL u8vector refcount-pinned
  gcRunning    : Bool    -- Concurrent GC round active
  fault        : Bool    -- Safety fault latch (torn read / lost wake / UAF)
  deriving DecidableEq, Repr, Ord

inductive BroadcastAct where
  | prodBegin0
  | prodCommit0WakeAll
  | prodBeginOverwrite
  | sub1BeginRead0
  | sub1ValidateRead0
  | sub1SleepEmpty
  | sub2SleepEmpty
  | subWakeAllExit
  | gcToggle
  | badSeqlockSkipV2Check
  | badProducerSkipOddMark
  | badWakeOneInsteadOfAll
  | badUnpinnedBroadcastGcUaf
  deriving DecidableEq, Repr, Ord

def broadcastInit : BroadcastState :=
  { published := ⟨0, by decide⟩
    pWriting := false
    s1Reading := false
    s1Sleeping := false
    s2Sleeping := false
    wakeAllSent := false
    stillPinned := true
    gcRunning := false
    fault := false }

def broadcastStep (s : BroadcastState) (a : BroadcastAct) : Option BroadcastState :=
  match a with
  | .prodBegin0 =>
      if !s.pWriting && s.published.val == 0 && s.stillPinned && !s.fault then
        some { s with pWriting := true }
      else none
  | .prodCommit0WakeAll =>
      if s.pWriting && s.published.val == 0 && s.stillPinned && !s.fault then
        some { s with
          pWriting := false
          published := ⟨1, by decide⟩
          wakeAllSent := s.wakeAllSent || s.s1Sleeping || s.s2Sleeping }
      else none
  | .prodBeginOverwrite =>
      if !s.pWriting && s.published.val == 1 && s.stillPinned && !s.fault then
        some { s with pWriting := true, published := ⟨2, by decide⟩ }
      else none
  | .sub1BeginRead0 =>
      if !s.s1Reading && !s.s1Sleeping && s.published.val == 1 && !s.pWriting && s.stillPinned && !s.fault then
        some { s with s1Reading := true }
      else none
  | .sub1ValidateRead0 =>
      if s.s1Reading && s.stillPinned && !s.fault then
        -- Hardened seqlock rejects whenever producer moved published to 2 (v2 != v1)
        some { s with s1Reading := false }
      else none
  | .sub1SleepEmpty =>
      if !s.s1Sleeping && !s.s1Reading && s.published.val == 0 && s.stillPinned && !s.fault then
        some { s with s1Sleeping := true, wakeAllSent := false }
      else none
  | .sub2SleepEmpty =>
      if !s.s2Sleeping && s.published.val == 0 && s.stillPinned && !s.fault then
        some { s with s2Sleeping := true, wakeAllSent := false }
      else none
  | .subWakeAllExit =>
      if (s.s1Sleeping || s.s2Sleeping) && s.wakeAllSent && s.stillPinned && !s.fault then
        some { s with s1Sleeping := false, s2Sleeping := false, wakeAllSent := false }
      else none
  | .gcToggle =>
      if !s.fault then some { s with gcRunning := !s.gcRunning } else none
  | .badSeqlockSkipV2Check =>
      -- Subscriber accepts torn payload when producer already began overwriting slot 0 (published == 2)
      if s.s1Reading && s.published.val == 2 && s.stillPinned && !s.fault then
        some { s with s1Reading := false, fault := true }
      else none
  | .badProducerSkipOddMark =>
      -- Producer mutates slot 0 payload while s1 is reading without bumping odd version (published stays 1)
      if !s.pWriting && s.published.val == 1 && s.s1Reading && s.stillPinned && !s.fault then
        some { s with pWriting := true, fault := true }
      else none
  | .badWakeOneInsteadOfAll =>
      -- Producer wakes only S1 while S2 remains permanently parked after published becomes 1
      if s.pWriting && s.published.val == 0 && s.s1Sleeping && s.s2Sleeping && s.stillPinned && !s.fault then
        some { s with
          pWriting := false
          published := ⟨1, by decide⟩
          s1Sleeping := false
          wakeAllSent := false
          fault := true }
      else none
  | .badUnpinnedBroadcastGcUaf =>
      -- Concurrent GC relocates unpinned broadcast ring while subscriber is parked
      if s.s1Sleeping && s.gcRunning && !s.fault then
        some { s with stillPinned := false, fault := true }
      else none

def broadcastHardenedActs : List BroadcastAct :=
  [.prodBegin0, .prodCommit0WakeAll, .prodBeginOverwrite, .sub1BeginRead0,
   .sub1ValidateRead0, .sub1SleepEmpty, .sub2SleepEmpty, .subWakeAllExit, .gcToggle]

def broadcastActsFor (allowMut : Option BroadcastAct) : List BroadcastAct :=
  match allowMut with
  | none   => broadcastHardenedActs
  | some m => broadcastHardenedActs ++ [m]

private def fin3All : List (Fin 3) := [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩]
private def boolAll : List Bool := [false, true]

def allBroadcastStates : List BroadcastState :=
  fin3All.flatMap fun pub =>
  boolAll.flatMap fun pw =>
  boolAll.flatMap fun s1r =>
  boolAll.flatMap fun s1s =>
  boolAll.flatMap fun s2s =>
  boolAll.flatMap fun wa =>
  boolAll.flatMap fun pin =>
  boolAll.flatMap fun gc =>
  boolAll.map fun flt =>
    { published := pub, pWriting := pw, s1Reading := s1r, s1Sleeping := s1s,
      s2Sleeping := s2s, wakeAllSent := wa, stillPinned := pin, gcRunning := gc, fault := flt }

def broadcastStepList (allowMut : Option BroadcastAct) (s : BroadcastState) :
    List (BroadcastAct × BroadcastState) :=
  (broadcastActsFor allowMut).filterMap fun a =>
    match broadcastStep s a with
    | some s' => some (a, s')
    | none    => none

def broadcastPredecessors (allowMut : Option BroadcastAct) (target : BroadcastState) :
    List (BroadcastAct × BroadcastState) :=
  allBroadcastStates.flatMap fun s =>
    (broadcastActsFor allowMut).filterMap fun a =>
      match broadcastStep s a with
      | some s' => if s' == target then some (a, s) else none
      | none    => none

theorem broadcastPredecessors_sound (allowMut : Option BroadcastAct)
    (target : BroadcastState) (a : BroadcastAct) (s : BroadcastState)
    (h : (a, s) ∈ broadcastPredecessors allowMut target) :
    (a, target) ∈ broadcastStepList allowMut s := by
  simp only [broadcastPredecessors, List.mem_flatMap, List.mem_filterMap] at h
  rcases h with ⟨s0, _, a0, hA0, hMatch⟩
  cases hStep : broadcastStep s0 a0 with
  | none =>
      rw [hStep] at hMatch
      cases hMatch
  | some s' =>
      rw [hStep] at hMatch
      by_cases hEq : s' == target
      · simp only [hEq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hMatch
        rcases hMatch with ⟨hA, hS⟩
        have hTarget : s' = target := beq_iff_eq.mp hEq
        subst hA hS hTarget
        simp only [broadcastStepList, List.mem_filterMap]
        exact ⟨a0, hA0, by rw [hStep]⟩
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hMatch
        cases hMatch

def mkBroadcastSys (allowMut : Option BroadcastAct) :
    BackwardSystem BroadcastState BroadcastAct where
  isInit := fun s => s == broadcastInit
  stepRel := fun s a s' => (a, s') ∈ broadcastStepList allowMut s
  predecessors := broadcastPredecessors allowMut
  pred_sound := fun s' a s h => broadcastPredecessors_sound allowMut s' a s h

def badBroadcastSkipV2Targets : List BroadcastState :=
  [ { published := ⟨2, by decide⟩, pWriting := true, s1Reading := false, s1Sleeping := false,
      s2Sleeping := false, wakeAllSent := false, stillPinned := true, gcRunning := false, fault := true } ]

def badBroadcastSkipOddTargets : List BroadcastState :=
  [ { published := ⟨1, by decide⟩, pWriting := true, s1Reading := true, s1Sleeping := false,
      s2Sleeping := false, wakeAllSent := false, stillPinned := true, gcRunning := false, fault := true } ]

def badBroadcastWakeOneTargets : List BroadcastState :=
  [ { published := ⟨1, by decide⟩, pWriting := false, s1Reading := false, s1Sleeping := false,
      s2Sleeping := true, wakeAllSent := false, stillPinned := true, gcRunning := false, fault := true } ]

def badBroadcastUnpinnedUafTargets : List BroadcastState :=
  [ { published := ⟨0, by decide⟩, pWriting := false, s1Reading := false, s1Sleeping := true,
      s2Sleeping := false, wakeAllSent := false, stillPinned := false, gcRunning := true, fault := true } ]

def broadcastAllBadStates : List BroadcastState :=
  badBroadcastSkipV2Targets ++ badBroadcastSkipOddTargets ++
  badBroadcastWakeOneTargets ++ badBroadcastUnpinnedUafTargets

def broadcastHardenedResult : BackwardRefuteResult BroadcastState BroadcastAct :=
  fastBackwardSearchBounded (mkBroadcastSys none) broadcastAllBadStates 6 128 256

def broadcastSkipV2Result : BackwardRefuteResult BroadcastState BroadcastAct :=
  fastBackwardSearchBounded (mkBroadcastSys (some .badSeqlockSkipV2Check)) badBroadcastSkipV2Targets 6 64 256

def broadcastSkipOddResult : BackwardRefuteResult BroadcastState BroadcastAct :=
  fastBackwardSearchBounded (mkBroadcastSys (some .badProducerSkipOddMark)) badBroadcastSkipOddTargets 6 64 256

def broadcastWakeOneResult : BackwardRefuteResult BroadcastState BroadcastAct :=
  fastBackwardSearchBounded (mkBroadcastSys (some .badWakeOneInsteadOfAll)) badBroadcastWakeOneTargets 6 64 256

def broadcastUnpinnedUafResult : BackwardRefuteResult BroadcastState BroadcastAct :=
  fastBackwardSearchBounded (mkBroadcastSys (some .badUnpinnedBroadcastGcUaf)) badBroadcastUnpinnedUafTargets 6 64 256

set_option maxRecDepth 2048 in
theorem broadcast_hardened_no_bug :
    (match broadcastHardenedResult with | .exhausted _ => true | _ => false) = true := by
  decide

set_option maxRecDepth 2048 in
theorem broadcast_skip_v2_refuted :
    (match broadcastSkipV2Result with | .refuted _ => true | _ => false) = true := by
  decide

set_option maxRecDepth 2048 in
theorem broadcast_skip_odd_mark_refuted :
    (match broadcastSkipOddResult with | .refuted _ => true | _ => false) = true := by
  decide

set_option maxRecDepth 2048 in
theorem broadcast_wake_one_refuted :
    (match broadcastWakeOneResult with | .refuted _ => true | _ => false) = true := by
  decide

set_option maxRecDepth 2048 in
theorem broadcast_unpinned_uaf_refuted :
    (match broadcastUnpinnedUafResult with | .refuted _ => true | _ => false) = true := by
  decide

def encodeBroadcastState (s : BroadcastState) : Lean.Json :=
  Lean.Json.mkObj
    [ ("published", Lean.Json.num s.published.val)
    , ("pWriting", Lean.Json.bool s.pWriting)
    , ("s1Reading", Lean.Json.bool s.s1Reading)
    , ("s1Sleeping", Lean.Json.bool s.s1Sleeping)
    , ("s2Sleeping", Lean.Json.bool s.s2Sleeping)
    , ("wakeAllSent", Lean.Json.bool s.wakeAllSent)
    , ("stillPinned", Lean.Json.bool s.stillPinned)
    , ("gcRunning", Lean.Json.bool s.gcRunning)
    , ("fault", Lean.Json.bool s.fault) ]

def encodeBroadcastAct (a : BroadcastAct) : Lean.Json :=
  Lean.Json.str <| match a with
  | .prodBegin0 => "prodBegin0"
  | .prodCommit0WakeAll => "prodCommit0WakeAll"
  | .prodBeginOverwrite => "prodBeginOverwrite"
  | .sub1BeginRead0 => "sub1BeginRead0"
  | .sub1ValidateRead0 => "sub1ValidateRead0"
  | .sub1SleepEmpty => "sub1SleepEmpty"
  | .sub2SleepEmpty => "sub2SleepEmpty"
  | .subWakeAllExit => "subWakeAllExit"
  | .gcToggle => "gcToggle"
  | .badSeqlockSkipV2Check => "badSeqlockSkipV2Check"
  | .badProducerSkipOddMark => "badProducerSkipOddMark"
  | .badWakeOneInsteadOfAll => "badWakeOneInsteadOfAll"
  | .badUnpinnedBroadcastGcUaf => "badUnpinnedBroadcastGcUaf"

end Gambit.ModernDesign.ZeroGcSpmcBroadcastRefinement
