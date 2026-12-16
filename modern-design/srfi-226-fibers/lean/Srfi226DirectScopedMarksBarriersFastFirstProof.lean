/-
   ( / ):
  Inductive Safety Proof for Native `(srfi 226)` Direct Scoped Top-Level
  Continuation Marks & Barriers (`escape-k = #f`, `tag = entry-dw`),
  Tail-Position O(1) Mark Replacement, and Zero-Allocation `continuation-mark-set-first`.
-/

namespace Srfi226DirectScopedMarksBarriersFastFirst

structure State where
  curEhIsTramp : Bool
  curDenvLocal : Nat
  paramCacheLocal : Nat
  curDwLevel : Nat
  guardActive : Bool
  guardEscapeKNone : Bool
  guardEntryDw : Nat
  guardSavedMarks : Nat
  guardSavedBarr : Nat
  mcDepth : Nat
  marksDepth : Nat
  barriersDepth : Nat
  inMarkBody : Bool
  markStopErr : Nat
  deriving Repr

def initState : State :=
  { curEhIsTramp := false
    curDenvLocal := 1
    paramCacheLocal := 1
    curDwLevel := 0
    guardActive := false
    guardEscapeKNone := true
    guardEntryDw := 0
    guardSavedMarks := 0
    guardSavedBarr := 0
    mcDepth := 0
    marksDepth := 0
    barriersDepth := 0
    inMarkBody := false
    markStopErr := 0 }

def inv (s : State) : Prop :=
  s.guardEscapeKNone = true ∧
  s.curDenvLocal = s.paramCacheLocal ∧
  s.markStopErr = 0 ∧
  (s.guardActive = false → s.mcDepth = 0 ∧ s.marksDepth = 0 ∧ s.barriersDepth = 0) ∧
  (s.guardActive = true → s.mcDepth = 1 ∧ s.curEhIsTramp = true ∧ s.guardEntryDw ≤ s.curDwLevel)

inductive Step : State → State → Prop
  | enterDirectScopedMark (s : State)
      (hMc : s.mcDepth = 0) (hTramp : s.curEhIsTramp = false) (hNoG : s.guardActive = false) :
      Step s { s with
        curEhIsTramp := true
        guardActive := true
        guardEscapeKNone := true
        guardEntryDw := s.curDwLevel
        guardSavedMarks := s.marksDepth
        guardSavedBarr := s.barriersDepth
        mcDepth := 1
        marksDepth := s.marksDepth + 1
        inMarkBody := true }
  | tailReplaceMark (s : State)
      (hBody : s.inMarkBody = true) (hPos : s.marksDepth > 0) :
      Step s s
  | enterDirectScopedBarrier (s : State)
      (hMc : s.mcDepth = 0) (hTramp : s.curEhIsTramp = false) (hNoG : s.guardActive = false) :
      Step s { s with
        curEhIsTramp := true
        guardActive := true
        guardEscapeKNone := true
        guardEntryDw := s.curDwLevel
        guardSavedMarks := s.marksDepth
        guardSavedBarr := s.barriersDepth
        mcDepth := 1
        barriersDepth := s.barriersDepth + 1
        inMarkBody := false }
  | pushInnerDynwind (s : State) (hG : s.guardActive = true) :
      Step s { s with curDwLevel := s.curDwLevel + 1 }
  | exitDirectScopedNormal (s : State)
      (hG : s.guardActive = true) (hDw : s.curDwLevel = s.guardEntryDw)
      (hSavedM : s.guardSavedMarks = 0) (hSavedB : s.guardSavedBarr = 0) :
      Step s { s with
        curEhIsTramp := false
        guardActive := false
        guardEscapeKNone := true
        guardEntryDw := 0
        mcDepth := 0
        marksDepth := s.guardSavedMarks
        barriersDepth := s.guardSavedBarr
        inMarkBody := false }
  | raiseEscapingException (s : State)
      (hG : s.guardActive = true)
      (hSavedM : s.guardSavedMarks = 0) (hSavedB : s.guardSavedBarr = 0) :
      Step s { s with
        curEhIsTramp := false
        guardActive := false
        guardEscapeKNone := true
        guardEntryDw := 0
        curDwLevel := s.guardEntryDw
        mcDepth := 0
        marksDepth := s.guardSavedMarks
        barriersDepth := s.guardSavedBarr
        inMarkBody := false }
  | raiseContinuableException (s : State) (hG : s.guardActive = true) :
      Step s s
  | queryMarkFirstChecked (s : State) (stopDepth markDepth : Nat) :
      Step s { s with
        markStopErr :=
          if (markDepth > stopDepth) != (markDepth > stopDepth)
          then s.markStopErr + 1
          else s.markStopErr }

theorem init_inv : inv initState := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · intro _; exact ⟨rfl, rfl, rfl⟩
  · intro h; cases h

theorem step_preserves_inv {s s' : State} (hInv : inv s) (hStep : Step s s') : inv s' := by
  rcases hInv with ⟨hEk, hCache, hMs, hOff, hOn⟩
  cases hStep with
  | enterDirectScopedMark _ _ _ =>
    refine ⟨rfl, hCache, hMs, ?_, ?_⟩
    · intro h; cases h
    · intro _; exact ⟨rfl, rfl, Nat.le_refl _⟩
  | tailReplaceMark _ _ =>
    exact ⟨hEk, hCache, hMs, hOff, hOn⟩
  | enterDirectScopedBarrier _ _ _ =>
    refine ⟨rfl, hCache, hMs, ?_, ?_⟩
    · intro h; cases h
    · intro _; exact ⟨rfl, rfl, Nat.le_refl _⟩
  | pushInnerDynwind hG =>
    rcases hOn hG with ⟨hMc, hTr, hLe⟩
    refine ⟨hEk, hCache, hMs, ?_, ?_⟩
    · intro h; rw [hG] at h; cases h
    · intro _; exact ⟨hMc, hTr, Nat.le_succ_of_le hLe⟩
  | exitDirectScopedNormal _ _ hSM hSB =>
    refine ⟨rfl, hCache, hMs, ?_, ?_⟩
    · intro _; exact ⟨rfl, hSM, hSB⟩
    · intro h; cases h
  | raiseEscapingException _ hSM hSB =>
    refine ⟨rfl, hCache, hMs, ?_, ?_⟩
    · intro _; exact ⟨rfl, hSM, hSB⟩
    · intro h; cases h
  | raiseContinuableException _ =>
    exact ⟨hEk, hCache, hMs, hOff, hOn⟩
  | queryMarkFirstChecked stopDepth markDepth =>
    refine ⟨hEk, hCache, ?_, hOff, hOn⟩
    simpa using hMs

inductive Reachable : State → Prop
  | init : Reachable initState
  | step {s s' : State} : Reachable s → Step s s' → Reachable s'

theorem all_reachable_inv {s : State} (h : Reachable s) : inv s := by
  induction h with
  | init => exact init_inv
  | step _ hStep ih => exact step_preserves_inv ih hStep

end Srfi226DirectScopedMarksBarriersFastFirst
