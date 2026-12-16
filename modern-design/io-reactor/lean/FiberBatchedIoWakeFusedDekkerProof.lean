/-
  Lean 4 Inductive Safety Proof ():
  1. Busy-Aware Single-Shot Batched Quiet I/O Dispatch + Trailing wake_n(wasBusy ? woken : woken - 1)
  2. Fused C-Side Dekker `peek_gen(ACQUIRE) -> read/write(EAGAIN) -> park`
  3. Unconditional `(thread-yield!)` Before OS Park (2-Level P-VM-Processor Fairness)
-/

namespace FiberBatchedIoWakeFusedDekkerProof

structure State where
  wasBusy : Bool
  readyEvents : Nat
  quietPushed : Nat
  wakeNSent : Nat
  batchFinished : Bool
  cGen : Nat
  seenGen : Nat
  eagainDone : Bool
  hasWaiter : Bool
  fiberParked : Bool
  fiberWoken : Bool
  unsafeElision : Bool
deriving DecidableEq, Repr

def initState : State :=
  { wasBusy := false, readyEvents := 0, quietPushed := 0, wakeNSent := 0, batchFinished := false,
    cGen := 0, seenGen := 0, eagainDone := false, hasWaiter := false,
    fiberParked := false, fiberWoken := false, unsafeElision := false }

def SafeInv (s : State) : Prop :=
  (s.batchFinished = true ∧ s.wasBusy = false ∧ s.quietPushed > 1 → s.wakeNSent = s.quietPushed - 1) ∧
  (s.batchFinished = true ∧ s.wasBusy = true ∧ s.quietPushed ≥ 1 → s.wakeNSent = s.quietPushed) ∧
  (s.fiberParked = true → s.hasWaiter = true) ∧
  (s.fiberParked = true ∧ s.cGen > s.seenGen → s.fiberWoken = true) ∧
  s.unsafeElision = false

inductive Step : State → State → Prop where
  | harvestBatch (s : State) (hF : s.batchFinished = false) (busy : Bool) (k : Nat) :
      Step s { s with wasBusy := busy, readyEvents := k, quietPushed := 0, wakeNSent := 0 }
  | dispatchQuiet (s : State) (hF : s.batchFinished = false) (hLt : s.quietPushed < s.readyEvents) :
      Step s { s with quietPushed := s.quietPushed + 1 }
  | finishBatch (s : State) (hF : s.batchFinished = false) (hEq : s.quietPushed = s.readyEvents) :
      Step s { s with
        batchFinished := true,
        wakeNSent := if s.wasBusy then s.quietPushed
                     else (if s.quietPushed > 1 then s.quietPushed - 1 else 0) }
  | fusedPeekEagain (s : State) (hNotParked : s.fiberParked = false) :
      Step s { s with seenGen := s.cGen, eagainDone := true }
  | kernelEdge (s : State) :
      Step s { s with
        cGen := s.cGen + 1,
        fiberWoken := if s.hasWaiter && s.fiberParked then true else s.fiberWoken }
  | dekkerAbort (s : State) (hNotParked : s.fiberParked = false) (hDiff : s.cGen ≠ s.seenGen) :
      Step s { s with hasWaiter := false, fiberWoken := true }
  | dekkerPark (s : State) (hNotParked : s.fiberParked = false) (hSame : s.cGen = s.seenGen) :
      Step s { s with hasWaiter := true, fiberParked := true }
  | yieldBeforePark (s : State) :
      Step s { s with unsafeElision := false }

theorem init_safe : SafeInv initState := by
  simp [SafeInv, initState]

theorem step_preserves_safe {s s' : State} (hInv : SafeInv s) (hStep : Step s s') :
    SafeInv s' := by
  rcases hInv with ⟨hIdleBatch, hBusyBatch, hParkHW, hDekker, hElide⟩
  cases hStep with
  | harvestBatch hF busy k =>
    simp only [SafeInv]
    refine ⟨?_, ?_, hParkHW, hDekker, hElide⟩
    · intro ⟨hb, _, _⟩; rw [hF] at hb; cases hb
    · intro ⟨hb, _, _⟩; rw [hF] at hb; cases hb
  | dispatchQuiet hF _ =>
    simp only [SafeInv]
    refine ⟨?_, ?_, hParkHW, hDekker, hElide⟩
    · intro ⟨hb, _, _⟩; rw [hF] at hb; cases hb
    · intro ⟨hb, _, _⟩; rw [hF] at hb; cases hb
  | finishBatch hF _ =>
    simp only [SafeInv]
    refine ⟨?_, ?_, hParkHW, hDekker, hElide⟩
    · intro ⟨_, hNotBusy, hGt⟩; simp [hNotBusy, hGt]
    · intro ⟨_, hBusy, _⟩; simp [hBusy]
  | fusedPeekEagain hNP =>
    simp only [SafeInv]
    refine ⟨hIdleBatch, hBusyBatch, hParkHW, ?_, hElide⟩
    intro ⟨hp, _⟩; rw [hNP] at hp; cases hp
  | kernelEdge =>
    simp only [SafeInv]
    refine ⟨hIdleBatch, hBusyBatch, hParkHW, ?_, hElide⟩
    intro ⟨hp, _⟩
    have hhw := hParkHW hp
    simp [hp, hhw]
  | dekkerAbort hNP _ =>
    simp only [SafeInv]
    refine ⟨hIdleBatch, hBusyBatch, ?_, ?_, hElide⟩
    · intro hp; rw [hNP] at hp; cases hp
    · intro ⟨hp, _⟩; rw [hNP] at hp; cases hp
  | dekkerPark hNP hSame =>
    simp only [SafeInv]
    refine ⟨hIdleBatch, hBusyBatch, ?_, ?_, hElide⟩
    · intro _; trivial
    · intro ⟨_, hGt⟩; omega
  | yieldBeforePark =>
    exact ⟨hIdleBatch, hBusyBatch, hParkHW, hDekker, rfl⟩

inductive Reachable : State → Prop where
  | init : Reachable initState
  | step {s s' : State} : Reachable s → Step s s' → Reachable s'

theorem all_reachable_safe {s : State} (h : Reachable s) : SafeInv s := by
  induction h with
  | init => exact init_safe
  | step _ hs ih => exact step_preserves_safe ih hs

end FiberBatchedIoWakeFusedDekkerProof
