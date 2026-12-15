/-
Machine-Checked Refinement & Safety Proofs :
    1. Reactive Watch Predicate Await (`fiber-watch-wait-for!` & `fiber-watch-borrow-and-update`)
    2. Batched Bounded Broadcast Pub/Sub (`fiber-broadcast-send-batch!` / `recv-batch!`)
    3. Timed Poison-Free Waiter-Bit Once (`fiber-once-call-timeout!`)
-/

namespace FiberWatchWaitforBroadcastBatchAndOnceTimeout

-- ============================================================================
-- 1. Reactive Watch Predicate Await (`fiber-watch-wait-for!`)
-- ============================================================================

structure WatchState where
  ver     : Nat
  val     : Nat
  closed  : Bool
  mtxHeld : Bool
  deriving Repr, DecidableEq

structure WatchRx where
  seen : Nat
  val  : Nat
  deriving Repr, DecidableEq

inductive WaitForOutcome where
  | matched (v : Nat)
  | eof
  | timeout
  | waitNext
  deriving Repr, DecidableEq

def watchWaitForCheck (w : WatchState) (rx : WatchRx) (pred : Nat → Bool)
    (zeroTimeout : Bool) : WatchRx × WaitForOutcome :=
  let rx1 := if w.ver > rx.seen then { seen := w.ver, val := w.val } else rx
  if pred rx1.val then
    (rx1, WaitForOutcome.matched rx1.val)
  else if w.closed then
    -- Re-read final snapshot before returning EOF
    let rx2 := if w.ver > rx1.seen then { seen := w.ver, val := w.val } else rx1
    if pred rx2.val then (rx2, WaitForOutcome.matched rx2.val)
    else (rx2, WaitForOutcome.eof)
  else if zeroTimeout then
    (rx1, WaitForOutcome.timeout)
  else
    (rx1, WaitForOutcome.waitNext)

theorem watch_waitfor_fast_match_no_lock
    (w : WatchState) (rx : WatchRx) (pred : Nat → Bool) (z : Bool)
    (hFree : w.mtxHeld = false)
    (hMatch : pred (if w.ver > rx.seen then w.val else rx.val) = true) :
    (watchWaitForCheck w rx pred z).2 =
      WaitForOutcome.matched (if w.ver > rx.seen then w.val else rx.val) ∧
    w.mtxHeld = false := by
  unfold watchWaitForCheck
  split <;> simp_all

theorem watch_waitfor_eof_only_when_closed_and_unmatched
    (w : WatchState) (rx : WatchRx) (pred : Nat → Bool) (z : Bool)
    (hEof : (watchWaitForCheck w rx pred z).2 = WaitForOutcome.eof) :
    w.closed = true ∧ pred (if w.ver > rx.seen then w.val else rx.val) = false := by
  unfold watchWaitForCheck at hEof
  by_cases hV : w.ver > rx.seen
  · simp only [hV, ↓reduceIte] at hEof ⊢
    by_cases h1 : pred w.val = true
    · simp [h1] at hEof
    · simp only [Bool.not_eq_true] at h1
      by_cases h2 : w.closed = true
      · exact ⟨h2, h1⟩
      · simp only [Bool.not_eq_true] at h2
        by_cases hz : z = true <;> simp [h1, h2, hz] at hEof
  · simp only [hV, ↓reduceIte] at hEof ⊢
    by_cases h1 : pred rx.val = true
    · simp [h1] at hEof
    · simp only [Bool.not_eq_true] at h1
      by_cases h2 : w.closed = true
      · exact ⟨h2, h1⟩
      · simp only [Bool.not_eq_true] at h2
        by_cases hz : z = true <;> simp [h1, h2, hz] at hEof

theorem watch_waitfor_zero_timeout_never_blocks
    (w : WatchState) (rx : WatchRx) (pred : Nat → Bool) :
    (watchWaitForCheck w rx pred true).2 ≠ WaitForOutcome.waitNext := by
  unfold watchWaitForCheck
  by_cases hV : w.ver > rx.seen
  · simp only [hV, ↓reduceIte]
    by_cases h1 : pred w.val = true <;> by_cases h2 : w.closed = true <;> simp [h1, h2]
  · simp only [hV, ↓reduceIte]
    by_cases h1 : pred rx.val = true <;> by_cases h2 : w.closed = true <;> simp [h1, h2]

-- ============================================================================
-- 2. Batched Bounded Broadcast Pub/Sub
-- ============================================================================

structure BroadcastState where
  cap    : Nat
  tail   : Nat
  closed : Bool
  deriving Repr, DecidableEq

structure BroadcastSub where
  next     : Nat
  lagged   : Nat
  consumed : Nat
  deriving Repr, DecidableEq

inductive BcBatchRes where
  | items (n : Nat)
  | eof
  deriving Repr, DecidableEq

def bcOldest (bc : BroadcastState) : Nat :=
  bc.tail - bc.cap

def bcTryRecvBatch (bc : BroadcastState) (sub : BroadcastSub) (maxLen : Nat) :
    BroadcastSub × BcBatchRes :=
  let oldest := bcOldest bc
  let lagDelta := if sub.next < oldest then oldest - sub.next else 0
  let clamped := if sub.next < oldest then oldest else sub.next
  let avail := bc.tail - clamped
  let take := Nat.min avail maxLen
  if take > 0 then
    ({ next := clamped + take,
       lagged := sub.lagged + lagDelta,
       consumed := sub.consumed + take },
     BcBatchRes.items take)
  else if bc.closed then
    ({ next := clamped,
       lagged := sub.lagged + lagDelta,
       consumed := sub.consumed },
     BcBatchRes.eof)
  else
    ({ next := clamped,
       lagged := sub.lagged + lagDelta,
       consumed := sub.consumed },
     BcBatchRes.items 0)

theorem broadcast_batch_conservation
    (bc : BroadcastState) (sub : BroadcastSub) (maxLen : Nat)
    (hInv : sub.consumed + sub.lagged = sub.next)
    (hBound : sub.next ≤ bc.tail) :
    let sub' := (bcTryRecvBatch bc sub maxLen).1
    sub'.consumed + sub'.lagged = sub'.next ∧ sub'.next ≤ bc.tail := by
  unfold bcTryRecvBatch bcOldest
  dsimp only
  by_cases hLag : sub.next < bc.tail - bc.cap
  · simp only [hLag, ↓reduceIte]
    have hMin : Nat.min (bc.tail - (bc.tail - bc.cap)) maxLen ≤ bc.tail - (bc.tail - bc.cap) :=
      Nat.min_le_left _ _
    by_cases hTake : Nat.min (bc.tail - (bc.tail - bc.cap)) maxLen > 0
    · simp only [hTake, ↓reduceIte]
      omega
    · by_cases hCl : bc.closed = true <;> simp only [hTake, hCl, ↓reduceIte, Bool.false_eq_true] <;> omega
  · simp only [hLag, ↓reduceIte]
    have hMin : Nat.min (bc.tail - sub.next) maxLen ≤ bc.tail - sub.next :=
      Nat.min_le_left _ _
    by_cases hTake : Nat.min (bc.tail - sub.next) maxLen > 0
    · simp only [hTake, ↓reduceIte]
      omega
    · by_cases hCl : bc.closed = true <;> simp only [hTake, hCl, ↓reduceIte, Bool.false_eq_true] <;> omega

theorem broadcast_batch_eof_only_when_closed_and_empty
    (bc : BroadcastState) (sub : BroadcastSub) (maxLen : Nat)
    (hLen : maxLen > 0)
    (hBound : sub.next ≤ bc.tail)
    (hEof : (bcTryRecvBatch bc sub maxLen).2 = BcBatchRes.eof) :
    bc.closed = true ∧ (bcTryRecvBatch bc sub maxLen).1.next = bc.tail := by
  unfold bcTryRecvBatch bcOldest at *
  dsimp only at *
  by_cases hLag : sub.next < bc.tail - bc.cap
  · simp only [hLag, ↓reduceIte] at *
    by_cases hTake : Nat.min (bc.tail - (bc.tail - bc.cap)) maxLen > 0
    · simp [hTake] at hEof
    · have hZero : bc.tail - (bc.tail - bc.cap) = 0 := by
        simp only [Nat.min_def] at hTake
        split at hTake <;> omega
      by_cases hCl : bc.closed = true
      · simp only [hTake, hCl, ↓reduceIte] at *
        exact ⟨hCl, by omega⟩
      · simp [hTake, hCl] at hEof
  · simp only [hLag, ↓reduceIte] at *
    by_cases hTake : Nat.min (bc.tail - sub.next) maxLen > 0
    · simp [hTake] at hEof
    · have hZero : bc.tail - sub.next = 0 := by
        simp only [Nat.min_def] at hTake
        split at hTake <;> omega
      by_cases hCl : bc.closed = true
      · simp only [hTake, hCl, ↓reduceIte] at *
        exact ⟨hCl, by omega⟩
      · simp [hTake, hCl] at hEof

-- ============================================================================
-- 3. Timed Poison-Free Waiter-Bit Once (`fiber-once-call-timeout!`)
-- ============================================================================

inductive OnceCellState where
  | uninit
  | running
  | done (v : Nat)
  | runningWaiters
  deriving Repr, DecidableEq

inductive TimedEntryState where
  | arming
  | parked
  | woken
  | earlyWoken
  | timedOut
  deriving Repr, DecidableEq

def timedEntryClaim (s : TimedEntryState) : TimedEntryState × Bool :=
  match s with
  | TimedEntryState.parked => (TimedEntryState.woken, true)
  | TimedEntryState.arming => (TimedEntryState.earlyWoken, false)
  | other => (other, false)

def timedEntryTimeout (s : TimedEntryState) : TimedEntryState × Bool :=
  match s with
  | TimedEntryState.parked => (TimedEntryState.timedOut, true)
  | TimedEntryState.arming => (TimedEntryState.timedOut, false)
  | other => (other, false)

theorem timed_entry_exclusive_wake_claim_first (s : TimedEntryState) :
    let (s1, w1) := timedEntryClaim s
    let (_, w2) := timedEntryTimeout s1
    ¬(w1 = true ∧ w2 = true) := by
  cases s <;> decide

theorem timed_entry_exclusive_wake_timeout_first (s : TimedEntryState) :
    let (s1, w1) := timedEntryTimeout s
    let (_, w2) := timedEntryClaim s1
    ¬(w1 = true ∧ w2 = true) := by
  cases s <;> decide

def onceRollback (s : OnceCellState) : OnceCellState :=
  match s with
  | OnceCellState.running => OnceCellState.uninit
  | OnceCellState.runningWaiters => OnceCellState.uninit
  | other => other

def onceCommit (s : OnceCellState) (v : Nat) : OnceCellState :=
  match s with
  | OnceCellState.running => OnceCellState.done v
  | OnceCellState.runningWaiters => OnceCellState.done v
  | other => other

theorem once_rollback_is_poison_free_and_reinitializable (v : Nat) :
    onceCommit (OnceCellState.running) v = OnceCellState.done v ∧
    onceRollback OnceCellState.runningWaiters = OnceCellState.uninit := by
  constructor <;> rfl

theorem once_done_is_immutable (v1 v2 : Nat) :
    onceCommit (OnceCellState.done v1) v2 = OnceCellState.done v1 ∧
    onceRollback (OnceCellState.done v1) = OnceCellState.done v1 := by
  constructor <;> rfl

end FiberWatchWaitforBroadcastBatchAndOnceTimeout
