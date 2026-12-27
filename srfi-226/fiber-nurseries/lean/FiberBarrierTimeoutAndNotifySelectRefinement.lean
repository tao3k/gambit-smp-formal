/-
Machine-Checked Refinement & Safety Proofs :
    1. Generation-Safe Timed Reusable Barrier (`fiber-barrier-wait-timeout!`)
    2. Cancel-Safe Native `fiber-notify` in `fiber-select` (12/12 Unified Endpoints)
-/

namespace FiberBarrierTimeoutAndNotifySelect

-- ============================================================================
-- 1. Generation-Safe Timed Reusable Barrier
-- ============================================================================

structure BarrierState where
  parties    : Nat
  gen        : Nat
  remaining  : Nat
  waitQ      : Nat
  timedLive  : Nat
  timedDead  : Nat
  deriving Repr, DecidableEq

def barrierConserved (b : BarrierState) : Prop :=
  b.parties ≥ 1 ∧ b.remaining ≥ 1 ∧ b.remaining + b.waitQ + b.timedLive + b.timedDead = b.parties

/-- Purging dead (est == 4) timed entries under `bar.lock` refunds `remaining`
    by `timedDead` and zeroes `timedDead`, strictly preserving conservation. -/
def barrierPurgeDead (b : BarrierState) : BarrierState :=
  { b with remaining := b.remaining + b.timedDead, timedDead := 0 }

theorem barrier_purge_preserves_conservation (b : BarrierState)
    (h : barrierConserved b) :
    barrierConserved (barrierPurgeDead b) := by
  unfold barrierConserved barrierPurgeDead at *
  dsimp only
  exact ⟨h.1, by omega, by omega⟩

/-- An arriving fiber after purging dead entries either completes the
    generation (when `effRem == 1`) with exact participant count `= parties`,
    or decrements `effRem` and parks. -/
def barrierArrive (b : BarrierState) : BarrierState × Nat :=
  let b1 := barrierPurgeDead b
  if b1.remaining = 1 then
    ({ parties := b1.parties,
       gen := b1.gen + 1,
       remaining := b1.parties,
       waitQ := 0,
       timedLive := 0,
       timedDead := 0 },
     1 + b1.waitQ + b1.timedLive)
  else
    ({ b1 with remaining := b1.remaining - 1, waitQ := b1.waitQ + 1 }, 0)

theorem barrier_arrive_exact_participants_and_conservation
    (b : BarrierState) (h : barrierConserved b) :
    let (b', participants) := barrierArrive b
    barrierConserved b' ∧
    (b'.gen = b.gen + 1 → participants = b.parties) ∧
    (b'.gen = b.gen → participants = 0) := by
  unfold barrierArrive barrierPurgeDead barrierConserved at *
  dsimp only
  by_cases h1 : b.remaining + b.timedDead = 1
  · simp only [h1, ↓reduceIte]
    refine ⟨⟨by omega, by omega, by omega⟩, ?_, ?_⟩
    · intro _; omega
    · intro hEq; omega
  · simp only [h1, ↓reduceIte]
    refine ⟨⟨by omega, by omega, by omega⟩, ?_, ?_⟩
    · intro hEq; omega
    · intro _; trivial

/-- Post-timeout cleanup unlinks a dead entry iff it is still linked (`timedDead ≥ 1`),
    preventing double-refund when a leader/arriver already purged it. -/
def barrierTimeoutUnlink (b : BarrierState) (stillLinked : Bool) : BarrierState :=
  if stillLinked ∧ b.timedDead ≥ 1 then
    { b with remaining := b.remaining + 1, timedDead := b.timedDead - 1 }
  else
    b

theorem barrier_timeout_unlink_no_double_refund
    (b : BarrierState) (linked : Bool) (h : barrierConserved b) :
    barrierConserved (barrierTimeoutUnlink b linked) := by
  unfold barrierTimeoutUnlink barrierConserved at *
  split
  · dsimp only
    exact ⟨h.1, by omega, by omega⟩
  · exact h

-- ============================================================================
-- 2. Cancel-Safe Native `fiber-notify` in `fiber-select`
-- ============================================================================

inductive NotifyState where
  | empty
  | notified
  | waiting
  deriving Repr, DecidableEq

structure NotifyModel where
  state    : NotifyState
  selReg   : Bool
  produced : Nat
  consumed : Nat
  deriving Repr, DecidableEq

def notifyConserved (m : NotifyModel) : Prop :=
  m.consumed ≤ m.produced ∧
  m.produced - m.consumed = (if m.state = NotifyState.notified then 1 else 0) ∧
  (m.selReg = true → m.state = NotifyState.waiting)

def notifyOneStep (m : NotifyModel) : NotifyModel :=
  match m.state with
  | NotifyState.empty =>
      { m with state := NotifyState.notified, selReg := false, produced := m.produced + 1 }
  | NotifyState.notified => m
  | NotifyState.waiting =>
      { m with state := NotifyState.notified, selReg := false, produced := m.produced + 1 }

def notifySelectCancel (m : NotifyModel) : NotifyModel :=
  match m.state with
  | NotifyState.waiting => { m with state := NotifyState.empty, selReg := false }
  | other => { m with state := other, selReg := false }

def notifyTryConsume (m : NotifyModel) : NotifyModel × Bool :=
  match m.state with
  | NotifyState.notified =>
      ({ m with state := NotifyState.empty, consumed := m.consumed + 1 }, true)
  | _ => (m, false)

theorem notify_one_preserves_conservation (m : NotifyModel) (h : notifyConserved m) :
    notifyConserved (notifyOneStep m) := by
  unfold notifyOneStep notifyConserved at *
  cases hs : m.state <;> simp [hs] at h ⊢
  · exact ⟨by omega, by omega⟩
  · exact h
  · exact ⟨by omega, by omega⟩

theorem notify_select_cancel_never_drops_permit (m : NotifyModel) (h : notifyConserved m) :
    notifyConserved (notifySelectCancel m) ∧
    (m.state = NotifyState.notified → (notifySelectCancel m).state = NotifyState.notified) := by
  unfold notifySelectCancel notifyConserved at *
  cases hs : m.state <;> simp [hs] at h ⊢
  · exact ⟨h.1, h.2.1⟩
  · exact ⟨h.1, h.2.1⟩
  · exact h

theorem notify_try_consume_preserves_conservation (m : NotifyModel) (h : notifyConserved m) :
    notifyConserved (notifyTryConsume m).1 := by
  unfold notifyTryConsume notifyConserved at *
  cases hs : m.state <;> simp [hs] at h ⊢
  · exact h
  · exact ⟨by omega, by omega, h.2.2⟩
  · exact h

end FiberBarrierTimeoutAndNotifySelect
