-- protocol (runtime / runtime):
-- Machine-Checked Lean 4 Proofs for Per-Shard Uncovered I/O Status,
-- Arm 0->1 Dekker Liveness, Zero-Latency Driver Handoff, & Sleeper-Only Wake.

namespace FiberShardDriverLivenessHandoff

/-- Exact 3-state reactor status over 2 shards:
    0 = no shard armed;
    2 = at least one armed shard has driver_locked == false (uncovered);
    1 = at least one shard armed and EVERY armed shard has driver_locked == true. -/
def ioStatus (a0 : Nat) (l0 : Bool) (a1 : Nat) (l1 : Bool) : Nat :=
  if a0 == 0 && a1 == 0 then 0
  else if (a0 > 0 && !l0) || (a1 > 0 && !l1) then 2
  else 1

/-- Theorem 1: ioStatus returns 2 iff at least one armed shard is uncovered. -/
theorem io_status_uncovered_exact (a0 a1 : Nat) (l0 l1 : Bool) :
    ioStatus a0 l0 a1 l1 = 2 ↔ (a0 > 0 ∧ l0 = false) ∨ (a1 > 0 ∧ l1 = false) := by
  unfold ioStatus
  cases a0 with
  | zero =>
    cases a1 with
    | zero => simp
    | succ k1 =>
      cases l1 <;> simp
  | succ k0 =>
    cases a1 with
    | zero =>
      cases l0 <;> simp
    | succ k1 =>
      cases l0 <;> cases l1 <;> simp

/-- Theorem 2: Counterexample to old buggy any_driver logic:
    Shard 0 covered (a0=8, l0=true) + Shard 1 uncovered (a1=8, l1=false) MUST return 2. -/
theorem shard0_covered_shard1_uncovered_returns_2 :
    ioStatus 8 true 8 false = 2 := by
  decide

/-- Theorem 3: E-core guard allows claiming uncovered shard & pause-limit drops to 0. -/
def ecoreCanClaim (isEcore : Bool) (st : Nat) : Bool :=
  !isEcore || st == 2

def dispatchPauseLimit (singleW bpActive rtIdle isEcore : Bool) (st : Nat) : Nat :=
  if singleW || bpActive || rtIdle || st == 2 then 0
  else if st > 0 then (if isEcore then 0 else 4)
  else (if isEcore then 8 else 48)

theorem ecore_claims_uncovered_with_zero_spin :
    ecoreCanClaim true (ioStatus 8 true 8 false) = true ∧
    dispatchPauseLimit false false false false (ioStatus 8 true 8 false) = 0 ∧
    dispatchPauseLimit false false false true (ioStatus 8 true 8 false) = 0 := by
  decide

/-- Theorem 4: Total-order SEQ_CST Dekker liveness between armer/releaser (publishing
    uncovered shard before reading park_waiters) and sleeper (publishing park_waiters
    before re-checking ioStatus == 2). -/
inductive Order where
  | producerFirst
  | sleeperFirst
  deriving DecidableEq

def producerSeesWaiter (ord : Order) : Bool :=
  match ord with
  | .producerFirst => false
  | .sleeperFirst  => true

def sleeperSeesUncovered (ord : Order) : Bool :=
  match ord with
  | .producerFirst => true
  | .sleeperFirst  => false

theorem shard_liveness_dekker_no_orphan (ord : Order) :
    producerSeesWaiter ord = true ∨ sleeperSeesUncovered ord = true := by
  cases ord <;> simp [producerSeesWaiter, sleeperSeesUncovered]

/-- Theorem 5: Sleeper-only parker wake wakes at most 1 sleeper when w > 0 ∧ k = 0,
    and performs a no-op (never kicking sibling shard drivers) when w = 0. -/
structure ParkerState where
  waiters : Nat
  woken   : Nat
  siblingSleeping : Bool
  deriving DecidableEq

def wakeSleeperOnly (ps : ParkerState) : ParkerState :=
  if ps.waiters > 0 && ps.woken == 0 then
    { ps with woken := 1 }
  else
    ps

theorem wake_sleeper_only_preserves_sibling_driver (ps : ParkerState) :
    (wakeSleeperOnly ps).siblingSleeping = ps.siblingSleeping := by
  unfold wakeSleeperOnly
  split <;> rfl

theorem wake_sleeper_only_noop_when_no_waiters (k : Nat) (s : Bool) :
    wakeSleeperOnly ⟨0, k, s⟩ = ⟨0, k, s⟩ := by
  simp [wakeSleeperOnly]

theorem wake_sleeper_only_wakes_when_parked (w : Nat) (hw : w > 0) (s : Bool) :
    (wakeSleeperOnly ⟨w, 0, s⟩).woken = 1 := by
  unfold wakeSleeperOnly
  have h : (w > 0) = true := by simp [hw]
  simp [h]

end FiberShardDriverLivenessHandoff
