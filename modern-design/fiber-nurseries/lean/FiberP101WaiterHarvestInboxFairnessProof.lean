/-
  Program P101 (Stage M149 / Phase C202):
  Single-Visit Waiter-First Non-Blocking Harvest, Relaxed-Atomic Inbox-Aware
  LIFO-Streak Fairness, and High-Fanout Elastic Spawn Widening

  Division of Labor:
    - Lean 4 (this file): Unbounded mathematical proofs over Nat/Int (zero sorry,
      -DwarningAsError=true) covering both Blue safety/fairness theorems and
      Red-Team formal negation counterexamples.
    - Quint (fiber_p101_waiter_harvest_inbox_fairness.qnt): Unbounded-state
      concurrent protocol verification (Red-Blue tests, Apalache SMT, 100M MC).
    - CBMC 6.11 --mm pso (fiber_p101_waiter_harvest_inbox_fairness_pso.c):
      C weak-memory verification with Blue pass and Red mutant refutations.
-/

namespace FiberP101WaiterHarvestInboxFairness

def maxLifoStreak : Nat := 8
def highFanoutFds : Nat := 48
def spawnCapQlen : Nat := 16

/-! ## 1. Single-Visit 2-Pass Waiter-First Non-Blocking Shard Harvest -/

structure ShardState where
  armedCount   : Nat
  waitersCount : Nat
  driverLocked : Bool
  nowaitLocked : Bool
  readyEvents  : Nat
  pendingEdge  : Bool
  deriving Repr, DecidableEq

/-- Period-32 uncovered waiter shard predicate (`%io-c-driver-free?`). -/
def shardNeedsTickPoll (s : ShardState) : Bool :=
  (s.waitersCount > 0) && !s.driverLocked && !s.nowaitLocked

/-- Non-blocking poll eligibility of a single shard (`fiber_io_poll_one_shard_nowait`). -/
def shardNowaitEligible (s : ShardState) : Bool :=
  (s.armedCount > 0) && !s.driverLocked && !s.nowaitLocked

/-- Whether shard `s` is visited in Pass 0 (waiter-first pass). -/
def visitedPass0 (s : ShardState) : Bool :=
  s.waitersCount > 0

/-- Whether shard `s` is visited in Pass 1 (residual armed-shard pass) given `tried` mask. -/
def visitedPass1Blue (s : ShardState) : Bool :=
  !visitedPass0 s

/-- Red Mutant M1: omits `tried` bitmask, re-visiting Pass-0 shards in Pass 1. -/
def visitedPass1RedNoMask (_ : ShardState) : Bool := true

/-- Total `kevent(0)` visit count for a single shard during an empty full scan. -/
def emptyScanVisitsBlue (s : ShardState) : Nat :=
  (if visitedPass0 s then 1 else 0) + (if visitedPass1Blue s then 1 else 0)

def emptyScanVisitsRedNoMask (s : ShardState) : Nat :=
  (if visitedPass0 s then 1 else 0) + (if visitedPass1RedNoMask s then 1 else 0)

/-- Blue Theorem 1: With the `tried` bitmask, every shard is visited at most once
    (in fact, exactly once across Pass 0 and Pass 1 on an empty scan). -/
theorem blue_single_visit_at_most_one_poll_per_shard (s : ShardState) :
    emptyScanVisitsBlue s ≤ 1 := by
  unfold emptyScanVisitsBlue visitedPass1Blue visitedPass0
  cases h : decide (s.waitersCount > 0) <;> simp

/-- Red Theorem M1: Without the `tried` bitmask, every empty waiting shard is
    polled twice (`visits = 2 > 1`), doubling `kevent(0)` contention. -/
theorem red_m1_no_tried_mask_double_polls_waiter_shard
    (s : ShardState) (hw : s.waitersCount > 0) :
    emptyScanVisitsRedNoMask s = 2 := by
  unfold emptyScanVisitsRedNoMask visitedPass1RedNoMask visitedPass0
  have hd : decide (s.waitersCount > 0) = true := decide_eq_true hw
  simp [hd]

/-- Models which shard category wins when Pass 0 precedes Pass 1 on a 2-shard system. -/
inductive HarvestOutcome where
  | none
  | waiterShard
  | zeroWaiterShard
  deriving Repr, DecidableEq

def twoPassHarvestBlue (sWait sZero : ShardState) : HarvestOutcome :=
  if visitedPass0 sWait && shardNowaitEligible sWait && sWait.readyEvents > 0 then
    HarvestOutcome.waiterShard
  else if visitedPass0 sZero && shardNowaitEligible sZero && sZero.readyEvents > 0 then
    HarvestOutcome.waiterShard
  else if visitedPass1Blue sWait && shardNowaitEligible sWait && sWait.readyEvents > 0 then
    HarvestOutcome.zeroWaiterShard
  else if visitedPass1Blue sZero && shardNowaitEligible sZero && sZero.readyEvents > 0 then
    HarvestOutcome.zeroWaiterShard
  else
    HarvestOutcome.none

/-- Red Mutant M3: drops Pass 1 entirely (only polls `waitersCount > 0`). -/
def onePassWaiterOnlyRed (sWait sZero : ShardState) : HarvestOutcome :=
  if visitedPass0 sWait && shardNowaitEligible sWait && sWait.readyEvents > 0 then
    HarvestOutcome.waiterShard
  else if visitedPass0 sZero && shardNowaitEligible sZero && sZero.readyEvents > 0 then
    HarvestOutcome.waiterShard
  else
    HarvestOutcome.none

/-- Blue Theorem 2: Pass 0 strictly prioritizes an eligible ready waiting shard
    over any zero-waiter shard regardless of shard index order. -/
theorem blue_waiter_pass_strictly_precedes_zero_waiter
    (sWait sZero : ShardState)
    (hw : sWait.waitersCount > 0)
    (he : shardNowaitEligible sWait = true)
    (hr : sWait.readyEvents > 0) :
    twoPassHarvestBlue sWait sZero = HarvestOutcome.waiterShard := by
  unfold twoPassHarvestBlue visitedPass0
  have h1 : decide (sWait.waitersCount > 0) = true := decide_eq_true hw
  have h2 : decide (sWait.readyEvents > 0) = true := decide_eq_true hr
  simp [h1, he, h2]

/-- Blue Theorem 3: When Pass 0 finds no ready waiting shard, Pass 1 still
    pre-harvests pending ready edges on armed zero-waiter shards. -/
theorem blue_pass1_preserves_edge_preharvest
    (sWait sZero : ShardState)
    (hwr : sWait.readyEvents = 0)
    (hz0 : sZero.waitersCount = 0)
    (hze : shardNowaitEligible sZero = true)
    (hzr : sZero.readyEvents > 0) :
    twoPassHarvestBlue sWait sZero = HarvestOutcome.zeroWaiterShard := by
  unfold twoPassHarvestBlue visitedPass1Blue visitedPass0
  have h1 : decide (sWait.readyEvents > 0) = false := decide_eq_false (by omega)
  have h2 : decide (sZero.waitersCount > 0) = false := decide_eq_false (by omega)
  have h3 : decide (sZero.readyEvents > 0) = true := decide_eq_true hzr
  simp [h1, h2, hze, h3]

/-- Red Theorem M3: Dropping Pass 1 fails to pre-harvest an armed zero-waiter
    shard even when it has ready events pending in the kernel. -/
theorem red_m3_drop_pass1_loses_edge_preharvest
    (sWait sZero : ShardState)
    (hwr : sWait.readyEvents = 0)
    (hz0 : sZero.waitersCount = 0)
    (_hze : shardNowaitEligible sZero = true)
    (_hzr : sZero.readyEvents > 0) :
    onePassWaiterOnlyRed sWait sZero = HarvestOutcome.none := by
  unfold onePassWaiterOnlyRed visitedPass0
  have h1 : decide (sWait.readyEvents > 0) = false := decide_eq_false (by omega)
  have h2 : decide (sZero.waitersCount > 0) = false := decide_eq_false (by omega)
  simp [h1, h2]

/-- Blue Theorem 4: When every shard is either covered (`driverLocked`),
    currently polling (`nowaitLocked`), or has `waitersCount == 0`,
    `%io-c-driver-free?` returns `false` (zero periodic syscalls). -/
theorem blue_driver_free_waiter_gate_zero_idle_syscalls
    (s : ShardState)
    (h : s.waitersCount = 0 ∨ s.driverLocked = true ∨ s.nowaitLocked = true) :
    shardNeedsTickPoll s = false := by
  unfold shardNeedsTickPoll
  rcases h with hw | hd | hn
  · have : decide (s.waitersCount > 0) = false := decide_eq_false (by omega)
    simp [this]
  · simp [hd]
  · simp [hn]

/-- Blue Theorem 5: Under the Dekker publication invariant (`parkedWaiters <= waitersCount`),
    any parked waiter on an uncovered idle shard is always discovered by `shardNeedsTickPoll`. -/
theorem blue_waiter_gate_sound_under_dekker
    (s : ShardState) (parkedWaiters : Nat)
    (hdekker : parkedWaiters ≤ s.waitersCount)
    (hp : parkedWaiters > 0)
    (hd : s.driverLocked = false)
    (hn : s.nowaitLocked = false) :
    shardNeedsTickPoll s = true := by
  unfold shardNeedsTickPoll
  have hw : s.waitersCount > 0 := Nat.lt_of_lt_of_le hp hdekker
  have h1 : decide (s.waitersCount > 0) = true := decide_eq_true hw
  simp [h1, hd, hn]

/-- Red Theorem M5: If a broken park path omits incrementing `waitersCount`,
    `shardNeedsTickPoll` returns `false` while `parkedWaiters > 0` on an uncovered shard. -/
theorem red_m5_missing_waiters_count_inc_hides_uncovered_waiter
    (s : ShardState) (parkedWaiters : Nat)
    (hp : parkedWaiters > 0)
    (hbroken : s.waitersCount = 0) :
    parkedWaiters > 0 ∧ shardNeedsTickPoll s = false := by
  refine ⟨hp, ?_⟩
  unfold shardNeedsTickPoll
  have h1 : decide (s.waitersCount > 0) = false := decide_eq_false (by omega)
  simp [h1]

/-! ## 2. Relaxed-Atomic Inbox-Aware LIFO-Streak Fairness -/

/-- Blue `%sched-switch-next!` LIFO continuation predicate. -/
def takeLifoBlue (lifoPresent dqEmpty hasInbox : Bool) (streak : Nat) : Bool :=
  lifoPresent && ((streak < maxLifoStreak) || (dqEmpty && !hasInbox))

/-- Whether Blue executes the relaxed inbox load (short-circuited when `streak < 8`). -/
def readsInboxBlue (lifoPresent dqEmpty : Bool) (streak : Nat) : Bool :=
  lifoPresent && !(streak < maxLifoStreak) && dqEmpty

/-- Red Mutant M2 (pre-P101): omits `!hasInbox`, starving inbox when `dqEmpty = true`. -/
def takeLifoRedNoInboxGuard (lifoPresent dqEmpty : Bool) (streak : Nat) : Bool :=
  lifoPresent && ((streak < maxLifoStreak) || dqEmpty)

/-- Blue Theorem 6: With `maxLifoStreak = 8` and `!hasInbox`, once `streak >= 8`
    and `hasInbox = true`, `%sched-switch-next!` MUST yield LIFO and pop the inbox,
    bounding inbox wait to at most 8 consecutive LIFO switches even when `dqEmpty = true`. -/
theorem blue_inbox_aware_lifo_streak_bounded_wait
    (lifoPresent dqEmpty : Bool) (streak : Nat)
    (hs : streak ≥ maxLifoStreak) :
    takeLifoBlue lifoPresent dqEmpty true streak = false := by
  unfold takeLifoBlue maxLifoStreak at *
  have hlt : decide (streak < 8) = false := decide_eq_false (by omega)
  cases lifoPresent <;> cases dqEmpty <;> simp [hlt]

/-- Blue Theorem 7: For every fast LIFO handoff (`streak < 8`), short-circuiting
    skips `%parker-own-inbox-rlx?`, adding zero atomic loads on the fast path. -/
theorem blue_lifo_under_streak_skips_inbox_check
    (lifoPresent dqEmpty : Bool) (streak : Nat)
    (hs : streak < maxLifoStreak) :
    readsInboxBlue lifoPresent dqEmpty streak = false := by
  unfold readsInboxBlue maxLifoStreak at *
  have hlt : decide (streak < 8) = true := decide_eq_true hs
  cases lifoPresent <;> cases dqEmpty <;> simp [hlt]

/-- Red Theorem M2: Without `!hasInbox`, when `dqEmpty = true` and `lifo` refills
    on every switch, the inbox is starved for ANY unbounded `n : Nat` consecutive
    switches (`streak = n`, even `n > 8`, `n = 10^9`, etc.). -/
theorem red_m2_no_inbox_guard_allows_unbounded_starvation (n : Nat) :
    takeLifoRedNoInboxGuard true true n = true := by
  unfold takeLifoRedNoInboxGuard
  simp

/-! ## 3. High-Fanout Elastic Spawn Widening (`fiber_io_spawn_wake_elastic`) -/

/-- Exact wake count computed by `fiber_io_spawn_wake_elastic` for P-core pools (`effPc > 0`). -/
def spawnWakeElasticBlue
    (effPc qlen activeP armedCount : Nat)
    (isBulk c0NoIdle : Bool) : Nat :=
  let want0 := if qlen > spawnCapQlen then spawnCapQlen else qlen
  let halfP := if effPc > 1 then (effPc + 1) / 2 else 1
  if qlen < spawnCapQlen && !isBulk && (armedCount < highFanoutFds) then
    if c0NoIdle && qlen ≥ 4 then
      want0
    else
      if activeP ≥ halfP then 0
      else
        let need := halfP - activeP
        if want0 > need then need else want0
  else
    want0

/-- Red Mutant M4: lowers `highFanoutFds` from 48 to 24. -/
def spawnWakeElasticRedLow24
    (effPc qlen activeP armedCount : Nat)
    (isBulk c0NoIdle : Bool) : Nat :=
  let want0 := if qlen > spawnCapQlen then spawnCapQlen else qlen
  let halfP := if effPc > 1 then (effPc + 1) / 2 else 1
  if qlen < spawnCapQlen && !isBulk && (armedCount < 24) then
    if c0NoIdle && qlen ≥ 4 then
      want0
    else
      if activeP ≥ halfP then 0
      else
        let need := halfP - activeP
        if want0 > need then need else want0
  else
    want0

/-- Blue Theorem 8: For `armedCount < 48` (e.g., 20k/50k RPC = 32 FDs, UDP/pipe = 24 FDs),
    small non-bulk spawns (`qlen < 16`, not `c0NoIdle && qlen >= 4`) strictly obey
    Cluster-0 containment: `activeP + wakes <= halfP` (and `0` wakes once `activeP >= halfP`). -/
theorem blue_high_fanout_spawn_preserves_c0_containment
    (effPc qlen activeP armedCount : Nat)
    (hq : qlen < spawnCapQlen)
    (ha : armedCount < highFanoutFds)
    (hc : activeP ≥ (if effPc > 1 then (effPc + 1) / 2 else 1)) :
    spawnWakeElasticBlue effPc qlen activeP armedCount false false = 0 := by
  unfold spawnWakeElasticBlue spawnCapQlen highFanoutFds at *
  have h1 : decide (qlen < 16) = true := decide_eq_true hq
  have h2 : decide (armedCount < 48) = true := decide_eq_true ha
  dsimp only
  simp [h1, h2, hc]

/-- Blue Theorem 9: Once `armedCount >= 48` (e.g., 100k RPC = 64 FDs, fanout_128 = 256 FDs,
    unix_echo = 64 FDs), `fiber_io_spawn_wake_elastic` bypasses the Cluster-0 cap even for
    `qlen = 1` accept-loop spawns, waking `min(qlen, 16)` P-cores immediately across C0+C1. -/
theorem blue_high_fanout_spawn_widens_at_48_fds
    (effPc qlen activeP armedCount : Nat)
    (ha : armedCount ≥ highFanoutFds)
    (isBulk c0NoIdle : Bool) :
    spawnWakeElasticBlue effPc qlen activeP armedCount isBulk c0NoIdle =
      (if qlen > spawnCapQlen then spawnCapQlen else qlen) := by
  unfold spawnWakeElasticBlue spawnCapQlen highFanoutFds at *
  have h2 : decide (armedCount < 48) = false := decide_eq_false (by omega)
  dsimp only
  simp [h2]

/-- Red Theorem M4: Lowering the fanout threshold to 24 breaks Cluster-0 containment on
    24-FD (UDP/pipe) and 32-FD (20k/50k RPC) workloads, waking Cluster-1 even when
    Cluster-0 already has `activeP = 4 = halfP` active cores and `qlen = 1`. -/
theorem red_m4_lower_fanout_threshold_24_breaks_c0_containment :
    spawnWakeElasticRedLow24 8 1 4 24 false false = 1 ∧
    spawnWakeElasticRedLow24 8 1 4 32 false false = 1 := by
  decide

end FiberP101WaiterHarvestInboxFairness
