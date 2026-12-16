/-
  1-to-1 Lean 4 Mechanized Proof for protocol (runtime / runtime):
    Elastic Demand-Driven I/O Concurrency Soft-Cap & Backlog Hysteresis:
      1. halfP(pc) = (pc + 1) / 2 bounds (`1 <= halfP pc <= pc` for all `pc >= 1`).
      2. 3-Tier Elastic Batch Dispatch (`routeElastic` in `io/reactor.scm`):
         - Tier 1: awake owner with empty inbox (`inbox == 0`) -> zero-wake affinity
         - Tier 2: `activeP < halfP && anyIdleP` -> immediate ramp to idle owner or idle P-core
         - Tier 3: `activeP >= halfP` -> NEVER wakes a parked P-core per event; routes only
                   to awake owner (`inbox < 2`) or coalesces onto local deque
      3. End-of-batch surplus wakeup `surplusWake(woken) = if woken >= 3 then 1 else 0`:
         - Bounded `<= 1`, suppresses wakes for `woken <= 2`, fires on `woken >= 3`
      4. Unified Elastic Sleeper Wakeup (`fiber_io_wake_sleeper_elastic` in `io/reactor.scm` & `io/park.scm`):
         - Suppresses wakes when `backlog == 0`, `searching > 0`, or (`backlog < 3 && activeP >= halfP`)
         - Guarantees fast ramp when `activeP < halfP && backlog >= 1 && searching == 0`
         - Guarantees burst expansion to full 12 cores when `backlog >= 3 && searching == 0`
-/

namespace FiberElasticIoConcurrencySoftcap

/-- Elastic P-core soft-cap threshold `half_p = (pc > 1) ? ((pc + 1) >> 1): 1`. -/
def halfP (pc : Nat) : Nat :=
  if pc > 1 then (pc + 1) / 2 else 1

/-- Theorem 1: `halfP` evaluates to 4 on 8-P-core Apple M2 Pro, 2 on 4-P-core, and 1 on 1-core. -/
theorem halfP_concrete_values :
    halfP 8 = 4 ∧ halfP 4 = 2 ∧ halfP 2 = 1 ∧ halfP 1 = 1 := by
  decide

/-- Theorem 2: For every `pc >= 1`, `1 <= halfP pc <= pc`. -/
theorem halfP_in_bounds (pc : Nat) (h : pc ≥ 1) :
    1 ≤ halfP pc ∧ halfP pc ≤ pc := by
  unfold halfP
  split <;> omega

/-- Elastic batch dispatch target classification in `fiber_io_dispatch_batch_inline`. -/
inductive ElasticRoute where
  | awakeOwnerEmpty
  | rampIdleOwner
  | rampIdlePeer
  | awakeOwnerSecond
  | coalesceLocal
  deriving DecidableEq

def routeElastic (ownOk ownerAwake ownerIdle anyIdleP : Bool)
    (ownInbox activeP pc : Nat) : ElasticRoute :=
  if ownOk && ownerAwake && (ownInbox == 0) then ElasticRoute.awakeOwnerEmpty
  else if (activeP < halfP pc) && anyIdleP then
    if ownOk && ownerIdle then ElasticRoute.rampIdleOwner else ElasticRoute.rampIdlePeer
  else if ownOk && ownerAwake && (ownInbox < 2) then ElasticRoute.awakeOwnerSecond
  else ElasticRoute.coalesceLocal

def wakesParkedCore : ElasticRoute → Bool
  | ElasticRoute.rampIdleOwner => true
  | ElasticRoute.rampIdlePeer  => true
  | _                          => false

/-- Theorem 3: Tier-1 awake empty-inbox owner always preserves zero-wake stack affinity. -/
theorem tier1_awake_empty_zero_wake (ownerIdle anyIdleP : Bool) (activeP pc : Nat) :
    routeElastic true true ownerIdle anyIdleP 0 activeP pc = ElasticRoute.awakeOwnerEmpty ∧
    wakesParkedCore (routeElastic true true ownerIdle anyIdleP 0 activeP pc) = false := by
  simp [routeElastic, wakesParkedCore]

/-- Theorem 4: Below `halfP`, idle owner receives immediate ramp priority. -/
theorem tier2_ramp_prefers_idle_owner (ownInbox activeP pc : Nat) (hlt : activeP < halfP pc) :
    routeElastic true false true true ownInbox activeP pc = ElasticRoute.rampIdleOwner := by
  simp [routeElastic, hlt]

/-- Theorem 5: Below `halfP`, self-owned (`ownOk = false`) overflow spills to an idle P-core. -/
theorem tier2_ramp_spills_self_owned (ownInbox activeP pc : Nat) (hlt : activeP < halfP pc) :
    routeElastic false false false true ownInbox activeP pc = ElasticRoute.rampIdlePeer := by
  simp [routeElastic, hlt]

/-- Theorem 6: At or above `halfP`, per-event routing NEVER wakes any parked P-core. -/
theorem softcap_never_wakes_parked_above_halfP (ownOk ownerAwake ownerIdle anyIdleP : Bool)
    (ownInbox activeP pc : Nat) (hge : activeP ≥ halfP pc) :
    wakesParkedCore (routeElastic ownOk ownerAwake ownerIdle anyIdleP ownInbox activeP pc) = false := by
  have hnot : ¬ (activeP < halfP pc) := by omega
  unfold routeElastic
  simp only [hnot, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  split
  · rfl
  · split <;> rfl

/-- Theorem 7: At or above `halfP`, awake owner with `inbox == 1` still gets zero-wake Tier-3 routing. -/
theorem tier3_awake_second_slot_above_halfP (ownerIdle anyIdleP : Bool)
    (activeP pc : Nat) (hge : activeP ≥ halfP pc) :
    routeElastic true true ownerIdle anyIdleP 1 activeP pc = ElasticRoute.awakeOwnerSecond := by
  have hnot : ¬ (activeP < halfP pc) := by omega
  simp [routeElastic, hnot]

/-- Theorem 8: At or above `halfP`, self-owned overflow coalesces onto the local deque. -/
theorem tier3_self_owned_coalesces_local (anyIdleP : Bool)
    (ownInbox activeP pc : Nat) (hge : activeP ≥ halfP pc) :
    routeElastic false false false anyIdleP ownInbox activeP pc = ElasticRoute.coalesceLocal := by
  have hnot : ¬ (activeP < halfP pc) := by omega
  simp [routeElastic, hnot]

/-- End-of-batch elastic surplus wake count in `%io-driver-dispatch-fast-c!`. -/
def surplusWake (woken : Nat) : Nat :=
  if woken ≥ 3 then 1 else 0

/-- Theorem 9: End-of-batch surplus wakeup is strictly bounded `<= 1` and suppressed for `woken <= 2`. -/
theorem surplusWake_bounded_and_gated (woken : Nat) :
    surplusWake woken ≤ 1 ∧ (woken < 3 → surplusWake woken = 0) ∧ (woken ≥ 3 → surplusWake woken = 1) := by
  unfold surplusWake
  refine ⟨by split <;> omega, ?_, ?_⟩
  · intro h; simp [Nat.not_le.mpr h]
  · intro h; simp [h]

/-- Unified elastic sleeper wakeup predicate (`fiber_io_wake_sleeper_elastic`). -/
def shouldWakeElastic (backlog activeP pc searching : Nat) : Bool :=
  (backlog > 0) && (searching == 0) && ((backlog ≥ 3) || (activeP < halfP pc))

/-- Theorem 10: Zero backlog or active searcher (`searching > 0`) suppresses wakeup. -/
theorem elastic_wake_suppressed_empty_or_searching (backlog activeP pc searching : Nat) :
    shouldWakeElastic 0 activeP pc searching = false ∧
    (searching > 0 → shouldWakeElastic backlog activeP pc searching = false) := by
  constructor
  · simp [shouldWakeElastic]
  · intro hs
    have hne : searching ≠ 0 := by omega
    simp [shouldWakeElastic, hne]

/-- Theorem 11: Hysteresis soft-cap — at/above `halfP` with small backlog `< 3`, NEVER wakes extra cores. -/
theorem elastic_wake_hysteresis_suppresses_overfanout (backlog activeP pc searching : Nat)
    (hsmall : backlog < 3) (hge : activeP ≥ halfP pc) :
    shouldWakeElastic backlog activeP pc searching = false := by
  have h1 : ¬ (backlog ≥ 3) := by omega
  have h2 : ¬ (activeP < halfP pc) := by omega
  simp [shouldWakeElastic, h1, h2]

/-- Theorem 12: Below `halfP`, any backlog `>= 1` with `searching == 0` wakes immediately. -/
theorem elastic_wake_fast_ramp_below_halfP (backlog activeP pc : Nat)
    (hpos : backlog ≥ 1) (hlt : activeP < halfP pc) :
    shouldWakeElastic backlog activeP pc 0 = true := by
  have hgt : backlog > 0 := by omega
  simp [shouldWakeElastic, hgt, hlt]

/-- Theorem 13: Genuine burst (`backlog >= 3`, `searching == 0`) ALWAYS expands regardless of `activeP`. -/
theorem elastic_wake_burst_expands_all_cores (backlog activeP pc : Nat)
    (hburst : backlog ≥ 3) :
    shouldWakeElastic backlog activeP pc 0 = true := by
  have hgt : backlog > 0 := by omega
  simp [shouldWakeElastic, hgt, hburst]

end FiberElasticIoConcurrencySoftcap
