/-
Machine-Checked Refinement & Safety Proofs :
    1. Deterministic Biased Select (`fiber-select` `(biased:)`)
    2. Structured Timeout Combinators (`fiber-join-all-timeout` / `fiber-race-timeout`)
    3. Batched Worker Pool Admission vs Close Drain (`fiber-pool-submit-batch!`)
-/

namespace FiberBiasedSelectTimeoutCombinatorsAndPoolBatch

-- ============================================================================
-- 1. Deterministic Biased Select Priority Proof
-- ============================================================================

def pollBiased (ready : List Bool) : Option Nat :=
  let rec go (i : Nat) : List Bool → Option Nat
    | [] => none
    | true :: _ => some i
    | false :: rest => go (i + 1) rest
  go 0 ready

theorem biased_select_go_spec (i : Nat) (xs : List Bool) (k : Nat)
    (h : pollBiased.go i xs = some k) :
    i ≤ k ∧ k - i < xs.length ∧ xs[k - i]! = true ∧
    ∀ j, j < k - i → xs[j]! = false := by
  induction xs generalizing i with
  | nil =>
      simp [pollBiased.go] at h
  | cons b rest ih =>
      cases b with
      | true =>
          simp [pollBiased.go] at h
          subst h
          refine ⟨Nat.le_refl _, by simp, by simp, ?_⟩
          intro j hj; omega
      | false =>
          simp [pollBiased.go] at h
          have ⟨hLe, hLt, hTrue, hPre⟩ := ih (i + 1) h
          refine ⟨by omega, by simp; omega, ?_, ?_⟩
          · have hSub : k - i = (k - (i + 1)) + 1 := by omega
            rw [hSub]
            simpa using hTrue
          · intro j hj
            cases j with
            | zero => simp
            | succ j' =>
                simpa using hPre j' (by omega)

theorem biased_select_strict_priority (ready : List Bool) (k : Nat)
    (h : pollBiased ready = some k) :
    k < ready.length ∧ ready[k]! = true ∧ ∀ j, j < k → ready[j]! = false := by
  have ⟨_, hLt, hTrue, hPre⟩ := biased_select_go_spec 0 ready k h
  simp only [Nat.sub_zero] at hLt hTrue hPre
  exact ⟨hLt, hTrue, hPre⟩

-- ============================================================================
-- 2. Hedged `fiber-race-timeout` & Exact `fiber-join-all-timeout` Semantics
-- ============================================================================

inductive CombOutcome where
  | pending
  | ok
  | err
  | timedOut
  deriving Repr, DecidableEq

structure RaceState where
  total    : Nat
  errors   : Nat
  outcome  : CombOutcome
  deriving Repr, DecidableEq

def raceOnError (r : RaceState) : RaceState :=
  let e' := r.errors + 1
  if e' = r.total ∧ r.outcome = CombOutcome.pending then
    { r with errors := e', outcome := CombOutcome.err }
  else
    { r with errors := e' }

theorem race_hedged_no_premature_fail (r : RaceState)
    (hPend : r.outcome = CombOutcome.pending)
    (hMore : r.errors + 1 < r.total) :
    (raceOnError r).outcome = CombOutcome.pending := by
  unfold raceOnError
  have hNe : r.errors + 1 ≠ r.total := by omega
  simp [hNe, hPend]

theorem race_fails_when_all_branches_err (r : RaceState)
    (hPend : r.outcome = CombOutcome.pending)
    (hLast : r.errors + 1 = r.total) :
    (raceOnError r).outcome = CombOutcome.err := by
  unfold raceOnError
  simp [hLast, hPend]

structure JoinAllState where
  rem     : Nat
  hasErr  : Bool
  outcome : CombOutcome
  deriving Repr, DecidableEq

def joinAllOnOk (s : JoinAllState) : JoinAllState :=
  let r' := s.rem - 1
  if r' = 0 ∧ s.outcome = CombOutcome.pending then
    { s with rem := 0, outcome := CombOutcome.ok }
  else
    { s with rem := r' }

theorem join_all_no_early_ok (s : JoinAllState)
    (hPend : s.outcome = CombOutcome.pending)
    (hRem : s.rem ≥ 2) :
    (joinAllOnOk s).outcome = CombOutcome.pending := by
  unfold joinAllOnOk
  have hNe : s.rem - 1 ≠ 0 := by omega
  simp [hNe, hPend]

-- ============================================================================
-- 3. Batched Worker Pool Admission & Close Drain Safety
-- ============================================================================

structure PoolState where
  closed    : Bool
  qchClosed : Bool
  pending   : Nat
  deriving Repr, DecidableEq

def poolSafe (p : PoolState) : Prop :=
  p.qchClosed = true → p.closed = true ∧ p.pending = 0

def poolAdmitBatch (p : PoolState) : PoolState × Bool :=
  if p.closed = false then
    ({ p with pending := p.pending + 1 }, true)
  else
    (p, false)

def poolCloseQch (p : PoolState) : PoolState :=
  if p.closed = true ∧ p.pending = 0 then
    { p with qchClosed := true }
  else
    p

theorem pool_admit_preserves_safety (p : PoolState) (h : poolSafe p) :
    poolSafe (poolAdmitBatch p).1 ∧
    ((poolAdmitBatch p).2 = true → p.qchClosed = false) := by
  unfold poolAdmitBatch poolSafe at *
  by_cases hc : p.closed = false
  · simp only [hc, ↓reduceIte]
    constructor
    · intro hq
      have ⟨hCl, _⟩ := h hq
      simp [hc] at hCl
    · intro _
      cases hq : p.qchClosed
      · rfl
      · have ⟨hCl, _⟩ := h hq
        simp [hc] at hCl
  · simp only [hc]
    exact ⟨h, by intro hF; cases hF⟩

theorem pool_close_qch_preserves_safety (p : PoolState) (h : poolSafe p) :
    poolSafe (poolCloseQch p) := by
  unfold poolCloseQch poolSafe at *
  split
  · next hCond =>
      intro _; exact hCond
  · exact h

end FiberBiasedSelectTimeoutCombinatorsAndPoolBatch
