-- Lean 4 Refinement Proof for Fiber Condition Variable
-- (5-State Unlock-Before-Park + Timeout) & One-Shot Fiber Promise.

namespace FiberCondvarAndPromise

-- Condvar entry states:
--   0 = REGISTERING, 1 = PARKED, 2 = CLAIMED, 3 = EARLY_SIGNAL, 4 = EARLY_TIMEOUT
structure CvEntry where
  st      : Nat
  wakes   : Nat
  outcome : Nat   -- 0 = none, 1 = signaled, 2 = timeout
  deriving Repr, DecidableEq

def cvWf (e : CvEntry) : Prop :=
  e.st ≤ 4 ∧
  e.wakes ≤ 1 ∧
  (e.st = 2 ↔ e.wakes = 1) ∧
  (e.st ≥ 2 → e.outcome > 0)

def cvSignal (e : CvEntry) : CvEntry :=
  if e.st = 1 then { st := 2, wakes := e.wakes + 1, outcome := 1 }
  else if e.st = 0 then { st := 3, wakes := e.wakes, outcome := 1 }
  else e

def cvTimeout (e : CvEntry) : CvEntry :=
  if e.st = 1 then { st := 2, wakes := e.wakes + 1, outcome := 2 }
  else if e.st = 0 then { st := 4, wakes := e.wakes, outcome := 2 }
  else e

private theorem wakes_zero_of_ne_two
    (st wakes : Nat)
    (hWLe : wakes ≤ 1)
    (hIff : st = 2 ↔ wakes = 1)
    (hNe : st ≠ 2) :
    wakes = 0 := by
  by_cases hw : wakes = 0
  · exact hw
  · have hw1 : wakes = 1 := by omega
    have hst2 : st = 2 := hIff.mpr hw1
    exact False.elim (hNe hst2)

-- Theorem 1: cvSignal preserves well-formedness and never wakes a REGISTERING entry.
theorem cv_signal_preserves_wf
    (e : CvEntry)
    (hWf : cvWf e) :
    cvWf (cvSignal e) ∧ (e.st = 0 → (cvSignal e).wakes = 0) := by
  cases e with
  | mk st wakes outcome =>
    rcases hWf with ⟨hLe, hWLe, hIff, hOut⟩
    simp only at hLe hWLe hIff hOut
    by_cases h1 : st = 1
    · have hw0 : wakes = 0 := wakes_zero_of_ne_two st wakes hWLe hIff (by omega)
      simp [cvWf, cvSignal, h1, hw0]
    · by_cases h0 : st = 0
      · have hw0 : wakes = 0 := wakes_zero_of_ne_two st wakes hWLe hIff (by omega)
        simp [cvWf, cvSignal, h0, hw0]
      · simp only [cvWf, cvSignal, h1, h0, ↓reduceIte]
        exact ⟨⟨hLe, hWLe, hIff, hOut⟩, fun h => False.elim h⟩

-- Theorem 2: Racing cvSignal and cvTimeout on a PARKED entry wakes the waiter at most once.
theorem cv_signal_timeout_race_at_most_one_wake
    (e : CvEntry)
    (hParked : e.st = 1)
    (hWf : cvWf e) :
    (cvTimeout (cvSignal e)).wakes = 1 ∧ (cvSignal (cvTimeout e)).wakes = 1 := by
  cases e with
  | mk st wakes outcome =>
    rcases hWf with ⟨_, hWLe, hIff, _⟩
    simp only at hParked hWLe hIff
    have hw0 : wakes = 0 := wakes_zero_of_ne_two st wakes hWLe hIff (by omega)
    simp [cvSignal, cvTimeout, hParked, hw0]

-- Theorem 3: An early signal (state = 0 -> 3) prevents subsequent timeout from overwriting
-- the signal outcome and prevents spurious wake calls.
theorem cv_early_signal_blocks_timeout
    (e : CvEntry)
    (hReg : e.st = 0)
    (hWf : cvWf e) :
    (cvTimeout (cvSignal e)).st = 3 ∧
    (cvTimeout (cvSignal e)).outcome = 1 ∧
    (cvTimeout (cvSignal e)).wakes = 0 := by
  cases e with
  | mk st wakes outcome =>
    rcases hWf with ⟨_, hWLe, hIff, _⟩
    simp only at hReg hWLe hIff
    have hw0 : wakes = 0 := wakes_zero_of_ne_two st wakes hWLe hIff (by omega)
    simp [cvSignal, cvTimeout, hReg, hw0]

-- One-shot fiber-promise state:
--   0 = PENDING, 1 = WRITING, 2 = OK, 3 = ERR
structure PromiseState where
  st     : Nat
  writes : Nat
  closed : Bool
  deriving Repr, DecidableEq

def promWf (p : PromiseState) : Prop :=
  p.st ≤ 3 ∧
  p.writes ≤ 1 ∧
  (p.st = 0 → p.writes = 0 ∧ p.closed = false) ∧
  (p.st = 1 → p.writes = 1 ∧ p.closed = false) ∧
  (p.st ≥ 2 → p.writes = 1 ∧ p.closed = true)

def promDeliver (p : PromiseState) (isErr : Bool) : PromiseState :=
  if p.st = 0 then
    { st := if isErr then 3 else 2, writes := p.writes + 1, closed := true }
  else
    p

-- Theorem 4: Deliver/fail preserves single-write exclusivity and closes done-ch
-- strictly upon publishing state 2 (OK) or 3 (ERR).
theorem promise_deliver_preserves_wf
    (p : PromiseState)
    (isErr : Bool)
    (hWf : promWf p) :
    promWf (promDeliver p isErr) := by
  cases p with
  | mk st writes closed =>
    rcases hWf with ⟨hLe, hWLe, h0, h1, h2⟩
    simp only at hLe hWLe h0 h1 h2
    by_cases hPend : st = 0
    · have hw0 : writes = 0 := (h0 hPend).1
      cases isErr <;> simp [promWf, promDeliver, hPend, hw0]
    · simp only [promWf, promDeliver, hPend, ↓reduceIte]
      exact ⟨hLe, hWLe, fun h => False.elim h, h1, h2⟩

-- Theorem 5: A second deliver/fail on an already fulfilled promise is a pure no-op
-- (never overwrites payload or increments writes).
theorem promise_second_deliver_is_noop
    (p : PromiseState)
    (b1 b2 : Bool)
    (hPend : p.st = 0)
    (hWf : promWf p) :
    promDeliver (promDeliver p b1) b2 = promDeliver p b1 ∧
    (promDeliver (promDeliver p b1) b2).writes = 1 := by
  cases p with
  | mk st writes closed =>
    rcases hWf with ⟨_, _, h0, _, _⟩
    simp only at hPend h0
    have hw0 : writes = 0 := (h0 hPend).1
    cases b1 <;> cases b2 <;> simp [promDeliver, hPend, hw0]

end FiberCondvarAndPromise
