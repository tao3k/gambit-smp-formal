-- Stage M18 (Phase C71): Lean 4 Refinement Proof for Structured
-- fiber-async / fiber-await & Lock-Free Counting fiber-semaphore.

namespace FiberAsyncAndSemaphore

inductive TaskStatus where
  | running
  | ok
  | err
  deriving Repr, DecidableEq

structure AsyncTaskState where
  status       : TaskStatus
  resultStored : Bool
  doneClosed   : Bool
  deriving Repr, DecidableEq

def taskWf (s : AsyncTaskState) : Prop :=
  (s.status ≠ .running → s.resultStored = true ∧ s.doneClosed = true)

def completeTask (_s : AsyncTaskState) (isErr : Bool) : AsyncTaskState :=
  { status := if isErr then .err else .ok, resultStored := true, doneClosed := true }

-- Theorem 1: Completing an async task (with value or exception) always stores
-- the result/exception and closes the broadcast done-channel.
theorem complete_task_publishes_result_and_closes_done_ch
    (s : AsyncTaskState) (isErr : Bool) :
    taskWf (completeTask s isErr) ∧
    (completeTask s isErr).resultStored = true ∧
    (completeTask s isErr).doneClosed = true := by
  cases isErr <;> simp [completeTask, taskWf]

structure SemState where
  total   : Nat
  permits : Nat
  held    : Nat
  waiters : Nat
  deriving Repr, DecidableEq

def semWf (s : SemState) : Prop :=
  s.permits + s.held = s.total ∧
  ¬ (s.permits > 0 ∧ s.waiters > 0)

def semAcquire (s : SemState) : SemState :=
  if s.permits > 0 then
    { s with permits := s.permits - 1, held := s.held + 1 }
  else
    { s with waiters := s.waiters + 1 }

def semRelease (s : SemState) : SemState :=
  if s.waiters > 0 then
    { s with waiters := s.waiters - 1 }
  else
    { s with permits := s.permits + 1, held := s.held - 1 }

-- Theorem 2: Acquiring a semaphore (fast CAS when permits > 0, or Dekker park
-- when permits = 0) preserves exact permit conservation and zero lost wakeups.
theorem sem_acquire_preserves_wf
    (s : SemState)
    (hWf : semWf s) :
    semWf (semAcquire s) := by
  cases s with
  | mk total permits held waiters =>
    rcases hWf with ⟨hCons, hNoLost⟩
    simp only at hCons hNoLost
    by_cases hp : permits > 0
    · simp only [semWf, semAcquire, hp, ↓reduceIte]
      exact ⟨by omega, by intro ⟨_, hw⟩; exact hNoLost ⟨hp, hw⟩⟩
    · simp only [semWf, semAcquire, hp, ↓reduceIte]
      exact ⟨by omega, by intro ⟨h1, _⟩; exact h1⟩

-- Theorem 3: Releasing a held semaphore permit (direct handoff to a waiter if
-- waiters > 0, else incrementing permits) preserves exact conservation and zero lost wakeups.
theorem sem_release_preserves_wf
    (s : SemState)
    (hWf : semWf s)
    (hHeld : s.held > 0) :
    semWf (semRelease s) := by
  cases s with
  | mk total permits held waiters =>
    rcases hWf with ⟨hCons, hNoLost⟩
    simp only at hCons hNoLost hHeld
    by_cases hw : waiters > 0
    · simp only [semWf, semRelease, hw, ↓reduceIte]
      exact ⟨by omega, by intro ⟨hp, _⟩; exact hNoLost ⟨hp, hw⟩⟩
    · simp only [semWf, semRelease, hw, ↓reduceIte]
      exact ⟨by omega, by intro ⟨_, h2⟩; exact h2⟩

-- Theorem 4: Bounded concurrency cap: active holders `held` never exceed `total` permits.
theorem sem_held_never_exceeds_total
    (s : SemState)
    (hWf : semWf s) :
    s.held ≤ s.total := by
  rcases hWf with ⟨hCons, _⟩
  omega

-- Theorem 5: Acquire followed by release on an uncontended semaphore with permits > 0
-- restores the exact initial state (with-fiber-semaphore zero-leak guarantee).
theorem with_semaphore_roundtrip_restores_state
    (s : SemState)
    (hWf : semWf s)
    (hp : s.permits > 0) :
    semRelease (semAcquire s) = s := by
  cases s with
  | mk total permits held waiters =>
    rcases hWf with ⟨hCons, hNoLost⟩
    simp only at hp hCons hNoLost
    have hw0 : waiters = 0 := by omega
    have hnotw : ¬ (waiters > 0) := by omega
    simp only [semAcquire, semRelease, hp, hnotw, ↓reduceIte]
    congr 1 <;> omega

end FiberAsyncAndSemaphore
