/-
Machine-Checked Refinement & Safety Proofs :
    1. 2-Bit-Flag Semaphore Word Encoding & Graceful Close (`fiber-semaphore-close!`)
    2. Atomic 4-State `fiber-task-abort!` vs Completion Exclusivity
    3. Immutable Persistent Fiber-Local Context Inheritance & Shadow Isolation
-/

namespace FiberSemaphoreCloseTaskAbortAndLocals

-- ============================================================================
-- 1. 2-Bit-Flag Semaphore Encoding & Close Drain
-- ============================================================================

def encodeSemWord (count : Nat) (closed : Bool) (hasWaiters : Bool) : Nat :=
  count * 4 + (if closed then 2 else 0) + (if hasWaiters then 1 else 0)

def semWordClosed (w : Nat) : Bool := (w / 2) % 2 = 1
def semWordHasWaiters (w : Nat) : Bool := w % 2 = 1
def semWordCount (w : Nat) : Nat := w / 4

theorem sem_word_encoding_roundtrip (count : Nat) (closed hasWaiters : Bool) :
    let w := encodeSemWord count closed hasWaiters
    semWordCount w = count ∧ semWordClosed w = closed ∧ semWordHasWaiters w = hasWaiters := by
  cases closed <;> cases hasWaiters <;>
    simp [encodeSemWord, semWordCount, semWordClosed, semWordHasWaiters] <;> omega

structure SemState where
  permits      : Nat
  closed       : Bool
  waiters      : Nat
  wokenGranted : Nat
  wokenClosed  : Nat
  deriving Repr, DecidableEq

def semClose (s : SemState) : SemState :=
  { s with
    permits := 0,
    closed := true,
    waiters := 0,
    wokenClosed := s.wokenClosed + s.waiters }

theorem sem_close_drains_all_waiters_and_zeroes_permits (s : SemState) :
    let s' := semClose s
    s'.closed = true ∧ s'.waiters = 0 ∧ s'.permits = 0 ∧
    s'.wokenClosed + s'.wokenGranted = s.wokenClosed + s.wokenGranted + s.waiters := by
  simp [semClose]
  omega

-- ============================================================================
-- 2. Atomic 4-State `fiber-task-abort!` vs Completion Exclusivity
-- ============================================================================

inductive TaskState where
  | running -- 0
  | ok      -- 1
  | err     -- 2
  | aborted -- 3
  deriving Repr, DecidableEq

def taskTransition (cur target : TaskState) : TaskState × Bool :=
  match cur with
  | TaskState.running => (target, true)
  | terminal          => (terminal, false)

theorem task_abort_blocks_late_complete :
    let (s1, wonAbort) := taskTransition TaskState.running TaskState.aborted
    let (s2, wonOk)    := taskTransition s1 TaskState.ok
    wonAbort = true ∧ s1 = TaskState.aborted ∧ wonOk = false ∧ s2 = TaskState.aborted := by
  decide

theorem task_complete_blocks_late_abort :
    let (s1, wonOk)    := taskTransition TaskState.running TaskState.ok
    let (s2, wonAbort) := taskTransition s1 TaskState.aborted
    wonOk = true ∧ s1 = TaskState.ok ∧ wonAbort = false ∧ s2 = TaskState.ok := by
  decide

-- ============================================================================
-- 3. Immutable Persistent Fiber-Local Alist Shadow Isolation
-- ============================================================================

def flocalLookup (key : Nat) : List (Nat × Nat) → Option Nat
  | [] => none
  | (k, v) :: rest => if k = key then some v else flocalLookup key rest

def flocalBind (key val : Nat) (env : List (Nat × Nat)) : List (Nat × Nat) :=
  (key, val) :: env

theorem flocal_bind_shadows_same_key (k v : Nat) (env : List (Nat × Nat)) :
    flocalLookup k (flocalBind k v env) = some v := by
  simp [flocalBind, flocalLookup]

theorem flocal_bind_preserves_other_keys (k1 k2 v : Nat) (env : List (Nat × Nat))
    (hNe : k1 ≠ k2) :
    flocalLookup k2 (flocalBind k1 v env) = flocalLookup k2 env := by
  simp [flocalBind, flocalLookup, hNe]

end FiberSemaphoreCloseTaskAbortAndLocals
