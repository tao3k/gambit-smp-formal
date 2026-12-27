-- Lean 4 Refinement Proof for Hierarchical Cancellation
-- Token Trees (fiber-cancel-token) & Permit-Storing Event Notify (fiber-notify).

namespace FiberCancelTokenAndNotify

structure TokenTree where
  rootCancelled  : Bool
  childAttached  : Bool
  childCancelled : Bool
  sibCancelled   : Bool
  deriving Repr, DecidableEq

def tokWf (t : TokenTree) : Prop :=
  (t.rootCancelled = true → t.sibCancelled = true) ∧
  (t.rootCancelled = true → t.childAttached = true → t.childCancelled = true)

def tokCancelRoot (t : TokenTree) : TokenTree :=
  { t with
    rootCancelled := true,
    sibCancelled := true,
    childCancelled := if t.childAttached then true else t.childCancelled }

def tokCancelChild (t : TokenTree) : TokenTree :=
  { t with childCancelled := true }

def tokCreateChild (rootCancelled : Bool) (sibCancelled : Bool) : TokenTree :=
  { rootCancelled := rootCancelled,
    childAttached := true,
    childCancelled := rootCancelled,
    sibCancelled := sibCancelled }

-- Theorem 1: Cancelling root cascades cancellation to all attached children and siblings.
theorem tok_cancel_root_cascades
    (t : TokenTree) :
    tokWf (tokCancelRoot t) ∧
    (tokCancelRoot t).sibCancelled = true ∧
    (t.childAttached = true → (tokCancelRoot t).childCancelled = true) := by
  cases t with
  | mk rc ca cc sc =>
    cases ca <;> simp [tokWf, tokCancelRoot]

-- Theorem 2: Cancelling a child preserves root and sibling state untouched (child isolation).
theorem tok_cancel_child_isolates_parent_and_sibling
    (t : TokenTree)
    (hWf : tokWf t) :
    tokWf (tokCancelChild t) ∧
    (tokCancelChild t).rootCancelled = t.rootCancelled ∧
    (tokCancelChild t).sibCancelled = t.sibCancelled := by
  cases t with
  | mk rc ca cc sc =>
    rcases hWf with ⟨hSib, _⟩
    simp only [tokWf, tokCancelChild] at *
    exact ⟨⟨hSib, fun _ _ => trivial⟩, trivial, trivial⟩

-- Theorem 3: Creating a child under an already-cancelled root immediately returns
-- a cancelled child token (zero orphan uncancelled children).
theorem tok_create_child_inherits_cancelled_root
    (rc sc : Bool)
    (hSib : rc = true → sc = true) :
    tokWf (tokCreateChild rc sc) ∧
    (rc = true → (tokCreateChild rc sc).childCancelled = true) := by
  cases rc
  · simp [tokWf, tokCreateChild]
  · simp [tokWf, tokCreateChild, hSib rfl]

-- Permit-storing fiber-notify state
structure NotifyState where
  stored   : Nat   -- 0 or 1
  waiters  : Nat
  tickets  : Nat
  bcastGen : Nat
  deriving Repr, DecidableEq

def notifyWf (s : NotifyState) : Prop :=
  s.stored ≤ 1 ∧ s.tickets ≤ s.waiters

def notifyOne (s : NotifyState) : NotifyState :=
  if s.tickets < s.waiters then
    { s with tickets := s.tickets + 1 }
  else
    { s with stored := 1 }

def notifyWait (s : NotifyState) : NotifyState :=
  if s.stored = 1 then
    { s with stored := 0 }
  else
    { s with waiters := s.waiters + 1 }

def notifyWaiters (s : NotifyState) : NotifyState :=
  if s.waiters > 0 then
    { s with waiters := 0, tickets := 0, bcastGen := s.bcastGen + 1 }
  else
    s

-- Theorem 4: notifyOne preserves coalesced permit bound (stored <= 1) and ticket bound.
theorem notify_one_preserves_wf
    (s : NotifyState)
    (hWf : notifyWf s) :
    notifyWf (notifyOne s) := by
  cases s with
  | mk stored waiters tickets bcastGen =>
    rcases hWf with ⟨hS, hT⟩
    simp only at hS hT
    by_cases hLt : tickets < waiters
    · simp only [notifyWf, notifyOne, hLt, ↓reduceIte]; omega
    · simp only [notifyWf, notifyOne, hLt, ↓reduceIte]; omega

-- Theorem 5: notifyWait and notifyWaiters preserve well-formedness, and notifyWaiters
-- never fabricates a lingering stored permit.
theorem notify_wait_and_waiters_preserve_wf
    (s : NotifyState)
    (hWf : notifyWf s) :
    notifyWf (notifyWait s) ∧
    notifyWf (notifyWaiters s) ∧
    (notifyWaiters s).stored = s.stored := by
  cases s with
  | mk stored waiters tickets bcastGen =>
    rcases hWf with ⟨hS, hT⟩
    simp only at hS hT
    refine ⟨?_, ?_, ?_⟩
    · by_cases h1 : stored = 1
      · simp only [notifyWf, notifyWait, h1, ↓reduceIte]; omega
      · simp only [notifyWf, notifyWait, h1, ↓reduceIte]; omega
    · by_cases hw : waiters > 0
      · simp only [notifyWf, notifyWaiters, hw, ↓reduceIte]; omega
      · simp only [notifyWf, notifyWaiters, hw, ↓reduceIte]; omega
    · by_cases hw : waiters > 0
      · simp [notifyWaiters, hw]
      · simp [notifyWaiters, hw]

end FiberCancelTokenAndNotify
