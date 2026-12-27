-- Lean 4 Machine-Checked Proof: protocol (runtime / runtime)
--
-- Proves 9 core safety & progress theorems matching the final runtime 1-to-1:
-- 1. Recycled-FD connect status verification (`%io-c-fd-connect-status`, `io/tcp.scm`):
-- returns connected (0) iff `soError = 0 ∧ peerConnected = true`; stale `w_gen`
-- with `ENOTCONN` returns retry (-1) and never exposes an unconnected socket.
-- 2. Connect status propagates every non-zero `SO_ERROR` faithfully (never masks error).
-- 3. `fiber_parker_wake_sleepers_io` preserves the parker invariant `k' ≤ w`.
-- 4. `fiber_parker_wake_sleepers_io` strictly advances `k' > k` whenever an uncovered
-- I/O shard needs a replacement blocking driver (`uncovered > 0 ∧ k < w ∧ k < cap`),
-- even when `k ≥ 1` task-stealing sleeper is already in flight.
-- 5. `fiber_parker_wake_sleepers_io` bounds `k'` by `max k (surplus + uncovered + 1)`
-- (zero unbounded wake snowballing across consecutive driver harvests).
-- 6. When `uncovered = 0`, `fiber_parker_wake_sleepers_io` reduces identically to
-- `fiber_parker_wake_sleepers_n` (`max k (min surplus w)`).
-- 7. Direct C-inline `fiber-semaphore-try-acquire!` fast CAS guards closed & waiter bits,
-- prevents permit underflow, and conserves `count + held`.
-- 8. Direct C-inline `fiber-semaphore-release!` fast CAS guards closed & waiter bits
-- and conserves `count + held`.
-- 9. Direct C-inline `fiber-semaphore-acquire!` with `need = 0` returns CLOSED iff closed.

namespace FiberConnectVerifySemIoWake

-- ===== Pillar 1: Recycled-FD TCP Connect Verification =====

inductive ConnectStatus where
  | connected     -- 0: SO_ERROR == 0 && getpeername == 0
  | retryPending  -- -1: SO_ERROR == 0 && getpeername == ENOTCONN/EINPROGRESS
  | failed (err : Nat) -- > 0: non-zero errno
  deriving DecidableEq, Repr

/-- Exact 1-to-1 model of `%io-c-fd-connect-status` in `io/ffi-fd.scm`. -/
def fdConnectStatus (soError : Nat) (peerConnected : Bool) : ConnectStatus :=
  if soError != 0 then .failed soError
  else if peerConnected then .connected
  else .retryPending

/-- Theorem 1: `%io-c-fd-connect-status` returns `.connected` iff `soError = 0` AND
    `peerConnected = true`. A stale recycled-FD `EVFILT_WRITE` while `peerConnected = false`
    always yields `.retryPending` and never returns an unconnected stream. -/
theorem connect_verify_never_returns_unconnected (soError : Nat) (peerConnected : Bool) :
    fdConnectStatus soError peerConnected = .connected ↔
    (soError = 0 ∧ peerConnected = true) := by
  unfold fdConnectStatus
  cases soError with
  | zero =>
    cases peerConnected <;> simp
  | succ n =>
    simp

/-- Theorem 2: Non-zero `SO_ERROR` always produces `.failed soError` (never `.connected`
    or `.retryPending`). -/
theorem connect_verify_propagates_error (soError : Nat) (peerConnected : Bool)
    (h : soError ≠ 0) :
    fdConnectStatus soError peerConnected = .failed soError := by
  unfold fdConnectStatus
  have hne : (soError != 0) = true := bne_iff_ne.mpr h
  simp [hne]

-- ===== Pillar 2: fiber_parker_wake_sleepers_io(surplus, uncovered) =====

/-- Exact 1-to-1 model of the new in-flight waking count `k'` computed by
    `fiber_parker_wake_sleepers_io(p, surplus, uncovered)` in `atomics.scm`. -/
def wakeSleepersIoNextK (w k surplus uncovered : Nat) : Nat :=
  if w == 0 || (surplus == 0 && uncovered == 0) then k
  else
    let want :=
      if uncovered > 0 then
        min (max surplus k + uncovered) (surplus + uncovered + 1)
      else
        surplus
    let target := min want w
    if target ≤ k then k else target

/-- Theorem 3: `fiber_parker_wake_sleepers_io` always preserves `k' ≤ w` and `k ≤ k'`. -/
theorem wake_io_preserves_k_le_w (w k surplus uncovered : Nat) (hkw : k ≤ w) :
    k ≤ wakeSleepersIoNextK w k surplus uncovered ∧
    wakeSleepersIoNextK w k surplus uncovered ≤ w := by
  unfold wakeSleepersIoNextK
  split
  · exact ⟨Nat.le_refl k, hkw⟩
  · dsimp only
    split
    · split <;> omega
    · split <;> omega

/-- Theorem 4: When an armed shard is uncovered (`uncovered > 0`), at least one parked
    sleeper is available (`k < w`), and `k` is below the anti-snowball cap
    (`k < surplus + uncovered + 1`), `fiber_parker_wake_sleepers_io` STRICTLY increases `k`
    (guaranteeing a replacement blocking shard driver even when `k ≥ 1` task stealer is
    already waking). -/
theorem wake_io_guarantees_uncovered_progress (w k surplus uncovered : Nat)
    (hu : uncovered > 0) (hkw : k < w) (hcap : k < surplus + uncovered + 1) :
    k < wakeSleepersIoNextK w k surplus uncovered := by
  unfold wakeSleepersIoNextK
  have hw0 : w ≠ 0 := by omega
  have hu0 : uncovered ≠ 0 := by omega
  have hcond : (w == 0 || (surplus == 0 && uncovered == 0)) = false := by
    simp [hw0, hu0]
  rw [hcond]
  simp only [Bool.false_eq_true, ↓reduceIte, hu]
  split <;> omega

/-- Theorem 5: Anti-snowball bound: for `uncovered > 0`, `k'` never exceeds
    `max k (surplus + uncovered + 1)`. -/
theorem wake_io_bounded_no_snowball (w k surplus uncovered : Nat) (hu : uncovered > 0) :
    wakeSleepersIoNextK w k surplus uncovered ≤ max k (surplus + uncovered + 1) := by
  unfold wakeSleepersIoNextK
  split
  · exact Nat.le_max_left k _
  · dsimp only
    split <;> omega

/-- Theorem 6: When `uncovered = 0`, `fiber_parker_wake_sleepers_io` reduces identically
    to `fiber_parker_wake_sleepers_n` (`max k (min surplus w)`). -/
theorem wake_io_zero_uncovered_matches_wake_n (w k surplus : Nat) (hkw : k ≤ w) :
    wakeSleepersIoNextK w k surplus 0 = max k (min surplus w) := by
  unfold wakeSleepersIoNextK
  by_cases hw : w = 0
  · subst hw
    have hk : k = 0 := by omega
    subst hk
    simp
  · by_cases hs : surplus = 0
    · subst hs
      simp
    · have hcond : (w == 0 || (surplus == 0 && (0 : Nat) == 0)) = false := by
        simp [hw, hs]
      rw [hcond]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.lt_irrefl]
      split <;> omega

-- ===== Pillar 3: Direct C-inline Single-Atomic Semaphore CAS =====

structure SemState where
  count      : Nat
  closed     : Bool
  hasWaiters : Bool
  held       : Nat
  deriving DecidableEq, Repr

/-- Exact 1-to-1 model of direct C-inline `fiber-semaphore-try-acquire!` fast CAS. -/
def semTryAcquireFast (s : SemState) (need : Nat) : Bool × SemState :=
  if need == 0 then
    if s.closed then (false, s) else (true, s)
  else if s.closed || s.hasWaiters || s.count < need then
    (false, s)
  else
    (true, { s with count := s.count - need, held := s.held + need })

/-- Exact 1-to-1 model of direct C-inline `fiber-semaphore-release!` fast CAS. -/
def semReleaseFast (s : SemState) (add : Nat) : Bool × SemState :=
  if s.closed || s.hasWaiters then
    (false, s)
  else
    (true, { s with count := s.count + add, held := s.held - add })

/-- Exact 1-to-1 model of direct C-inline `fiber-semaphore-acquire!` status (`1=ACQ, 2=CLOSED, 0=SLOW`). -/
def semAcquireFastStatus (s : SemState) (need : Nat) : Nat :=
  if need == 0 then
    if s.closed then 2 else 1
  else if s.closed then 2
  else if s.hasWaiters || s.count < need then 0
  else 1

/-- Theorem 7: `fiber-semaphore-try-acquire!` fast CAS succeeds for `need > 0` ONLY when
    open, waiter-free, and `need ≤ count`, and strictly conserves `count + held`. -/
theorem sem_try_acquire_conserves_and_guards (s : SemState) (need : Nat) (hpos : need > 0)
    (hok : (semTryAcquireFast s need).1 = true) :
    s.closed = false ∧
    s.hasWaiters = false ∧
    need ≤ s.count ∧
    (semTryAcquireFast s need).2.count + (semTryAcquireFast s need).2.held = s.count + s.held := by
  unfold semTryAcquireFast at hok ⊢
  have hne : (need == 0) = false := by
    have : need ≠ 0 := by omega
    simp [this]
  rw [hne] at hok ⊢
  simp only [Bool.false_eq_true, ↓reduceIte] at hok ⊢
  cases hc : s.closed <;> cases hw : s.hasWaiters
  · simp only [Bool.false_or] at hok ⊢
    by_cases hlt : s.count < need
    · simp [hlt] at hok
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine ⟨trivial, trivial, by omega, by omega⟩
  · simp [hc, hw] at hok
  · simp [hc, hw] at hok
  · simp [hc, hw] at hok

/-- Theorem 8: `fiber-semaphore-release!` fast CAS succeeds ONLY when open and waiter-free,
    and conserves `count + held` whenever `add ≤ s.held`. -/
theorem sem_release_fast_guards_and_conserves (s : SemState) (add : Nat) (hheld : add ≤ s.held)
    (hok : (semReleaseFast s add).1 = true) :
    s.closed = false ∧
    s.hasWaiters = false ∧
    (semReleaseFast s add).2.count + (semReleaseFast s add).2.held = s.count + s.held := by
  unfold semReleaseFast at hok ⊢
  cases hc : s.closed <;> cases hw : s.hasWaiters
  · simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, trivial, by omega⟩
  · simp [hc, hw] at hok
  · simp [hc, hw] at hok
  · simp [hc, hw] at hok

/-- Theorem 9: For `need = 0`, `fiber-semaphore-acquire!` returns CLOSED (`2`) iff
    `s.closed = true`, and ACQUIRED (`1`) iff `s.closed = false`. -/
theorem sem_acquire_zero_closed_semantics (s : SemState) :
    (semAcquireFastStatus s 0 = 2 ↔ s.closed = true) ∧
    (semAcquireFastStatus s 0 = 1 ↔ s.closed = false) := by
  unfold semAcquireFastStatus
  cases s.closed <;> simp

end FiberConnectVerifySemIoWake
