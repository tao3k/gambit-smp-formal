/-
Lean 4 Mechanized Refinement Proofs
  1. Batched lock-free unbounded channel conservation & post-close last-batch broadcast
  2. Wait-bit timed fiber-mutex skip-dead-entry handoff & ownership conservation
  3. Direct zero-channel timed cancel-token / latch single-wake exclusivity & cleanup
-/

namespace FiberBatchUnboundedAndTimedMutexLatch

-- ==== 1. Batched Lock-Free Unbounded Channel ====
structure UchBatchState where
  len : Nat
  qLen : Nat
  closed : Bool
  admitted : Nat
  received : Nat
  r2Parked : Bool
  r2Woken : Bool
  deriving Repr, DecidableEq

def uchInv (s : UchBatchState) : Prop :=
  s.admitted = s.len + s.received ∧
  s.qLen ≤ s.len ∧
  (s.closed = true ∧ s.len = 0 ∧ s.r2Parked = true → s.r2Woken = true)

def uchAdmitBatch (s : UchBatchState) (k : Nat) : UchBatchState :=
  if s.closed then s
  else { s with len := s.len + k, admitted := s.admitted + k }

def uchRecvBatch (s : UchBatchState) (m : Nat) (_hm : m ≤ s.qLen) : UchBatchState :=
  let newLen := s.len - m
  let wake := s.closed && (s.len == m) && s.r2Parked
  { s with
    len := newLen,
    qLen := s.qLen - m,
    received := s.received + m,
    r2Woken := s.r2Woken || wake }

theorem uch_admit_batch_preserves_inv (s : UchBatchState) (k : Nat)
    (h : uchInv s) : uchInv (uchAdmitBatch s k) := by
  rcases h with ⟨hcons, hq, hbc⟩
  unfold uchAdmitBatch uchInv
  split
  · exact ⟨hcons, hq, hbc⟩
  · refine ⟨?_, ?_, ?_⟩
    · simp only []; omega
    · simp only []; omega
    · intro ⟨hclosed, _, _⟩
      contradiction

theorem uch_recv_batch_preserves_inv (s : UchBatchState) (m : Nat)
    (hm : m ≤ s.qLen) (h : uchInv s) : uchInv (uchRecvBatch s m hm) := by
  rcases h with ⟨hcons, hq, hbc⟩
  unfold uchRecvBatch uchInv
  refine ⟨?_, ?_, ?_⟩
  · simp only []; omega
  · simp only []; omega
  · intro ⟨hclosed, hlen0, hpark⟩
    simp only [] at hclosed hlen0 hpark
    have hsm : s.len = m := by omega
    simp [hclosed, hpark, hsm]

-- ==== 2. Wait-Bit Timed Fiber Mutex ====
inductive EntryState where
  | parked | woken | timedOut
  deriving Repr, DecidableEq

inductive MutexOwner where
  | none | holder | waiterA | waiterB
  deriving Repr, DecidableEq

structure TimedMutexState where
  locked : Nat          -- 0=FREE, 1=LOCKED, 3=LOCKED|WAITERS
  owner : MutexOwner
  qA : Bool
  qB : Bool
  aEst : EntryState
  aWakes : Nat
  deriving Repr, DecidableEq

def mtxInv (s : TimedMutexState) : Prop :=
  s.aWakes ≤ 1 ∧
  ¬(s.aEst = EntryState.timedOut ∧ s.owner = MutexOwner.waiterA) ∧
  (s.qB = true → s.locked = 3) ∧
  (s.owner ≠ MutexOwner.none → s.locked = 1 ∨ s.locked = 3)

def mtxUnlockSkipDead (s : TimedMutexState) : TimedMutexState :=
  if s.qA && (s.aEst == EntryState.parked) then
    { s with
      qA := false,
      aEst := EntryState.woken,
      aWakes := s.aWakes + 1,
      owner := MutexOwner.waiterA,
      locked := if s.qB then 3 else 1 }
  else if s.qB then
    { s with
      qA := false,
      qB := false,
      owner := MutexOwner.waiterB,
      locked := 1 }
  else
    { s with
      qA := false,
      qB := false,
      owner := MutexOwner.none,
      locked := 0 }

theorem mtx_unlock_never_grants_timed_out (s : TimedMutexState)
    (hTo : s.aEst = EntryState.timedOut) :
    (mtxUnlockSkipDead s).owner ≠ MutexOwner.waiterA := by
  unfold mtxUnlockSkipDead
  simp [hTo]
  split <;> simp

theorem mtx_unlock_preserves_live_b (s : TimedMutexState)
    (hTo : s.aEst = EntryState.timedOut) (hB : s.qB = true) :
    (mtxUnlockSkipDead s).owner = MutexOwner.waiterB ∧
    (mtxUnlockSkipDead s).locked = 1 := by
  unfold mtxUnlockSkipDead
  simp [hTo, hB]

theorem mtx_unlock_releases_when_all_dead (s : TimedMutexState)
    (hTo : s.aEst = EntryState.timedOut) (hNoB : s.qB = false) :
    (mtxUnlockSkipDead s).owner = MutexOwner.none ∧
    (mtxUnlockSkipDead s).locked = 0 := by
  unfold mtxUnlockSkipDead
  simp [hTo, hNoB]

-- ==== 3. Direct Zero-Channel Timed CancelToken / Latch ====
structure DirectTimedWaitState where
  done : Bool
  waiter : Nat          -- 0=NONE, 1=A, 2=B
  aEst : EntryState
  aWakes : Nat
  aCleaned : Bool
  deriving Repr, DecidableEq

def directCleanup (s : DirectTimedWaitState) : DirectTimedWaitState :=
  if s.aEst == EntryState.timedOut then
    { s with waiter := if s.waiter == 1 then 0 else s.waiter, aCleaned := true }
  else s

theorem direct_cleanup_clears_stale_waiter (s : DirectTimedWaitState)
    (hTo : s.aEst = EntryState.timedOut) :
    (directCleanup s).waiter ≠ 1 ∧ (directCleanup s).aCleaned = true := by
  unfold directCleanup
  simp [hTo]
  split <;> simp_all

end FiberBatchUnboundedAndTimedMutexLatch
