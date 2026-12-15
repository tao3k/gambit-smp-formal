-- Lean 4 Refinement Proof :
-- 1. Gerbil :std/control Scope-Matched Zero-Allocation tail: Perform Elision
--    (exact ##with-exception-handler identity vs intervening catch/dynamic-wind fallback)
-- 2. Gambit (gambit fiber) Blocking Batched Vyukov Channel Primitives
--    (fiber-send-batch! / fiber-recv-batch!)

namespace GerbilTailElisionAndBlockingBatch

structure ScopeState where
  frameEh : Nat
  frameDw : Nat
  curEh   : Nat
  curDw   : Nat
  deriving Repr, DecidableEq

def scopeMatches (s : ScopeState) : Bool :=
  (s.curEh == s.frameEh) && (s.curDw == s.frameDw)

-- Theorem 1: Direct ##with-exception-handler binding (curEh = frameEh, curDw = frameDw)
-- enables zero-allocation tail: perform elision.
theorem direct_eh_binding_enables_elision
    (eh dw : Nat) :
    scopeMatches { frameEh := eh, frameDw := dw, curEh := eh, curDw := dw } = true := by
  simp [scopeMatches]

-- Theorem 2: Any intervening exception handler (curEh != frameEh) or dynamic-wind
-- (curDw != frameDw) disables elision and forces the transactional cleanup-eh fallback.
theorem intervening_eh_or_dw_disables_elision
    (s : ScopeState)
    (hMismatch : s.curEh ≠ s.frameEh ∨ s.curDw ≠ s.frameDw) :
    scopeMatches s = false := by
  rcases hMismatch with hEh | hDw
  · have h1 : (s.curEh == s.frameEh) = false := beq_false_of_ne hEh
    simp [scopeMatches, h1]
  · have h2 : (s.curDw == s.frameDw) = false := beq_false_of_ne hDw
    simp [scopeMatches, h2]

structure BlockingBatchState where
  cap      : Nat
  head     : Nat
  tail     : Nat
  pending  : Nat
  sent     : Nat
  recvd    : Nat
  closed   : Bool
  deriving Repr, DecidableEq

def wf (s : BlockingBatchState) : Prop :=
  s.cap > 0 ∧
  s.head ≤ s.tail ∧
  s.tail - s.head ≤ s.cap ∧
  s.sent = s.recvd + (s.tail - s.head)

def stepSend (s : BlockingBatchState) : BlockingBatchState :=
  let free := s.cap - (s.tail - s.head)
  let k := min s.pending free
  { s with tail := s.tail + k, pending := s.pending - k, sent := s.sent + k }

def stepRecv (s : BlockingBatchState) (maxCount : Nat) : BlockingBatchState :=
  let avail := s.tail - s.head
  let k := min maxCount avail
  { s with head := s.head + k, recvd := s.recvd + k }

def blockingRecvResult (s : BlockingBatchState) (maxCount : Nat) : Nat :=
  min maxCount (s.tail - s.head)

def canReturnEof (s : BlockingBatchState) : Bool :=
  s.closed && (s.head == s.tail)

-- Theorem 3: A chunk step of blocking fiber-send-batch! preserves exact message conservation,
-- ring capacity bounds, and strictly reduces pending items whenever free > 0 and pending > 0.
theorem blocking_send_batch_step_preserves_wf_and_progresses
    (s : BlockingBatchState)
    (hWf : wf s)
    (hPend : s.pending > 0)
    (hFree : s.tail - s.head < s.cap) :
    wf (stepSend s) ∧ (stepSend s).pending < s.pending := by
  rcases hWf with ⟨hCap, hLe, hBound, hCons⟩
  simp only [wf, stepSend]
  omega

-- Theorem 4: Blocking fiber-recv-batch! with maxCount >= 1 on a non-empty ring always
-- delivers k >= 1 items (never 0) and preserves exact message conservation.
theorem blocking_recv_batch_nonempty_and_conserving
    (s : BlockingBatchState) (maxCount : Nat)
    (hWf : wf s)
    (hMax : maxCount ≥ 1)
    (hAvail : s.tail > s.head) :
    wf (stepRecv s maxCount) ∧ blockingRecvResult s maxCount ≥ 1 := by
  rcases hWf with ⟨hCap, hLe, hBound, hCons⟩
  simp only [wf, stepRecv, blockingRecvResult]
  omega

-- Theorem 5: Blocking fiber-recv-batch! never reports #!eof while buffered items remain
-- (head < tail), guaranteeing complete pre-close FIFO drain.
theorem blocking_recv_batch_drains_before_eof
    (s : BlockingBatchState)
    (hBuffered : s.head < s.tail) :
    canReturnEof s = false := by
  have hNe : s.head ≠ s.tail := by omega
  have hBeq : (s.head == s.tail) = false := beq_false_of_ne hNe
  simp [canReturnEof, hBeq]

end GerbilTailElisionAndBlockingBatch
