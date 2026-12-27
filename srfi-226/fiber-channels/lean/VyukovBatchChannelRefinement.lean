-- Lean 4 Refinement Proof for Lock-Free Batched
-- Vyukov Bounded Ring Channel Primitives (fiber-try-send-batch! / fiber-try-recv-batch!).

namespace VyukovBatchChannel

structure RingState where
  cap        : Nat
  head       : Nat
  tail       : Nat
  inFlight   : Nat
  committed  : Nat
  closed     : Bool
  sent       : Nat
  recvd      : Nat
  deriving Repr, DecidableEq

def wellFormed (s : RingState) : Prop :=
  s.cap > 0 ∧
  s.head ≤ s.tail ∧
  s.tail - s.head ≤ s.cap ∧
  s.tail - s.head = s.committed + s.inFlight ∧
  s.sent = s.recvd + s.committed + s.inFlight

def batchReserve (s : RingState) (k : Nat) : RingState :=
  { s with tail := s.tail + k, inFlight := s.inFlight + k, sent := s.sent + k }

def batchCommit (s : RingState) : RingState :=
  { s with committed := s.committed + s.inFlight, inFlight := 0 }

def batchPop (s : RingState) (k : Nat) : RingState :=
  { s with head := s.head + k, committed := s.committed - k, recvd := s.recvd + k }

def canReturnEof (s : RingState) : Bool :=
  s.closed && s.head == s.tail && s.committed == 0 && s.inFlight == 0

-- Theorem 1: A single-CAS batch reservation of k <= cap - (tail - head) preserves all ring invariants.
theorem batch_send_reserve_preserves_invariants
    (s : RingState) (k : Nat)
    (hWf : wellFormed s)
    (hFree : k ≤ s.cap - (s.tail - s.head)) :
    wellFormed (batchReserve s k) := by
  rcases hWf with ⟨hCap, hLe, hBound, hSum, hCons⟩
  simp only [wellFormed, batchReserve]
  omega

-- Theorem 2: Committing an in-flight batch push preserves exact conservation and ring bounds.
theorem batch_send_commit_preserves_invariants
    (s : RingState)
    (hWf : wellFormed s) :
    wellFormed (batchCommit s) := by
  rcases hWf with ⟨hCap, hLe, hBound, hSum, hCons⟩
  simp only [wellFormed, batchCommit]
  omega

-- Theorem 3: A single-CAS batch pop of k <= committed items preserves exact conservation and bounds.
theorem batch_recv_pop_preserves_invariants
    (s : RingState) (k : Nat)
    (hWf : wellFormed s)
    (hAvail : k ≤ s.committed) :
    wellFormed (batchPop s k) := by
  rcases hWf with ⟨hCap, hLe, hBound, hSum, hCons⟩
  simp only [wellFormed, batchPop]
  omega

-- Theorem 4: All k indices (pos + i) % cap in a batch with k <= cap are pairwise distinct (no slot overlap).
theorem batch_indices_distinct_within_cap
    (cap pos i j : Nat)
    (hCap : cap > 0)
    (hi : i < cap) (hj : j < cap)
    (hEq : (pos + i) % cap = (pos + j) % cap) :
    i = j := by
  have hr : pos % cap < cap := Nat.mod_lt pos hCap
  have hModI : (pos + i) % cap = (pos % cap + i) % cap := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt hi]
  have hModJ : (pos + j) % cap = (pos % cap + j) % cap := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt hj]
  rw [hModI, hModJ] at hEq
  have hRed : ∀ x, x < cap →
      ((pos % cap + x < cap ∧ (pos % cap + x) % cap = pos % cap + x) ∨
       (cap ≤ pos % cap + x ∧ (pos % cap + x) % cap = pos % cap + x - cap)) := by
    intro x hx
    by_cases hlt : pos % cap + x < cap
    · exact Or.inl ⟨hlt, Nat.mod_eq_of_lt hlt⟩
    · have hge : cap ≤ pos % cap + x := Nat.le_of_not_lt hlt
      have hsub : pos % cap + x - cap < cap := by omega
      have hmod : (pos % cap + x) % cap = pos % cap + x - cap := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub]
      exact Or.inr ⟨hge, hmod⟩
  rcases hRed i hi with ⟨_, hiEq⟩ | ⟨_, hiEq⟩ <;>
  rcases hRed j hj with ⟨_, hjEq⟩ | ⟨_, hjEq⟩ <;>
  omega

-- Theorem 5: Closed channel never reports EOF while pre-close in-flight items remain (head < tail).
theorem closed_channel_never_reports_eof_while_inflight
    (s : RingState)
    (hWf : wellFormed s)
    (hInFlight : s.inFlight > 0) :
    canReturnEof s = false := by
  rcases hWf with ⟨_, _, _, hSum, _⟩
  have hNe : s.head ≠ s.tail := by omega
  have hBeq : (s.head == s.tail) = false := beq_false_of_ne hNe
  simp [canReturnEof, hBeq]

end VyukovBatchChannel
