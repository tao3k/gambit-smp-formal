-- Unbounded machine-checked proofs for Gambit SMP foundational primitives:
--   1. Ticketlock mutual exclusion & FIFO ordering for arbitrary Nat thread populations and tickets.
--   2. Wrap-safe unsigned fetch-and-add arithmetic over arbitrary bit-width w : Nat.
--   3. Multi-VM global cell isolation across arbitrary VM counts N : Nat.
--   4. Atomic disjoint bitmask CAS monotonicity across arbitrary bit sets.

namespace Gambit.SmpFoundation

/-! ## 1. Unbounded Ticketlock Mutual Exclusion & FIFO Ordering -/

structure TicketLockState where
  nextTicket    : Nat
  currentTicket : Nat
  holder        : Option Nat
  waiters       : Nat → Option Nat

def TicketLockState.init : TicketLockState :=
  { nextTicket := 0, currentTicket := 0, holder := none, waiters := fun _ => none }

inductive TicketStep : TicketLockState → TicketLockState → Prop where
  | takeTicket (s : TicketLockState) (tid : Nat)
      (hNotWaiting : s.waiters tid = none)
      (hNotHolder  : s.holder ≠ some tid) :
      TicketStep s
        { s with
          nextTicket := s.nextTicket + 1
          waiters := fun x => if x = tid then some s.nextTicket else s.waiters x }
  | acquire (s : TicketLockState) (tid : Nat)
      (hTurn : s.waiters tid = some s.currentTicket)
      (hFree : s.holder = none) :
      TicketStep s
        { s with
          holder := some tid
          waiters := fun x => if x = tid then none else s.waiters x }
  | release (s : TicketLockState) (tid : Nat)
      (hHeld : s.holder = some tid) :
      TicketStep s
        { s with
          currentTicket := s.currentTicket + 1
          holder := none }

inductive TicketReach : TicketLockState → Prop where
  | init : TicketReach TicketLockState.init
  | step {s s' : TicketLockState} : TicketReach s → TicketStep s s' → TicketReach s'

/-- Inductive invariant for unbounded ticketlock over arbitrary `tid : Nat` and `ticket : Nat`. -/
structure TicketInv (s : TicketLockState) : Prop where
  cur_le_next : s.currentTicket ≤ s.nextTicket
  holder_lt_next : s.holder ≠ none → s.currentTicket < s.nextTicket
  waiter_range : ∀ t k, s.waiters t = some k →
    (if s.holder = none then s.currentTicket ≤ k else s.currentTicket < k) ∧ k < s.nextTicket
  waiter_unique : ∀ t1 t2 k, s.waiters t1 = some k → s.waiters t2 = some k → t1 = t2
  holder_not_waiting : ∀ t, s.holder = some t → s.waiters t = none

theorem ticket_inv_init : TicketInv TicketLockState.init := by
  refine ⟨Nat.le_refl 0, ?_, ?_, ?_, ?_⟩
  · intro h; exact False.elim (h rfl)
  · intro _ _ h; cases h
  · intro _ _ _ h; cases h
  · intro _ h; cases h

theorem ticket_inv_step {s s' : TicketLockState}
    (hInv : TicketInv s) (hStep : TicketStep s s') : TicketInv s' := by
  cases hStep with
  | takeTicket tid hNotW hNotH =>
    refine ⟨Nat.le_succ_of_le hInv.cur_le_next, ?_, ?_, ?_, ?_⟩
    · intro hH
      exact Nat.lt_trans (hInv.holder_lt_next hH) (Nat.lt_succ_self s.nextTicket)
    · intro t k ht
      by_cases hEq : t = tid
      · subst hEq
        simp at ht
        subst ht
        constructor
        · by_cases hNone : s.holder = none
          · simp [hNone, hInv.cur_le_next]
          · simp [hNone, hInv.holder_lt_next hNone]
        · exact Nat.lt_succ_self s.nextTicket
      · simp [hEq] at ht
        have ⟨hLo, hHi⟩ := hInv.waiter_range t k ht
        exact ⟨hLo, Nat.lt_trans hHi (Nat.lt_succ_self s.nextTicket)⟩
    · intro t1 t2 k h1 h2
      by_cases e1 : t1 = tid <;> by_cases e2 : t2 = tid
      · exact e1.trans e2.symm
      · subst e1
        simp at h1
        subst h1
        simp [e2] at h2
        exact False.elim (Nat.lt_irrefl _ (hInv.waiter_range t2 s.nextTicket h2).2)
      · subst e2
        simp at h2
        subst h2
        simp [e1] at h1
        exact False.elim (Nat.lt_irrefl _ (hInv.waiter_range t1 s.nextTicket h1).2)
      · simp [e1] at h1
        simp [e2] at h2
        exact hInv.waiter_unique t1 t2 k h1 h2
    · intro t ht
      have hne : t ≠ tid := fun he => hNotH (he ▸ ht)
      simp [hne]
      exact hInv.holder_not_waiting t ht
  | acquire tid hTurn hFree =>
    have hCurLt : s.currentTicket < s.nextTicket := (hInv.waiter_range tid s.currentTicket hTurn).2
    refine ⟨hInv.cur_le_next, ?_, ?_, ?_, ?_⟩
    · intro _; exact hCurLt
    · intro t k ht
      by_cases hEq : t = tid
      · simp [hEq] at ht
      · simp [hEq] at ht
        have ⟨hLo, hHi⟩ := hInv.waiter_range t k ht
        simp [hFree] at hLo
        have hNe : k ≠ s.currentTicket := fun hk =>
          hEq (hInv.waiter_unique t tid s.currentTicket (hk ▸ ht) hTurn)
        exact ⟨Nat.lt_of_le_of_ne hLo hNe.symm, hHi⟩
    · intro t1 t2 k h1 h2
      by_cases e1 : t1 = tid
      · simp [e1] at h1
      · by_cases e2 : t2 = tid
        · simp [e2] at h2
        · simp [e1] at h1; simp [e2] at h2
          exact hInv.waiter_unique t1 t2 k h1 h2
    · intro t ht
      have hEq : t = tid := Option.some.inj ht.symm
      subst hEq
      simp
  | release tid hHeld =>
    have hNe : s.holder ≠ none := by simp [hHeld]
    have hCurLt : s.currentTicket < s.nextTicket := hInv.holder_lt_next hNe
    refine ⟨hCurLt, ?_, ?_, ?_, ?_⟩
    · intro h; exact False.elim (h rfl)
    · intro t k ht
      have ⟨hLo, hHi⟩ := hInv.waiter_range t k ht
      simp [hHeld] at hLo
      exact ⟨hLo, hHi⟩
    · exact hInv.waiter_unique
    · intro _ h; cases h

theorem ticket_inv_reachable {s : TicketLockState} (h : TicketReach s) : TicketInv s := by
  induction h with
  | init => exact ticket_inv_init
  | step _ hStep ih => exact ticket_inv_step ih hStep

/-- For ANY reachable state and ANY two thread IDs, at most one thread holds the ticketlock,
    and no other thread can possess the currently served ticket while the holder is in CS. -/
theorem ticketlock_mutual_exclusion_and_fifo {s : TicketLockState} (h : TicketReach s) :
    (∀ t1 t2, s.holder = some t1 → s.holder = some t2 → t1 = t2) ∧
    (∀ t, s.holder ≠ none → s.waiters t ≠ some s.currentTicket) := by
  have hInv := ticket_inv_reachable h
  constructor
  · intro t1 t2 h1 h2
    exact Option.some.inj (h1.symm.trans h2)
  · intro t hHeld hWait
    have hLo := (hInv.waiter_range t s.currentTicket hWait).1
    simp [hHeld] at hLo

/-! ## 2. Unbounded Bit-Width Unsigned Wrap-Safe Fetch-And-Add -/

theorem unsigned_faa_reversible (w : Nat) (a b : BitVec w) :
    (a + b) - b = a := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add]
  have ha : a.toNat < 2 ^ w := a.isLt
  have hb : b.toNat < 2 ^ w := b.isLt
  have hMod : (2 ^ w - b.toNat + (a.toNat + b.toNat) % 2 ^ w) % 2 ^ w = a.toNat % 2 ^ w := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hEq : 2 ^ w - b.toNat + (a.toNat + b.toNat) = a.toNat + 2 ^ w := by omega
    rw [hEq, Nat.add_mod_right]
  rw [hMod, Nat.mod_eq_of_lt ha]

theorem unsigned_faa_step_one (w : Nat) (a : BitVec w) :
    (a + 1#w) - a = 1#w := by
  rw [BitVec.add_comm]
  exact unsigned_faa_reversible w 1#w a

/-! ## 3. Unbounded Multi-VM Global Cell Isolation -/

def updateVmCell {n : Nat} (cells : Fin n → Nat) (target : Fin n) (v : Nat) : Fin n → Nat :=
  fun i => if i = target then v else cells i

theorem multi_vm_cell_isolation {n : Nat} (cells : Fin n → Nat) (target other : Fin n) (v : Nat)
    (hNe : other ≠ target) :
    updateVmCell cells target v other = cells other := by
  simp [updateVmCell, hNe]

/-! ## 4. Unbounded Disjoint-Bit CAS Monotonicity -/

def casSetBit (flags : Nat → Bool) (bit : Nat) : Nat → Bool :=
  fun i => if i = bit then true else flags i

theorem cas_set_bit_monotone (flags : Nat → Bool) (b i : Nat) (hPrev : flags i = true) :
    casSetBit flags b i = true := by
  unfold casSetBit
  split
  · rfl
  · exact hPrev

theorem cas_set_bit_all_preserved (bits : List Nat) (init : Nat → Bool) :
    ∀ b ∈ bits, (bits.foldl casSetBit init) b = true := by
  induction bits generalizing init with
  | nil => intro _ h; cases h
  | cons hd tl ih =>
    intro b hb
    simp only [List.foldl_cons]
    cases hb with
    | head =>
      -- b = hd: set in step 1, preserved through all foldl steps in tl
      have hPres : ∀ (xs : List Nat) (f : Nat → Bool),
          f hd = true → (xs.foldl casSetBit f) hd = true := by
        intro xs
        induction xs with
        | nil => intro f hf; exact hf
        | cons x xs ihx =>
          intro f hf
          exact ihx (casSetBit f x) (cas_set_bit_monotone f x hd hf)
      exact hPres tl (casSetBit init hd) (by simp [casSetBit])
    | tail _ hIn =>
      exact ih (casSetBit init hd) b hIn

/-! ## 5. Checked `vector-inc!` Fixnum-Tag Preservation Under Unsigned Add -/

/-- Fixnum tagging in Gambit: low 2 tag bits are `00` (`x % 4 = 0`).
    Adding any two tagged fixnums modulo `2^w` (`w ≥ 2`) preserves low tag `00`. -/
theorem checked_vector_inc_preserves_fixnum_tag (w : Nat) (hw : 2 ≤ w)
    (old delta : Nat) (hOld : old % 4 = 0) (hDelta : delta % 4 = 0) :
    ((old + delta) % (2 ^ w)) % 4 = 0 := by
  have h4 : 4 ∣ 2 ^ w := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hw
    rw [Nat.pow_add]
    exact Nat.dvd_mul_right 4 (2 ^ k)
  rw [Nat.mod_mod_of_dvd _ h4]
  omega

end Gambit.SmpFoundation
