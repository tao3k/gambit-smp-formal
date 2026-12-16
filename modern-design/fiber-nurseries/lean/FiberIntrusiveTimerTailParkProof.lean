/-
  protocol / runtime / runtime:
  Formal Proofs for Intrusive Zero-Cons Timer-Node Lifecycle,
  Generational Nursery Sleep-Node & FK Pre-Refill Pool Fence,
  Zero-Cons Drain Hysteresis, Tail-Call Continuation Return Domain
  Preservation, and Inlined Pure-ASCII Line-Slice Decoding.

  Pure Lean 4 core (no Mathlib imports), 0 sorry / 0 warnings.
-/

namespace FiberIntrusiveTimerTailPark

-- 1. Intrusive Timer-Node Slot-5 Disjoint Lifecycle & Nursery Pool Fence
inductive NodePhase where
  | free | inInbox | inHeap | toFire
  deriving DecidableEq, Repr

structure TimerNodeState where
  phase     : NodePhase
  isSleep   : Bool
  claimed   : Bool
  nextLink  : Bool
  gen       : Nat
  ownerW    : Nat
  poolW     : Option Nat
  fireCount : Nat
  deriving DecidableEq, Repr

def nodeInv (gcEpoch : Nat) (n : TimerNodeState) : Prop :=
  ((n.phase = .free ∨ n.phase = .inHeap) → n.nextLink = false) ∧
  (∀ w, n.poolW = some w → n.isSleep = true ∧ n.phase = .free ∧ n.gen = gcEpoch ∧ n.ownerW = w) ∧
  (n.isSleep = false → n.poolW = none) ∧
  n.fireCount ≤ 1

def allocSleep (gcEpoch w : Nat) (n : TimerNodeState) : TimerNodeState :=
  let fromPool := n.poolW = some w ∧ n.gen = gcEpoch ∧ n.ownerW = w
  { phase     := .inInbox
    isSleep   := true
    claimed   := false
    nextLink  := true
    gen       := if fromPool then n.gen else gcEpoch
    ownerW    := if fromPool then n.ownerW else w
    poolW     := none
    fireCount := 0 }

def ingestToHeap (n : TimerNodeState) : TimerNodeState :=
  if n.claimed then
    { n with phase := .free, nextLink := false }
  else
    { n with phase := .inHeap, nextLink := false }

def popToFire (n : TimerNodeState) : TimerNodeState :=
  if n.claimed then
    { n with phase := .free, nextLink := false }
  else
    { n with phase := .toFire, nextLink := true }

def fireAndMaybeRecycle (gcEpoch w : Nat) (n : TimerNodeState) : TimerNodeState :=
  let won := !n.claimed
  let canRecycle := won && n.isSleep && (n.gen == gcEpoch) && (n.ownerW == w)
  { n with
    phase     := .free
    claimed   := if won then true else n.claimed
    nextLink  := false
    fireCount := if won then n.fireCount + 1 else n.fireCount
    poolW     := if canRecycle then some w else none }

theorem allocSleep_preserves_inv (gcEpoch w : Nat) (n : TimerNodeState) :
    nodeInv gcEpoch (allocSleep gcEpoch w n) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; rcases h with h | h <;> simp [allocSleep] at h
  · intro w' hw; simp [allocSleep] at hw
  · intro h; simp [allocSleep] at h
  · simp [allocSleep]

theorem ingestToHeap_clears_slot5 (gcEpoch : Nat) (n : TimerNodeState)
    (hinv : nodeInv gcEpoch n) (hph : n.phase = .inInbox) :
    nodeInv gcEpoch (ingestToHeap n) ∧ (ingestToHeap n).nextLink = false := by
  rcases hinv with ⟨_, hpool, hnoslp, hfc⟩
  have hpn : n.poolW = none := by
    cases hp : n.poolW with
    | none => rfl
    | some w =>
      have := hpool w hp
      rw [hph] at this
      exact absurd this.2.1 (by decide)
  by_cases hc : n.claimed = true
  · simp [ingestToHeap, hc, nodeInv, hpn, hfc]
  · simp [ingestToHeap, hc, nodeInv, hpn, hfc]

theorem popToFire_preserves_inv (gcEpoch : Nat) (n : TimerNodeState)
    (hinv : nodeInv gcEpoch n) (hph : n.phase = .inHeap) :
    nodeInv gcEpoch (popToFire n) := by
  rcases hinv with ⟨_, hpool, hnoslp, hfc⟩
  have hpn : n.poolW = none := by
    cases hp : n.poolW with
    | none => rfl
    | some w =>
      have := hpool w hp
      rw [hph] at this
      exact absurd this.2.1 (by decide)
  by_cases hc : n.claimed = true
  · simp [popToFire, hc, nodeInv, hpn, hfc]
  · simp [popToFire, hc, nodeInv, hpn, hfc]

theorem fireAndMaybeRecycle_preserves_inv (gcEpoch w : Nat) (n : TimerNodeState)
    (hinv : nodeInv gcEpoch n) (hzero : n.claimed = false → n.fireCount = 0) :
    nodeInv gcEpoch (fireAndMaybeRecycle gcEpoch w n) := by
  rcases hinv with ⟨_, _, _, hfc⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _; simp [fireAndMaybeRecycle]
  · intro w' hw
    simp [fireAndMaybeRecycle] at hw
    rcases hw with ⟨⟨⟨⟨_, his⟩, hgen⟩, hown⟩, heq⟩
    subst heq
    exact ⟨his, rfl, hgen, hown⟩
  · intro hns
    simp only [fireAndMaybeRecycle] at hns ⊢
    simp [hns]
  · by_cases hc : n.claimed = true
    · simp [fireAndMaybeRecycle, hc, hfc]
    · have hcf : n.claimed = false := Bool.eq_false_iff.mpr hc
      have h0 := hzero hcf
      simp [fireAndMaybeRecycle, hcf, h0]

theorem gc_flush_preserves_inv (gcEpoch : Nat) (n : TimerNodeState)
    (hinv : nodeInv gcEpoch n) :
    nodeInv (gcEpoch + 1) { n with poolW := none } := by
  rcases hinv with ⟨h1, _, _, h4⟩
  refine ⟨h1, ?_, ?_, h4⟩
  · intro w hw; cases hw
  · intro _; rfl

-- 2. Zero-Cons Drain Hysteresis Exactness (`tw.had-work?` == `(or batch to-fire)`)
def drainHadWork (batchNonEmpty toFireNonEmpty : Bool) : Bool :=
  batchNonEmpty || toFireNonEmpty

theorem drainHadWork_iff (b f : Bool) :
    drainHadWork b f = true ↔ (b = true ∨ f = true) := by
  cases b <;> cases f <;> simp [drainHadWork]

-- 3. Sleep FK-Pool Pre-Refill Guarantees Non-Empty Nursery Pool
structure FkPoolState where
  len : Nat
  gen : Nat
  deriving DecidableEq, Repr

def preRefillFkPool (gcEpoch : Nat) (p : FkPoolState) : FkPoolState :=
  if p.len = 0 ∨ p.gen ≠ gcEpoch then { len := 1, gen := gcEpoch } else p

theorem preRefillFkPool_nonempty_and_fresh (gcEpoch : Nat) (p : FkPoolState) :
    (preRefillFkPool gcEpoch p).len ≥ 1 ∧ (preRefillFkPool gcEpoch p).gen = gcEpoch := by
  unfold preRefillFkPool
  split
  · simp
  · rename_i h
    have h1 : p.len ≠ 0 ∧ p.gen = gcEpoch := by
      constructor
      · intro hl; exact h (Or.inl hl)
      · by_cases hg : p.gen = gcEpoch
        · exact hg
        · exact absurd (Or.inr hg) h
    exact ⟨Nat.pos_of_ne_zero h1.1, h1.2⟩

-- 4. Tail-Call Continuation Return Domain Equivalence
inductive IoUntimedRet where
  | ready | closed
  deriving DecidableEq, Repr

def ioRetToBool : IoUntimedRet → Bool
  | .ready  => true
  | .closed => false

theorem io_tail_call_eq_true_redundant (r : IoUntimedRet) :
    (ioRetToBool r == true) = ioRetToBool r := by
  cases r <;> rfl

inductive SleepRet where
  | void
  deriving DecidableEq, Repr

theorem sleep_tail_call_void_id (r : SleepRet) : r = .void := by
  cases r; rfl

-- 5. Inlined Pure-ASCII Line-Slice Decoding Soundness
def isAsciiByte (b : Nat) : Bool := decide (b < 128)

def asciiFastOk (bs : List Nat) : Bool :=
  bs.all isAsciiByte

theorem asciiFastOk_implies_all_lt_128 (bs : List Nat) (hok : asciiFastOk bs = true) :
    ∀ b ∈ bs, b < 128 := by
  intro b hb
  unfold asciiFastOk at hok
  have h := List.all_eq_true.mp hok b hb
  unfold isAsciiByte at h
  exact of_decide_eq_true h

theorem nonAscii_forces_utf8_fallback (bs : List Nat) (b : Nat)
    (hb : b ∈ bs) (hge : b ≥ 128) :
    asciiFastOk bs = false := by
  cases h : asciiFastOk bs with
  | false => rfl
  | true =>
    have hlt := asciiFastOk_implies_all_lt_128 bs h b hb
    omega

theorem ascii_empty_slice_ok : asciiFastOk [] = true := rfl

end FiberIntrusiveTimerTailPark
