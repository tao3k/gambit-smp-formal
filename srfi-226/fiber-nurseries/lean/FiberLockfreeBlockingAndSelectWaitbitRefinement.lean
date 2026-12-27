--
-- Lock-Free Blocking-Offload Pool & Select Wait-Bit Clearing Refinement (Lean 4)

namespace FiberLockfreeBlockingAndSelectWaitbitRefinement

structure PoolState where
  maxWorkers : Nat
  queueLen   : Nat
  submitted  : Nat
  completed  : Nat
  workers    : Nat
  busy       : Nat
  idle       : Nat
  closed     : Bool
  signaled   : Bool
  deriving Repr

def poolInv (p : PoolState) : Prop :=
  p.maxWorkers ≥ 1 ∧
  p.workers ≤ p.maxWorkers ∧
  p.busy + p.idle ≤ p.workers ∧
  p.submitted = p.queueLen + p.busy + p.completed ∧
  (p.queueLen > 0 → p.idle < p.workers ∨ p.signaled = true)

def bpSubmit (p : PoolState) : PoolState :=
  let newQ := p.queueLen + 1
  let needSpawn := p.workers < p.maxWorkers ∧ p.idle = 0 ∧
                   (p.workers = 0 ∨ (p.busy ≥ p.workers ∧ newQ > p.workers))
  { p with
    queueLen := newQ
    submitted := p.submitted + 1
    workers := if needSpawn then p.workers + 1 else p.workers
    signaled := if p.idle > 0 then true else p.signaled }

def bpWorkerTake (p : PoolState) : PoolState :=
  { p with
    queueLen := p.queueLen - 1
    busy := p.busy + 1 }

def bpWorkerComplete (p : PoolState) : PoolState :=
  { p with
    busy := p.busy - 1
    completed := p.completed + 1 }

def bpWorkerPark (p : PoolState) : PoolState :=
  { p with
    idle := p.idle + 1 }

theorem bp_submit_preserves_inv (p : PoolState) (h : poolInv p) :
    poolInv (bpSubmit p) := by
  rcases h with ⟨hm, hw, hbi, hcons, _⟩
  by_cases hs : p.workers < p.maxWorkers ∧ p.idle = 0 ∧
                (p.workers = 0 ∨ (p.busy ≥ p.workers ∧ p.queueLen + 1 > p.workers))
  · have hpos : p.idle = 0 := hs.2.1
    have hstep : bpSubmit p =
        { p with queueLen := p.queueLen + 1, submitted := p.submitted + 1,
                 workers := p.workers + 1 } := by
      simp [bpSubmit, hs]
    rw [hstep]
    unfold poolInv; dsimp only
    refine ⟨hm, by omega, by omega, by omega, fun _ => Or.inl (by omega)⟩
  · by_cases hi : p.idle > 0
    · have hstep : bpSubmit p =
          { p with queueLen := p.queueLen + 1, submitted := p.submitted + 1,
                   signaled := true } := by
        simp [bpSubmit, hs, hi]
      rw [hstep]
      unfold poolInv; dsimp only
      refine ⟨hm, hw, hbi, by omega, fun _ => Or.inr rfl⟩
    · have hi0 : p.idle = 0 := by omega
      have hwnz : p.workers > 0 := by
        rcases Nat.eq_zero_or_pos p.workers with hw0 | hgt
        · exact False.elim (hs ⟨by omega, hi0, Or.inl hw0⟩)
        · exact hgt
      have hstep : bpSubmit p =
          { p with queueLen := p.queueLen + 1, submitted := p.submitted + 1 } := by
        simp [bpSubmit, hs, hi]
      rw [hstep]
      unfold poolInv; dsimp only
      refine ⟨hm, hw, hbi, by omega, fun _ => Or.inl (by omega)⟩

theorem bp_take_preserves_inv (p : PoolState) (h : poolInv p)
    (hq : p.queueLen > 0) (ha : p.busy + p.idle < p.workers) :
    poolInv (bpWorkerTake p) := by
  rcases h with ⟨hm, hw, hbi, hcons, _⟩
  unfold bpWorkerTake poolInv
  dsimp only
  refine ⟨hm, hw, by omega, by omega, fun _ => Or.inl (by omega)⟩

theorem bp_complete_preserves_inv (p : PoolState) (h : poolInv p)
    (hb : p.busy > 0) :
    poolInv (bpWorkerComplete p) := by
  rcases h with ⟨hm, hw, hbi, hcons, hwake⟩
  unfold bpWorkerComplete poolInv
  dsimp only
  refine ⟨hm, hw, by omega, by omega, hwake⟩

theorem bp_park_preserves_inv (p : PoolState) (h : poolInv p)
    (hq : p.queueLen = 0) (ha : p.busy + p.idle < p.workers) :
    poolInv (bpWorkerPark p) := by
  rcases h with ⟨hm, hw, hbi, hcons, _⟩
  unfold bpWorkerPark poolInv
  dsimp only
  refine ⟨hm, hw, by omega, by omega, fun hgt => by omega⟩

-- Part 2: Channel Select Wait-Bit Soundness & Zero-Stale-Bit Invariant
structure ChWaitState where
  directWaiters : Nat
  selWaiters    : Nat
  waitBit       : Bool
  deriving Repr

def chWaitInv (c : ChWaitState) : Prop :=
  (c.directWaiters + c.selWaiters > 0 → c.waitBit = true) ∧
  (c.directWaiters = 0 ∧ c.selWaiters = 0 → c.waitBit = false)

def chSelectUnregister (c : ChWaitState) : ChWaitState :=
  let ns := c.selWaiters - 1
  { c with
    selWaiters := ns
    waitBit := if c.directWaiters = 0 ∧ ns = 0 then false else c.waitBit }

theorem ch_select_unregister_preserves_inv (c : ChWaitState) (h : chWaitInv c)
    (hs : c.selWaiters > 0) :
    chWaitInv (chSelectUnregister c) := by
  rcases h with ⟨hset, _⟩
  have hbit : c.waitBit = true := hset (by omega)
  unfold chSelectUnregister chWaitInv
  dsimp only
  by_cases hempty : c.directWaiters = 0 ∧ c.selWaiters - 1 = 0
  · have hite : (if c.directWaiters = 0 ∧ c.selWaiters - 1 = 0 then false else c.waitBit) = false := by
      simp [hempty]
    rw [hite]
    exact ⟨fun hgt => by omega, fun _ => rfl⟩
  · have hite : (if c.directWaiters = 0 ∧ c.selWaiters - 1 = 0 then false else c.waitBit) = c.waitBit := by
      simp [hempty]
    rw [hite]
    exact ⟨fun _ => hbit, fun h0 => False.elim (hempty h0)⟩

end FiberLockfreeBlockingAndSelectWaitbitRefinement
