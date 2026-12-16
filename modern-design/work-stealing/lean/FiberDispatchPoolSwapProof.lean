/-
  protocol (runtime / runtime):
  Machine-checked Lean 4 proofs for:
    (1) Batch-coalesced register-LIFO I/O dispatch task conservation & direct-out exclusivity
    (2) Spurious-wakeup-free steal gating
    (3) Fused single-barrier fk_pool pop-swap ownership & exact rollback
    (4) Nursery-proven SATB-only write barrier observational equivalence
    (5) Fast non-pair tag bypass exactness in fiber-recv!
    (6) UDP IPv4 peer-cache fast path soundness
-/

namespace FiberDispatchPoolSwap

/-- Batch-coalesced register-LIFO dispatch result. -/
structure BatchOut where
  directOut : Nat   -- 0 or 1
  ctxLifo   : Nat   -- 0 or 1
  dqLen     : Nat
  deriving Repr, DecidableEq

def runDispatchBatch (wantDirect : Bool) (slowN : Nat) (origLifo : Nat) (origDqLen : Nat) (woken : Nat) : BatchOut :=
  let totalReg := origLifo + woken
  let pushed   := if totalReg > 1 then totalReg - 1 else 0
  let hasCur   := if totalReg > 0 then 1 else 0
  let useDir   := wantDirect && (slowN == 0) && (origLifo == 0) && (woken > 0)
  { directOut := if useDir then hasCur else 0
  , ctxLifo   := if useDir then 0 else hasCur
  , dqLen     := origDqLen + pushed }

/-- Theorem 1: Exact task conservation across register-LIFO + single-release dq batching. -/
theorem dispatch_batch_conserves_tasks
    (wantDirect : Bool) (slowN origLifo origDqLen woken : Nat)
    (_hOrig : origLifo ≤ 1) :
    let out := runDispatchBatch wantDirect slowN origLifo origDqLen woken
    out.directOut + out.ctxLifo + out.dqLen = origLifo + origDqLen + woken := by
  simp only [runDispatchBatch]
  by_cases hDir : (wantDirect && (slowN == 0) && (origLifo == 0) && (woken > 0)) = true <;>
    simp [hDir] <;> split <;> split <;> omega

/-- Theorem 2: Direct-return register handoff leaves ctx.lifo empty and pushes woken - 1 tasks to dq. -/
theorem dispatch_direct_out_disjoint
    (origDqLen woken : Nat) (hW : woken ≥ 1) :
    let out := runDispatchBatch true 0 0 origDqLen woken
    out.directOut = 1 ∧ out.ctxLifo = 0 ∧ out.dqLen = origDqLen + (woken - 1) := by
  simp only [runDispatchBatch]
  have h1 : (decide (0 < woken)) = true := decide_eq_true (by omega)
  simp [h1]
  omega

/-- Steal wakeup gate: wake a sleeping carrier iff victim still has remaining tasks and no searcher is active. -/
def shouldWakeSteal (victimAvail searching : Nat) : Bool :=
  (victimAvail > 1) && (searching == 0)

/-- Theorem 3: Stealing the sole task (avail = 1) never fires a spurious sleeper wakeup;
    stealing with remaining work (avail >= 2) and zero active searchers always wakes a sleeper. -/
theorem steal_wake_no_spurious_empty (avail searching : Nat) :
    (avail = 1 → shouldWakeSteal avail searching = false) ∧
    (shouldWakeSteal avail searching = true → avail ≥ 2 ∧ searching = 0) ∧
    (avail ≥ 2 → searching = 0 → shouldWakeSteal avail searching = true) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h1; subst h1; simp [shouldWakeSteal]
  · intro hT
    simp only [shouldWakeSteal, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hT
    omega
  · intro h2 h0
    simp only [shouldWakeSteal, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    omega

/-- Fused single-barrier fk_pool pop-swap outcomes. -/
inductive SwapOutcome where
  | okJump
  | okRollback
  | cancelRecovered
  | cancelClaimed
  deriving Repr, DecidableEq

structure PoolState where
  rxfSlot  : Nat   -- 0 = empty, 1 = oldFk
  poolHead : Nat   -- 0 = empty, 1 = oldFk, 2 = poolNxt, 3 = lifoFk
  poolTail : Nat   -- 0 = empty, 2 = poolNxt
  poolLen  : Nat
  deriving Repr, DecidableEq

def execPoolSwap (oc : SwapOutcome) (lifoNursery tailNursery : Bool) : PoolState :=
  let effTail := if tailNursery then 2 else 0
  let effRem  := if tailNursery then 1 else 0
  match oc with
  | .okJump =>
      if lifoNursery then { rxfSlot := 1, poolHead := 3, poolTail := effTail, poolLen := effRem + 1 }
      else                { rxfSlot := 1, poolHead := 2, poolTail := 0,       poolLen := 1 }
  | .okRollback =>
      if lifoNursery then { rxfSlot := 1, poolHead := effTail, poolTail := 0, poolLen := effRem }
      else                { rxfSlot := 1, poolHead := 2,       poolTail := 0, poolLen := 1 }
  | .cancelRecovered =>
      { rxfSlot := 0, poolHead := 2, poolTail := 0, poolLen := 1 }
  | .cancelClaimed =>
      { rxfSlot := 0, poolHead := 2, poolTail := 0, poolLen := 1 }

def poolExactLen (st : PoolState) : Nat :=
  if st.poolHead == 0 then 0
  else if st.poolTail == 0 then 1
  else 2

/-- Theorem 4: Parked fk (id 1) is never aliased in ctx.fk_pool across all 4 swap/rollback/cancel paths,
    and poolLen always matches the exact number of nodes in ctx.fk_pool. -/
theorem pool_swap_preserves_ownership_and_len
    (oc : SwapOutcome) (lifoNursery tailNursery : Bool) :
    let st := execPoolSwap oc lifoNursery tailNursery
    (st.rxfSlot = 0 ∨ (st.poolHead ≠ st.rxfSlot ∧ st.poolTail ≠ st.rxfSlot)) ∧
    st.poolLen = poolExactLen st := by
  cases oc <;> cases lifoNursery <;> cases tailNursery <;> simp [execPoolSwap, poolExactLen]

/-- Full write barrier triggers generational slow path iff (valMemAlloc ∧ ¬containerInNursery)
    and triggers SATB barrier iff satbActive. -/
def fullBarrierNeeded (containerInNursery valMemAlloc satbActive : Bool) : Bool × Bool :=
  (satbActive, valMemAlloc && !containerInNursery)

def nurserySatbOnlyBarrier (satbActive : Bool) : Bool × Bool :=
  (satbActive, false)

/-- Theorem 5: For any nursery-proven %fiber-k container, SATB-only barrier is observationally
    identical to the full generational + SATB write barrier. -/
theorem nursery_barrier_elision_sound (valMemAlloc satbActive : Bool) :
    fullBarrierNeeded true valMemAlloc satbActive = nurserySatbOnlyBarrier satbActive := by
  cases valMemAlloc <;> cases satbActive <;> rfl

/-- Value classes for fiber-recv! fast non-pair tag bypass. -/
inductive RecvVal where
  | userNonPair
  | userPair
  | chEmpty
  | chClosedEmpty
  | chRetry
  | chWakeTx
  | chWakeRx
  deriving Repr, DecidableEq

def isPairVal : RecvVal → Bool
  | .userNonPair => false
  | _            => true

def recvDispatchSpec (v : RecvVal) : RecvVal := v

def recvDispatchFast (v : RecvVal) : RecvVal :=
  if v == .chEmpty then .chEmpty
  else if !isPairVal v then .userNonPair
  else if v == .chClosedEmpty then .chClosedEmpty
  else if v == .chRetry then .chRetry
  else if v == .chWakeTx then .chWakeTx
  else if v == .chWakeRx then .chWakeRx
  else .userPair

/-- Theorem 6: Fast non-pair tag bypass in fiber-recv! is 100% observationally equivalent to
    full 5-sentinel dispatch across all user and sentinel value classes. -/
theorem recv_nonpair_bypass_exact (v : RecvVal) :
    recvDispatchFast v = recvDispatchSpec v := by
  cases v <;> rfl

/-- Theorem 7: UDP IPv4 peer-cache fast hit returns cached host iff packet AF is IPv4,
    cache AF is IPv4, and IPv4 address matches. -/
def udpFastHit (pktAf cacheAf : Nat) (ipEq : Bool) : Bool :=
  (pktAf == 4) && (cacheAf == 4) && ipEq

theorem udp_peer_cache_hit_sound (pktAf cacheAf : Nat) (ipEq : Bool) :
    udpFastHit pktAf cacheAf ipEq = true ↔ (pktAf = 4 ∧ cacheAf = 4 ∧ ipEq = true) := by
  simp [udpFastHit, and_assoc]

end FiberDispatchPoolSwap
