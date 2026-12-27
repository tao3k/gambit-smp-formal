/-
  protocol (runtime / runtime):
  Mechanized Lean 4 proofs (pure core, zero axioms, zero unproven placeholders)
  for:
   1. fiber_io_reactor_acquire_or_poll 2-round spin + early-abort shard coverage
      restoration (io/c-driver.scm:613-624),
   2. Early qlen==4 P-core-first bounded batch wake respecting in-flight km
      (spawn.scm:668-683),
   3. Fused fiber-buf-read-line! seen_gen fixnum encoding injectivity/decoding
      and sentinel disjointness, fiber-buf-flush! closed sentinel disjointness,
      and fiber-buf-write-string! buffer-bounds & non-ASCII rollback preservation
      (io/buf.scm).
-/

namespace FiberEarlySpawnWakeAcquireAbortCoverBufFusion

/-! ## Part 1: Pre-sleep acquire_or_poll early-abort shard coverage -/

structure ShardState where
  armed       : Nat
  drvLocked   : Bool
  coverWaking : Nat
  parkedP     : Nat
  parkedE     : Nat
  activeOther : Nat
deriving DecidableEq, Repr

def shardCoveredOrActive (st : ShardState) : Prop :=
  st.armed = 0 ∨ st.drvLocked = true ∨ st.coverWaking > 0 ∨ st.activeOther > 0

def ensureShardCovered (st : ShardState) : ShardState :=
  if st.armed = 0 ∨ st.drvLocked = true ∨ st.coverWaking > 0 then
    st
  else if st.parkedP > 0 then
    { st with coverWaking := 2, parkedP := st.parkedP - 1 }
  else if st.parkedE > 0 then
    { st with coverWaking := 3, parkedE := st.parkedE - 1 }
  else
    st

def acquireEarlyAbort (st : ShardState) : ShardState :=
  let released := { st with drvLocked := false, activeOther := st.activeOther + 1 }
  ensureShardCovered released

theorem ensureShardCovered_preserves_armed (st : ShardState) :
    (ensureShardCovered st).armed = st.armed := by
  unfold ensureShardCovered
  split <;> try rfl
  split <;> try rfl
  split <;> rfl

theorem ensureShardCovered_restores_when_sleeper (st : ShardState)
    (hSleep : st.parkedP > 0 ∨ st.parkedE > 0) :
    (ensureShardCovered st).armed = 0 ∨
    (ensureShardCovered st).drvLocked = true ∨
    (ensureShardCovered st).coverWaking > 0 := by
  unfold ensureShardCovered
  by_cases h0 : st.armed = 0 ∨ st.drvLocked = true ∨ st.coverWaking > 0
  · simp [h0]
  · simp [h0]
    by_cases hp : st.parkedP > 0
    · simp [hp]
    · simp [hp]
      have he : st.parkedE > 0 := by
        cases hSleep with
        | inl h => exact absurd h hp
        | inr h => exact h
      simp [he]

theorem acquireEarlyAbort_never_leaves_deadlock (st : ShardState) :
    shardCoveredOrActive (acquireEarlyAbort st) := by
  unfold acquireEarlyAbort shardCoveredOrActive ensureShardCovered
  right; right; right
  dsimp only
  split
  · simp
  · split
    · simp
    · split <;> simp

theorem acquireEarlyAbort_releases_lock (st : ShardState) :
    (acquireEarlyAbort st).drvLocked = false := by
  unfold acquireEarlyAbort ensureShardCovered
  dsimp only
  split <;> try rfl
  split <;> try rfl
  split <;> rfl

/-! ## Part 2: Early qlen == 4 bounded batch wake (spawn.scm) -/

def isBatchWake (qlen tail : Nat) : Bool :=
  (qlen == 4) || (qlen == 8) || (qlen == 11) || ((qlen >= 16) && ((tail % 16) == 0))

def batchWakeWant (qlen : Nat) : Nat :=
  if qlen > 16 then 16 else qlen

def tierWakeClaim (parked waking want : Nat) : Nat :=
  let delta := want - waking
  if parked < delta then parked else delta

theorem batchWake_fires_at_4 (tail : Nat) : isBatchWake 4 tail = true := by
  simp [isBatchWake]

theorem batchWakeWant_bounded (qlen : Nat) : batchWakeWant qlen ≤ 16 := by
  unfold batchWakeWant
  split <;> omega

theorem tierWakeClaim_le_parked (parked waking want : Nat) :
    tierWakeClaim parked waking want ≤ parked := by
  unfold tierWakeClaim
  dsimp only
  split <;> omega

theorem tierWakeClaim_no_overwake (parked waking want : Nat) :
    waking + tierWakeClaim parked waking want ≤ max waking want := by
  unfold tierWakeClaim
  dsimp only
  split <;> omega

/-! ## Part 3: Buffered I/O C-fusion invariants (io/buf.scm) -/

def encodeSeenGen (seen : Int) : Int :=
  -1000000 - (seen + 1)

def decodeSeenGen (rc : Int) : Int :=
  (-1000000 - rc) - 1

theorem encodeSeenGen_roundtrip (seen : Int) :
    decodeSeenGen (encodeSeenGen seen) = seen := by
  unfold encodeSeenGen decodeSeenGen
  omega

theorem encodeSeenGen_injective (s1 s2 : Int)
    (h : encodeSeenGen s1 = encodeSeenGen s2) : s1 = s2 := by
  have h1 := congrArg decodeSeenGen h
  rw [encodeSeenGen_roundtrip, encodeSeenGen_roundtrip] at h1
  exact h1

theorem encodeSeenGen_disjoint_from_status (seen : Int) (hLo : -1 ≤ seen) :
    encodeSeenGen seen ≤ -1000000 := by
  unfold encodeSeenGen
  omega

theorem flush_closed_sentinel_disjoint (n err : Int)
    (hn : 0 ≤ n) (herr : 0 < err) (herrMax : err < 100000) :
    (-1000000 : Int) ≠ n ∧ (-1000000 : Int) ≠ -1 ∧ (-1000000 : Int) ≠ (-2 - err) := by
  omega

def writeStringFast (len cap n : Nat) (asciiOk : Bool) : Nat × Int :=
  if n = 0 then (len, 0)
  else if n ≤ cap - len ∧ asciiOk = true then (len + n, (n : Int))
  else (len, -1)

theorem writeStringFast_preserves_bounds (len cap n : Nat) (asciiOk : Bool)
    (hBound : len ≤ cap) :
    (writeStringFast len cap n asciiOk).1 ≤ cap := by
  unfold writeStringFast
  split
  · exact hBound
  · split
    · rename_i h
      omega
    · exact hBound

theorem writeStringFast_nonascii_rollback (len cap n : Nat) (hPos : 0 < n) :
    writeStringFast len cap n false = (len, -1) := by
  unfold writeStringFast
  have hne : n ≠ 0 := by omega
  simp [hne]

end FiberEarlySpawnWakeAcquireAbortCoverBufFusion
