/-
  protocol (runtime / runtime):
  Mechanized Lean 4 proofs (pure core, zero axioms, zero unproven placeholders)
  for:
   1. fiber_io_reactor_wait_owned saw_wake zero-event shard re-coverage
      (io/c-driver.scm:647-665) and timer-hijack shard re-coverage in
      %io-park-and-poll-driver! (io/reactor.scm:939-944),
   2. Disjointness, injectivity, and exact round-trip decoding of the fused
      %io-stream-read-exact! / fiber-fd-read-exact! / %io-stream-write! /
      %io-stream-write-all! return-code domains (io/stream.scm, io/fd.scm),
   3. Single-argument fused fiber-buf-flush! byte conservation, close-check
      safety, and full vs partial compaction invariant (io/buf.scm:609-642).
-/

namespace FiberWaitWakeTimerCoverStreamFdBufFusion

/-! ## Part 1: Wait-Owned Saw-Wake & Timer-Hijack Shard Coverage Handoff -/

structure ShardCoverState where
  armed       : Nat
  drvLocked   : Bool
  coverWaking : Nat
  parkedP     : Nat
  parkedE     : Nat
  activeOther : Nat
  stop        : Bool
deriving DecidableEq, Repr

def ensureShardCovered (st : ShardCoverState) : ShardCoverState :=
  if st.stop = true ∨ st.armed = 0 ∨ st.drvLocked = true ∨ st.coverWaking > 0 then
    st
  else if st.parkedP > 0 then
    { st with coverWaking := 2, parkedP := st.parkedP - 1 }
  else if st.parkedE > 0 then
    { st with coverWaking := 3, parkedE := st.parkedE - 1 }
  else
    st

def waitOwnedExitSawWake (st : ShardCoverState) (sawWake : Bool) : ShardCoverState :=
  let released := { st with drvLocked := false, activeOther := st.activeOther + 1 }
  if sawWake = true ∧ st.stop = false then
    ensureShardCovered released
  else
    released

def waitOwnedExitTimeout (st : ShardCoverState) (timerWokeLifo : Bool) : ShardCoverState :=
  let released := { st with drvLocked := false, activeOther := st.activeOther + 1 }
  if timerWokeLifo = true then
    ensureShardCovered released
  else
    released

theorem ensureShardCovered_restores_when_sleeper (st : ShardCoverState)
    (hRun : st.stop = false)
    (hSleep : st.parkedP > 0 ∨ st.parkedE > 0) :
    (ensureShardCovered st).armed = 0 ∨
    (ensureShardCovered st).drvLocked = true ∨
    (ensureShardCovered st).coverWaking > 0 := by
  unfold ensureShardCovered
  by_cases h0 : st.stop = true ∨ st.armed = 0 ∨ st.drvLocked = true ∨ st.coverWaking > 0
  · simp [h0]
    rcases h0 with hStop | hRest
    · rw [hRun] at hStop; cases hStop
    · exact hRest
  · simp [h0]
    by_cases hp : st.parkedP > 0
    · simp [hp]
    · simp [hp]
      have he : st.parkedE > 0 := by
        cases hSleep with
        | inl h => exact absurd h hp
        | inr h => exact h
      simp [he]

theorem waitOwnedExitSawWake_covers_when_sleeper (st : ShardCoverState)
    (hRun : st.stop = false)
    (hSleep : st.parkedP > 0 ∨ st.parkedE > 0) :
    let st' := waitOwnedExitSawWake st true
    st'.armed = 0 ∨ st'.drvLocked = true ∨ st'.coverWaking > 0 := by
  dsimp only [waitOwnedExitSawWake]
  simp [hRun]
  exact ensureShardCovered_restores_when_sleeper
    { st with drvLocked := false, activeOther := st.activeOther + 1, stop := false } rfl hSleep

theorem waitOwnedExitTimeout_timer_covers_when_sleeper (st : ShardCoverState)
    (hRun : st.stop = false)
    (hSleep : st.parkedP > 0 ∨ st.parkedE > 0) :
    let st' := waitOwnedExitTimeout st true
    st'.armed = 0 ∨ st'.drvLocked = true ∨ st'.coverWaking > 0 := by
  dsimp only [waitOwnedExitTimeout]
  simp
  exact ensureShardCovered_restores_when_sleeper
    { st with drvLocked := false, activeOther := st.activeOther + 1 } hRun hSleep

theorem waitOwnedExitTimeout_idle_zero_wakes (st : ShardCoverState) :
    (waitOwnedExitTimeout st false).parkedP = st.parkedP ∧
    (waitOwnedExitTimeout st false).parkedE = st.parkedE := by
  simp [waitOwnedExitTimeout]

theorem waitOwnedExitSawWake_stopped_zero_wakes (st : ShardCoverState) (hStop : st.stop = true) :
    (waitOwnedExitSawWake st true).parkedP = st.parkedP ∧
    (waitOwnedExitSawWake st true).parkedE = st.parkedE := by
  simp [waitOwnedExitSawWake, hStop]

/-! ## Part 2: Stream & FD Fused Return-Code Domain Disjointness & Round-Trip -/

def PARTIAL_BASE : Int := 100000000
def SEEN_BASE    : Int := -1000000
def WRITE_CLOSED : Int := -999999

def encSeenGen (seen : Int) : Int := SEEN_BASE - (seen + 1)
def decSeenGen (rc : Int)   : Int := (SEEN_BASE - rc) - 1

def encPartial (got : Int)  : Int := PARTIAL_BASE + got
def decPartial (rc : Int)   : Int := rc - PARTIAL_BASE

theorem seenGen_roundtrip (seen : Int) :
    decSeenGen (encSeenGen seen) = seen := by
  unfold decSeenGen encSeenGen SEEN_BASE
  omega

theorem seenGen_in_range (seen : Int) (hGe : seen ≥ -1) :
    encSeenGen seen ≤ SEEN_BASE := by
  unfold encSeenGen SEEN_BASE
  omega

theorem seenGen_injective (g1 g2 : Int) (h : encSeenGen g1 = encSeenGen g2) :
    g1 = g2 := by
  unfold encSeenGen SEEN_BASE at h
  omega

theorem partial_roundtrip (got : Int) :
    decPartial (encPartial got) = got := by
  unfold decPartial encPartial PARTIAL_BASE
  omega

theorem partial_disjoint_from_exact (exactN got : Int)
    (hExact : 0 ≤ exactN ∧ exactN < PARTIAL_BASE)
    (hGot : 0 < got ∧ got < PARTIAL_BASE) :
    exactN ≠ encPartial got := by
  unfold encPartial PARTIAL_BASE at *
  omega

theorem writeClosed_disjoint_from_errno (err : Int) (hErr : 1 ≤ err ∧ err < 999997) :
    WRITE_CLOSED ≠ -2 - err := by
  unfold WRITE_CLOSED
  omega

theorem writeClosed_disjoint_from_seenGen (seen : Int) (hGe : seen ≥ -1) :
    WRITE_CLOSED ≠ encSeenGen seen := by
  unfold WRITE_CLOSED encSeenGen SEEN_BASE
  omega

theorem errno_disjoint_from_seenGen (err seen : Int)
    (hErr : 1 ≤ err ∧ err < 999997) (hGe : seen ≥ -1) :
    -2 - err ≠ encSeenGen seen := by
  unfold encSeenGen SEEN_BASE
  omega

/-! ## Part 3: Single-Arg Fused fiber-buf-flush! Byte Conservation & Close Safety -/

structure FlushState where
  len     : Nat
  flushed : Nat
  fdc     : Bool
  hc      : Bool
deriving DecidableEq, Repr

inductive FlushOutcome where
  | closed
  | full (next : FlushState)
  | partialOk (next : FlushState) (rem : Nat)
deriving DecidableEq, Repr

def flushFastStep (st : FlushState) (wrote : Nat) : FlushOutcome :=
  if st.fdc = true ∨ st.hc = true then
    FlushOutcome.closed
  else if wrote = st.len then
    FlushOutcome.full { st with len := 0, flushed := st.flushed + wrote }
  else if wrote < st.len then
    let rem := st.len - wrote
    FlushOutcome.partialOk { st with len := rem, flushed := st.flushed + wrote } rem
  else
    FlushOutcome.full { st with len := 0, flushed := st.flushed + st.len }

theorem flushFastStep_rejects_closed (st : FlushState) (wrote : Nat)
    (hCl : st.fdc = true ∨ st.hc = true) :
    flushFastStep st wrote = FlushOutcome.closed := by
  unfold flushFastStep
  simp [hCl]

theorem flushFastStep_full_conserves_bytes (st : FlushState)
    (hOpen : st.fdc = false ∧ st.hc = false) :
    match flushFastStep st st.len with
    | FlushOutcome.full st' => st'.len = 0 ∧ st'.flushed + st'.len = st.flushed + st.len
    | _ => False := by
  unfold flushFastStep
  simp [hOpen.1, hOpen.2]

theorem flushFastStep_partial_conserves_bytes (st : FlushState) (wrote : Nat)
    (hOpen : st.fdc = false ∧ st.hc = false)
    (hLt : wrote < st.len) :
    match flushFastStep st wrote with
    | FlushOutcome.partialOk st' rem =>
        rem = st.len - wrote ∧ st'.len = rem ∧ st'.flushed + st'.len = st.flushed + st.len
    | _ => False := by
  unfold flushFastStep
  have hNe : wrote ≠ st.len := Nat.ne_of_lt hLt
  simp [hOpen.1, hOpen.2, hNe, hLt]
  omega

end FiberWaitWakeTimerCoverStreamFdBufFusion
