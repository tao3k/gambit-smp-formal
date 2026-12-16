/-
  protocol (runtime / runtime):
  Lossless Shard-Coverage Token, Force-Cover Driver Honoring,
  Fused 2-FD 4-State Commit/Rollback, and Universal Secondary-Park Coverage.

  Pure Lean 4 core proof (zero Mathlib dependencies, complete proofs, zero warnings).
-/

namespace FiberLosslessCoverTokenForceDriver

inductive CoverResult where
  | noCover
  | gotCover
  deriving DecidableEq, Repr

inductive DriverOutcome where
  | harvested
  | parkedBlocking
  | abortedForLocalWorkAndReCovered
  | abortedForShutdown
  | allShardsAlreadyCovered
  deriving DecidableEq, Repr

inductive EntryState where
  | reg      -- 0
  | parked   -- 1
  | claimed  -- 2
  | early    -- 3
  deriving DecidableEq, Repr

/-- Result of `%parker-abort-wait!` returning `fiber_parker_leave_wait_ptr`. -/
def abortWaitReturn (coverWakingMatch : Bool) : CoverResult :=
  if coverWakingMatch then CoverResult.gotCover else CoverResult.noCover

/-- Whether a worker exiting wait with `res` preserves shard coverage responsibility. -/
def preservesCoverAfterAbort (res : CoverResult) (reEnsureCalled : Bool) : Bool :=
  match res with
  | CoverResult.noCover  => true
  | CoverResult.gotCover => reEnsureCalled

/-- `%io-park-and-poll-driver!` pre-acquire skip predicate. -/
def preAcquireSkips (caller0Done quiescent forceCover anyRemoteWork : Bool) : Bool :=
  caller0Done || quiescent || ((!forceCover) && anyRemoteWork)

/-- `%io-park-and-poll-driver!` post-acquire abort predicate. -/
def postAcquireAborts (caller0Done quiescent forceCover localWork anyRemoteWork : Bool) : Bool :=
  caller0Done || quiescent || (if forceCover then localWork else anyRemoteWork)

/-- post-acquire abort re-cover trigger. -/
def postAcquireReCovers (caller0Done quiescent : Bool) : Bool :=
  (!caller0Done) && (!quiescent)

/-- Fused 2-FD registration return code and post-state. -/
structure Fused2FdResult where
  rc          : Int       -- 1=parked, 0=early/retry, -1=fallback
  finalEst    : EntryState
  slot0Linked : Bool
  slot1Linked : Bool
  covered     : Bool
  deriving DecidableEq, Repr

/-- Exact transition model of `fiber_io_sel_reg_2fd`. -/
def runFused2Fd (bothArmed : Bool) (earlySignal : Bool) (casRemoveSucceeded : Bool) : Fused2FdResult :=
  if !bothArmed then
    -- Slot0 rolled back after storing EARLY(3); if CAS remove succeeded, reset est=0 for Scheme fallback.
    if casRemoveSucceeded then
      { rc := -1, finalEst := EntryState.reg, slot0Linked := false, slot1Linked := false, covered := false }
    else
      { rc := 0, finalEst := EntryState.early, slot0Linked := false, slot1Linked := false, covered := false }
  else if earlySignal then
    { rc := 0, finalEst := EntryState.early, slot0Linked := false, slot1Linked := false, covered := false }
  else
    { rc := 1, finalEst := EntryState.parked, slot0Linked := true, slot1Linked := true, covered := true }

/-- Multi-shard bitmask accumulation for 1..4 TCP select streams over `ns` shards. -/
def shardBit (s : Nat) : Nat := Nat.shiftLeft 1 s

def tcp4ShardMask (shards : List Nat) : Nat :=
  shards.foldl (fun acc s => Nat.lor acc (shardBit s)) 0

/-- 32-tick periodic uncovered-shard poll predicate (`(ticks & 31) == 31`). -/
def uncoveredPollDue (ticks : Nat) (driverFree : Bool) : Bool :=
  (ticks % 32 == 31) && driverFree

-- Theorem 1: `%parker-abort-wait!` returns `gotCover` iff this worker held a shard cover token.
theorem abort_wait_returns_got_cover_iff (m : Bool) :
    abortWaitReturn m = CoverResult.gotCover ↔ m = true := by
  cases m <;> simp [abortWaitReturn]

-- Theorem 2: Lossless abort-wait handoff preserves coverage whenever `reEnsureCalled = true` on `gotCover`.
theorem abort_wait_handoff_lossless (m : Bool) :
    preservesCoverAfterAbort (abortWaitReturn m) m = true := by
  cases m <;> simp [abortWaitReturn, preservesCoverAfterAbort]

-- Theorem 3: `force-cover? = true` NEVER skips pre-acquire due to remote peer work.
theorem force_cover_immune_to_remote_work_pre (anyRemote : Bool) :
    preAcquireSkips false false true anyRemote = false := by
  cases anyRemote <;> rfl

-- Theorem 4: `force-cover? = true` still honors `caller0Done` and `quiescent` exit immediately.
theorem force_cover_honors_shutdown_pre (c0 q anyRemote : Bool) (h : c0 = true ∨ q = true) :
    preAcquireSkips c0 q true anyRemote = true := by
  rcases h with rfl | rfl <;> simp [preAcquireSkips]

-- Theorem 5: `force-cover? = true` NEVER aborts post-acquire on remote work when local queues are empty.
theorem force_cover_immune_to_remote_work_post (anyRemote : Bool) :
    postAcquireAborts false false true false anyRemote = false := by
  cases anyRemote <;> rfl

-- Theorem 6: `force-cover? = true` aborts post-acquire on local work and re-publishes shard coverage.
theorem force_cover_local_abort_re_covers (anyRemote : Bool) :
    postAcquireAborts false false true true anyRemote = true ∧
    postAcquireReCovers false false = true := by
  cases anyRemote <;> simp [postAcquireAborts, postAcquireReCovers]

-- Theorem 7: Shutdown/quiescence abort never spuriously wakes cover sleepers.
theorem shutdown_abort_no_spurious_recover (c0 q : Bool) (h : c0 = true ∨ q = true) :
    postAcquireReCovers c0 q = false := by
  rcases h with rfl | rfl <;> simp [postAcquireReCovers]

-- Theorem 8: Fused 2-FD fast-path commit (`rc = 1`) guarantees PARKED state, both slots linked, and shard covered.
theorem fused_2fd_commit_sound :
    let r := runFused2Fd true false true
    r.rc = 1 ∧ r.finalEst = EntryState.parked ∧ r.slot0Linked = true ∧ r.slot1Linked = true ∧ r.covered = true := by
  simp [runFused2Fd]

-- Theorem 9: Fused 2-FD early-signal rollback (`rc = 0`) leaves zero linked slots and state EARLY.
theorem fused_2fd_early_rollback_sound (casOk : Bool) :
    let r := runFused2Fd true true casOk
    r.rc = 0 ∧ r.finalEst = EntryState.early ∧ r.slot0Linked = false ∧ r.slot1Linked = false := by
  simp [runFused2Fd]

-- Theorem 10: Fused 2-FD clean fallback (`rc = -1`) resets `est = reg (0)` with zero linked slots.
theorem fused_2fd_fallback_resets_reg :
    let r := runFused2Fd false false true
    r.rc = -1 ∧ r.finalEst = EntryState.reg ∧ r.slot0Linked = false ∧ r.slot1Linked = false := by
  simp [runFused2Fd]

-- Theorem 11: Fused 2-FD raced rollback (dispatcher already claimed slot0) converts `-1` to `0` (retry) with zero linked slots.
theorem fused_2fd_raced_rollback_converts_to_retry (early : Bool) :
    let r := runFused2Fd false early false
    r.rc = 0 ∧ r.finalEst = EntryState.early ∧ r.slot0Linked = false ∧ r.slot1Linked = false := by
  simp [runFused2Fd]

-- Theorem 12: Zero-syscall steady state when all shards are covered (`driverFree = false`),
-- and bounded <= 32 ticks polling latency when an armed shard is uncovered (`driverFree = true`).
theorem periodic_poll_zero_when_covered (t : Nat) :
    uncoveredPollDue t false = false := by
  simp [uncoveredPollDue]

theorem periodic_poll_fires_within_32_ticks (t : Nat) :
    ∃ k : Nat, k < 32 ∧ uncoveredPollDue (t + k) true = true := by
  refine ⟨31 - (t % 32), by omega, ?_⟩
  simp [uncoveredPollDue]
  omega

end FiberLosslessCoverTokenForceDriver
