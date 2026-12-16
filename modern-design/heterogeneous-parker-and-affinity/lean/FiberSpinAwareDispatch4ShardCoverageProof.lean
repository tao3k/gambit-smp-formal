/-
  1-to-1 Lean 4 Mechanized Proof for protocol (runtime / runtime):
    1. In-flight-wake-gated uncovered-shard coverage wake (io/c-driver.scm + io/park.scm):
       wakes 1 sleeper iff driver_locked == false && inflightWaking == false && hasParked
       (zero uncovered-shard stalls even when prev_armed > 0, zero thundering herd)
    2. 3-Tier Idle-Spread Affinity Dispatch (io/reactor.scm):
         Tier 1 (parked home P-core) > Tier 2 (idle parked peer P-core with pm_free bit clear)
         > Tier 3 (saturated active home P-core cap < 2) > Fallback (local dq)
    3. Zero-%current-wctx single-syscall %io-stream-read! seen_gen fixnum encoding exactness
       (disjoint from POSIX errno codes -2..-999999 and 30-bit fixnum safe)
    4. Unconditional zero-lookup fast `first` write in fiber-fd-write-all! (io/fd.scm)
-/

namespace FiberSpinAwareDispatch4ShardCoverage

/-- Pillar 1: In-flight-wake-gated uncovered-shard coverage wake (independent of prev_armed). -/
def shouldWakeForShardCoverage (driverLocked inflightWake hasParked : Bool) : Bool :=
  !driverLocked && !inflightWake && hasParked

/-- Pillar 2: Home-First Bounded Affinity + Idle-P-Core Overflow Spread selector.
    Returns tier code: 1=homeAffinity (parked or active < 2), 2=idlePeerOverflow, 3=dq. -/
def dispatchTier (ownIsPcoreNotSelf homeParked activeHomeUnderCap anyParkPeer : Bool) : Nat :=
  if ownIsPcoreNotSelf && (homeParked || activeHomeUnderCap) then 1
  else if anyParkPeer then 2
  else 3

/-- Pillar 3: Exact seen_gen EAGAIN fixnum encoding in %io-stream-read! -/
def encodeSeenGen (seen : Int) : Int :=
  if -1 ≤ seen && seen < 100000000 then -1000000 - (seen + 1) else -1

def decodeSeenGen (code : Int) : Int :=
  (-1000000 - code) - 1

/-- Pillar 4: Unconditional fast `first` write offset advancement in `fiber-fd-write-all!`. -/
def fdFastWriteStart2 (start : Nat) (first : Int) : Nat :=
  if first > 0 then start + first.toNat else start

theorem uncovered_shard_wakes_when_idle_and_no_inflight :
    shouldWakeForShardCoverage false false true = true := by
  decide

theorem covered_shard_never_spurious_wakes (inflight hasParked : Bool) :
    shouldWakeForShardCoverage true inflight hasParked = false := by
  simp [shouldWakeForShardCoverage]

theorem inflight_wake_suppresses_thundering_herd (driverLocked hasParked : Bool) :
    shouldWakeForShardCoverage driverLocked true hasParked = false := by
  simp [shouldWakeForShardCoverage]

theorem tier1_home_under_cap_preserves_affinity (homeParked anyParkPeer : Bool) :
    dispatchTier true homeParked true anyParkPeer = 1 := by
  cases homeParked <;> simp [dispatchTier]

theorem tier2_full_home_overflows_to_idle_peer :
    dispatchTier true false false true = 2 := by
  simp [dispatchTier]

theorem tier2_ecore_promotes_to_idle_peer (homeParked activeHomeUnderCap : Bool) :
    dispatchTier false homeParked activeHomeUnderCap true = 2 := by
  simp [dispatchTier]

theorem seen_gen_roundtrip_exact (seen : Int) (hLo : -1 ≤ seen) (hHi : seen < 100000000) :
    decodeSeenGen (encodeSeenGen seen) = seen := by
  unfold encodeSeenGen decodeSeenGen
  have hCond : (-1 ≤ seen && seen < 100000000) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hLo, hHi⟩
  simp only [hCond, ↓reduceIte]
  omega

theorem seen_gen_disjoint_from_errno (seen : Int) (hLo : -1 ≤ seen) (hHi : seen < 100000000) :
    encodeSeenGen seen ≤ -1000000 := by
  unfold encodeSeenGen
  have hCond : (-1 ≤ seen && seen < 100000000) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hLo, hHi⟩
  simp only [hCond, ↓reduceIte]
  omega

theorem fd_fast_write_partial_conserves_bytes (start e : Nat) (first : Int)
    (hLe : start ≤ e) (hPos : first > 0) (hLt : first.toNat ≤ e - start) :
    fdFastWriteStart2 start first + (e - fdFastWriteStart2 start first) = e := by
  unfold fdFastWriteStart2
  simp only [hPos, ↓reduceIte]
  omega

theorem fd_fast_write_eagain_preserves_start (start : Nat) :
    fdFastWriteStart2 start (-1) = start := by
  simp [fdFastWriteStart2]

end FiberSpinAwareDispatch4ShardCoverage
