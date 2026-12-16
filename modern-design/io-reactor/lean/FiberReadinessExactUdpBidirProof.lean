/-
  protocol (runtime / runtime): Machine-Checked Proofs for
  Unified Zero-EAGAIN Readiness & Byte-Credit Protocol Across `read-exact`,
  `write-all`, `copy`, UDP Recv, and Armed-Gated Bidir Stall-Unblock Re-Check.

  Zero sorry, zero warnings, pure Lean 4 core (no Mathlib dependency).
-/

namespace FiberReadinessExactUdpBidir

-- ============================================================================
-- Part 1: Packed `r_state` Byte-Credit & EV_EOF Soundness (`read-exact`)
-- ============================================================================

/-- `avail = none` models `FIBER_IO_AVAIL_UNKNOWN` (EV_EOF or non-byte-stream);
    `avail = some k` models exact kqueue readable byte credit `k`. -/
structure RxState where
  bytes : Nat
  eof   : Bool
  ready : Bool
  gen   : Nat
  avail : Option Nat
deriving DecidableEq

/-- `fiber_io_st_consume_read`: decrements `avail` or clears `ready` iff
    `st.gen = seen` and `avail = some k` with `k > 0`. -/
def consumeRead (st : RxState) (seen n : Nat) : RxState :=
  if st.gen ≠ seen then st
  else match st.avail with
    | none => st
    | some 0 => st
    | some av =>
        if n ≥ av then { st with ready := false, avail := some 0 }
        else { st with avail := some (av - n) }

/-- Reactor byte arrival: advances `gen`, sets `ready = true`, updates `avail`. -/
def rxArriveBytes (st : RxState) (addB : Nat) : RxState :=
  { st with
    bytes := st.bytes + addB
    ready := true
    gen   := st.gen + 1
    avail := if st.eof then none else some (st.bytes + addB) }

/-- Reactor `EV_EOF` arrival: advances `gen`, sets `ready = true` and `avail = none`. -/
def rxArriveEof (st : RxState) : RxState :=
  { st with eof := true, ready := true, gen := st.gen + 1, avail := none }

/-- `fiber_io_st_clear_ready_at`: clears `ready` ONLY when `st.gen = seen`. -/
def clearReadyAt (st : RxState) (seen : Nat) : RxState :=
  if st.gen = seen then { st with ready := false, avail := some 0 } else st

/-- Exact consumption (`n = av`, `st.gen = seen`) clears `ready`, enabling zero-EAGAIN next round. -/
theorem consumeRead_exact_clears_ready (st : RxState) (av : Nat)
    (hav : st.avail = some av) (hpos : av > 0) :
    (consumeRead st st.gen av).ready = false := by
  unfold consumeRead
  have hne : ¬(st.gen ≠ st.gen) := fun h => h rfl
  simp only [hne, ite_false, hav]
  cases av with
  | zero => omega
  | succ k => simp

/-- Partial consumption (`n < av`) preserves `ready = true` and exact remaining credit `av - n`. -/
theorem consumeRead_partial_preserves_ready (st : RxState) (av n : Nat)
    (hav : st.avail = some av) (hlt : n < av) :
    (consumeRead st st.gen n).ready = st.ready ∧
    (consumeRead st st.gen n).avail = some (av - n) := by
  unfold consumeRead
  have hne : ¬(st.gen ≠ st.gen) := fun h => h rfl
  simp only [hne, ite_false, hav]
  cases av with
  | zero => omega
  | succ k =>
      have hge : ¬(n ≥ k + 1) := by omega
      simp [hge]

/-- `EV_EOF` (`avail = none`) is NEVER cleared by `consumeRead`, so trailing `read == 0` is never hidden. -/
theorem consumeRead_eof_preserves_ready (st : RxState) (seen n : Nat)
    (heof : st.avail = none) :
    (consumeRead st seen n).ready = st.ready := by
  unfold consumeRead
  by_cases h : st.gen ≠ seen <;> simp [h, heof]

/-- Stale `consumeRead` (`st.gen ≠ seen`) NEVER clobbers a concurrent reactor arrival. -/
theorem consumeRead_stale_no_clobber (st : RxState) (seen n : Nat)
    (hne : st.gen ≠ seen) :
    consumeRead st seen n = st := by
  unfold consumeRead
  simp [hne]

/-- Stale `clearReadyAt` (`st.gen ≠ seen`) NEVER clobbers a concurrent reactor publish. -/
theorem clearReadyAt_stale_no_clobber (st : RxState) (seen : Nat)
    (hne : st.gen ≠ seen) :
    (clearReadyAt st seen).ready = st.ready := by
  unfold clearReadyAt
  simp [hne]

/-- Any byte arrival strictly advances `gen`, invalidating any pre-arrival `seen` snapshot. -/
theorem rxArriveBytes_invalidates_seen (st : RxState) (addB seen : Nat)
    (hle : seen ≤ st.gen) :
    (rxArriveBytes st addB).gen ≠ seen := by
  unfold rxArriveBytes
  simp
  omega

/-- Any `EV_EOF` arrival strictly advances `gen` and forces `avail = none`. -/
theorem rxArriveEof_invalidates_seen_and_unknown (st : RxState) (seen : Nat)
    (hle : seen ≤ st.gen) :
    (rxArriveEof st).gen ≠ seen ∧ (rxArriveEof st).avail = none := by
  unfold rxArriveEof
  simp
  omega

-- ============================================================================
-- Part 2: Readiness-Gated UDP Fast Path (`byte_stream = 0`, `avail = UNKNOWN`)
-- ============================================================================

structure UdpState where
  qNormal : Nat
  qZero   : Nat
  ready   : Bool
  gen     : Nat
deriving DecidableEq

def udpArrive (st : UdpState) (addNorm addZero : Nat) : UdpState :=
  { qNormal := st.qNormal + addNorm
  , qZero   := st.qZero + addZero
  , ready   := true
  , gen     := st.gen + 1 }

def udpClearReadyAt (st : UdpState) (seen : Nat) : UdpState :=
  if st.gen = seen then { st with ready := false } else st

def udpRecvOne (st : UdpState) : UdpState :=
  if st.qNormal > 0 then { st with qNormal := st.qNormal - 1 }
  else if st.qZero > 0 then { st with qZero := st.qZero - 1 }
  else st

theorem udp_clearReadyAt_stale_no_clobber (st : UdpState) (seen : Nat)
    (hne : st.gen ≠ seen) :
    (udpClearReadyAt st seen).ready = st.ready := by
  unfold udpClearReadyAt
  simp [hne]

theorem udp_arrival_invalidates_seen (st : UdpState) (addN addZ seen : Nat)
    (hle : seen ≤ st.gen) :
    (udpArrive st addN addZ).gen ≠ seen := by
  unfold udpArrive
  simp
  omega

/-- Consuming a 64B datagram from a `64B + 0B` pair leaves the 0B datagram queued AND `ready = true`. -/
theorem udp_pair_preserves_zero_byte_datagram (st : UdpState)
    (hnorm : st.qNormal ≥ 1) (hzero : st.qZero ≥ 1) (hready : st.ready = true) :
    (udpRecvOne st).qZero ≥ 1 ∧ (udpRecvOne st).ready = true := by
  unfold udpRecvOne
  simp [Nat.zero_lt_of_lt hnorm, hzero, hready]

-- ============================================================================
-- Part 3: Armed-Gated `fiber_io_bidir_step_c` Stall-Unblock Re-Check
-- ============================================================================

structure BidirDir where
  skip : Bool
  seen : Nat
deriving DecidableEq

/-- `fiber_io_st_peek_ready_acq` returns `true` whenever `armed = false`. -/
def peekReadyAcq (armed readyBit : Bool) : Bool :=
  if !armed then true else readyBit

/-- Armed-gated opportunistic re-check in `fiber_io_bidir_step_c`. -/
def bidirRecheckArmed (d : BidirDir) (armed readyBit : Bool) : BidirDir :=
  if d.skip ∧ armed ∧ peekReadyAcq armed readyBit then { d with skip := false } else d

/-- An unarmed filter (`armed = false`, e.g., first `EVFILT_WRITE` `EAGAIN`) NEVER spuriously unblocks! -/
theorem bidir_unarmed_never_spurious_unblock (d : BidirDir) (readyBit : Bool) :
    bidirRecheckArmed d false readyBit = d := by
  unfold bidirRecheckArmed
  simp

/-- An armed filter whose readiness bit flipped to `true` unblocks immediately in-C. -/
theorem bidir_armed_ready_unblocks (d : BidirDir) (hs : d.skip = true) :
    (bidirRecheckArmed d true true).skip = false := by
  unfold bidirRecheckArmed peekReadyAcq
  simp [hs]

/-- An armed filter that is still not ready preserves `skip = true` AND the pre-EAGAIN `seen` guard. -/
theorem bidir_armed_not_ready_preserves_guard (d : BidirDir) :
    bidirRecheckArmed d true false = d := by
  unfold bidirRecheckArmed peekReadyAcq
  simp

/-- Park registration always detects any post-EAGAIN arrival (`seen < curGen`). -/
theorem bidir_park_detects_post_eagain_arrival (seen curGen : Nat) (hadv : seen < curGen) :
    curGen ≠ seen := by
  omega

end FiberReadinessExactUdpBidir
