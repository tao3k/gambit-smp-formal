/-
  protocol (runtime / runtime):
  Dedicated Per-Shard Driver-Coverage Token Protocol & Full-Chunk Streaming
  Read-Credit Preservation — Machine-Checked Lean 4 Core Proof (0 sorry).
-/

namespace FiberShardCoverStreamCredit

inductive CoverToken where
  | idle
  | claiming
  | assigned (wid : Nat)
  deriving DecidableEq, Repr

inductive WorkerParkState where
  | awake
  | parked
  | wakingInbox
  | wakingCover
  deriving DecidableEq, Repr

structure ShardCoverState where
  armed : Bool
  driverLocked : Bool
  token : CoverToken
  deriving DecidableEq, Repr

/-- Dekker publication outcome when producer writes `assigned wid` and reads `stillKm`. -/
def publishCover (stillKm : Bool) (wid : Nat) : CoverToken :=
  if stillKm then CoverToken.assigned wid else CoverToken.idle

/-- Worker exit from parker clears any matching `assigned wid` token. -/
def leaveClearToken (tok : CoverToken) (wid : Nat) : CoverToken :=
  match tok with
  | CoverToken.assigned w => if w == wid then CoverToken.idle else tok
  | other => other

/-- Worker exit returns `gotCover = true` iff it cleared its own assigned token. -/
def leaveGotCover (tok : CoverToken) (wid : Nat) : Bool :=
  match tok with
  | CoverToken.assigned w => w == wid
  | _ => false

/-- Driver acquisition unconditionally clears `cover_waking` to `idle`. -/
def acquireShard (sh : ShardCoverState) : ShardCoverState :=
  { sh with driverLocked := true, token := CoverToken.idle }

/-- Coverage token admission gate: immune to `km` (inbox-routed wakes),
    capped strictly by `token == idle` and `armed && !driverLocked`. -/
def canClaimCover (sh : ShardCoverState) (hasParked : Bool) : Bool :=
  sh.armed && !sh.driverLocked && (sh.token == CoverToken.idle) && hasParked

/-- Read-credit availability state (`none` = UNKNOWN, `some av` = exact credit). -/
structure ReadCreditState where
  gen : Nat
  ready : Bool
  avail : Option Nat
  deriving DecidableEq, Repr

/-- Exact `fiber_io_st_consume_read` transition. -/
def consumeRead (st : ReadCreditState) (seenGen n reqLen : Nat) : ReadCreditState :=
  if st.gen != seenGen then
    st
  else
    match st.avail with
    | none => st
    | some 0 => st
    | some av =>
      if n >= av then
        if reqLen >= 4096 && n >= reqLen then
          { st with avail := none }
        else
          { st with ready := false, avail := some 0 }
      else
        { st with avail := some (av - n) }

-- Theorem 1: Dekker non-leakage when worker already exited before publish.
theorem dekker_no_leak_if_worker_left (wid : Nat) :
    publishCover false wid = CoverToken.idle := by
  rfl

-- Theorem 2: Dekker non-leakage when worker leaves after publish.
theorem dekker_no_leak_if_worker_leaves_after (wid : Nat) :
    leaveClearToken (publishCover true wid) wid = CoverToken.idle := by
  simp [publishCover, leaveClearToken]

-- Theorem 3: Worker leaving after publish receives dedicated cover role.
theorem dekker_worker_gets_cover_role (wid : Nat) :
    leaveGotCover (publishCover true wid) wid = true := by
  simp [publishCover, leaveGotCover]

-- Theorem 4: Unrelated worker leaving never clears another worker's token.
theorem leave_unrelated_preserves_token (w1 w2 : Nat) (h : w1 ≠ w2) :
    leaveClearToken (CoverToken.assigned w1) w2 = CoverToken.assigned w1 := by
  simp [leaveClearToken, beq_iff_eq, h]

-- Theorem 5: Unrelated worker leaving never steals cover role.
theorem leave_unrelated_no_cover_role (w1 w2 : Nat) (h : w1 ≠ w2) :
    leaveGotCover (CoverToken.assigned w1) w2 = false := by
  simp [leaveGotCover, h]

-- Theorem 6: Acquiring shard driver clears any pending cover token.
theorem acquire_clears_token (sh : ShardCoverState) :
    (acquireShard sh).token = CoverToken.idle ∧ (acquireShard sh).driverLocked = true := by
  simp [acquireShard]

-- Theorem 7: Single-wake thundering-herd cap — once claiming or assigned, second claim rejected.
theorem no_duplicate_claim_when_claiming (a d hp : Bool) :
    canClaimCover { armed := a, driverLocked := d, token := CoverToken.claiming } hp = false := by
  simp [canClaimCover]

theorem no_duplicate_claim_when_assigned (a d hp : Bool) (wid : Nat) :
    canClaimCover { armed := a, driverLocked := d, token := CoverToken.assigned wid } hp = false := by
  simp [canClaimCover]

-- Theorem 8: Covered shard never wakes extra sleepers.
theorem covered_shard_never_claims (a hp : Bool) (tok : CoverToken) :
    canClaimCover { armed := a, driverLocked := true, token := tok } hp = false := by
  simp [canClaimCover]

-- Theorem 9: Armed uncovered shard with a parked worker is always claimable regardless of km.
theorem uncovered_armed_shard_claimable :
    canClaimCover { armed := true, driverLocked := false, token := CoverToken.idle } true = true := by
  rfl

-- Theorem 10: Full bulk streaming read (>= 4096, n >= reqLen, n >= av) preserves r_ready
-- and widens avail to UNKNOWN (none).
theorem full_bulk_read_preserves_ready
    (gen av n reqLen : Nat) (hav : av > 0) (hn : n >= av) (hreq : reqLen >= 4096) (hfull : n >= reqLen) :
    let st : ReadCreditState := { gen := gen, ready := true, avail := some av }
    let st' := consumeRead st gen n reqLen
    st'.ready = true ∧ st'.avail = none ∧ st'.gen = gen := by
  have hav0 : av ≠ 0 := Nat.ne_of_gt hav
  cases av with
  | zero => contradiction
  | succ k =>
    simp [consumeRead, hn, hreq, hfull]

-- Theorem 11: Small RPC read (reqLen < 4096) draining credit clears r_ready (zero-EAGAIN preserved).
theorem small_rpc_read_clears_ready
    (gen av n reqLen : Nat) (hav : av > 0) (hn : n >= av) (hsmall : reqLen < 4096) :
    let st : ReadCreditState := { gen := gen, ready := true, avail := some av }
    let st' := consumeRead st gen n reqLen
    st'.ready = false ∧ st'.avail = some 0 := by
  have hnot : ¬ (reqLen >= 4096) := Nat.not_le_of_lt hsmall
  cases av with
  | zero => exact False.elim (Nat.lt_irrefl 0 hav)
  | succ k =>
    simp [consumeRead, hn, hnot]

-- Theorem 12: Short read (n < reqLen) draining credit clears r_ready (e.g. buf_lines 64B into 8192B).
theorem short_read_clears_ready
    (gen av n reqLen : Nat) (hav : av > 0) (hn : n >= av) (hshort : n < reqLen) :
    let st : ReadCreditState := { gen := gen, ready := true, avail := some av }
    let st' := consumeRead st gen n reqLen
    st'.ready = false ∧ st'.avail = some 0 := by
  have hnot : ¬ (n >= reqLen) := Nat.not_le_of_lt hshort
  cases av with
  | zero => exact False.elim (Nat.lt_irrefl 0 hav)
  | succ k =>
    simp [consumeRead, hn, hnot]

-- Theorem 13: Partial credit subtraction preserves exact remaining byte credit & r_ready.
theorem partial_credit_exact
    (gen av n reqLen : Nat) (hav : av > 0) (hlt : n < av) :
    let st : ReadCreditState := { gen := gen, ready := true, avail := some av }
    let st' := consumeRead st gen n reqLen
    st'.ready = true ∧ st'.avail = some (av - n) := by
  have hnot : ¬ (n >= av) := Nat.not_le_of_lt hlt
  cases av with
  | zero => exact False.elim (Nat.lt_irrefl 0 hav)
  | succ k =>
    simp [consumeRead, hnot]

-- Theorem 14: Stale seen_gen never mutates a newer generation's r_ready or avail.
theorem stale_gen_noop
    (st : ReadCreditState) (seenGen n reqLen : Nat) (hne : st.gen ≠ seenGen) :
    consumeRead st seenGen n reqLen = st := by
  simp [consumeRead, bne_iff_ne, hne]

-- Theorem 15: UNKNOWN avail is a fixed point of consumeRead (never drops readiness).
theorem unknown_avail_fixed_point (gen n reqLen : Nat) (rdy : Bool) :
    consumeRead { gen := gen, ready := rdy, avail := none } gen n reqLen =
      { gen := gen, ready := rdy, avail := none } := by
  simp [consumeRead]

end FiberShardCoverStreamCredit
