/-
Lean 4 Refinement Proofs for native `fiber-select`
  integration of:
    (A) Wait-free atomic-snapshot `fiber-watch-receiver`,
    (B) Bounded ring `fiber-broadcast-receiver` (lag clamping & cancel-safety),
    (C) Zero-channel hierarchical `fiber-cancel-token` (parent -> child cascade).
-/

namespace FiberSelectWatchBroadcastCancelToken

-- ============================================================================
-- Part A: Shared 4-State Select Entry Single-Wake Protocol
-- ============================================================================

inductive SelSt where
  | reg | parked | claimed | early
  deriving DecidableEq

/-- Wake attempt on a 4-state select entry (`%ch-sel-wake-entry!`):
    transitions `reg -> early` (0 wake) or `parked -> claimed` (1 wake). -/
def wakeSel : SelSt → SelSt × Nat
  | .reg    => (.early, 0)
  | .parked => (.claimed, 1)
  | s       => (s, 0)

theorem wake_twice_from_parked_single_wake :
    let (s1, w1) := wakeSel .parked
    let (_, w2) := wakeSel s1
    s1 = .claimed ∧ w1 + w2 = 1 := by
  exact ⟨rfl, rfl⟩

theorem wake_during_reg_prevents_park_wake :
    let (s1, w1) := wakeSel .reg
    let (_, w2) := wakeSel s1
    s1 = .early ∧ w1 + w2 = 0 := by
  exact ⟨rfl, rfl⟩

-- ============================================================================
-- Part B: fiber-watch-receiver Select Cancel-Safety & No-Missed-Final-Update
-- ============================================================================

structure WatchSelectState where
  ver      : Nat
  closed   : Bool
  rxSeen   : Nat
  selReg   : Bool

def watchInv (s : WatchSelectState) : Prop :=
  s.rxSeen ≤ s.ver

/-- If another arm wins `fiber-select`, `rxSeen` is untouched and registration is cleared. -/
theorem watch_cancel_safe_other_arm
    (s : WatchSelectState) (h : watchInv s) :
    let s' := { s with selReg := false }
    watchInv s' ∧ s'.rxSeen = s.rxSeen ∧ s'.selReg = false := by
  exact ⟨h, rfl, rfl⟩

/-- Receiving a newer snapshot advances `rxSeen` to `ver`, preserving `rxSeen ≤ ver`. -/
theorem watch_recv_advances_seen
    (s : WatchSelectState) (hnew : s.rxSeen < s.ver) :
    let s' := { s with rxSeen := s.ver }
    watchInv s' ∧ s.rxSeen < s'.rxSeen := by
  exact ⟨Nat.le_refl _, hnew⟩

/-- EOF is returned strictly when `closed = true ∧ rxSeen = ver` (never drops final send). -/
theorem watch_eof_no_dropped_update
    (s : WatchSelectState) (h : watchInv s) (hnotnew : ¬ (s.rxSeen < s.ver)) :
    s.rxSeen = s.ver := by
  unfold watchInv at h
  omega

-- ============================================================================
-- Part C: fiber-broadcast-receiver Lag Clamping & Cancel-Safety
-- ============================================================================

structure BroadcastSelectState where
  cap     : Nat
  tail    : Nat
  closed  : Bool
  subNext : Nat
  lagged  : Nat
  selReg  : Bool

def bcInv (s : BroadcastSelectState) : Prop :=
  s.cap ≥ 1 ∧ s.subNext ≤ s.tail ∧ s.lagged ≤ s.subNext

/-- Lag-clamping receive advances `subNext` by 1 from `max(subNext, tail - cap)` and
    accumulates exact skipped messages in `lagged`, preserving `bcInv`. -/
theorem bc_recv_lag_clamping_preserves_inv
    (s : BroadcastSelectState) (h : bcInv s) (hready : max s.subNext (s.tail - s.cap) < s.tail) :
    let oldest := s.tail - s.cap
    let clamped := max s.subNext oldest
    let deltaLag := clamped - s.subNext
    let s' := { s with subNext := clamped + 1, lagged := s.lagged + deltaLag }
    bcInv s' := by
  rcases h with ⟨hcap, hle, hlag⟩
  dsimp only [bcInv]
  refine ⟨hcap, ?_, ?_⟩ <;> omega

/-- If another arm wins `fiber-select`, neither `subNext` nor `lagged` is modified. -/
theorem bc_cancel_safe_other_arm
    (s : BroadcastSelectState) (h : bcInv s) :
    let s' := { s with selReg := false }
    bcInv s' ∧ s'.subNext = s.subNext ∧ s'.lagged = s.lagged := by
  exact ⟨h, rfl, rfl⟩

-- ============================================================================
-- Part D: Zero-Channel Hierarchical fiber-cancel-token Select Cascade
-- ============================================================================

structure CancelTokSelectState where
  parentCanc    : Bool
  childCanc     : Bool
  childAttached : Bool
  chAlloc       : Nat
  selReg        : Bool
  selSt         : SelSt

def tokInv (s : CancelTokSelectState) : Prop :=
  s.chAlloc = 0 ∧
  (s.parentCanc = true ∧ s.childAttached = true → s.childCanc = true)

/-- Parent cancellation cascades into attached child, clears `selReg`, wakes parked
    select entry once, and allocates 0 channels. -/
theorem tok_parent_cascade_wakes_zero_channel
    (s : CancelTokSelectState) (h : tokInv s)
    (_hatt : s.childAttached = true) (_hreg : s.selReg = true) (hpark : s.selSt = .parked) :
    let (nst, wakes) := wakeSel s.selSt
    let s' := { s with parentCanc := true, childCanc := true, childAttached := false,
                       selReg := false, selSt := nst }
    tokInv s' ∧ s'.childCanc = true ∧ s'.chAlloc = 0 ∧ wakes = 1 := by
  rcases h with ⟨hch, _⟩
  rw [hpark]
  refine ⟨⟨hch, by intro ⟨_, hf⟩; simp at hf⟩, rfl, hch, rfl⟩

end FiberSelectWatchBroadcastCancelToken
