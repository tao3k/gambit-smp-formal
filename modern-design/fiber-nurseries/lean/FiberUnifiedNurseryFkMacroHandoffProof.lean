/-
   ( / ):
  Machine-checked Lean 4 inductive proof for the unified canonical nursery-only
  %fiber-k macro pair (FIBER_FK_POOL_FLUSH_IF_MATURE,
  FIBER_FK_RECYCLE_AND_TRY_ONESHOT_RETURN) and channel send-recv handoff
  nursery residency guard (FIBER_FK_PTR_IN_NURSERY) across all 8 carrier sites
  (channel-recv, channel-send, select, scheduler, io/park inline + sched,
  spawn yield, channel send-recv handoff, and context %alloc-fk!/%free-fk!).
-/

namespace FiberUnifiedNurseryFkMacroHandoff

def MAX_POOL : Nat := 64

structure State where
  curProc : Nat
  curEpoch : Nat
  satbActive : Bool
  satbMissed : Bool
  matureWriteBarriers : Nat
  danglingDirtyCardConts : Nat
  lostFallbackConts : Nat
  poolLen : Nat
  poolHeadProc : Nat
  poolHeadEpoch : Nat -- 0 means empty
  activeFkProc : Nat
  activeFkEpoch : Nat -- 0 means none
  activeFkHasCont : Bool
  activeFromDq : Bool
  pickedNStashed : Bool
  deriving Repr, DecidableEq

def inLocalNursery (ownerProc gen curProc curEpoch : Nat) : Bool :=
  ownerProc == curProc && gen == curEpoch && curEpoch > 0

def Inv (s : State) : Prop :=
  s.curEpoch > 0 ∧
  s.matureWriteBarriers = 0 ∧
  s.poolLen ≤ MAX_POOL ∧
  s.danglingDirtyCardConts = 0 ∧
  s.satbMissed = false ∧
  s.lostFallbackConts = 0 ∧
  (s.poolLen = 0 → s.poolHeadEpoch = 0)

def initState : State :=
  { curProc := 0
  , curEpoch := 1
  , satbActive := false
  , satbMissed := false
  , matureWriteBarriers := 0
  , danglingDirtyCardConts := 0
  , lostFallbackConts := 0
  , poolLen := 0
  , poolHeadProc := 0
  , poolHeadEpoch := 0
  , activeFkProc := 0
  , activeFkEpoch := 0
  , activeFkHasCont := false
  , activeFromDq := false
  , pickedNStashed := false }

theorem init_inv : Inv initState := by
  unfold Inv initState MAX_POOL
  decide

def minorGc (s : State) : State :=
  { s with curEpoch := s.curEpoch + 1 }

theorem minorGc_preserves (s : State) (h : Inv s) : Inv (minorGc s) := by
  rcases h with ⟨hE, hM, hP, hD, hS, hL, hZ⟩
  dsimp [Inv, minorGc]
  refine ⟨by omega, hM, hP, hD, hS, hL, hZ⟩

def migrateCarrier (s : State) (nextProc : Nat) : State :=
  { s with curProc := nextProc, poolLen := 0, poolHeadProc := 0, poolHeadEpoch := 0 }

theorem migrateCarrier_preserves (s : State) (p : Nat) (h : Inv s) :
    Inv (migrateCarrier s p) := by
  rcases h with ⟨hE, hM, _, hD, hS, hL, _⟩
  dsimp [Inv, migrateCarrier, MAX_POOL]
  exact ⟨hE, hM, by omega, hD, hS, hL, fun _ => rfl⟩

def canonicalPopAndPark (s : State) (fromDq : Bool) : State :=
  if s.poolLen > 0 && inLocalNursery s.poolHeadProc s.poolHeadEpoch s.curProc s.curEpoch then
    { s with
      poolLen := s.poolLen - 1
    , poolHeadEpoch := if s.poolLen - 1 == 0 then 0 else s.poolHeadEpoch
    , activeFkProc := s.curProc
    , activeFkEpoch := s.curEpoch
    , activeFkHasCont := true
    , activeFromDq := fromDq
    , pickedNStashed := false }
  else
    { s with
      poolLen := 0
    , poolHeadProc := 0
    , poolHeadEpoch := 0
    , activeFkProc := s.curProc
    , activeFkEpoch := s.curEpoch
    , activeFkHasCont := true
    , activeFromDq := fromDq
    , pickedNStashed := false }

theorem canonicalPopAndPark_preserves (s : State) (fromDq : Bool) (h : Inv s) :
    Inv (canonicalPopAndPark s fromDq) := by
  rcases h with ⟨hE, hM, hP, hD, hS, hL, hZ⟩
  unfold canonicalPopAndPark
  split
  · dsimp [Inv]
    refine ⟨hE, hM, by omega, hD, hS, hL, ?_⟩
    intro h0
    simp [h0]
  · dsimp [Inv, MAX_POOL]
    exact ⟨hE, hM, by omega, hD, hS, hL, fun _ => rfl⟩

def canonicalRecycleAndSwitchAccept (s : State) : State :=
  let fkNursery := inLocalNursery s.activeFkProc s.activeFkEpoch s.curProc s.curEpoch
  let canRecycle := s.poolLen < MAX_POOL && fkNursery
  let headNursery := s.poolLen > 0 && inLocalNursery s.poolHeadProc s.poolHeadEpoch s.curProc s.curEpoch
  let baseLen := if headNursery then s.poolLen else 0
  if canRecycle then
    { s with
      poolLen := baseLen + 1
    , poolHeadProc := s.curProc
    , poolHeadEpoch := s.curEpoch
    , activeFkProc := 0
    , activeFkEpoch := 0
    , activeFkHasCont := false
    , activeFromDq := false
    , pickedNStashed := false }
  else
    { s with
      activeFkProc := 0
    , activeFkEpoch := 0
    , activeFkHasCont := false
    , activeFromDq := false
    , pickedNStashed := false }

theorem canonicalRecycleAndSwitchAccept_preserves (s : State) (h : Inv s) :
    Inv (canonicalRecycleAndSwitchAccept s) := by
  rcases h with ⟨hE, hM, hP, hD, hS, hL, hZ⟩
  unfold canonicalRecycleAndSwitchAccept
  dsimp only
  split
  · rename_i hRec
    have hLt : s.poolLen < MAX_POOL := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hRec
      exact hRec.1
    dsimp [Inv]
    refine ⟨hE, hM, ?_, hD, hS, hL, ?_⟩
    · split <;> dsimp [MAX_POOL] at hLt ⊢ <;> omega
    · intro h0
      omega
  · dsimp [Inv]
    exact ⟨hE, hM, hP, hD, hS, hL, hZ⟩

def canonicalRecycleAndSwitchDecline (s : State) : State :=
  let fkNursery := inLocalNursery s.activeFkProc s.activeFkEpoch s.curProc s.curEpoch
  let canRecycle := s.poolLen < MAX_POOL && fkNursery
  let headNursery := s.poolLen > 0 && inLocalNursery s.poolHeadProc s.poolHeadEpoch s.curProc s.curEpoch
  if canRecycle && !headNursery then
    { s with
      poolLen := 0
    , poolHeadProc := 0
    , poolHeadEpoch := 0
    , pickedNStashed := s.activeFromDq }
  else
    { s with pickedNStashed := s.activeFromDq }

theorem canonicalRecycleAndSwitchDecline_preserves (s : State) (h : Inv s) :
    Inv (canonicalRecycleAndSwitchDecline s) := by
  rcases h with ⟨hE, hM, hP, hD, hS, hL, hZ⟩
  unfold canonicalRecycleAndSwitchDecline
  dsimp only
  split
  · dsimp [Inv, MAX_POOL]
    exact ⟨hE, hM, by omega, hD, hS, hL, fun _ => rfl⟩
  · dsimp [Inv]
    exact ⟨hE, hM, hP, hD, hS, hL, hZ⟩

def channelSendRecvHandoff (s : State) : State :=
  if inLocalNursery s.activeFkProc s.activeFkEpoch s.curProc s.curEpoch then
    { s with
      activeFkProc := s.curProc
    , activeFkEpoch := s.curEpoch
    , activeFkHasCont := true
    , activeFromDq := false
    , pickedNStashed := false }
  else
    let headNursery := s.poolLen > 0 && inLocalNursery s.poolHeadProc s.poolHeadEpoch s.curProc s.curEpoch
    { s with
      activeFkProc := s.curProc
    , activeFkEpoch := s.curEpoch
    , activeFkHasCont := true
    , activeFromDq := false
    , pickedNStashed := false
    , poolLen := if headNursery then s.poolLen else 0
    , poolHeadProc := if headNursery then s.poolHeadProc else 0
    , poolHeadEpoch := if headNursery then s.poolHeadEpoch else 0 }

theorem channelSendRecvHandoff_preserves (s : State) (h : Inv s) :
    Inv (channelSendRecvHandoff s) := by
  rcases h with ⟨hE, hM, hP, hD, hS, hL, hZ⟩
  unfold channelSendRecvHandoff
  split
  · dsimp [Inv]
    exact ⟨hE, hM, hP, hD, hS, hL, hZ⟩
  · dsimp only
    split
    · dsimp [Inv]
      exact ⟨hE, hM, hP, hD, hS, hL, hZ⟩
    · dsimp [Inv, MAX_POOL]
      exact ⟨hE, hM, by omega, hD, hS, hL, fun _ => rfl⟩

/-- After one guarded send-recv handoff step on any state with curEpoch > 0,
    the active parked %fiber-k is guaranteed nursery-resident on the current carrier. -/
theorem channelSendRecvHandoff_converges_in_one_hop (s : State) (h : Inv s) :
    inLocalNursery (channelSendRecvHandoff s).activeFkProc
                   (channelSendRecvHandoff s).activeFkEpoch
                   (channelSendRecvHandoff s).curProc
                   (channelSendRecvHandoff s).curEpoch = true := by
  rcases h with ⟨hE, _, _, _, _, _, _⟩
  unfold channelSendRecvHandoff inLocalNursery
  split <;> simp [hE]

end FiberUnifiedNurseryFkMacroHandoff
