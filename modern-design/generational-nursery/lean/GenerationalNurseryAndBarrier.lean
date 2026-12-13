-- Unbounded Lean 4 proofs for Gambit modern-design generational write barriers,
-- remembered-set geometric capacity growth, and zero-STW processor-local young
-- nursery reclamation.
-- Zero sorry, zero custom axioms.

namespace Gambit.GenerationalNurseryAndBarrier

/-! ## 1. Unbounded Generational Write Barrier Coverage (Zero Dangling Mature->Young Edges) -/

structure BarrierState (MatureId YoungId : Type) where
  maturePointsToYoung : MatureId → YoungId → Bool
  stillDirty          : MatureId → Bool
  allCardsDirty       : MatureId → Bool

def BarrierState.init (M Y : Type) : BarrierState M Y :=
  { maturePointsToYoung := fun _ _ => false
    stillDirty          := fun _ => false
    allCardsDirty       := fun _ => false }

def BarrierInv {M Y : Type} (s : BarrierState M Y) : Prop :=
  ∀ m y, s.maturePointsToYoung m y = true →
    (s.stillDirty m = true ∨ s.allCardsDirty m = true)

inductive BarrierStep {M Y : Type} [DecidableEq M] [DecidableEq Y] :
    BarrierState M Y → BarrierState M Y → Prop where
  | storeSlotWithBarrier (s : BarrierState M Y) (m : M) (y : Y) :
      BarrierStep s
        { maturePointsToYoung := fun m' y' => if m' = m ∧ y' = y then true else s.maturePointsToYoung m' y'
          stillDirty          := fun m' => if m' = m then true else s.stillDirty m'
          allCardsDirty       := s.allCardsDirty }
  | storeRangeWithBarrier (s : BarrierState M Y) (m : M) (y : Y) :
      BarrierStep s
        { maturePointsToYoung := fun m' y' => if m' = m ∧ y' = y then true else s.maturePointsToYoung m' y'
          stillDirty          := s.stillDirty
          allCardsDirty       := fun m' => if m' = m then true else s.allCardsDirty m' }
  | minorGcPromotesAndClears (s : BarrierState M Y) :
      BarrierStep s (BarrierState.init M Y)

inductive BarrierReach {M Y : Type} [DecidableEq M] [DecidableEq Y] :
    BarrierState M Y → Prop where
  | init : BarrierReach (BarrierState.init M Y)
  | step {s s' : BarrierState M Y} : BarrierReach s → BarrierStep s s' → BarrierReach s'

/-- For arbitrary mature container types `M` and young object types `Y`, every
    mature->young reference created by `still_mark_dirty_slot` or
    `___gc_write_barrier_range` is covered by `___STILL_FLAG_DIRTY` or
    `___STILL_FLAG_ALL_CARDS_DIRTY`, so `scan_remembered_set` never drops a live
    young target during minor GC. -/
theorem write_barrier_records_mature_to_young_edge
    {M Y : Type} [DecidableEq M] [DecidableEq Y]
    {s : BarrierState M Y} (h : BarrierReach s) :
    BarrierInv s := by
  induction h with
  | init =>
    intro m y hEdge
    cases hEdge
  | step _ hStep ih =>
    cases hStep with
    | storeSlotWithBarrier m y =>
      intro m' y' hEdge
      dsimp at hEdge ⊢
      by_cases hm : m' = m
      · left; simp [hm]
      · have hNot : ¬(m' = m ∧ y' = y) := fun hAnd => hm hAnd.1
        simp [hNot] at hEdge
        rcases ih m' y' hEdge with hD | hA
        · left; simp [hm, hD]
        · right; exact hA
    | storeRangeWithBarrier m y =>
      intro m' y' hEdge
      dsimp at hEdge ⊢
      by_cases hm : m' = m
      · right; simp [hm]
      · have hNot : ¬(m' = m ∧ y' = y) := fun hAnd => hm hAnd.1
        simp [hNot] at hEdge
        rcases ih m' y' hEdge with hD | hA
        · left; exact hD
        · right; simp [hm, hA]
    | minorGcPromotesAndClears =>
      intro m' y' hEdge
      cases hEdge

/-! ## 2. Unbounded Processor-Local Young Nursery Soundness & Conservative Abort -/

structure LocalNurseryState (ObjId : Type) where
  localRootReachable   : ObjId → Bool
  externalReachable    : ObjId → Bool
  localYoungEscaped    : Bool
  concurrentMajorActive : Bool
  tracerAborted        : Bool
  reclaimed            : ObjId → Bool

def LocalNurseryInv {ObjId : Type} (s : LocalNurseryState ObjId) : Prop :=
  (s.localYoungEscaped = false → ∀ o, s.externalReachable o = false) ∧
  (∀ o, s.reclaimed o = true →
    s.localRootReachable o = false ∧ s.externalReachable o = false)

def LocalNurseryState.init (ObjId : Type) (roots : ObjId → Bool) : LocalNurseryState ObjId :=
  { localRootReachable    := roots
    externalReachable     := fun _ => false
    localYoungEscaped     := false
    concurrentMajorActive := false
    tracerAborted         := false
    reclaimed             := fun _ => false }

inductive LocalNurseryStep {ObjId : Type} [DecidableEq ObjId] :
    LocalNurseryState ObjId → LocalNurseryState ObjId → Prop where
  | escapeToExternal (s : LocalNurseryState ObjId) (o : ObjId) (hLive : s.reclaimed o = false) :
      LocalNurseryStep s
        { s with
          externalReachable := fun o' => if o' = o then true else s.externalReachable o'
          localYoungEscaped := true }
  | startMajorCycle (s : LocalNurseryState ObjId) :
      LocalNurseryStep s { s with concurrentMajorActive := true }
  | finishMajorCycle (s : LocalNurseryState ObjId) :
      LocalNurseryStep s { s with concurrentMajorActive := false }
  | tracerOverflowAbort (s : LocalNurseryState ObjId) :
      LocalNurseryStep s { s with tracerAborted := true }
  | localSweepUnmarked (s : LocalNurseryState ObjId) (o : ObjId)
      (hNoEscape : s.localYoungEscaped = false)
      (hNoMajor  : s.concurrentMajorActive = false)
      (hNoAbort  : s.tracerAborted = false)
      (hUnmarked : s.localRootReachable o = false) :
      LocalNurseryStep s
        { s with reclaimed := fun o' => if o' = o then true else s.reclaimed o' }

inductive LocalNurseryReach {ObjId : Type} [DecidableEq ObjId] (roots : ObjId → Bool) :
    LocalNurseryState ObjId → Prop where
  | init : LocalNurseryReach roots (LocalNurseryState.init ObjId roots)
  | step {s s' : LocalNurseryState ObjId} :
      LocalNurseryReach roots s → LocalNurseryStep s s' → LocalNurseryReach roots s'

/-- Unbounded zero-STW local nursery soundness: for any object set `ObjId`,
    `try_local_young_still_gc` never reclaims any locally or externally live object,
    and conservative abort (`tracerAborted = true`) prevents all local sweeps. -/
theorem local_nursery_reclamation_sound
    {ObjId : Type} [DecidableEq ObjId] {roots : ObjId → Bool}
    {s : LocalNurseryState ObjId} (h : LocalNurseryReach roots s) :
    LocalNurseryInv s := by
  induction h with
  | init =>
    exact ⟨fun _ _ => rfl, fun _ hRec => by cases hRec⟩
  | step _ hStep ih =>
    rcases ih with ⟨hNoEsc, hSafe⟩
    cases hStep with
    | escapeToExternal o hLive =>
      constructor
      · intro hF; cases hF
      · intro o' hRec
        have hPrev := hSafe o' hRec
        by_cases hEq : o' = o
        · subst hEq; rw [hLive] at hRec; cases hRec
        · exact ⟨hPrev.1, by simp [hEq, hPrev.2]⟩
    | startMajorCycle => exact ⟨hNoEsc, hSafe⟩
    | finishMajorCycle => exact ⟨hNoEsc, hSafe⟩
    | tracerOverflowAbort => exact ⟨hNoEsc, hSafe⟩
    | localSweepUnmarked o hEsc hMaj hAb hUnm =>
      constructor
      · exact hNoEsc
      · intro o' hRec
        dsimp at hRec
        by_cases hEq : o' = o
        · subst hEq
          exact ⟨hUnm, hNoEsc hEsc o'⟩
        · simp [hEq] at hRec
          exact hSafe o' hRec

/-! ## 3. Unbounded Remembered-Set Geometric Growth Safety -/

def nextRemsetCap (cap : Nat) : Nat :=
  if cap = 0 then 64 else cap * 2

/-- Doubling remembered-set buffer capacity strictly exceeds current `count = cap`
    for every `cap : Nat`, preserving `count + 1 ≤ nextRemsetCap cap`. -/
theorem remset_buffer_geometric_capacity_bounds (cap : Nat) :
    cap < nextRemsetCap cap ∧ cap + 1 ≤ nextRemsetCap cap := by
  unfold nextRemsetCap
  split <;> omega

end Gambit.GenerationalNurseryAndBarrier
