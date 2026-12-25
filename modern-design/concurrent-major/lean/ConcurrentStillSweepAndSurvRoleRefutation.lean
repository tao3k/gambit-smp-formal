import Lean.Data.Json
import LeanPoo.Verification.BackwardSearch

/-!
  Kernel-Verified BackwardSearch Refutations for Parallel Survivor Chunk
  Role Publication & Zero-STW Concurrent Mature-Still Sweep Hint Safety
  (`Gambit.ModernDesign.ConcurrentStillSweepAndSurvRoleRefutation`).

  Decomposes the two production concurrency contracts into orthogonal exact
  32-state `BackwardSystem`s (`by decide` at default `maxRecDepth`, 0 `sorryAx`,
  0 `native_decide`):
    1. `SurvChunkRoleSys` (`lib/_mem/object-scanning.inc`, `generational-survivor.inc`):
       Release publication of `surv_msection->gc_role = 7` both on section claim
       and full-section chunk seal, paired with `LOAD_ACQUIRE(&csec->gc_role)`
       in `scan_complete_heap_chunk` during parallel chunk stealing.
       Proves hardened `.exhausted` and refutes:
         - `badNonAtomicSurvRoleSeal` (plain store race on `gc_role` after `end_surv_chunk`),
         - `badPublishSurvChunkBeforeRole` (missing new-survivor dirty card on stolen chunk).
    2. `StillSweepHintsSys` (`lib/_mem/concurrent-immix-sweep.inc`,
       `generational-card-scan.inc`, `concurrent-satb-handshake.inc`,
       `mem-setup-cleanup.inc`, `lib/_setup/vm-resize-tx.inc`):
       Unlink-before-free on `pps->mem.still_objs_`, atomic `gc_still_hints_.overflow`
       invalidation when Zero-STW `CONCURRENT_SWEEP` frees mature `___STILL` blocks,
       `RM_SYNC2` clearing of `wb_hot_still_obj_`, and idle/teardown `satb_buf_`
       discarding on VM shrink. Proves hardened `.exhausted` and refutes:
         - `badSweepFreeSkipStillHintsOverflow` (3-step UAF in `scan_dirty_mature_stills`),
         - `badSweepFreeBeforeUnlink` (transient dangling `still_objs_` link),
         - `badKeepWbHotStillAcrossRmSync2` (recycled `___STILL` address write-barrier miss),
         - `badFlushSatbDuringIdleTeardown` (stale `satb_buf_` dereference during teardown).
-/

namespace Gambit.ModernDesign.ConcurrentStillSweepAndSurvRoleRefutation

open LeanPoo.Verification

private def allBools : List Bool := [false, true]

/-! ### Part 1: Parallel Survivor Chunk Stealing `gc_role` Release/Acquire Protocol -/

structure SurvRoleState where
  survClaimed         : Bool
  chunkPublished      : Bool
  chunkStolenScanned  : Bool
  drf0RoleRace        : Bool
  missedSurvDirtyCard : Bool
  deriving DecidableEq, Repr

def survRoleInit : SurvRoleState :=
  { survClaimed := false, chunkPublished := false, chunkStolenScanned := false,
    drf0RoleRace := false, missedSurvDirtyCard := false }

inductive SurvRoleAct where
  | claimSurvSectionRelease
  | publishSurvChunk
  | stealAndScanChunkAcquire
  | sealFullSurvSectionRelease
  | badNonAtomicSurvRoleSeal
  | badPublishSurvChunkBeforeRole
  deriving DecidableEq, Repr

def encodeSurvRoleState (s : SurvRoleState) : Lean.Json :=
  Lean.Json.mkObj
    [ ("survClaimed", Lean.toJson s.survClaimed),
      ("chunkPublished", Lean.toJson s.chunkPublished),
      ("chunkStolenScanned", Lean.toJson s.chunkStolenScanned),
      ("drf0RoleRace", Lean.toJson s.drf0RoleRace),
      ("missedSurvDirtyCard", Lean.toJson s.missedSurvDirtyCard) ]

def survRoleStep (allowMut : Option SurvRoleAct) (s : SurvRoleState) (a : SurvRoleAct) :
    Option SurvRoleState :=
  match a with
  | .claimSurvSectionRelease =>
      if !s.survClaimed then some { s with survClaimed := true } else none
  | .publishSurvChunk =>
      if s.survClaimed && !s.chunkPublished then some { s with chunkPublished := true } else none
  | .stealAndScanChunkAcquire =>
      if s.survClaimed && s.chunkPublished && !s.chunkStolenScanned then
        some { s with chunkStolenScanned := true }
      else none
  | .sealFullSurvSectionRelease =>
      if s.survClaimed && s.chunkPublished then some s else none
  | .badNonAtomicSurvRoleSeal =>
      if allowMut == some .badNonAtomicSurvRoleSeal &&
         s.survClaimed && s.chunkPublished && !s.drf0RoleRace then
        some { s with drf0RoleRace := true }
      else none
  | .badPublishSurvChunkBeforeRole =>
      if allowMut == some .badPublishSurvChunkBeforeRole &&
         !s.survClaimed && !s.chunkPublished && !s.missedSurvDirtyCard then
        some { s with chunkPublished := true, chunkStolenScanned := true,
                      missedSurvDirtyCard := true }
      else none

def survRoleStepList (allowMut : Option SurvRoleAct) (s : SurvRoleState) :
    List (SurvRoleAct × SurvRoleState) :=
  let acts : List SurvRoleAct :=
    [ .claimSurvSectionRelease, .publishSurvChunk, .stealAndScanChunkAcquire,
      .sealFullSurvSectionRelease, .badNonAtomicSurvRoleSeal,
      .badPublishSurvChunkBeforeRole ]
  acts.filterMap fun a => (survRoleStep allowMut s a).map fun s' => (a, s')

private def allSurvRoleStates : List SurvRoleState :=
  allBools.flatMap fun b1 =>
  allBools.flatMap fun b2 =>
  allBools.flatMap fun b3 =>
  allBools.flatMap fun b4 =>
  allBools.map fun b5 =>
    { survClaimed := b1, chunkPublished := b2, chunkStolenScanned := b3,
      drf0RoleRace := b4, missedSurvDirtyCard := b5 }

def survRolePredecessors (allowMut : Option SurvRoleAct) (target : SurvRoleState) :
    List (SurvRoleAct × SurvRoleState) :=
  allSurvRoleStates.flatMap fun s =>
    (survRoleStepList allowMut s).filterMap fun (a, next) =>
      if next == target then some (a, s) else none

theorem survRolePredecessors_sound (allowMut : Option SurvRoleAct)
    (target : SurvRoleState) (a : SurvRoleAct) (s : SurvRoleState)
    (hMem : (a, s) ∈ survRolePredecessors allowMut target) :
    (a, target) ∈ survRoleStepList allowMut s := by
  unfold survRolePredecessors at hMem
  rw [List.mem_flatMap] at hMem
  rcases hMem with ⟨s0, _, hFilt⟩
  rw [List.mem_filterMap] at hFilt
  rcases hFilt with ⟨⟨a0, next⟩, hStep, hEq⟩
  dsimp only at hEq
  split at hEq
  · rename_i hBeq
    have hTarget : next = target := beq_iff_eq.mp hBeq
    injection hEq with hPair
    injection hPair with hA hS
    subst hA hS hTarget
    exact hStep
  · cases hEq

def mkSurvRoleSys (allowMut : Option SurvRoleAct) :
    BackwardSystem SurvRoleState SurvRoleAct where
  isInit := fun s => s == survRoleInit
  stepRel := fun s a s' => (a, s') ∈ survRoleStepList allowMut s
  predecessors := survRolePredecessors allowMut
  pred_sound := fun s' a s h => survRolePredecessors_sound allowMut s' a s h

def badSurvRoleRaceStates : List SurvRoleState :=
  allSurvRoleStates.filter fun s => s.drf0RoleRace

def badSurvMissedCardStates : List SurvRoleState :=
  allSurvRoleStates.filter fun s => s.missedSurvDirtyCard

def allSurvRoleBadStates : List SurvRoleState :=
  allSurvRoleStates.filter fun s => s.drf0RoleRace || s.missedSurvDirtyCard

def survRoleHardenedResult : BackwardRefuteResult SurvRoleState SurvRoleAct :=
  backwardSearch (mkSurvRoleSys none) allSurvRoleBadStates 5 32 96

def survNonAtomicSealResult : BackwardRefuteResult SurvRoleState SurvRoleAct :=
  backwardSearch (mkSurvRoleSys (some .badNonAtomicSurvRoleSeal)) badSurvRoleRaceStates 5 32 96

def survPublishBeforeRoleResult : BackwardRefuteResult SurvRoleState SurvRoleAct :=
  backwardSearch (mkSurvRoleSys (some .badPublishSurvChunkBeforeRole)) badSurvMissedCardStates 5 32 96

/-! ### Part 2: Zero-STW Concurrent Mature-Still Sweep & Hint/Teardown Safety -/

structure StillSweepState where
  stillHintRecorded   : Bool
  zeroStwSweptFreed   : Bool
  hintsInvalidated    : Bool
  uafOrDanglingBug    : Bool
  missedRecycledWbBug : Bool
  deriving DecidableEq, Repr

def stillSweepInit : StillSweepState :=
  { stillHintRecorded := false, zeroStwSweptFreed := false, hintsInvalidated := false,
    uafOrDanglingBug := false, missedRecycledWbBug := false }

inductive StillSweepAct where
  | dirtyAndDropMatureStill
  | rmSync2AndConcurrentSweepSafe
  | minorGcScanDirtyStillsStep
  | idleTeardownDiscardSatbSafe
  | badSweepFreeSkipStillHintsOverflow
  | badSweepFreeBeforeUnlink
  | badKeepWbHotStillAcrossRmSync2
  | badFlushSatbDuringIdleTeardown
  deriving DecidableEq, Repr

def encodeStillSweepState (s : StillSweepState) : Lean.Json :=
  Lean.Json.mkObj
    [ ("stillHintRecorded", Lean.toJson s.stillHintRecorded),
      ("zeroStwSweptFreed", Lean.toJson s.zeroStwSweptFreed),
      ("hintsInvalidated", Lean.toJson s.hintsInvalidated),
      ("uafOrDanglingBug", Lean.toJson s.uafOrDanglingBug),
      ("missedRecycledWbBug", Lean.toJson s.missedRecycledWbBug) ]

def stillSweepStep (allowMut : Option StillSweepAct) (s : StillSweepState) (a : StillSweepAct) :
    Option StillSweepState :=
  match a with
  | .dirtyAndDropMatureStill =>
      if !s.stillHintRecorded && !s.zeroStwSweptFreed then
        some { s with stillHintRecorded := true, hintsInvalidated := false }
      else none
  | .rmSync2AndConcurrentSweepSafe =>
      if s.stillHintRecorded && !s.zeroStwSweptFreed then
        some { s with zeroStwSweptFreed := true, hintsInvalidated := true }
      else none
  | .minorGcScanDirtyStillsStep =>
      if s.zeroStwSweptFreed && s.hintsInvalidated then
        some { s with stillHintRecorded := false, zeroStwSweptFreed := false,
                      hintsInvalidated := false }
      else if s.stillHintRecorded && s.zeroStwSweptFreed && !s.hintsInvalidated && !s.uafOrDanglingBug then
        some { s with uafOrDanglingBug := true }
      else none
  | .idleTeardownDiscardSatbSafe =>
      if s.zeroStwSweptFreed then some s else none
  | .badSweepFreeSkipStillHintsOverflow =>
      if allowMut == some .badSweepFreeSkipStillHintsOverflow &&
         s.stillHintRecorded && !s.zeroStwSweptFreed then
        some { s with zeroStwSweptFreed := true, hintsInvalidated := false }
      else none
  | .badSweepFreeBeforeUnlink =>
      if allowMut == some .badSweepFreeBeforeUnlink &&
         s.stillHintRecorded && !s.zeroStwSweptFreed && !s.uafOrDanglingBug then
        some { s with zeroStwSweptFreed := true, uafOrDanglingBug := true }
      else none
  | .badKeepWbHotStillAcrossRmSync2 =>
      if allowMut == some .badKeepWbHotStillAcrossRmSync2 &&
         s.stillHintRecorded && !s.zeroStwSweptFreed && !s.missedRecycledWbBug then
        some { s with zeroStwSweptFreed := true, hintsInvalidated := true,
                      missedRecycledWbBug := true }
      else none
  | .badFlushSatbDuringIdleTeardown =>
      if allowMut == some .badFlushSatbDuringIdleTeardown &&
         s.stillHintRecorded && s.zeroStwSweptFreed && !s.uafOrDanglingBug then
        some { s with uafOrDanglingBug := true }
      else none

def stillSweepStepList (allowMut : Option StillSweepAct) (s : StillSweepState) :
    List (StillSweepAct × StillSweepState) :=
  let acts : List StillSweepAct :=
    [ .dirtyAndDropMatureStill, .rmSync2AndConcurrentSweepSafe,
      .minorGcScanDirtyStillsStep, .idleTeardownDiscardSatbSafe,
      .badSweepFreeSkipStillHintsOverflow, .badSweepFreeBeforeUnlink,
      .badKeepWbHotStillAcrossRmSync2, .badFlushSatbDuringIdleTeardown ]
  acts.filterMap fun a => (stillSweepStep allowMut s a).map fun s' => (a, s')

private def allStillSweepStates : List StillSweepState :=
  allBools.flatMap fun b1 =>
  allBools.flatMap fun b2 =>
  allBools.flatMap fun b3 =>
  allBools.flatMap fun b4 =>
  allBools.map fun b5 =>
    { stillHintRecorded := b1, zeroStwSweptFreed := b2, hintsInvalidated := b3,
      uafOrDanglingBug := b4, missedRecycledWbBug := b5 }

def stillSweepPredecessors (allowMut : Option StillSweepAct) (target : StillSweepState) :
    List (StillSweepAct × StillSweepState) :=
  allStillSweepStates.flatMap fun s =>
    (stillSweepStepList allowMut s).filterMap fun (a, next) =>
      if next == target then some (a, s) else none

theorem stillSweepPredecessors_sound (allowMut : Option StillSweepAct)
    (target : StillSweepState) (a : StillSweepAct) (s : StillSweepState)
    (hMem : (a, s) ∈ stillSweepPredecessors allowMut target) :
    (a, target) ∈ stillSweepStepList allowMut s := by
  unfold stillSweepPredecessors at hMem
  rw [List.mem_flatMap] at hMem
  rcases hMem with ⟨s0, _, hFilt⟩
  rw [List.mem_filterMap] at hFilt
  rcases hFilt with ⟨⟨a0, next⟩, hStep, hEq⟩
  dsimp only at hEq
  split at hEq
  · rename_i hBeq
    have hTarget : next = target := beq_iff_eq.mp hBeq
    injection hEq with hPair
    injection hPair with hA hS
    subst hA hS hTarget
    exact hStep
  · cases hEq

def mkStillSweepSys (allowMut : Option StillSweepAct) :
    BackwardSystem StillSweepState StillSweepAct where
  isInit := fun s => s == stillSweepInit
  stepRel := fun s a s' => (a, s') ∈ stillSweepStepList allowMut s
  predecessors := stillSweepPredecessors allowMut
  pred_sound := fun s' a s h => stillSweepPredecessors_sound allowMut s' a s h

def badStillUafStates : List StillSweepState :=
  allStillSweepStates.filter fun s => s.uafOrDanglingBug

def badStillWbMissStates : List StillSweepState :=
  allStillSweepStates.filter fun s => s.missedRecycledWbBug

def allStillSweepBadStates : List StillSweepState :=
  allStillSweepStates.filter fun s => s.uafOrDanglingBug || s.missedRecycledWbBug

def stillSweepHardenedResult : BackwardRefuteResult StillSweepState StillSweepAct :=
  backwardSearch (mkStillSweepSys none) allStillSweepBadStates 6 32 96

def stillSkipHintsOverflowResult : BackwardRefuteResult StillSweepState StillSweepAct :=
  backwardSearch (mkStillSweepSys (some .badSweepFreeSkipStillHintsOverflow)) badStillUafStates 6 32 96

def stillFreeBeforeUnlinkResult : BackwardRefuteResult StillSweepState StillSweepAct :=
  backwardSearch (mkStillSweepSys (some .badSweepFreeBeforeUnlink)) badStillUafStates 6 32 96

def stillKeepWbHotResult : BackwardRefuteResult StillSweepState StillSweepAct :=
  backwardSearch (mkStillSweepSys (some .badKeepWbHotStillAcrossRmSync2)) badStillWbMissStates 6 32 96

def stillTeardownSatbFlushResult : BackwardRefuteResult StillSweepState StillSweepAct :=
  backwardSearch (mkStillSweepSys (some .badFlushSatbDuringIdleTeardown)) badStillUafStates 6 32 96

/-! ### Kernel-Verified Exhaustion & Mutant Refutation Theorems -/

theorem still_sweep_and_surv_role_hardened_no_bad_state :
    ((match survRoleHardenedResult with | .exhausted _ => true | _ => false) &&
     (match stillSweepHardenedResult with | .exhausted _ => true | _ => false)) = true := by
  decide

theorem surv_nonatomic_role_seal_refuted :
    (match survNonAtomicSealResult with
     | .refuted tr => tr.steps.any (fun st => st.1 == .badNonAtomicSurvRoleSeal)
     | _ => false) = true := by
  decide

theorem surv_publish_chunk_before_role_refuted :
    (match survPublishBeforeRoleResult with
     | .refuted tr => tr.steps.any (fun st => st.1 == .badPublishSurvChunkBeforeRole)
     | _ => false) = true := by
  decide

theorem still_sweep_skip_hints_overflow_uaf_refuted :
    (match stillSkipHintsOverflowResult with
     | .refuted tr =>
         tr.steps.any (fun st => st.1 == .badSweepFreeSkipStillHintsOverflow) &&
         tr.steps.any (fun st => st.1 == .minorGcScanDirtyStillsStep)
     | _ => false) = true := by
  decide

theorem still_sweep_free_before_unlink_refuted :
    (match stillFreeBeforeUnlinkResult with
     | .refuted tr => tr.steps.any (fun st => st.1 == .badSweepFreeBeforeUnlink)
     | _ => false) = true := by
  decide

theorem still_keep_wb_hot_across_rm_sync2_refuted :
    (match stillKeepWbHotResult with
     | .refuted tr => tr.steps.any (fun st => st.1 == .badKeepWbHotStillAcrossRmSync2)
     | _ => false) = true := by
  decide

theorem still_flush_satb_during_idle_teardown_refuted :
    (match stillTeardownSatbFlushResult with
     | .refuted tr => tr.steps.any (fun st => st.1 == .badFlushSatbDuringIdleTeardown)
     | _ => false) = true := by
  decide

end Gambit.ModernDesign.ConcurrentStillSweepAndSurvRoleRefutation
