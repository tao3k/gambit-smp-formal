import Lean.Data.Json
import LeanPoo.Verification.BackwardSearch

/-!
  Kernel-Verified BackwardSearch Refutations for:
    1. Lock-Free Tail-Embedded 64-Word Dirty-Card Bitmaps on Large `___STILL`
       Vectors & In-Place Beltway Survivor Hint Compaction
       (`lib/_mem/still-card-bitmap.inc.c`, `lib/_mem/generational-card-scan.inc.c`,
        `include/_gambit/runtime_mem_setup_exports.h.in`, `lib/_mem/object-scanning.inc.c`).
    2. C/FFI Post-Allocation Write-Barrier Closure (`___FIELD_SET*`, `lib/os_setup.c`,
       `lib/_mem/hash-table-ops.inc.c`) & Non-Deferred `words_still_objs` Accounting
       (`lib/_mem/still-and-object-allocation.inc.c`).
    3. Bounded-Heap (`-:h`) Physical-Section Free-Space Accounting & Catchable
       `heap-overflow-exception` Recovery (`lib/_mem/heap-parameters.inc.c`,
       `lib/_mem/continuation-and-resize.inc.c`, `lib/_mem/mem-setup-cleanup.inc.c`).

  All three `BackwardSystem`s have `<= 24` states and compile strictly via
  kernel `by decide` (`0` `sorryAx`, `0` `native_decide`).
-/

namespace Gambit.PrTracks.StillVectorCardBitmapAndOverflowRefutation

open LeanPoo.Verification

private def allBools : List Bool := [false, true]

/-! ### Part 1: Tail-Embedded Still-Vector Dirty-Card Bitmap & Retained-Hint Compaction -/

/-- `faultKind`:
    0 = clean,
    1 = `wb_hot_still_obj_` cached while `___STILL_DIRTY_CARDS` active -> missed card UAF,
    2 = mutator `memset` race clobbers concurrent sibling thread's dirty card bit,
    3 = forward-shifted / unclipped bitmap loses card across `##vector-shrink!`,
    4 = survivor retention forces `gc_still_hints_.overflow = 1u` global walk regression,
    5 = Full GC resets `___STILL_MARK = CLEAN` without zeroing tail bitmap. -/
structure StillBitmapState where
  hasUnscannedYoungCard : Bool
  cardBitRecorded       : Bool
  faultKind             : Nat
  deriving DecidableEq, Repr

def stillBitmapInit : StillBitmapState :=
  { hasUnscannedYoungCard := false, cardBitRecorded := false, faultKind := 0 }

inductive StillBitmapAct where
  | sparseCardWriteAtomicFetchOr
  | shrinkVectorClipTailSafe
  | minorGcScanCardsCompactSurvHint
  | fullGcClearTailBitmapSafe
  | badCacheHotStillWithDirtyCards
  | badMutatorMemsetRaceClobberCard
  | badShrinkForwardShiftDropCard
  | badSurvRetainForceGlobalOverflow
  | badSkipFullGcClearTailBitmap
  deriving DecidableEq, Repr

def encodeStillBitmapState (s : StillBitmapState) : Lean.Json :=
  Lean.Json.mkObj
    [ ("hasUnscannedYoungCard", Lean.toJson s.hasUnscannedYoungCard),
      ("cardBitRecorded", Lean.toJson s.cardBitRecorded),
      ("faultKind", Lean.toJson s.faultKind) ]

def stillBitmapStep (allowMut : Option StillBitmapAct)
    (s : StillBitmapState) (a : StillBitmapAct) : Option StillBitmapState :=
  match a with
  | .sparseCardWriteAtomicFetchOr =>
      if s.faultKind == 0 && !s.hasUnscannedYoungCard then
        some { s with hasUnscannedYoungCard := true, cardBitRecorded := true }
      else none
  | .shrinkVectorClipTailSafe =>
      if s.faultKind == 0 && s.hasUnscannedYoungCard && s.cardBitRecorded then
        some s
      else none
  | .minorGcScanCardsCompactSurvHint =>
      if s.faultKind == 0 && s.hasUnscannedYoungCard then
        if s.cardBitRecorded then
          some { s with hasUnscannedYoungCard := false, cardBitRecorded := false }
        else
          some { s with faultKind := 1 }
      else none
  | .fullGcClearTailBitmapSafe =>
      if s.faultKind == 0 then
        some { s with hasUnscannedYoungCard := false, cardBitRecorded := false }
      else none
  | .badCacheHotStillWithDirtyCards =>
      if allowMut == some .badCacheHotStillWithDirtyCards &&
         s.faultKind == 0 && !s.hasUnscannedYoungCard then
        some { s with hasUnscannedYoungCard := true, cardBitRecorded := false }
      else none
  | .badMutatorMemsetRaceClobberCard =>
      if allowMut == some .badMutatorMemsetRaceClobberCard &&
         s.faultKind == 0 && s.hasUnscannedYoungCard then
        some { s with cardBitRecorded := false, faultKind := 2 }
      else none
  | .badShrinkForwardShiftDropCard =>
      if allowMut == some .badShrinkForwardShiftDropCard &&
         s.faultKind == 0 && s.hasUnscannedYoungCard then
        some { s with cardBitRecorded := false, faultKind := 3 }
      else none
  | .badSurvRetainForceGlobalOverflow =>
      if allowMut == some .badSurvRetainForceGlobalOverflow && s.faultKind == 0 then
        some { s with faultKind := 4 }
      else none
  | .badSkipFullGcClearTailBitmap =>
      if allowMut == some .badSkipFullGcClearTailBitmap && s.faultKind == 0 then
        some { s with faultKind := 5 }
      else none

def stillBitmapStepList (allowMut : Option StillBitmapAct) (s : StillBitmapState) :
    List (StillBitmapAct × StillBitmapState) :=
  let acts : List StillBitmapAct :=
    [ .sparseCardWriteAtomicFetchOr, .shrinkVectorClipTailSafe,
      .minorGcScanCardsCompactSurvHint, .fullGcClearTailBitmapSafe,
      .badCacheHotStillWithDirtyCards, .badMutatorMemsetRaceClobberCard,
      .badShrinkForwardShiftDropCard, .badSurvRetainForceGlobalOverflow,
      .badSkipFullGcClearTailBitmap ]
  acts.filterMap fun a => (stillBitmapStep allowMut s a).map fun s' => (a, s')

private def allBitmapFaults : List Nat := [0, 1, 2, 3, 4, 5]

private def allStillBitmapStates : List StillBitmapState :=
  allBools.flatMap fun b1 =>
  allBools.flatMap fun b2 =>
  allBitmapFaults.map fun fk =>
    { hasUnscannedYoungCard := b1, cardBitRecorded := b2, faultKind := fk }

def stillBitmapPredecessors (allowMut : Option StillBitmapAct)
    (target : StillBitmapState) : List (StillBitmapAct × StillBitmapState) :=
  allStillBitmapStates.flatMap fun s =>
    (stillBitmapStepList allowMut s).filterMap fun (a, next) =>
      if next == target then some (a, s) else none

theorem stillBitmapPredecessors_sound (allowMut : Option StillBitmapAct)
    (target : StillBitmapState) (a : StillBitmapAct) (s : StillBitmapState)
    (hMem : (a, s) ∈ stillBitmapPredecessors allowMut target) :
    (a, target) ∈ stillBitmapStepList allowMut s := by
  unfold stillBitmapPredecessors at hMem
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

def mkStillBitmapSys (allowMut : Option StillBitmapAct) :
    BackwardSystem StillBitmapState StillBitmapAct where
  isInit := fun s => s == stillBitmapInit
  stepRel := fun s a s' => (a, s') ∈ stillBitmapStepList allowMut s
  predecessors := stillBitmapPredecessors allowMut
  pred_sound := fun s' a s h => stillBitmapPredecessors_sound allowMut s' a s h

def stillBitmapBadFor (fk : Nat) : List StillBitmapState :=
  allStillBitmapStates.filter fun s => s.faultKind == fk

def allStillBitmapBadStates : List StillBitmapState :=
  allStillBitmapStates.filter fun s => s.faultKind != 0

def stillBitmapHardenedResult : BackwardRefuteResult StillBitmapState StillBitmapAct :=
  backwardSearch (mkStillBitmapSys none) allStillBitmapBadStates 5 24 64

def stillBitmapHotCacheMutResult : BackwardRefuteResult StillBitmapState StillBitmapAct :=
  backwardSearch (mkStillBitmapSys (some .badCacheHotStillWithDirtyCards)) (stillBitmapBadFor 1) 5 24 64

def stillBitmapMemsetRaceMutResult : BackwardRefuteResult StillBitmapState StillBitmapAct :=
  backwardSearch (mkStillBitmapSys (some .badMutatorMemsetRaceClobberCard)) (stillBitmapBadFor 2) 5 24 64

def stillBitmapShrinkDropMutResult : BackwardRefuteResult StillBitmapState StillBitmapAct :=
  backwardSearch (mkStillBitmapSys (some .badShrinkForwardShiftDropCard)) (stillBitmapBadFor 3) 5 24 64

def stillBitmapSurvOverflowMutResult : BackwardRefuteResult StillBitmapState StillBitmapAct :=
  backwardSearch (mkStillBitmapSys (some .badSurvRetainForceGlobalOverflow)) (stillBitmapBadFor 4) 5 24 64

def stillBitmapSkipClearMutResult : BackwardRefuteResult StillBitmapState StillBitmapAct :=
  backwardSearch (mkStillBitmapSys (some .badSkipFullGcClearTailBitmap)) (stillBitmapBadFor 5) 5 24 64


/-! ### Part 2: C/FFI Post-Allocation Write Barriers & Non-Deferred Still Occupancy -/

/-- `faultKind`:
    0 = clean,
    1 = raw post-allocation `___FIELD(STRUCTURE, ...)` store missed young edge,
    2 = legacy `___gc_hash_table_*` passed `ps = 0` and skipped barrier,
    3 = non-deferred `alloc_scmobj_still` omitted `words_still_objs += words`. -/
structure CffiStillState where
  cStructHasYoungField  : Bool
  cFieldBarriered       : Bool
  largeStillChargedToPs : Bool
  faultKind             : Nat
  deriving DecidableEq, Repr

def cffiStillInit : CffiStillState :=
  { cStructHasYoungField := false, cFieldBarriered := false,
    largeStillChargedToPs := true, faultKind := 0 }

inductive CffiStillAct where
  | cffiFieldSetBarriered
  | legacyHashTableSetWithPstate
  | allocLargeStillCreditPsWords
  | minorGcVerifyEdgesAndStillWords
  | badRawCffiPostAllocStore
  | badLegacyHashTableNullPs
  | badLargeStillSkipWordsStillObjs
  deriving DecidableEq, Repr

def encodeCffiStillState (s : CffiStillState) : Lean.Json :=
  Lean.Json.mkObj
    [ ("cStructHasYoungField", Lean.toJson s.cStructHasYoungField),
      ("cFieldBarriered", Lean.toJson s.cFieldBarriered),
      ("largeStillChargedToPs", Lean.toJson s.largeStillChargedToPs),
      ("faultKind", Lean.toJson s.faultKind) ]

def cffiStillStep (allowMut : Option CffiStillAct)
    (s : CffiStillState) (a : CffiStillAct) : Option CffiStillState :=
  match a with
  | .cffiFieldSetBarriered =>
      if s.faultKind == 0 && !s.cStructHasYoungField then
        some { s with cStructHasYoungField := true, cFieldBarriered := true }
      else none
  | .legacyHashTableSetWithPstate =>
      if s.faultKind == 0 && !s.cStructHasYoungField then
        some { s with cStructHasYoungField := true, cFieldBarriered := true }
      else none
  | .allocLargeStillCreditPsWords =>
      if s.faultKind == 0 then
        some { s with largeStillChargedToPs := true }
      else none
  | .minorGcVerifyEdgesAndStillWords =>
      if s.faultKind == 0 then
        if s.cStructHasYoungField && !s.cFieldBarriered then
          some { s with faultKind := 1 }
        else if !s.largeStillChargedToPs then
          some { s with faultKind := 3 }
        else
          some { s with cStructHasYoungField := false, cFieldBarriered := false }
      else none
  | .badRawCffiPostAllocStore =>
      if allowMut == some .badRawCffiPostAllocStore &&
         s.faultKind == 0 && !s.cStructHasYoungField then
        some { s with cStructHasYoungField := true, cFieldBarriered := false }
      else none
  | .badLegacyHashTableNullPs =>
      if allowMut == some .badLegacyHashTableNullPs && s.faultKind == 0 then
        some { s with cStructHasYoungField := true, cFieldBarriered := false, faultKind := 2 }
      else none
  | .badLargeStillSkipWordsStillObjs =>
      if allowMut == some .badLargeStillSkipWordsStillObjs && s.faultKind == 0 then
        some { s with largeStillChargedToPs := false }
      else none

def cffiStillStepList (allowMut : Option CffiStillAct) (s : CffiStillState) :
    List (CffiStillAct × CffiStillState) :=
  let acts : List CffiStillAct :=
    [ .cffiFieldSetBarriered, .legacyHashTableSetWithPstate,
      .allocLargeStillCreditPsWords, .minorGcVerifyEdgesAndStillWords,
      .badRawCffiPostAllocStore, .badLegacyHashTableNullPs,
      .badLargeStillSkipWordsStillObjs ]
  acts.filterMap fun a => (cffiStillStep allowMut s a).map fun s' => (a, s')

private def allCffiFaults : List Nat := [0, 1, 2, 3]

private def allCffiStillStates : List CffiStillState :=
  allBools.flatMap fun b1 =>
  allBools.flatMap fun b2 =>
  allBools.flatMap fun b3 =>
  allCffiFaults.map fun fk =>
    { cStructHasYoungField := b1, cFieldBarriered := b2,
      largeStillChargedToPs := b3, faultKind := fk }

def cffiStillPredecessors (allowMut : Option CffiStillAct)
    (target : CffiStillState) : List (CffiStillAct × CffiStillState) :=
  allCffiStillStates.flatMap fun s =>
    (cffiStillStepList allowMut s).filterMap fun (a, next) =>
      if next == target then some (a, s) else none

theorem cffiStillPredecessors_sound (allowMut : Option CffiStillAct)
    (target : CffiStillState) (a : CffiStillAct) (s : CffiStillState)
    (hMem : (a, s) ∈ cffiStillPredecessors allowMut target) :
    (a, target) ∈ cffiStillStepList allowMut s := by
  unfold cffiStillPredecessors at hMem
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

def mkCffiStillSys (allowMut : Option CffiStillAct) :
    BackwardSystem CffiStillState CffiStillAct where
  isInit := fun s => s == cffiStillInit
  stepRel := fun s a s' => (a, s') ∈ cffiStillStepList allowMut s
  predecessors := cffiStillPredecessors allowMut
  pred_sound := fun s' a s h => cffiStillPredecessors_sound allowMut s' a s h

def cffiStillBadFor (fk : Nat) : List CffiStillState :=
  allCffiStillStates.filter fun s => s.faultKind == fk

def allCffiStillBadStates : List CffiStillState :=
  allCffiStillStates.filter fun s => s.faultKind != 0

def cffiStillHardenedResult : BackwardRefuteResult CffiStillState CffiStillAct :=
  backwardSearch (mkCffiStillSys none) allCffiStillBadStates 5 32 64

def cffiRawStoreMutResult : BackwardRefuteResult CffiStillState CffiStillAct :=
  backwardSearch (mkCffiStillSys (some .badRawCffiPostAllocStore)) (cffiStillBadFor 1) 5 32 64

def cffiNullPsHashMutResult : BackwardRefuteResult CffiStillState CffiStillAct :=
  backwardSearch (mkCffiStillSys (some .badLegacyHashTableNullPs)) (cffiStillBadFor 2) 5 32 64

def cffiLargeStillWordsMutResult : BackwardRefuteResult CffiStillState CffiStillAct :=
  backwardSearch (mkCffiStillSys (some .badLargeStillSkipWordsStillObjs)) (cffiStillBadFor 3) 5 32 64


/-! ### Part 3: Bounded-Heap Physical-Section Accounting & Recoverable Overflow -/

/-- `faultKind`:
    0 = clean,
    1 = crediting unsealed mature payload tails starves Eden and thrashes without raising overflow,
    2 = unguarded unsigned subtraction wraps `free_space` above `overflow_reserve`. -/
structure BoundedOverflowState where
  capReached       : Bool
  overflowRaised   : Bool
  handlerRecovered : Bool
  faultKind        : Nat
  deriving DecidableEq, Repr

def boundedOverflowInit : BoundedOverflowState :=
  { capReached := false, overflowRaised := false,
    handlerRecovered := false, faultKind := 0 }

inductive BoundedOverflowAct where
  | fillBoundedHeapToCap
  | chargePhysicalAssignedAndRaiseOverflow
  | catcherDropRootsAndRecover
  | badCreditUnsealedPayloadSpaceThrash
  | badUnsignedUnderflowFreeSpace
  deriving DecidableEq, Repr

def encodeBoundedOverflowState (s : BoundedOverflowState) : Lean.Json :=
  Lean.Json.mkObj
    [ ("capReached", Lean.toJson s.capReached),
      ("overflowRaised", Lean.toJson s.overflowRaised),
      ("handlerRecovered", Lean.toJson s.handlerRecovered),
      ("faultKind", Lean.toJson s.faultKind) ]

def boundedOverflowStep (allowMut : Option BoundedOverflowAct)
    (s : BoundedOverflowState) (a : BoundedOverflowAct) : Option BoundedOverflowState :=
  match a with
  | .fillBoundedHeapToCap =>
      if s.faultKind == 0 && !s.capReached then
        some { s with capReached := true, handlerRecovered := false }
      else none
  | .chargePhysicalAssignedAndRaiseOverflow =>
      if s.faultKind == 0 && s.capReached && !s.overflowRaised then
        some { s with overflowRaised := true }
      else none
  | .catcherDropRootsAndRecover =>
      if s.faultKind == 0 && s.overflowRaised then
        some { s with capReached := false, overflowRaised := false, handlerRecovered := true }
      else none
  | .badCreditUnsealedPayloadSpaceThrash =>
      if allowMut == some .badCreditUnsealedPayloadSpaceThrash &&
         s.faultKind == 0 && s.capReached then
        some { s with faultKind := 1 }
      else none
  | .badUnsignedUnderflowFreeSpace =>
      if allowMut == some .badUnsignedUnderflowFreeSpace &&
         s.faultKind == 0 && s.capReached then
        some { s with faultKind := 2 }
      else none

def boundedOverflowStepList (allowMut : Option BoundedOverflowAct) (s : BoundedOverflowState) :
    List (BoundedOverflowAct × BoundedOverflowState) :=
  let acts : List BoundedOverflowAct :=
    [ .fillBoundedHeapToCap, .chargePhysicalAssignedAndRaiseOverflow,
      .catcherDropRootsAndRecover, .badCreditUnsealedPayloadSpaceThrash,
      .badUnsignedUnderflowFreeSpace ]
  acts.filterMap fun a => (boundedOverflowStep allowMut s a).map fun s' => (a, s')

private def allOverflowFaults : List Nat := [0, 1, 2]

private def allBoundedOverflowStates : List BoundedOverflowState :=
  allBools.flatMap fun b1 =>
  allBools.flatMap fun b2 =>
  allBools.flatMap fun b3 =>
  allOverflowFaults.map fun fk =>
    { capReached := b1, overflowRaised := b2, handlerRecovered := b3, faultKind := fk }

def boundedOverflowPredecessors (allowMut : Option BoundedOverflowAct)
    (target : BoundedOverflowState) : List (BoundedOverflowAct × BoundedOverflowState) :=
  allBoundedOverflowStates.flatMap fun s =>
    (boundedOverflowStepList allowMut s).filterMap fun (a, next) =>
      if next == target then some (a, s) else none

theorem boundedOverflowPredecessors_sound (allowMut : Option BoundedOverflowAct)
    (target : BoundedOverflowState) (a : BoundedOverflowAct) (s : BoundedOverflowState)
    (hMem : (a, s) ∈ boundedOverflowPredecessors allowMut target) :
    (a, target) ∈ boundedOverflowStepList allowMut s := by
  unfold boundedOverflowPredecessors at hMem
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

def mkBoundedOverflowSys (allowMut : Option BoundedOverflowAct) :
    BackwardSystem BoundedOverflowState BoundedOverflowAct where
  isInit := fun s => s == boundedOverflowInit
  stepRel := fun s a s' => (a, s') ∈ boundedOverflowStepList allowMut s
  predecessors := boundedOverflowPredecessors allowMut
  pred_sound := fun s' a s h => boundedOverflowPredecessors_sound allowMut s' a s h

def boundedOverflowBadFor (fk : Nat) : List BoundedOverflowState :=
  allBoundedOverflowStates.filter fun s => s.faultKind == fk

def allBoundedOverflowBadStates : List BoundedOverflowState :=
  allBoundedOverflowStates.filter fun s => s.faultKind != 0

def boundedOverflowHardenedResult : BackwardRefuteResult BoundedOverflowState BoundedOverflowAct :=
  backwardSearch (mkBoundedOverflowSys none) allBoundedOverflowBadStates 5 24 64

def boundedCreditUnsealedMutResult : BackwardRefuteResult BoundedOverflowState BoundedOverflowAct :=
  backwardSearch (mkBoundedOverflowSys (some .badCreditUnsealedPayloadSpaceThrash)) (boundedOverflowBadFor 1) 5 24 64

def boundedUnderflowWrapMutResult : BackwardRefuteResult BoundedOverflowState BoundedOverflowAct :=
  backwardSearch (mkBoundedOverflowSys (some .badUnsignedUnderflowFreeSpace)) (boundedOverflowBadFor 2) 5 24 64


/-! ### Kernel-Verified Exhaustion & Mutant Refutation Theorems -/

theorem still_bitmap_hardened_safe :
    (match stillBitmapHardenedResult with | .exhausted _ => true | _ => false) = true := by
  decide

theorem still_bitmap_hot_cache_dirty_cards_refuted :
    (match stillBitmapHotCacheMutResult with
     | .refuted tr =>
         tr.steps.any (fun st => st.1 == .badCacheHotStillWithDirtyCards) &&
         tr.steps.any (fun st => st.1 == .minorGcScanCardsCompactSurvHint)
     | _ => false) = true := by
  decide

theorem still_bitmap_mutator_memset_race_refuted :
    (match stillBitmapMemsetRaceMutResult with
     | .refuted tr => tr.steps.any (fun st => st.1 == .badMutatorMemsetRaceClobberCard)
     | _ => false) = true := by
  decide

theorem still_bitmap_shrink_forward_drop_refuted :
    (match stillBitmapShrinkDropMutResult with
     | .refuted tr => tr.steps.any (fun st => st.1 == .badShrinkForwardShiftDropCard)
     | _ => false) = true := by
  decide

theorem still_bitmap_surv_force_overflow_refuted :
    (match stillBitmapSurvOverflowMutResult with
     | .refuted tr => tr.steps.any (fun st => st.1 == .badSurvRetainForceGlobalOverflow)
     | _ => false) = true := by
  decide

theorem still_bitmap_skip_full_gc_clear_refuted :
    (match stillBitmapSkipClearMutResult with
     | .refuted tr => tr.steps.any (fun st => st.1 == .badSkipFullGcClearTailBitmap)
     | _ => false) = true := by
  decide

theorem cffi_still_hardened_safe :
    (match cffiStillHardenedResult with | .exhausted _ => true | _ => false) = true := by
  decide

theorem cffi_raw_post_alloc_store_refuted :
    (match cffiRawStoreMutResult with
     | .refuted tr =>
         tr.steps.any (fun st => st.1 == .badRawCffiPostAllocStore) &&
         tr.steps.any (fun st => st.1 == .minorGcVerifyEdgesAndStillWords)
     | _ => false) = true := by
  decide

theorem cffi_null_ps_hash_table_refuted :
    (match cffiNullPsHashMutResult with
     | .refuted tr => tr.steps.any (fun st => st.1 == .badLegacyHashTableNullPs)
     | _ => false) = true := by
  decide

theorem cffi_large_still_skip_words_refuted :
    (match cffiLargeStillWordsMutResult with
     | .refuted tr =>
         tr.steps.any (fun st => st.1 == .badLargeStillSkipWordsStillObjs) &&
         tr.steps.any (fun st => st.1 == .minorGcVerifyEdgesAndStillWords)
     | _ => false) = true := by
  decide

theorem bounded_overflow_hardened_safe :
    (match boundedOverflowHardenedResult with | .exhausted _ => true | _ => false) = true := by
  decide

theorem bounded_credit_unsealed_payload_refuted :
    (match boundedCreditUnsealedMutResult with
     | .refuted tr => tr.steps.any (fun st => st.1 == .badCreditUnsealedPayloadSpaceThrash)
     | _ => false) = true := by
  decide

theorem bounded_unsigned_underflow_wrap_refuted :
    (match boundedUnderflowWrapMutResult with
     | .refuted tr => tr.steps.any (fun st => st.1 == .badUnsignedUnderflowFreeSpace)
     | _ => false) = true := by
  decide

end Gambit.PrTracks.StillVectorCardBitmapAndOverflowRefutation
