import Lean.Data.Json
import LeanPoo.Verification.BackwardSearch

/-!
  Kernel-Verified BackwardSearch Refutations for Lazy Uninterned Symkey CAS
  Materialization & Subvector/Subvalues Range Write-Barrier Safety
  (`Gambit.ModernDesign.LazySymkeyCasAndRangeBarrierRefutation`).

  Decomposes the two generational/SATB/enclave barrier contracts into orthogonal
  exact 32-state `BackwardSystem`s (`by decide` at default `maxRecDepth`,
  0 `sorryAx`, 0 `native_decide`):
    1. `LazySymkeyCasSys` (`lib/gambit/symkey/symkey.scm`,
       `include/_gambit/runtime_mem_setup_exports.h.in` `___gc_slot_cas_barrier`,
       `lib/_mem/gc-stack-and-obj-scan.inc`):
       Lazy uninterned gensyms/keywords (`(##make-uninterned-symbol counter hash)`)
       promoted to Mature Immix space (`___MOVABLE1`) and materialized via
       `##symbol->string` / `##keyword->string` CAS with a freshly allocated
       local-nursery/young string `fresh` (`___MOVABLE0`).
       Proves hardened `.exhausted` and refutes:
         - `badRawSymkeyCasNoBarrier` (dangling `sym->name` after local-nursery
           or Minor GC reclaims `fresh`, causing `FULL_COMPACT` corruption),
         - `badSymkeyCardDirtyNoLocalEscape` (core-private local nursery half-flip
           reclaims `fresh` while `local_young_escaped_ == 0`),
         - `badSymkeyOverwriteNoSatb` (concurrent Yuasa SATB snapshot loss when
           CAS overwrites a snapshotted mature value without SATB shading).
    2. `SubvectRangeBarrierSys` (`lib/_std#.scm`,
       `include/_gambit/gc_write_barrier_inline.h.in` `___GC_WRITE_BARRIER_RANGE`,
       `lib/_mem/write-barrier.inc` `___gc_write_barrier_range`):
       Bulk `memmove` of pointer-bearing Scheme slots (`##subvector-move!`,
       `##vector-copy`, `##subvalues-move!`, `##values-copy`) into Mature/Survivor
       containers or inside Zero-GC Enclaves.
       Proves hardened `.exhausted` and refutes:
         - `badSubvectMoveSkipRangeBarrier` (reverted `_std#.scm` defect: clean
           mature/survivor destination retains reclaimed young element),
         - `badRangeBarrierSkipSatbPreShade` (overwritten mature element lost
           during active concurrent SATB marking),
         - `badRangeBarrierAllowOffArenaEnclave` (off-arena `subvector-move!`
           escapes Zero-GC enclave without write-barrier violation trap).
-/

namespace Gambit.ModernDesign.LazySymkeyCasAndRangeBarrierRefutation

open LeanPoo.Verification

private def allBools : List Bool := [false, true]

/-! ### Part 1: Lazy Mature Symkey CAS Materialization (`___gc_slot_cas_barrier`) -/

structure SymkeyCasState where
  symMatureHasYoungStr : Bool
  cardDirtyAndEscaped  : Bool
  satbShadedOnCas      : Bool
  danglingSymNameUaf   : Bool
  satbLostSnapshot     : Bool
  deriving DecidableEq, Repr

def symkeyCasInit : SymkeyCasState :=
  { symMatureHasYoungStr := false, cardDirtyAndEscaped := false,
    satbShadedOnCas := false, danglingSymNameUaf := false,
    satbLostSnapshot := false }

inductive SymkeyCasAct where
  | casLazySymNameBarriered
  | localOrMinorGcPromoteSafe
  | fullCompactScanSymSafe
  | badRawSymkeyCasNoBarrier
  | badSymkeyCardDirtyNoLocalEscape
  | badSymkeyOverwriteNoSatb
  deriving DecidableEq, Repr

def encodeSymkeyCasState (s : SymkeyCasState) : Lean.Json :=
  Lean.Json.mkObj
    [ ("symMatureHasYoungStr", Lean.toJson s.symMatureHasYoungStr),
      ("cardDirtyAndEscaped", Lean.toJson s.cardDirtyAndEscaped),
      ("satbShadedOnCas", Lean.toJson s.satbShadedOnCas),
      ("danglingSymNameUaf", Lean.toJson s.danglingSymNameUaf),
      ("satbLostSnapshot", Lean.toJson s.satbLostSnapshot) ]

def symkeyCasStep (allowMut : Option SymkeyCasAct) (s : SymkeyCasState) (a : SymkeyCasAct) :
    Option SymkeyCasState :=
  match a with
  | .casLazySymNameBarriered =>
      if !s.symMatureHasYoungStr then
        some { s with symMatureHasYoungStr := true,
                      cardDirtyAndEscaped := true,
                      satbShadedOnCas := true }
      else none
  | .localOrMinorGcPromoteSafe =>
      if s.symMatureHasYoungStr then
        if s.cardDirtyAndEscaped then
          some { s with symMatureHasYoungStr := false, cardDirtyAndEscaped := false }
        else
          some { s with danglingSymNameUaf := true }
      else none
  | .fullCompactScanSymSafe =>
      if !s.danglingSymNameUaf && (!s.symMatureHasYoungStr || s.cardDirtyAndEscaped) then
        some s
      else none
  | .badRawSymkeyCasNoBarrier =>
      if allowMut == some .badRawSymkeyCasNoBarrier && !s.symMatureHasYoungStr then
        some { s with symMatureHasYoungStr := true, cardDirtyAndEscaped := false }
      else none
  | .badSymkeyCardDirtyNoLocalEscape =>
      if allowMut == some .badSymkeyCardDirtyNoLocalEscape && !s.symMatureHasYoungStr then
        some { s with symMatureHasYoungStr := true,
                      cardDirtyAndEscaped := false,
                      danglingSymNameUaf := true }
      else none
  | .badSymkeyOverwriteNoSatb =>
      if allowMut == some .badSymkeyOverwriteNoSatb && !s.satbLostSnapshot then
        some { s with symMatureHasYoungStr := true,
                      cardDirtyAndEscaped := true,
                      satbShadedOnCas := false,
                      satbLostSnapshot := true }
      else none

def symkeyCasStepList (allowMut : Option SymkeyCasAct) (s : SymkeyCasState) :
    List (SymkeyCasAct × SymkeyCasState) :=
  let acts : List SymkeyCasAct :=
    [ .casLazySymNameBarriered, .localOrMinorGcPromoteSafe, .fullCompactScanSymSafe,
      .badRawSymkeyCasNoBarrier, .badSymkeyCardDirtyNoLocalEscape,
      .badSymkeyOverwriteNoSatb ]
  acts.filterMap fun a => (symkeyCasStep allowMut s a).map fun s' => (a, s')

private def allSymkeyCasStates : List SymkeyCasState :=
  allBools.flatMap fun b1 =>
  allBools.flatMap fun b2 =>
  allBools.flatMap fun b3 =>
  allBools.flatMap fun b4 =>
  allBools.map fun b5 =>
    { symMatureHasYoungStr := b1, cardDirtyAndEscaped := b2,
      satbShadedOnCas := b3, danglingSymNameUaf := b4, satbLostSnapshot := b5 }

def symkeyCasPredecessors (allowMut : Option SymkeyCasAct) (target : SymkeyCasState) :
    List (SymkeyCasAct × SymkeyCasState) :=
  allSymkeyCasStates.flatMap fun s =>
    (symkeyCasStepList allowMut s).filterMap fun (a, next) =>
      if next == target then some (a, s) else none

theorem symkeyCasPredecessors_sound (allowMut : Option SymkeyCasAct)
    (target : SymkeyCasState) (a : SymkeyCasAct) (s : SymkeyCasState)
    (hMem : (a, s) ∈ symkeyCasPredecessors allowMut target) :
    (a, target) ∈ symkeyCasStepList allowMut s := by
  unfold symkeyCasPredecessors at hMem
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

def mkSymkeyCasSys (allowMut : Option SymkeyCasAct) :
    BackwardSystem SymkeyCasState SymkeyCasAct where
  isInit := fun s => s == symkeyCasInit
  stepRel := fun s a s' => (a, s') ∈ symkeyCasStepList allowMut s
  predecessors := symkeyCasPredecessors allowMut
  pred_sound := fun s' a s h => symkeyCasPredecessors_sound allowMut s' a s h

def badSymkeyUafStates : List SymkeyCasState :=
  allSymkeyCasStates.filter fun s => s.danglingSymNameUaf

def badSymkeySatbStates : List SymkeyCasState :=
  allSymkeyCasStates.filter fun s => s.satbLostSnapshot

def allSymkeyCasBadStates : List SymkeyCasState :=
  allSymkeyCasStates.filter fun s => s.danglingSymNameUaf || s.satbLostSnapshot

def symkeyCasHardenedResult : BackwardRefuteResult SymkeyCasState SymkeyCasAct :=
  backwardSearch (mkSymkeyCasSys none) allSymkeyCasBadStates 6 32 96

def symkeyRawCasResult : BackwardRefuteResult SymkeyCasState SymkeyCasAct :=
  backwardSearch (mkSymkeyCasSys (some .badRawSymkeyCasNoBarrier)) badSymkeyUafStates 6 32 96

def symkeyCardDirtyNoEscapeResult : BackwardRefuteResult SymkeyCasState SymkeyCasAct :=
  backwardSearch (mkSymkeyCasSys (some .badSymkeyCardDirtyNoLocalEscape)) badSymkeyUafStates 6 32 96

def symkeyOverwriteNoSatbResult : BackwardRefuteResult SymkeyCasState SymkeyCasAct :=
  backwardSearch (mkSymkeyCasSys (some .badSymkeyOverwriteNoSatb)) badSymkeySatbStates 6 32 96


/-! ### Part 2: Subvector / Subvalues Bulk Range Write Barrier (`___GC_WRITE_BARRIER_RANGE`) -/

structure RangeWbState where
  bulkMovedYoungToOld   : Bool
  rangeDirtyAndEscaped  : Bool
  danglingRangeSlotUaf  : Bool
  satbRangeSnapshotLost : Bool
  enclaveOffArenaEscape : Bool
  deriving DecidableEq, Repr

def rangeWbInit : RangeWbState :=
  { bulkMovedYoungToOld := false, rangeDirtyAndEscaped := false,
    danglingRangeSlotUaf := false, satbRangeSnapshotLost := false,
    enclaveOffArenaEscape := false }

inductive RangeWbAct where
  | subvectOrValuesMoveBarriered
  | minorOrLocalGcTraceRangeSafe
  | enclaveSubvectOffArenaTrapped
  | badSubvectMoveSkipRangeBarrier
  | badRangeBarrierSkipSatbPreShade
  | badRangeBarrierAllowOffArenaEnclave
  deriving DecidableEq, Repr

def encodeRangeWbState (s : RangeWbState) : Lean.Json :=
  Lean.Json.mkObj
    [ ("bulkMovedYoungToOld", Lean.toJson s.bulkMovedYoungToOld),
      ("rangeDirtyAndEscaped", Lean.toJson s.rangeDirtyAndEscaped),
      ("danglingRangeSlotUaf", Lean.toJson s.danglingRangeSlotUaf),
      ("satbRangeSnapshotLost", Lean.toJson s.satbRangeSnapshotLost),
      ("enclaveOffArenaEscape", Lean.toJson s.enclaveOffArenaEscape) ]

def rangeWbStep (allowMut : Option RangeWbAct) (s : RangeWbState) (a : RangeWbAct) :
    Option RangeWbState :=
  match a with
  | .subvectOrValuesMoveBarriered =>
      if !s.bulkMovedYoungToOld then
        some { s with bulkMovedYoungToOld := true, rangeDirtyAndEscaped := true }
      else none
  | .minorOrLocalGcTraceRangeSafe =>
      if s.bulkMovedYoungToOld then
        if s.rangeDirtyAndEscaped then
          some { s with bulkMovedYoungToOld := false, rangeDirtyAndEscaped := false }
        else
          some { s with danglingRangeSlotUaf := true }
      else none
  | .enclaveSubvectOffArenaTrapped =>
      if !s.enclaveOffArenaEscape then some s else none
  | .badSubvectMoveSkipRangeBarrier =>
      if allowMut == some .badSubvectMoveSkipRangeBarrier && !s.bulkMovedYoungToOld then
        some { s with bulkMovedYoungToOld := true, rangeDirtyAndEscaped := false }
      else none
  | .badRangeBarrierSkipSatbPreShade =>
      if allowMut == some .badRangeBarrierSkipSatbPreShade && !s.satbRangeSnapshotLost then
        some { s with bulkMovedYoungToOld := true,
                      rangeDirtyAndEscaped := true,
                      satbRangeSnapshotLost := true }
      else none
  | .badRangeBarrierAllowOffArenaEnclave =>
      if allowMut == some .badRangeBarrierAllowOffArenaEnclave && !s.enclaveOffArenaEscape then
        some { s with enclaveOffArenaEscape := true }
      else none

def rangeWbStepList (allowMut : Option RangeWbAct) (s : RangeWbState) :
    List (RangeWbAct × RangeWbState) :=
  let acts : List RangeWbAct :=
    [ .subvectOrValuesMoveBarriered, .minorOrLocalGcTraceRangeSafe,
      .enclaveSubvectOffArenaTrapped, .badSubvectMoveSkipRangeBarrier,
      .badRangeBarrierSkipSatbPreShade, .badRangeBarrierAllowOffArenaEnclave ]
  acts.filterMap fun a => (rangeWbStep allowMut s a).map fun s' => (a, s')

private def allRangeWbStates : List RangeWbState :=
  allBools.flatMap fun b1 =>
  allBools.flatMap fun b2 =>
  allBools.flatMap fun b3 =>
  allBools.flatMap fun b4 =>
  allBools.map fun b5 =>
    { bulkMovedYoungToOld := b1, rangeDirtyAndEscaped := b2,
      danglingRangeSlotUaf := b3, satbRangeSnapshotLost := b4,
      enclaveOffArenaEscape := b5 }

def rangeWbPredecessors (allowMut : Option RangeWbAct) (target : RangeWbState) :
    List (RangeWbAct × RangeWbState) :=
  allRangeWbStates.flatMap fun s =>
    (rangeWbStepList allowMut s).filterMap fun (a, next) =>
      if next == target then some (a, s) else none

theorem rangeWbPredecessors_sound (allowMut : Option RangeWbAct)
    (target : RangeWbState) (a : RangeWbAct) (s : RangeWbState)
    (hMem : (a, s) ∈ rangeWbPredecessors allowMut target) :
    (a, target) ∈ rangeWbStepList allowMut s := by
  unfold rangeWbPredecessors at hMem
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

def mkRangeWbSys (allowMut : Option RangeWbAct) :
    BackwardSystem RangeWbState RangeWbAct where
  isInit := fun s => s == rangeWbInit
  stepRel := fun s a s' => (a, s') ∈ rangeWbStepList allowMut s
  predecessors := rangeWbPredecessors allowMut
  pred_sound := fun s' a s h => rangeWbPredecessors_sound allowMut s' a s h

def badRangeUafStates : List RangeWbState :=
  allRangeWbStates.filter fun s => s.danglingRangeSlotUaf

def badRangeSatbStates : List RangeWbState :=
  allRangeWbStates.filter fun s => s.satbRangeSnapshotLost

def badRangeEnclaveStates : List RangeWbState :=
  allRangeWbStates.filter fun s => s.enclaveOffArenaEscape

def allRangeWbBadStates : List RangeWbState :=
  allRangeWbStates.filter fun s =>
    s.danglingRangeSlotUaf || s.satbRangeSnapshotLost || s.enclaveOffArenaEscape

def rangeWbHardenedResult : BackwardRefuteResult RangeWbState RangeWbAct :=
  backwardSearch (mkRangeWbSys none) allRangeWbBadStates 6 32 96

def rangeSkipSubvectMoveResult : BackwardRefuteResult RangeWbState RangeWbAct :=
  backwardSearch (mkRangeWbSys (some .badSubvectMoveSkipRangeBarrier)) badRangeUafStates 6 32 96

def rangeSkipSatbPreShadeResult : BackwardRefuteResult RangeWbState RangeWbAct :=
  backwardSearch (mkRangeWbSys (some .badRangeBarrierSkipSatbPreShade)) badRangeSatbStates 6 32 96

def rangeAllowOffArenaEnclaveResult : BackwardRefuteResult RangeWbState RangeWbAct :=
  backwardSearch (mkRangeWbSys (some .badRangeBarrierAllowOffArenaEnclave)) badRangeEnclaveStates 6 32 96


/-! ### Kernel-Verified Exhaustion & Mutant Refutation Theorems -/

theorem symkey_cas_hardened_safe :
    (match symkeyCasHardenedResult with | .exhausted _ => true | _ => false) = true := by
  decide

theorem symkey_raw_cas_no_barrier_refuted :
    (match symkeyRawCasResult with
     | .refuted tr =>
         tr.steps.any (fun st => st.1 == .badRawSymkeyCasNoBarrier) &&
         tr.steps.any (fun st => st.1 == .localOrMinorGcPromoteSafe)
     | _ => false) = true := by
  decide

theorem symkey_card_dirty_no_local_escape_refuted :
    (match symkeyCardDirtyNoEscapeResult with
     | .refuted tr => tr.steps.any (fun st => st.1 == .badSymkeyCardDirtyNoLocalEscape)
     | _ => false) = true := by
  decide

theorem symkey_cas_overwrite_no_satb_refuted :
    (match symkeyOverwriteNoSatbResult with
     | .refuted tr => tr.steps.any (fun st => st.1 == .badSymkeyOverwriteNoSatb)
     | _ => false) = true := by
  decide

theorem range_wb_hardened_safe :
    (match rangeWbHardenedResult with | .exhausted _ => true | _ => false) = true := by
  decide

theorem range_wb_skip_subvect_move_refuted :
    (match rangeSkipSubvectMoveResult with
     | .refuted tr =>
         tr.steps.any (fun st => st.1 == .badSubvectMoveSkipRangeBarrier) &&
         tr.steps.any (fun st => st.1 == .minorOrLocalGcTraceRangeSafe)
     | _ => false) = true := by
  decide

theorem range_wb_skip_satb_preshade_refuted :
    (match rangeSkipSatbPreShadeResult with
     | .refuted tr => tr.steps.any (fun st => st.1 == .badRangeBarrierSkipSatbPreShade)
     | _ => false) = true := by
  decide

theorem range_wb_allow_off_arena_enclave_refuted :
    (match rangeAllowOffArenaEnclaveResult with
     | .refuted tr => tr.steps.any (fun st => st.1 == .badRangeBarrierAllowOffArenaEnclave)
     | _ => false) = true := by
  decide

end Gambit.ModernDesign.LazySymkeyCasAndRangeBarrierRefutation
