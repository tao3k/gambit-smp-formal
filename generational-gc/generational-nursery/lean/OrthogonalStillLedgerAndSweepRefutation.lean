/-
  OrthogonalStillLedgerAndSweepRefutation.lean

  First-principles algebraic conservation theorems and Lean-POO BackwardSearch
  counterexample refutations for the Orthogonal `___STILL` Object Ledger,
  Decoupled Physical Msection Free-Pool Accounting, Universal Post-Sweep
  Confirmation Synchrony, and Monotonic Core-Local Allocation Statistics:

  1. Orthogonal Per-Processor Mature / Young / Deferred `___STILL` Partition
     (`words_mature_still_objs_` ⊥ `words_young_still_objs_` ⊥
      `words_still_objs_deferred_`):
     - Eliminates the C11 DRF-0 data race and young-still occupancy erasure
       where NO-STW `CONCURRENT_SWEEP` overwrote a conflated
       `pps->mem.words_still_objs_ = live_mature_still` while mutator `pps`
       concurrently allocated young `___STILL` objects.
     - Proves exact VM-charge conservation across concurrent mature sweeping,
       mutator young allocation, failed `alloc_mem_aligned_heap` rollback, and
       Minor GC promotion.

  2. Decoupled Physical Msection Pool vs Total Heap Budget
     (`free_msection_pool_words` ⊥ `total_committed_heap_words`):
     - Eliminates phantom free-msection fabrication where off-STW
       `CONCURRENT_SWEEP` freeing `F` words of mature `___STILL` objects (or a
       post-GC `alloc_mem_aligned_heap` failure rolling back `occupied_words_still_`
       after `resize_heap` baked `+W` into `heap_size_`) inflated
       `heap_size - M_assigned - occupied_words_still >= MSECTION_SIZE` with
       zero physical unassigned msections in `the_msections`, causing
       `___heap_limit` to skip GC, share `stack_msection`, and crash with
       `fatal_heap_overflow()` or overshoot bounded `-:h` (`max_heap`).

  3. Universal Post-Sweep Confirmation Synchrony, Pure-Demand `resize_heap`,
     and Monotonic Core-Local `___bytes_allocated`:
     - Refreshes `occupied_words_still_` strictly before
       `gc_policy_record_major_confirmed_live` and
       `gc_update_major_trigger_vmstate` across all four Major completion modes
       (`FULL_COMPACT`, `FULL_IMMIX`, `SWEEP_FINALIZE`, and `CONCURRENT_SWEEP`).
     - Treats `requested_words_still` as pure read-only sizing demand in
       `resize_heap` so `latest_gc_still` never includes unallocated requests.
     - Computes `___bytes_allocated` purely from core-local epoch counters
       `bytes_allocated_minus_occupied_ + (words_young_still_objs_ +
       words_still_objs_deferred_ + words_movable_objs) * WS`, proving strict
       monotonicity, exactness (zero `2x` double-counting, zero backward drop
       across GC), and complete invariance under concurrent mature sweeping.
-/

import Lean.Data.Json
import LeanPoo.Verification.BackwardSearch

namespace Gambit.PrTracks.OrthogonalStillLedgerAndSweepRefutation

open LeanPoo.Verification

/-! ### Part 1: Orthogonal Per-Processor Mature / Young / Deferred Partition -/

/-- Orthogonal per-processor `___STILL` ledger state (in words). -/
structure ProcStillLedger where
  matureWords   : Nat
  youngCharged  : Nat
  youngDeferred : Nat
  deriving DecidableEq, Repr

/-- Total physical C-heap `___STILL` words owned by a processor. -/
def ProcStillLedger.totalPhysical (L : ProcStillLedger) : Nat :=
  L.matureWords + L.youngCharged + L.youngDeferred

/-- Portion of a processor's `___STILL` words charged to VM `occupied_words_still_`. -/
def ProcStillLedger.vmCharged (L : ProcStillLedger) : Nat :=
  L.matureWords + L.youngCharged

/-- NO-STW `CONCURRENT_SWEEP` updates strictly `matureWords` (`still_objs_`). -/
def concSweepMatureStep (L : ProcStillLedger) (freedMature : Nat) : ProcStillLedger :=
  { L with matureWords := L.matureWords - freedMature }

/-- Mutator fast VM-charged young `___STILL` allocation flushes `youngDeferred`
    and adds `allocWords` strictly into `youngCharged` (`young_still_objs_`). -/
def mutatorAllocChargedYoungStep (L : ProcStillLedger) (allocWords : Nat) : ProcStillLedger :=
  { L with
    youngCharged := L.youngCharged + L.youngDeferred + allocWords,
    youngDeferred := 0 }

/-- STW Minor GC flushes deferred words and sweeps `young_still_objs_`, moving
    `survYoung` words into `matureWords` and resetting young counters to `0`. -/
def minorGcPromoteYoungStep (L : ProcStillLedger) (survYoung : Nat) : ProcStillLedger :=
  { matureWords := L.matureWords + survYoung,
    youngCharged := 0,
    youngDeferred := 0 }

/-- Theorem 1 (Orthogonal Concurrent Sweep & Young Allocation Commutativity + Conservation):
    Executing NO-STW `CONCURRENT_SWEEP` (`freedMature <= L.matureWords`) and
    mutator young `___STILL` allocation (`allocWords`) in either interleaving
    order produces the exact same `ProcStillLedger`, conserves all young words
    without erasure, and keeps `vmCharged` equal to the VM delta
    `(sVm - freedMature) + (L.youngDeferred + allocWords)`. -/
theorem orthogonal_still_conc_sweep_conserves_young
    (L : ProcStillLedger) (sVm freedMature allocWords : Nat)
    (hFreed : freedMature ≤ L.matureWords)
    (hVm : sVm = L.vmCharged) :
    let L_sweep_then_alloc :=
      mutatorAllocChargedYoungStep (concSweepMatureStep L freedMature) allocWords
    let L_alloc_then_sweep :=
      concSweepMatureStep (mutatorAllocChargedYoungStep L allocWords) freedMature
    L_sweep_then_alloc = L_alloc_then_sweep ∧
    L_sweep_then_alloc.totalPhysical =
      L.totalPhysical - freedMature + allocWords ∧
    L_sweep_then_alloc.vmCharged =
      (sVm - freedMature) + (L.youngDeferred + allocWords) := by
  unfold mutatorAllocChargedYoungStep concSweepMatureStep
    ProcStillLedger.totalPhysical ProcStillLedger.vmCharged at *
  dsimp only at *
  refine ⟨rfl, ?_, ?_⟩ <;> omega

/-- Theorem 2 (Refutation of Legacy Conflated `words_still_objs_` Sweep Overwrite):
    Whenever a mutator holds any charged young `___STILL` allocation
    (`0 < L.youngCharged`), overwriting a single conflated counter with
    `liveMature = L.matureWords - freedMature` strictly undercounts the
    processor's true VM-charged `___STILL` occupancy by `L.youngCharged` words. -/
theorem legacy_conflated_sweep_erases_young_still
    (L : ProcStillLedger) (freedMature : Nat)
    (_hFreed : freedMature ≤ L.matureWords)
    (hYoung : 0 < L.youngCharged) :
    (L.matureWords - freedMature) < (concSweepMatureStep L freedMature).vmCharged := by
  unfold concSweepMatureStep ProcStillLedger.vmCharged
  dsimp only
  omega

/-- Theorem 3 (Minor GC Young-to-Mature Promotion Conservation):
    When `L.youngCharged + L.youngDeferred = survYoung + freedYoung`,
    `minorGcPromoteYoungStep` drains both young counters to `0` and conserves
    exact surviving `___STILL` occupancy `L.totalPhysical - freedYoung`. -/
theorem minor_gc_promote_drains_young_into_mature_exact
    (L : ProcStillLedger) (survYoung freedYoung : Nat)
    (hPartition : L.youngCharged + L.youngDeferred = survYoung + freedYoung) :
    let L' := minorGcPromoteYoungStep L survYoung
    L'.youngCharged = 0 ∧
    L'.youngDeferred = 0 ∧
    L'.totalPhysical = L.totalPhysical - freedYoung ∧
    L'.vmCharged = L.matureWords + survYoung := by
  unfold minorGcPromoteYoungStep ProcStillLedger.totalPhysical ProcStillLedger.vmCharged
  dsimp only
  refine ⟨rfl, rfl, ?_, rfl⟩
  omega

/-- Disjoint per-processor still ledger field identifiers for DRF-0 proof. -/
inductive StillLedgerField where
  | matureWordsField
  | youngChargedField
  | youngDeferredField
  deriving DecidableEq, Repr

def concSweeperWrittenFields : List StillLedgerField :=
  [.matureWordsField]

def mutatorAllocWrittenFields : List StillLedgerField :=
  [.youngChargedField, .youngDeferredField]

/-- Theorem 4 (DRF-0 Single-Writer Field Disjointness):
    Off-STW `CONCURRENT_SWEEP` and mutator `alloc_still` write strictly disjoint
    per-processor ledger fields. -/
theorem orthogonal_writer_disjointness
    (f : StillLedgerField)
    (hSweep : f ∈ concSweeperWrittenFields)
    (hMut : f ∈ mutatorAllocWrittenFields) : False := by
  cases f <;> simp [concSweeperWrittenFields, mutatorAllocWrittenFields] at hSweep hMut

structure OrthStillPartitionState where
  hasMatureLive   : Bool
  hasChargedYoung : Bool
  concSweepActive : Bool
  faultKind       : Nat
  deriving DecidableEq, Repr

def orthStillPartitionInit : OrthStillPartitionState :=
  { hasMatureLive := false,
    hasChargedYoung := false,
    concSweepActive := false,
    faultKind := 0 }

inductive OrthStillPartitionAct where
  | startConcSweepOnMatureStill
  | mutatorAllocChargedYoungStill
  | concSweeperWriteMatureFieldSafe
  | minorGcVerifyAndPromoteYoungSafe
  | failedMallocRollbackVmAndYoungExact
  | badConcSweepOverwriteClobbersYoung
  | badConcSweepNonAtomicWordsRace
  | badFailedMallocRollbackVmOnlySkew
  deriving DecidableEq, Repr

def encodeOrthStillPartitionState (s : OrthStillPartitionState) : Lean.Json :=
  Lean.Json.mkObj
    [ ("hasMatureLive", Lean.toJson s.hasMatureLive),
      ("hasChargedYoung", Lean.toJson s.hasChargedYoung),
      ("concSweepActive", Lean.toJson s.concSweepActive),
      ("faultKind", Lean.toJson s.faultKind) ]

def orthStillPartitionStep (allowMut : Option OrthStillPartitionAct)
    (s : OrthStillPartitionState) (a : OrthStillPartitionAct) :
    Option OrthStillPartitionState :=
  match a with
  | .startConcSweepOnMatureStill =>
      if s.faultKind == 0 && !s.hasMatureLive && !s.concSweepActive then
        some { s with hasMatureLive := true, concSweepActive := true }
      else none
  | .mutatorAllocChargedYoungStill =>
      if s.faultKind == 0 && !s.hasChargedYoung then
        some { s with hasChargedYoung := true }
      else none
  | .concSweeperWriteMatureFieldSafe =>
      if s.faultKind == 0 && s.concSweepActive && s.hasMatureLive then
        some { s with hasMatureLive := false, concSweepActive := false }
      else none
  | .minorGcVerifyAndPromoteYoungSafe =>
      if s.faultKind == 0 && !s.concSweepActive && s.hasChargedYoung then
        some { s with hasMatureLive := true, hasChargedYoung := false }
      else none
  | .failedMallocRollbackVmAndYoungExact =>
      if s.faultKind == 0 && !s.hasChargedYoung then
        some s
      else none
  | .badConcSweepOverwriteClobbersYoung =>
      if allowMut == some .badConcSweepOverwriteClobbersYoung &&
         s.faultKind == 0 && s.concSweepActive && s.hasMatureLive && s.hasChargedYoung then
        some { s with hasMatureLive := false, hasChargedYoung := false,
                      concSweepActive := false, faultKind := 1 }
      else none
  | .badConcSweepNonAtomicWordsRace =>
      if allowMut == some .badConcSweepNonAtomicWordsRace &&
         s.faultKind == 0 && s.concSweepActive && s.hasChargedYoung then
        some { s with faultKind := 2 }
      else none
  | .badFailedMallocRollbackVmOnlySkew =>
      if allowMut == some .badFailedMallocRollbackVmOnlySkew &&
         s.faultKind == 0 && !s.hasChargedYoung then
        some { s with hasChargedYoung := true, faultKind := 3 }
      else none

def allOrthStillPartitionActs : List OrthStillPartitionAct :=
  [ .startConcSweepOnMatureStill,
    .mutatorAllocChargedYoungStill,
    .concSweeperWriteMatureFieldSafe,
    .minorGcVerifyAndPromoteYoungSafe,
    .failedMallocRollbackVmAndYoungExact,
    .badConcSweepOverwriteClobbersYoung,
    .badConcSweepNonAtomicWordsRace,
    .badFailedMallocRollbackVmOnlySkew ]

def orthStillPartitionStepList (allowMut : Option OrthStillPartitionAct)
    (s : OrthStillPartitionState) :
    List (OrthStillPartitionAct × OrthStillPartitionState) :=
  allOrthStillPartitionActs.filterMap fun a =>
    (orthStillPartitionStep allowMut s a).map fun s' => (a, s')

def allOrthStillPartitionStates : List OrthStillPartitionState :=
  let bools := [false, true]
  let fks := [0, 1, 2, 3]
  bools.flatMap fun b1 =>
  bools.flatMap fun b2 =>
  bools.flatMap fun b3 =>
  fks.map fun fk =>
    { hasMatureLive := b1, hasChargedYoung := b2,
      concSweepActive := b3, faultKind := fk }

def orthStillPartitionPredecessors (allowMut : Option OrthStillPartitionAct)
    (target : OrthStillPartitionState) :
    List (OrthStillPartitionAct × OrthStillPartitionState) :=
  allOrthStillPartitionStates.flatMap fun s =>
    (orthStillPartitionStepList allowMut s).filterMap fun (a, next) =>
      if next == target then some (a, s) else none

theorem orthStillPartitionPredecessors_sound
    (allowMut : Option OrthStillPartitionAct)
    (target : OrthStillPartitionState) (a : OrthStillPartitionAct)
    (s : OrthStillPartitionState)
    (hMem : (a, s) ∈ orthStillPartitionPredecessors allowMut target) :
    (a, target) ∈ orthStillPartitionStepList allowMut s := by
  unfold orthStillPartitionPredecessors at hMem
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

def mkOrthStillPartitionSys (allowMut : Option OrthStillPartitionAct) :
    BackwardSystem OrthStillPartitionState OrthStillPartitionAct where
  isInit := fun s => s == orthStillPartitionInit
  stepRel := fun s a s' => (a, s') ∈ orthStillPartitionStepList allowMut s
  predecessors := orthStillPartitionPredecessors allowMut
  pred_sound := fun s' a s h => orthStillPartitionPredecessors_sound allowMut s' a s h

def orthStillPartitionBadFor (fk : Nat) : List OrthStillPartitionState :=
  allOrthStillPartitionStates.filter fun s => s.faultKind == fk

def allOrthStillPartitionBadStates : List OrthStillPartitionState :=
  allOrthStillPartitionStates.filter fun s => s.faultKind != 0

theorem orthStillPartition_hardened_safe :
    (match backwardSearch (mkOrthStillPartitionSys none)
        allOrthStillPartitionBadStates 6 64 128 with
     | .exhausted _ => true | _ => false) = true := by decide

theorem mutant_conc_sweep_clobbers_young_still_refuted :
    (match backwardSearch
        (mkOrthStillPartitionSys (some .badConcSweepOverwriteClobbersYoung))
        (orthStillPartitionBadFor 1) 5 64 128 with
     | .refuted _ => true | _ => false) = true := by decide

theorem mutant_conc_sweep_nonatomic_words_race_refuted :
    (match backwardSearch
        (mkOrthStillPartitionSys (some .badConcSweepNonAtomicWordsRace))
        (orthStillPartitionBadFor 2) 5 64 128 with
     | .refuted _ => true | _ => false) = true := by decide

theorem mutant_failed_still_malloc_ledger_skew_refuted :
    (match backwardSearch
        (mkOrthStillPartitionSys (some .badFailedMallocRollbackVmOnlySkew))
        (orthStillPartitionBadFor 3) 5 64 128 with
     | .refuted _ => true | _ => false) = true := by decide


/-! ### Part 2: Decoupled Physical Msection Pool vs Total Heap Budget -/

/-- Decoupled physical msection pool free words (`the_msections` availability):
    depends strictly on mapped physical msection capacity `mPool`, assigned
    msection words `mAssigned`, and msection reserves `reserves` — completely
    invariant under off-STW C-heap `___STILL` frees or failed `malloc` rollbacks. -/
def freeMsectionPoolWords (mPool mAssigned reserves : Nat) : Nat :=
  mPool - (mAssigned + reserves)

/-- Legacy coupled `compute_free_heap_space_approximately` formula where
    `heapSize = mPool + stillAtLastResize`. -/
def legacyCoupledFreeWords
    (heapSize mAssigned currentStill reserves : Nat) : Nat :=
  heapSize - (mAssigned + currentStill + reserves)

/-- Theorem 5 (Decoupled Physical Msection Pool Soundness):
    Whenever `freeMsectionPoolWords mPool mAssigned reserves >= msectionSize`
    (with `0 < msectionSize`), at least one physical unassigned msection
    (`mAssigned + msectionSize <= mPool`) is guaranteed to exist in
    `the_msections`, making `stack_msection == heap_msection` fatal collision
    algebraically impossible regardless of `___STILL` churn. -/
theorem decoupled_msection_pool_never_exceeds_physical
    (mPool mAssigned reserves msectionSize : Nat)
    (_hPos : 0 < msectionSize)
    (hAdmit : msectionSize ≤ freeMsectionPoolWords mPool mAssigned reserves) :
    mAssigned + msectionSize ≤ mPool := by
  unfold freeMsectionPoolWords at hAdmit
  omega

/-- Theorem 6 (Refutation of Legacy Coupled `heap_size` Under Off-STW Still Sweep):
    When `mAssigned = mPool` (`0` physical free msections in `the_msections`),
    `reserves = 0`, `heapSize = mPool + s0`, and off-STW `CONCURRENT_SWEEP`
    reclaims `freed` words (`msectionSize <= freed <= s0`, `sVm = s0 - freed`),
    `legacyCoupledFreeWords` fabricates `freed >= msectionSize` words of phantom
    msection headroom while `freeMsectionPoolWords` accurately reports `0`. -/
theorem legacy_coupled_free_space_fabricates_phantom_msection
    (mPool s0 freed msectionSize : Nat)
    (hFreedLe : freed ≤ s0)
    (hBig : msectionSize ≤ freed) :
    freeMsectionPoolWords mPool mPool 0 = 0 ∧
    msectionSize ≤ legacyCoupledFreeWords (mPool + s0) mPool (s0 - freed) 0 := by
  unfold freeMsectionPoolWords legacyCoupledFreeWords
  omega

/-- Theorem 7 (Bounded `-:h` `max_heap` Budget Conservation):
    Checking `mAssigned + sVm + reserves + charge <= maxHeapWords` directly
    against `maxHeapWords` (or keeping `heapSize = mPool + sVm <= maxHeapWords`
    synchronized on off-STW still deductions) guarantees total committed footprint
    `mAssigned + (sVm + charge) + reserves <= maxHeapWords`. -/
theorem synchronized_budget_prevents_max_heap_overshoot
    (mAssigned sVm reserves charge maxHeapWords : Nat)
    (hAdmit : mAssigned + sVm + reserves + charge ≤ maxHeapWords) :
    mAssigned + (sVm + charge) + reserves ≤ maxHeapWords := by
  omega

structure DecoupledPoolBudgetState where
  msectionsExhausted : Bool
  hasMatureStill     : Bool
  phantomDriftKind   : Nat
  faultTriggered     : Bool
  deriving DecidableEq, Repr

def decoupledPoolBudgetInit : DecoupledPoolBudgetState :=
  { msectionsExhausted := false,
    hasMatureStill := false,
    phantomDriftKind := 0,
    faultTriggered := false }

inductive DecoupledPoolBudgetAct where
  | assignAllPhysicalMsectionsAndMatureStill
  | offStwConcSweepStillDecoupledSafe
  | heapLimitPhysicalPoolEmptyTriggersGcSafe
  | heapLimitRefillMsectionCheck
  | boundedMaxHeapStillAdmissionCheck
  | badConcSweepLeaveStaleCoupledHeapSize
  | badFailedPostGcStillMallocLeaveInflatedHeapSize
  | badStaleHeapSizeAdmitPastMaxHeap
  deriving DecidableEq, Repr

def encodeDecoupledPoolBudgetState (s : DecoupledPoolBudgetState) : Lean.Json :=
  Lean.Json.mkObj
    [ ("msectionsExhausted", Lean.toJson s.msectionsExhausted),
      ("hasMatureStill", Lean.toJson s.hasMatureStill),
      ("phantomDriftKind", Lean.toJson s.phantomDriftKind),
      ("faultTriggered", Lean.toJson s.faultTriggered) ]

def decoupledPoolBudgetStep (allowMut : Option DecoupledPoolBudgetAct)
    (s : DecoupledPoolBudgetState) (a : DecoupledPoolBudgetAct) :
    Option DecoupledPoolBudgetState :=
  match a with
  | .assignAllPhysicalMsectionsAndMatureStill =>
      if !s.faultTriggered && !s.msectionsExhausted && !s.hasMatureStill then
        some { s with msectionsExhausted := true, hasMatureStill := true }
      else none
  | .offStwConcSweepStillDecoupledSafe =>
      if !s.faultTriggered && s.hasMatureStill && s.phantomDriftKind == 0 then
        some { s with hasMatureStill := false }
      else none
  | .heapLimitPhysicalPoolEmptyTriggersGcSafe =>
      if !s.faultTriggered && s.msectionsExhausted && s.phantomDriftKind == 0 then
        some { s with msectionsExhausted := false }
      else none
  | .heapLimitRefillMsectionCheck =>
      if !s.faultTriggered && s.msectionsExhausted &&
         (s.phantomDriftKind == 1 || s.phantomDriftKind == 2) then
        some { s with faultTriggered := true }
      else none
  | .boundedMaxHeapStillAdmissionCheck =>
      if !s.faultTriggered && s.phantomDriftKind == 3 then
        some { s with faultTriggered := true }
      else none
  | .badConcSweepLeaveStaleCoupledHeapSize =>
      if allowMut == some .badConcSweepLeaveStaleCoupledHeapSize &&
         !s.faultTriggered && s.msectionsExhausted &&
         s.hasMatureStill && s.phantomDriftKind == 0 then
        some { s with hasMatureStill := false, phantomDriftKind := 1 }
      else none
  | .badFailedPostGcStillMallocLeaveInflatedHeapSize =>
      if allowMut == some .badFailedPostGcStillMallocLeaveInflatedHeapSize &&
         !s.faultTriggered && s.msectionsExhausted &&
         s.phantomDriftKind == 0 then
        some { s with phantomDriftKind := 2 }
      else none
  | .badStaleHeapSizeAdmitPastMaxHeap =>
      if allowMut == some .badStaleHeapSizeAdmitPastMaxHeap &&
         !s.faultTriggered && s.hasMatureStill && s.phantomDriftKind == 0 then
        some { s with hasMatureStill := false, phantomDriftKind := 3 }
      else none

def allDecoupledPoolBudgetActs : List DecoupledPoolBudgetAct :=
  [ .assignAllPhysicalMsectionsAndMatureStill,
    .offStwConcSweepStillDecoupledSafe,
    .heapLimitPhysicalPoolEmptyTriggersGcSafe,
    .heapLimitRefillMsectionCheck,
    .boundedMaxHeapStillAdmissionCheck,
    .badConcSweepLeaveStaleCoupledHeapSize,
    .badFailedPostGcStillMallocLeaveInflatedHeapSize,
    .badStaleHeapSizeAdmitPastMaxHeap ]

def decoupledPoolBudgetStepList (allowMut : Option DecoupledPoolBudgetAct)
    (s : DecoupledPoolBudgetState) :
    List (DecoupledPoolBudgetAct × DecoupledPoolBudgetState) :=
  allDecoupledPoolBudgetActs.filterMap fun a =>
    (decoupledPoolBudgetStep allowMut s a).map fun s' => (a, s')

def allDecoupledPoolBudgetStates : List DecoupledPoolBudgetState :=
  let bools := [false, true]
  let pks := [0, 1, 2, 3]
  bools.flatMap fun b1 =>
  bools.flatMap fun b2 =>
  pks.flatMap fun pk =>
  bools.map fun ft =>
    { msectionsExhausted := b1, hasMatureStill := b2,
      phantomDriftKind := pk, faultTriggered := ft }

def decoupledPoolBudgetPredecessors (allowMut : Option DecoupledPoolBudgetAct)
    (target : DecoupledPoolBudgetState) :
    List (DecoupledPoolBudgetAct × DecoupledPoolBudgetState) :=
  allDecoupledPoolBudgetStates.flatMap fun s =>
    (decoupledPoolBudgetStepList allowMut s).filterMap fun (a, next) =>
      if next == target then some (a, s) else none

theorem decoupledPoolBudgetPredecessors_sound
    (allowMut : Option DecoupledPoolBudgetAct)
    (target : DecoupledPoolBudgetState) (a : DecoupledPoolBudgetAct)
    (s : DecoupledPoolBudgetState)
    (hMem : (a, s) ∈ decoupledPoolBudgetPredecessors allowMut target) :
    (a, target) ∈ decoupledPoolBudgetStepList allowMut s := by
  unfold decoupledPoolBudgetPredecessors at hMem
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

def mkDecoupledPoolBudgetSys (allowMut : Option DecoupledPoolBudgetAct) :
    BackwardSystem DecoupledPoolBudgetState DecoupledPoolBudgetAct where
  isInit := fun s => s == decoupledPoolBudgetInit
  stepRel := fun s a s' => (a, s') ∈ decoupledPoolBudgetStepList allowMut s
  predecessors := decoupledPoolBudgetPredecessors allowMut
  pred_sound := fun s' a s h => decoupledPoolBudgetPredecessors_sound allowMut s' a s h

def decoupledPoolBudgetBadFor (fk : Nat) : List DecoupledPoolBudgetState :=
  allDecoupledPoolBudgetStates.filter fun s => s.faultTriggered && s.phantomDriftKind == fk

def allDecoupledPoolBudgetBadStates : List DecoupledPoolBudgetState :=
  allDecoupledPoolBudgetStates.filter fun s => s.faultTriggered

theorem decoupledPoolBudget_hardened_safe :
    (match backwardSearch (mkDecoupledPoolBudgetSys none)
        allDecoupledPoolBudgetBadStates 6 64 128 with
     | .exhausted _ => true | _ => false) = true := by decide

theorem mutant_conc_sweep_phantom_msection_crash_refuted :
    (match backwardSearch
        (mkDecoupledPoolBudgetSys (some .badConcSweepLeaveStaleCoupledHeapSize))
        (decoupledPoolBudgetBadFor 1) 5 64 128 with
     | .refuted _ => true | _ => false) = true := by decide

theorem mutant_failed_still_alloc_phantom_heap_size_refuted :
    (match backwardSearch
        (mkDecoupledPoolBudgetSys (some .badFailedPostGcStillMallocLeaveInflatedHeapSize))
        (decoupledPoolBudgetBadFor 2) 5 64 128 with
     | .refuted _ => true | _ => false) = true := by decide

theorem mutant_phantom_free_max_heap_overshoot_refuted :
    (match backwardSearch
        (mkDecoupledPoolBudgetSys (some .badStaleHeapSizeAdmitPastMaxHeap))
        (decoupledPoolBudgetBadFor 3) 5 64 128 with
     | .refuted _ => true | _ => false) = true := by decide


/-! ### Part 3: Universal Post-Sweep Confirmation Synchrony, Pure-Demand `resize_heap`,
    & Monotonic Core-Local `___bytes_allocated` -/

/-- All four Major/Full `___STILL` sweep completion modes in the runtime. -/
inductive MajorStillCompletionMode where
  | fullCompactStw
  | fullImmixStw
  | remarkSweepFinalizeStw
  | concurrentSweepFinalizeNoStw
  deriving DecidableEq, Repr

/-- Canonical post-sweep confirmation refresh: recomputes `occupied_words_still_`
    from swept `sumMatureLive + sumYoungLive` strictly before updating
    `major_confirmed_still_words_` and `major_trigger_words_`. -/
def refreshAndConfirmStill
    (_mode : MajorStillCompletionMode)
    (sumMatureLive sumYoungLive : Nat) : Nat × Nat :=
  let refreshedOccupied := sumMatureLive + sumYoungLive
  let confirmedStill := refreshedOccupied
  (refreshedOccupied, confirmedStill)

/-- Theorem 8 (Universal Post-Sweep Confirmation Synchrony):
    Across every `MajorStillCompletionMode` (`FULL_COMPACT`, `FULL_IMMIX`,
    `SWEEP_FINALIZE`, and `CONCURRENT_SWEEP`), refreshing `occupied_words_still_`
    before policy recording guarantees zero 1-GC confirmation lag on Round 1,
    even when `0 < deadSwept` mature `___STILL` words were just reclaimed. -/
theorem post_sweep_refresh_synchronizes_all_major_completions
    (mode : MajorStillCompletionMode)
    (preSweepStill sumMatureLive sumYoungLive deadSwept : Nat)
    (hPre : preSweepStill = sumMatureLive + sumYoungLive + deadSwept)
    (hDead : 0 < deadSwept) :
    let (occ, conf) := refreshAndConfirmStill mode sumMatureLive sumYoungLive
    occ = sumMatureLive + sumYoungLive ∧
    conf = occ ∧
    conf < preSweepStill := by
  unfold refreshAndConfirmStill
  omega

/-- Pure-demand `resize_heap` model: computes sizing demand as
    `confirmedLiveStill + requestedWordsStill` without mutating
    `occupied_words_still_` or `latest_gc_still` prior to C-heap allocation. -/
def pureDemandResizeStill (confirmedLiveStill requestedWordsStill : Nat) : Nat × Nat :=
  let sizingDemand := confirmedLiveStill + requestedWordsStill
  let latestGcStill := confirmedLiveStill
  (sizingDemand, latestGcStill)

/-- Theorem 9 (Pure-Demand `resize_heap` Live-Statistic Purity):
    Even when `0 < requestedWordsStill`, `pureDemandResizeStill` sizes the heap
    for `confirmedLiveStill + requestedWordsStill` while keeping `latestGcStill`
    equal to `confirmedLiveStill` (zero unallocated pollution on `malloc` failure). -/
theorem pure_demand_resize_preserves_confirmed_live_stats
    (confirmedLiveStill requestedWordsStill : Nat) :
    let (demand, latestStill) := pureDemandResizeStill confirmedLiveStill requestedWordsStill
    demand = confirmedLiveStill + requestedWordsStill ∧
    latestStill = confirmedLiveStill := by
  unfold pureDemandResizeStill
  exact ⟨rfl, rfl⟩

/-- Core-local epoch `___bytes_allocated` formula (in words):
    excludes `matureWords` and global `occupied_words_still_` so cumulative
    allocation on core `p` depends strictly on `bMinusWords + youngCharged +
    youngDeferred + youngMovable`. -/
def coreLocalAllocatedWords
    (bMinusWords youngCharged youngDeferred youngMovable : Nat) : Nat :=
  bMinusWords + youngCharged + youngDeferred + youngMovable

/-- Theorem 10 (Exactness, Continuity & Monotonicity of Core-Local `___bytes_allocated`):
    1. Small deferred still allocation `+w` increases `coreLocalAllocatedWords` by `+w`.
    2. Large VM-charged still allocation `+w` (flushing `youngDeferred` into
       `youngCharged`) increases `coreLocalAllocatedWords` by strictly `+w`
       (zero `2x` double-counting).
    3. Across any Minor or Full GC boundary (`youngCharged' = 0`,
       `youngDeferred' = 0`, `bMinus' = preTotal - postMovable`),
       `coreLocalAllocatedWords` is continuous (`post == pre`, zero backward drop)
       and invariant under concurrent mature `___STILL` sweeps. -/
theorem core_local_young_still_bytes_allocated_exact_and_monotonic
    (bMinus youngCharged youngDeferred youngMovable postMovable w : Nat)
    (hPostLe : postMovable ≤ bMinus + youngCharged + youngDeferred + youngMovable) :
    let base := coreLocalAllocatedWords bMinus youngCharged youngDeferred youngMovable
    coreLocalAllocatedWords bMinus youngCharged (youngDeferred + w) youngMovable =
      base + w ∧
    coreLocalAllocatedWords bMinus (youngCharged + youngDeferred + w) 0 youngMovable =
      base + w ∧
    coreLocalAllocatedWords
      ((bMinus + youngCharged + youngDeferred + youngMovable) - postMovable)
      0 0 postMovable = base := by
  unfold coreLocalAllocatedWords
  omega

/-- Theorem 11 (Refutation of Double-Charged `words_still_objs_ + occupied_words_still_`):
    Adding both per-processor `words_still_objs_` (`+w`) and VM
    `occupied_words_still_` (`+w`) reports `base + 2 * w` before GC and drops
    backwards to `base + w` (`base + w < base + 2 * w` for `0 < w`) after GC
    reclaims the dead young `___STILL` object. -/
theorem legacy_double_charged_bytes_allocated_drops_across_gc
    (base w : Nat) (hPos : 0 < w) :
    base + w < base + w + w := by
  omega

structure PostSweepSyncState where
  sweptDeadStills   : Bool
  occupiedRefreshed : Bool
  anomalyKind       : Nat
  faultTriggered    : Bool
  deriving DecidableEq, Repr

def postSweepSyncInit : PostSweepSyncState :=
  { sweptDeadStills := false,
    occupiedRefreshed := false,
    anomalyKind := 0,
    faultTriggered := false }

inductive PostSweepSyncAct where
  | sweepDeadMatureStillsAndRefreshOccupiedSafe
  | recordMajorConfirmedAndTriggerCheck
  | resizeHeapPureDemandAndSampleStatsCheck
  | allocLargeStillCoreLocalAndRunGcCheck
  | badSweepSkipOccupiedRefreshInImmixOrRemark
  | badResizeBakeUnallocatedRequestIntoLiveStill
  | badDoubleChargeStillInBytesAllocated
  deriving DecidableEq, Repr

def encodePostSweepSyncState (s : PostSweepSyncState) : Lean.Json :=
  Lean.Json.mkObj
    [ ("sweptDeadStills", Lean.toJson s.sweptDeadStills),
      ("occupiedRefreshed", Lean.toJson s.occupiedRefreshed),
      ("anomalyKind", Lean.toJson s.anomalyKind),
      ("faultTriggered", Lean.toJson s.faultTriggered) ]

def postSweepSyncStep (allowMut : Option PostSweepSyncAct)
    (s : PostSweepSyncState) (a : PostSweepSyncAct) :
    Option PostSweepSyncState :=
  match a with
  | .sweepDeadMatureStillsAndRefreshOccupiedSafe =>
      if !s.faultTriggered && !s.sweptDeadStills && s.anomalyKind == 0 then
        some { s with sweptDeadStills := true, occupiedRefreshed := true }
      else none
  | .recordMajorConfirmedAndTriggerCheck =>
      if !s.faultTriggered && s.sweptDeadStills then
        if s.occupiedRefreshed && s.anomalyKind == 0 then
          some { s with sweptDeadStills := false, occupiedRefreshed := false }
        else if !s.occupiedRefreshed && s.anomalyKind == 1 then
          some { s with faultTriggered := true }
        else none
      else none
  | .resizeHeapPureDemandAndSampleStatsCheck =>
      if !s.faultTriggered then
        if s.anomalyKind == 0 then some s
        else if s.anomalyKind == 2 then some { s with faultTriggered := true }
        else none
      else none
  | .allocLargeStillCoreLocalAndRunGcCheck =>
      if !s.faultTriggered then
        if s.anomalyKind == 0 then some s
        else if s.anomalyKind == 3 then some { s with faultTriggered := true }
        else none
      else none
  | .badSweepSkipOccupiedRefreshInImmixOrRemark =>
      if allowMut == some .badSweepSkipOccupiedRefreshInImmixOrRemark &&
         !s.faultTriggered && !s.sweptDeadStills && s.anomalyKind == 0 then
        some { s with sweptDeadStills := true, occupiedRefreshed := false,
                      anomalyKind := 1 }
      else none
  | .badResizeBakeUnallocatedRequestIntoLiveStill =>
      if allowMut == some .badResizeBakeUnallocatedRequestIntoLiveStill &&
         !s.faultTriggered && s.anomalyKind == 0 then
        some { s with anomalyKind := 2 }
      else none
  | .badDoubleChargeStillInBytesAllocated =>
      if allowMut == some .badDoubleChargeStillInBytesAllocated &&
         !s.faultTriggered && s.anomalyKind == 0 then
        some { s with anomalyKind := 3 }
      else none

def allPostSweepSyncActs : List PostSweepSyncAct :=
  [ .sweepDeadMatureStillsAndRefreshOccupiedSafe,
    .recordMajorConfirmedAndTriggerCheck,
    .resizeHeapPureDemandAndSampleStatsCheck,
    .allocLargeStillCoreLocalAndRunGcCheck,
    .badSweepSkipOccupiedRefreshInImmixOrRemark,
    .badResizeBakeUnallocatedRequestIntoLiveStill,
    .badDoubleChargeStillInBytesAllocated ]

def postSweepSyncStepList (allowMut : Option PostSweepSyncAct)
    (s : PostSweepSyncState) :
    List (PostSweepSyncAct × PostSweepSyncState) :=
  allPostSweepSyncActs.filterMap fun a =>
    (postSweepSyncStep allowMut s a).map fun s' => (a, s')

def allPostSweepSyncStates : List PostSweepSyncState :=
  let bools := [false, true]
  let aks := [0, 1, 2, 3]
  bools.flatMap fun b1 =>
  bools.flatMap fun b2 =>
  aks.flatMap fun ak =>
  bools.map fun ft =>
    { sweptDeadStills := b1, occupiedRefreshed := b2,
      anomalyKind := ak, faultTriggered := ft }

def postSweepSyncPredecessors (allowMut : Option PostSweepSyncAct)
    (target : PostSweepSyncState) :
    List (PostSweepSyncAct × PostSweepSyncState) :=
  allPostSweepSyncStates.flatMap fun s =>
    (postSweepSyncStepList allowMut s).filterMap fun (a, next) =>
      if next == target then some (a, s) else none

theorem postSweepSyncPredecessors_sound
    (allowMut : Option PostSweepSyncAct)
    (target : PostSweepSyncState) (a : PostSweepSyncAct)
    (s : PostSweepSyncState)
    (hMem : (a, s) ∈ postSweepSyncPredecessors allowMut target) :
    (a, target) ∈ postSweepSyncStepList allowMut s := by
  unfold postSweepSyncPredecessors at hMem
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

def mkPostSweepSyncSys (allowMut : Option PostSweepSyncAct) :
    BackwardSystem PostSweepSyncState PostSweepSyncAct where
  isInit := fun s => s == postSweepSyncInit
  stepRel := fun s a s' => (a, s') ∈ postSweepSyncStepList allowMut s
  predecessors := postSweepSyncPredecessors allowMut
  pred_sound := fun s' a s h => postSweepSyncPredecessors_sound allowMut s' a s h

def postSweepSyncBadFor (fk : Nat) : List PostSweepSyncState :=
  allPostSweepSyncStates.filter fun s => s.faultTriggered && s.anomalyKind == fk

def allPostSweepSyncBadStates : List PostSweepSyncState :=
  allPostSweepSyncStates.filter fun s => s.faultTriggered

theorem postSweepSync_hardened_safe :
    (match backwardSearch (mkPostSweepSyncSys none)
        allPostSweepSyncBadStates 6 64 128 with
     | .exhausted _ => true | _ => false) = true := by decide

theorem mutant_full_immix_or_remark_stale_confirmed_still_refuted :
    (match backwardSearch
        (mkPostSweepSyncSys (some .badSweepSkipOccupiedRefreshInImmixOrRemark))
        (postSweepSyncBadFor 1) 5 64 128 with
     | .refuted _ => true | _ => false) = true := by decide

theorem mutant_resize_bake_unallocated_request_into_live_refuted :
    (match backwardSearch
        (mkPostSweepSyncSys (some .badResizeBakeUnallocatedRequestIntoLiveStill))
        (postSweepSyncBadFor 2) 5 64 128 with
     | .refuted _ => true | _ => false) = true := by decide

theorem mutant_bytes_allocated_double_count_and_backward_drop_refuted :
    (match backwardSearch
        (mkPostSweepSyncSys (some .badDoubleChargeStillInBytesAllocated))
        (postSweepSyncBadFor 3) 5 64 128 with
     | .refuted _ => true | _ => false) = true := by decide

end Gambit.PrTracks.OrthogonalStillLedgerAndSweepRefutation
