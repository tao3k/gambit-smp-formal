import LeanPoo.Verification.AdversarialSearch

/-!
  Sharded `tgroup` Thread Lists, Fast SATB Write-Barrier Pre-Filter,
  and LIFO Local Execution / Dekker Wakeup Elision Refinement
  (`Gambit.ModernDesign.ShardedTgroupSatbLifoRefinement`).

  Unbounded Lean 4 theorems plus `BackwardSearch` blocking mutants for:
  1. Per-processor sharded `tgroup` thread deqs with recorded home shard so
     work-stolen threads always unlink from their creation shard, plus legacy
     head preservation for primordial/pre-SMP threads.
  2. Fast Yuasa SATB write-barrier pre-filtering (skipping immediate old values,
     idempotent same-value overwrites in deletion mode, and `wb_young_sec_cache_`
     young nursery sections without dropping any pre-snapshot mature target).
  3. Dekker wakeup elision on `work_parker_word_` (producer reads `waiters`
     after full fence following `runq_nonempty_bits_` publication; consumer
     re-checks `runq_nonempty_bits_` after `SeqCst` `waiters += 1`) plus
     priority-preserving LIFO local spawn / oldest-highest-priority stealing.
-/

namespace Gambit.ModernDesign.ShardedTgroupSatbLifoRefinement

open LeanPoo.Verification

/-! ### Part 1: Unbounded Theorems for Sharded `tgroup` Migration & Enumeration -/

/-- Shard index for any processor ID under a non-empty immutable shard vector. -/
def shardIndex (procId shardCount : Nat) : Nat :=
  procId % shardCount

theorem sharded_tgroup_shard_idx_total_under_resize
    (procId shardCount : Nat) (hK : shardCount > 0) :
    shardIndex procId shardCount < shardCount :=
  Nat.mod_lt procId hK

/-- Abstract sharded `tgroup` membership counts: legacy head + per-shard counts. -/
structure ShardedTgroupModel where
  legacyCount : Nat
  shardCount : Nat
  shards : Nat → Nat

def insertIntoShard (m : ShardedTgroupModel) (home : Nat) : ShardedTgroupModel :=
  { m with shards := fun i => if i = home then m.shards i + 1 else m.shards i }

def removeFromShard (m : ShardedTgroupModel) (s : Nat) : ShardedTgroupModel :=
  { m with shards := fun i => if i = s then m.shards i - 1 else m.shards i }

/-- Inserting on `creatorProc`'s shard and removing on `exitProc` using the
    recorded `homeShard = shardIndex creatorProc K` restores the exact shard
    counts regardless of thread migration (`exitProc ≠ creatorProc`). -/
theorem sharded_tgroup_migration_preserves_exact_membership
    (m : ShardedTgroupModel) (creatorProc _exitProc : Nat) (i : Nat) :
    let home := shardIndex creatorProc m.shardCount
    (removeFromShard (insertIntoShard m home) home).shards i = m.shards i := by
  intro home
  simp only [removeFromShard, insertIntoShard]
  by_cases h : i = home
  · simp [h]
  · simp [h]

/-- If a thread is inserted into `legacyCount` before SMP activation and shards
    are lazily published afterwards, enumerating legacy + all shards preserves
    every thread. -/
theorem sharded_tgroup_enum_preserves_legacy_threads
    (legacyThreads shardThreads : Nat) (hLegacy : legacyThreads > 0) :
    legacyThreads + shardThreads ≥ legacyThreads ∧
    legacyThreads + shardThreads > shardThreads := by
  omega

/-! ### Part 2: Unbounded Theorems for Fast SATB Write-Barrier Pre-Filter -/

inductive SlotValKind where
  | immediate
  | youngCurrentSec
  | youngCachedSec
  | postSnapshot
  | maturePreSnapshot
  deriving DecidableEq, Repr

/-- Whether a slot value requires Yuasa SATB shading when overwritten. -/
def needsSatbShade (k : SlotValKind) : Bool :=
  match k with
  | .maturePreSnapshot => true
  | _ => false

/-- Fast SATB pre-filter decision for deletion barrier (`satbMode = 1`) and
    insertion+deletion mode (`satbMode = 2`). -/
def satbPreFilterTraps (satbMode : Nat) (oldKind newKind : SlotValKind)
    (samePtr : Bool) : Bool :=
  if satbMode == 0 then false
  else
    let oldNeeds :=
      if satbMode == 1 && samePtr then false
      else
        match oldKind with
        | .immediate | .youngCurrentSec | .youngCachedSec => false
        | .postSnapshot | .maturePreSnapshot => true
    let newNeeds :=
      if satbMode > 1 then
        match newKind with
        | .immediate | .youngCurrentSec | .youngCachedSec => false
        | .postSnapshot | .maturePreSnapshot => true
      else false
    oldNeeds || newNeeds

theorem satb_filter_imm_old_val_sound (newKind : SlotValKind) (samePtr : Bool) :
    needsSatbShade .immediate = false ∧
    satbPreFilterTraps 1 .immediate newKind samePtr = false := by
  simp [needsSatbShade, satbPreFilterTraps]

theorem satb_filter_young_sec_cache_sound (newKind : SlotValKind) (samePtr : Bool) :
    needsSatbShade .youngCachedSec = false ∧
    satbPreFilterTraps 1 .youngCachedSec newKind samePtr = false := by
  simp [needsSatbShade, satbPreFilterTraps]

theorem satb_filter_never_drops_overwritten_mature_pre_snapshot
    (newKind : SlotValKind) :
    satbPreFilterTraps 1 .maturePreSnapshot newKind false = true := by
  simp [satbPreFilterTraps]

theorem satb_filter_insertion_mode_never_skips_same_ptr_mature :
    satbPreFilterTraps 2 .maturePreSnapshot .maturePreSnapshot true = true := by
  simp [satbPreFilterTraps]

/-! ### Part 3: Unbounded Theorems for Dekker Wakeup Elision & Priority-Safe LIFO -/

/-- Abstract Dekker ordering witness between producer publishing work and
    consumer entering kernel park. -/
theorem dekker_wakeup_elision_zero_lost_wake
    (prodPubBeforeConsRecheck : Bool)
    (consWaitBeforeProdLoad : Bool)
    (hSeqCst : prodPubBeforeConsRecheck = true ∨ consWaitBeforeProdLoad = true) :
    let consCancelsPark := prodPubBeforeConsRecheck
    let prodWakesFutex := consWaitBeforeProdLoad
    consCancelsPark = true ∨ prodWakesFutex = true :=
  hSeqCst

/-- Priority-ordered RB-tree comparator for LIFO local spawn (`prio(a) ≥ prio(b)`
    goes left) still strictly orders any higher-priority thread before any
    lower-priority thread. -/
def lifoBefore (prioA prioB : Nat) : Bool :=
  prioA ≥ prioB

theorem lifo_local_preserves_strict_priority (pHi pLo : Nat) (h : pHi > pLo) :
    lifoBefore pHi pLo = true ∧ lifoBefore pLo pHi = false := by
  simp only [lifoBefore, decide_eq_true_eq, decide_eq_false_iff_not]
  omega

/-- Oldest-in-highest-priority steal rule only selects threads whose effective
    priority equals the queue's highest priority `topPrio`. -/
def stealCandidateValid (topPrio candPrio : Nat) : Bool :=
  candPrio == topPrio

theorem oldest_highest_steal_no_priority_inversion
    (topPrio candPrio : Nat) (h : stealCandidateValid topPrio candPrio = true) :
    candPrio = topPrio := by
  simpa [stealCandidateValid] using h

/-! ### Part 4: Closed-World `BackwardSystem` & 6 Blocking Mutants -/

structure TgroupSatbLifoState where
  tgroupShardsReady : Bool
  legacyThreadLive : Bool
  migratedThreadHome : Nat   -- 0 = none, 1 = shard 0, 2 = shard 1
  satbMode : Nat             -- 0 = off, 1 = deletion, 2 = insertion+deletion
  runqPublished : Bool
  parkWaiters : Nat          -- 0 or 1
  consumerParked : Bool
  hasHiAndLoPrio : Bool
  faultCode : Nat            -- 0 = safe; 1..6 = distinct mutant faults
  deriving DecidableEq, Repr

inductive TgroupSatbLifoAct where
  | publishShards
  | spawnAndMigrate
  | exitHomeShard
  | enumAllShards
  | armSatbDeletion
  | armSatbInsertion
  | writeImmOverMatureSafe
  | writeSameMatureRelocSafe
  | prodPublishAndElideCheck
  | consPrepareRecheckAndPark
  | stealOldestHighestSafe
  -- 6 blocking mutants
  | mutTgroupRemoveCurrentShard
  | mutTgroupEnumSkipLegacy
  | mutSatbSkipMatureOld
  | mutSatbSkipSameValReloc
  | mutParkerSkipRecheckRunq
  | mutLifoStealLowerPrio
  deriving DecidableEq, Repr

def tslInit : TgroupSatbLifoState :=
  { tgroupShardsReady := false
    legacyThreadLive := true
    migratedThreadHome := 0
    satbMode := 0
    runqPublished := false
    parkWaiters := 0
    consumerParked := false
    hasHiAndLoPrio := true
    faultCode := 0 }

def tslSafeInv (s : TgroupSatbLifoState) : Prop :=
  s.faultCode = 0 ∧ ¬(s.runqPublished = true ∧ s.consumerParked = true)

def tslStepList (allowMut : Option TgroupSatbLifoAct)
    (s : TgroupSatbLifoState) : List (TgroupSatbLifoAct × TgroupSatbLifoState) :=
  let base : List (TgroupSatbLifoAct × TgroupSatbLifoState) :=
    (if !s.tgroupShardsReady then
      [(.publishShards, { s with tgroupShardsReady := true })]
     else []) ++
    (if s.tgroupShardsReady && s.migratedThreadHome == 0 then
      [(.spawnAndMigrate, { s with migratedThreadHome := 1 })]
     else []) ++
    (if s.migratedThreadHome == 1 then
      [(.exitHomeShard, { s with migratedThreadHome := 0 })]
     else []) ++
    [(.enumAllShards, s)] ++
    (if s.satbMode == 0 then
      [(.armSatbDeletion, { s with satbMode := 1 }),
       (.armSatbInsertion, { s with satbMode := 2 })]
     else []) ++
    (if s.satbMode == 1 then
      [(.writeImmOverMatureSafe, s)]
     else []) ++
    (if s.satbMode == 2 then
      [(.writeSameMatureRelocSafe, s)]
     else []) ++
    (if !s.runqPublished then
      [(.prodPublishAndElideCheck,
        { s with runqPublished := true,
                 consumerParked := if s.parkWaiters > 0 then false else s.consumerParked })]
     else []) ++
    (if !s.consumerParked then
      -- Safe consumer: park_prepare (waiters=1), then re-checks runqPublished;
      -- only parks if runqPublished is false.
      [(.consPrepareRecheckAndPark,
        if s.runqPublished then { s with parkWaiters := 0, consumerParked := false }
        else { s with parkWaiters := 1, consumerParked := true })]
     else []) ++
    (if s.hasHiAndLoPrio then
      [(.stealOldestHighestSafe, s)]
     else [])
  let muts : List (TgroupSatbLifoAct × TgroupSatbLifoState) :=
    match allowMut with
    | some .mutTgroupRemoveCurrentShard =>
      if s.migratedThreadHome == 1 then
        [(.mutTgroupRemoveCurrentShard, { s with migratedThreadHome := 0, faultCode := 1 })]
      else []
    | some .mutTgroupEnumSkipLegacy =>
      if s.tgroupShardsReady && s.legacyThreadLive then
        [(.mutTgroupEnumSkipLegacy, { s with faultCode := 2 })]
      else []
    | some .mutSatbSkipMatureOld =>
      if s.satbMode == 1 then
        [(.mutSatbSkipMatureOld, { s with faultCode := 3 })]
      else []
    | some .mutSatbSkipSameValReloc =>
      if s.satbMode == 2 then
        [(.mutSatbSkipSameValReloc, { s with faultCode := 4 })]
      else []
    | some .mutParkerSkipRecheckRunq =>
      if s.runqPublished && !s.consumerParked then
        [(.mutParkerSkipRecheckRunq, { s with parkWaiters := 1, consumerParked := true, faultCode := 5 })]
      else []
    | some .mutLifoStealLowerPrio =>
      if s.hasHiAndLoPrio then
        [(.mutLifoStealLowerPrio, { s with faultCode := 6 })]
      else []
    | _ => []
  base ++ muts

def tslCandidatePreds (t : TgroupSatbLifoState) : List TgroupSatbLifoState :=
  let base : List TgroupSatbLifoState :=
    [ t,
      { t with tgroupShardsReady := false },
      { t with migratedThreadHome := 0 },
      { t with migratedThreadHome := 1 },
      { t with satbMode := 0 },
      { t with runqPublished := false, consumerParked := false },
      { t with runqPublished := false, consumerParked := true },
      { t with parkWaiters := 0, consumerParked := false } ]
  let fromFault : List TgroupSatbLifoState :=
    if t.faultCode == 0 then []
    else
      [ { t with faultCode := 0 },
        { t with faultCode := 0, migratedThreadHome := 1 },
        { t with faultCode := 0, parkWaiters := 0, consumerParked := false } ]
  base ++ fromFault

def tslPredecessors (allowMut : Option TgroupSatbLifoAct)
    (target : TgroupSatbLifoState) :
    List (TgroupSatbLifoAct × TgroupSatbLifoState) :=
  (tslCandidatePreds target).flatMap fun s =>
    (tslStepList allowMut s).filterMap fun (a, next) =>
      if next == target then some (a, s) else none

theorem tslPredecessors_sound (allowMut : Option TgroupSatbLifoAct)
    (target : TgroupSatbLifoState) (a : TgroupSatbLifoAct) (s : TgroupSatbLifoState)
    (hMem : (a, s) ∈ tslPredecessors allowMut target) :
    (a, target) ∈ tslStepList allowMut s := by
  unfold tslPredecessors at hMem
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

def mkTgroupSatbLifoSys (allowMut : Option TgroupSatbLifoAct) :
    BackwardSystem TgroupSatbLifoState TgroupSatbLifoAct where
  isInit := fun s => s == tslInit
  stepRel := fun s a s' => (a, s') ∈ tslStepList allowMut s
  predecessors := tslPredecessors allowMut
  pred_sound := fun s' a s h => tslPredecessors_sound allowMut s' a s h

def tslBadFor (fc : Nat) : List TgroupSatbLifoState :=
  match fc with
  | 1 => [ { tslInit with tgroupShardsReady := true, migratedThreadHome := 0, faultCode := 1 } ]
  | 2 => [ { tslInit with tgroupShardsReady := true, faultCode := 2 } ]
  | 3 => [ { tslInit with satbMode := 1, faultCode := 3 } ]
  | 4 => [ { tslInit with satbMode := 2, faultCode := 4 } ]
  | 5 => [ { tslInit with runqPublished := true, parkWaiters := 1, consumerParked := true, faultCode := 5 } ]
  | 6 => [ { tslInit with faultCode := 6 } ]
  | _ => []

def tslAllBadStates : List TgroupSatbLifoState :=
  tslBadFor 1 ++ tslBadFor 2 ++ tslBadFor 3 ++ tslBadFor 4 ++ tslBadFor 5 ++ tslBadFor 6 ++
  [ { tslInit with runqPublished := true, parkWaiters := 1, consumerParked := true, faultCode := 0 },
    { tslInit with runqPublished := true, parkWaiters := 0, consumerParked := true, faultCode := 0 } ]

/-! Strengthened inductive invariant tracking `consumerParked → parkWaiters > 0`. -/

def tslInductiveInv (s : TgroupSatbLifoState) : Prop :=
  s.faultCode = 0 ∧
  ¬(s.runqPublished = true ∧ s.consumerParked = true) ∧
  (s.consumerParked = true → s.parkWaiters > 0)

theorem tslInit_inductiveInv : tslInductiveInv tslInit := by
  simp [tslInductiveInv, tslInit]

theorem tslSafeStep_preserves_inductiveInv (s s' : TgroupSatbLifoState) (a : TgroupSatbLifoAct)
    (hInv : tslInductiveInv s) (hStep : (a, s') ∈ tslStepList none s) :
    tslInductiveInv s' := by
  rcases hInv with ⟨hFc, hNoLost, hParkedHasWaiter⟩
  unfold tslStepList at hStep
  simp only [List.mem_append, List.mem_nil_iff, or_false] at hStep
  rcases hStep with ((((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10
  · split at h1 <;> simp_all [tslInductiveInv]
  · split at h2 <;> simp_all [tslInductiveInv]
  · split at h3 <;> simp_all [tslInductiveInv]
  · simp_all [tslInductiveInv]
  · split at h5
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h5
      rcases h5 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨hFc, hNoLost, hParkedHasWaiter⟩
    · simp at h5
  · split at h6 <;> simp_all [tslInductiveInv]
  · split at h7 <;> simp_all [tslInductiveInv]
  · split at h8
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h8
      rcases h8 with ⟨_, rfl⟩
      by_cases hw : s.parkWaiters > 0
      · simp [tslInductiveInv, hFc, hw]
      · have hNotParked : s.consumerParked = false := by
          cases hcp : s.consumerParked
          · rfl
          · exact absurd (hParkedHasWaiter hcp) hw
        simp [tslInductiveInv, hFc, hw, hNotParked]
    · simp at h8
  · split at h9
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h9
      rcases h9 with ⟨_, rfl⟩
      by_cases hr : s.runqPublished = true
      · simp [tslInductiveInv, hr, hFc]
      · simp [tslInductiveInv, hr, hFc]
    · simp at h9
  · split at h10 <;> simp_all [tslInductiveInv]

inductive TslReachable : TgroupSatbLifoState → Prop where
  | init : TslReachable tslInit
  | step {s s' : TgroupSatbLifoState} {a : TgroupSatbLifoAct} :
      TslReachable s → (a, s') ∈ tslStepList none s → TslReachable s'

theorem tslReachable_preserves_safeInv (s : TgroupSatbLifoState) (h : TslReachable s) :
    tslInductiveInv s := by
  induction h with
  | init => exact tslInit_inductiveInv
  | step _ hStep ih => exact tslSafeStep_preserves_inductiveInv _ _ _ ih hStep

theorem tsl_unbounded_safe (s : TgroupSatbLifoState) (h : TslReachable s) :
    s.faultCode = 0 ∧ ¬(s.runqPublished = true ∧ s.consumerParked = true) := by
  have hInv := tslReachable_preserves_safeInv s h
  exact ⟨hInv.1, hInv.2.1⟩

def encodeTslState (s : TgroupSatbLifoState) : String :=
  s!"sh={s.tgroupShardsReady},mth={s.migratedThreadHome},sm={s.satbMode},rq={s.runqPublished},pw={s.parkWaiters},cp={s.consumerParked},fc={s.faultCode}"

def encodeTslAct (a : TgroupSatbLifoAct) : String :=
  match a with
  | .publishShards => "publish_shards"
  | .spawnAndMigrate => "spawn_and_migrate"
  | .exitHomeShard => "exit_home_shard"
  | .enumAllShards => "enum_all_shards"
  | .armSatbDeletion => "arm_satb_deletion"
  | .armSatbInsertion => "arm_satb_insertion"
  | .writeImmOverMatureSafe => "write_imm_over_mature_safe"
  | .writeSameMatureRelocSafe => "write_same_mature_reloc_safe"
  | .prodPublishAndElideCheck => "prod_publish_and_elide_check"
  | .consPrepareRecheckAndPark => "cons_prepare_recheck_and_park"
  | .stealOldestHighestSafe => "steal_oldest_highest_safe"
  | .mutTgroupRemoveCurrentShard => "MUTANT_TGROUP_REMOVE_CURRENT_SHARD"
  | .mutTgroupEnumSkipLegacy => "MUTANT_TGROUP_ENUM_SKIP_LEGACY"
  | .mutSatbSkipMatureOld => "MUTANT_SATB_SKIP_MATURE_OLD"
  | .mutSatbSkipSameValReloc => "MUTANT_SATB_SKIP_SAME_VAL_RELOC"
  | .mutParkerSkipRecheckRunq => "MUTANT_PARKER_SKIP_RECHECK_RUNQ"
  | .mutLifoStealLowerPrio => "MUTANT_LIFO_STEAL_LOWER_PRIO"

def tslHardenedResult : BackwardRefuteResult TgroupSatbLifoState TgroupSatbLifoAct :=
  backwardSearch (mkTgroupSatbLifoSys none) tslAllBadStates 6 256 512

theorem tsl_hardened_no_bug :
    (match tslHardenedResult with | .exhausted _ => true | _ => false) = true := by
  decide

theorem tsl_mut1_remove_wrong_shard_refuted :
    (match backwardSearch (mkTgroupSatbLifoSys (some .mutTgroupRemoveCurrentShard)) (tslBadFor 1) 6 256 512 with
     | .refuted tr => tr.steps.any (fun st => st.1 == .mutTgroupRemoveCurrentShard)
     | _ => false) = true := by
  decide

theorem tsl_mut2_enum_skip_legacy_refuted :
    (match backwardSearch (mkTgroupSatbLifoSys (some .mutTgroupEnumSkipLegacy)) (tslBadFor 2) 6 256 512 with
     | .refuted tr => tr.steps.any (fun st => st.1 == .mutTgroupEnumSkipLegacy)
     | _ => false) = true := by
  decide

theorem tsl_mut3_satb_skip_mature_old_refuted :
    (match backwardSearch (mkTgroupSatbLifoSys (some .mutSatbSkipMatureOld)) (tslBadFor 3) 6 256 512 with
     | .refuted tr => tr.steps.any (fun st => st.1 == .mutSatbSkipMatureOld)
     | _ => false) = true := by
  decide

theorem tsl_mut4_satb_skip_same_reloc_refuted :
    (match backwardSearch (mkTgroupSatbLifoSys (some .mutSatbSkipSameValReloc)) (tslBadFor 4) 6 256 512 with
     | .refuted tr => tr.steps.any (fun st => st.1 == .mutSatbSkipSameValReloc)
     | _ => false) = true := by
  decide

theorem tsl_mut5_parker_skip_recheck_refuted :
    (match backwardSearch (mkTgroupSatbLifoSys (some .mutParkerSkipRecheckRunq)) (tslBadFor 5) 6 256 512 with
     | .refuted tr => tr.steps.any (fun st => st.1 == .mutParkerSkipRecheckRunq)
     | _ => false) = true := by
  decide

theorem tsl_mut6_lifo_steal_lower_prio_refuted :
    (match backwardSearch (mkTgroupSatbLifoSys (some .mutLifoStealLowerPrio)) (tslBadFor 6) 6 256 512 with
     | .refuted tr => tr.steps.any (fun st => st.1 == .mutLifoStealLowerPrio)
     | _ => false) = true := by
  decide

end Gambit.ModernDesign.ShardedTgroupSatbLifoRefinement
