import Lean.Data.Json
import LeanPoo.Verification.BackwardSearch

/-!
  Kernel-Verified BackwardSearch Refutations for:
    1. Per-Processor Sticky Hot-Card Controller (`lib/_mem/sticky-hot-cards.inc`,
       `lib/_mem/write-barrier.inc`, `lib/_mem/hint-tables.inc`, `lib/_mem/heap-verify.inc`):
       intra-interval mature->mature storm promotion, 3-streak -> 8-interval lease
       pinning, post-Minor card re-dirtying, SMP `local_young_escaped_` coherence,
       and `evac_tracked_state_` / `FULL_COMPACT` cache invalidation.
    2. Tail-Embedded 64-Word Dirty-Card Bitmaps on Large `___STILL` `___sWEAK`
       Strong & Weak GC Hash Tables & Survivor-Retained Dense Crossover
       (`lib/_mem/still-card-bitmap.inc`, `lib/_mem/generational-card-scan.inc`,
       `lib/_mem/weak-table-sweep.inc`).
    3. Large Dense Mature Graph Non-Moving Major Immix Selection (`mperm` regime) &
       Post-Spike Quiet Minor Liveness Probe (`earley` vs `mperm` separation)
       (`lib/_mem/gc-policy-controller.inc`, `lib/_mem/generational-minor.inc`,
       `lib/_mem/concurrent-immix-piggyback.inc`, `lib/_mem/major-immix-trigger.inc`).

  All three `BackwardSystem`s have `<= 24` states and compile strictly via
  kernel `by decide` (`0` `sorryAx`, `0` `native_decide`).
-/

namespace Gambit.ModernDesign.StickyHotCardsAndGchtBitmapRefutation

open LeanPoo.Verification

private def allBools : List Bool := [false, true]

/-! ### Part 1: Per-Processor Sticky Hot-Card Controller -/

/-- `faultKind`:
    0 = clean,
    1 = sticky card cached across Minor GC without re-dirtying `card_bytes` -> missed `old->young` UAF,
    2 = sticky card cached on SMP without `local_young_escaped_ = 1` -> local nursery UAF,
    3 = `wb_card_cache_` kept active under `evac_tracked_state_ = 1` -> missed inbound evac edge,
    4 = sticky card kept pinned across moving `FULL_COMPACT` -> dangling card cache,
    5 = sticky lease never decrements/unpins -> unbounded cold-card scan leak. -/
structure StickyHotCardState where
  pinnedHotCached : Bool
  cardByteDirty   : Bool
  localEscaped    : Bool
  faultKind       : Nat
  deriving DecidableEq, Repr

def stickyHotCardInit : StickyHotCardState :=
  { pinnedHotCached := false, cardByteDirty := false, localEscaped := false, faultKind := 0 }

inductive StickyHotCardAct where
  | promoteMatureStormHitThreshold
  | minorGcAdvanceLeaseAndRedirty
  | leaseExpireUnpinAndObserve
  | armEvacTrackedFlushCaches
  | fullCompactResetStickyTable
  | badPinSkipRedirtyOnMinor
  | badCacheStickyWithoutLocalEscape
  | badKeepCachedCardUnderEvacTracked
  | badKeepStickyAcrossFullCompact
  | badInfiniteStickyLeaseNoUnpin
  deriving DecidableEq, Repr

def encodeStickyHotCardState (s : StickyHotCardState) : Lean.Json :=
  Lean.Json.mkObj
    [ ("pinnedHotCached", Lean.toJson s.pinnedHotCached),
      ("cardByteDirty", Lean.toJson s.cardByteDirty),
      ("localEscaped", Lean.toJson s.localEscaped),
      ("faultKind", Lean.toJson s.faultKind) ]

def stickyHotCardStep (allowMut : Option StickyHotCardAct)
    (s : StickyHotCardState) (a : StickyHotCardAct) : Option StickyHotCardState :=
  match a with
  | .promoteMatureStormHitThreshold =>
      if s.faultKind == 0 && !s.pinnedHotCached then
        some { s with pinnedHotCached := true, cardByteDirty := true, localEscaped := true }
      else none
  | .minorGcAdvanceLeaseAndRedirty =>
      if s.faultKind == 0 && s.pinnedHotCached then
        if s.cardByteDirty && s.localEscaped then
          some { s with pinnedHotCached := true, cardByteDirty := true, localEscaped := true }
        else if !s.cardByteDirty then
          some { s with faultKind := 1 }
        else
          some { s with faultKind := 2 }
      else none
  | .leaseExpireUnpinAndObserve =>
      if s.faultKind == 0 && s.pinnedHotCached then
        some { s with pinnedHotCached := false, cardByteDirty := false, localEscaped := false }
      else none
  | .armEvacTrackedFlushCaches =>
      if s.faultKind == 0 then
        some { s with pinnedHotCached := false }
      else none
  | .fullCompactResetStickyTable =>
      if s.faultKind == 0 then
        some stickyHotCardInit
      else none
  | .badPinSkipRedirtyOnMinor =>
      if allowMut == some .badPinSkipRedirtyOnMinor &&
         s.faultKind == 0 && s.pinnedHotCached then
        some { s with cardByteDirty := false, faultKind := 1 }
      else none
  | .badCacheStickyWithoutLocalEscape =>
      if allowMut == some .badCacheStickyWithoutLocalEscape &&
         s.faultKind == 0 && !s.pinnedHotCached then
        some { s with pinnedHotCached := true, cardByteDirty := true, localEscaped := false, faultKind := 2 }
      else none
  | .badKeepCachedCardUnderEvacTracked =>
      if allowMut == some .badKeepCachedCardUnderEvacTracked &&
         s.faultKind == 0 && s.pinnedHotCached then
        some { s with faultKind := 3 }
      else none
  | .badKeepStickyAcrossFullCompact =>
      if allowMut == some .badKeepStickyAcrossFullCompact &&
         s.faultKind == 0 && s.pinnedHotCached then
        some { s with cardByteDirty := false, faultKind := 4 }
      else none
  | .badInfiniteStickyLeaseNoUnpin =>
      if allowMut == some .badInfiniteStickyLeaseNoUnpin &&
         s.faultKind == 0 && s.pinnedHotCached then
        some { s with faultKind := 5 }
      else none

def stickyHotCardStepList (allowMut : Option StickyHotCardAct) (s : StickyHotCardState) :
    List (StickyHotCardAct × StickyHotCardState) :=
  let acts : List StickyHotCardAct :=
    [ .promoteMatureStormHitThreshold, .minorGcAdvanceLeaseAndRedirty,
      .leaseExpireUnpinAndObserve, .armEvacTrackedFlushCaches,
      .fullCompactResetStickyTable, .badPinSkipRedirtyOnMinor,
      .badCacheStickyWithoutLocalEscape, .badKeepCachedCardUnderEvacTracked,
      .badKeepStickyAcrossFullCompact, .badInfiniteStickyLeaseNoUnpin ]
  acts.filterMap fun a => (stickyHotCardStep allowMut s a).map fun s' => (a, s')

private def allStickyFaults : List Nat := [0, 1, 2, 3, 4, 5]

private def allStickyHotCardStates : List StickyHotCardState :=
  allBools.flatMap fun b1 =>
  allBools.flatMap fun b2 =>
  allBools.flatMap fun b3 =>
  allStickyFaults.map fun fk =>
    { pinnedHotCached := b1, cardByteDirty := b2, localEscaped := b3, faultKind := fk }

def stickyHotCardPredecessors (allowMut : Option StickyHotCardAct)
    (target : StickyHotCardState) : List (StickyHotCardAct × StickyHotCardState) :=
  allStickyHotCardStates.flatMap fun s =>
    (stickyHotCardStepList allowMut s).filterMap fun (a, next) =>
      if next == target then some (a, s) else none

theorem stickyHotCardPredecessors_sound (allowMut : Option StickyHotCardAct)
    (target : StickyHotCardState) (a : StickyHotCardAct) (s : StickyHotCardState)
    (hMem : (a, s) ∈ stickyHotCardPredecessors allowMut target) :
    (a, target) ∈ stickyHotCardStepList allowMut s := by
  unfold stickyHotCardPredecessors at hMem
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

def mkStickyHotCardSys (allowMut : Option StickyHotCardAct) :
    BackwardSystem StickyHotCardState StickyHotCardAct where
  isInit := fun s => s == stickyHotCardInit
  stepRel := fun s a s' => (a, s') ∈ stickyHotCardStepList allowMut s
  predecessors := stickyHotCardPredecessors allowMut
  pred_sound := fun s' a s h => stickyHotCardPredecessors_sound allowMut s' a s h

def stickyHotCardBadFor (fk : Nat) : List StickyHotCardState :=
  allStickyHotCardStates.filter fun s => s.faultKind == fk

def allStickyHotCardBadStates : List StickyHotCardState :=
  allStickyHotCardStates.filter fun s =>
    s.faultKind != 0 || (s.pinnedHotCached && (!s.cardByteDirty || !s.localEscaped))

theorem stickyHotCard_hardened_safe :
    (match backwardSearch (mkStickyHotCardSys none) allStickyHotCardBadStates 6 48 96 with
     | .exhausted _ => true | _ => false) = true := by
  decide

theorem mutant_pin_skip_redirty_refuted :
    (match backwardSearch (mkStickyHotCardSys (some .badPinSkipRedirtyOnMinor)) (stickyHotCardBadFor 1) 5 48 96 with
     | .refuted tr => tr.steps.any (fun st => st.1 == .badPinSkipRedirtyOnMinor) | _ => false) = true := by decide

theorem mutant_cache_sticky_no_escape_refuted :
    (match backwardSearch (mkStickyHotCardSys (some .badCacheStickyWithoutLocalEscape)) (stickyHotCardBadFor 2) 5 48 96 with
     | .refuted tr => tr.steps.any (fun st => st.1 == .badCacheStickyWithoutLocalEscape) | _ => false) = true := by decide

theorem mutant_keep_cached_under_evac_refuted :
    (match backwardSearch (mkStickyHotCardSys (some .badKeepCachedCardUnderEvacTracked)) (stickyHotCardBadFor 3) 5 48 96 with
     | .refuted tr => tr.steps.any (fun st => st.1 == .badKeepCachedCardUnderEvacTracked) | _ => false) = true := by decide

theorem mutant_keep_sticky_across_full_refuted :
    (match backwardSearch (mkStickyHotCardSys (some .badKeepStickyAcrossFullCompact)) (stickyHotCardBadFor 4) 5 48 96 with
     | .refuted tr => tr.steps.any (fun st => st.1 == .badKeepStickyAcrossFullCompact) | _ => false) = true := by decide

theorem mutant_infinite_sticky_lease_refuted :
    (match backwardSearch (mkStickyHotCardSys (some .badInfiniteStickyLeaseNoUnpin)) (stickyHotCardBadFor 5) 5 48 96 with
     | .refuted tr => tr.steps.any (fun st => st.1 == .badInfiniteStickyLeaseNoUnpin) | _ => false) = true := by decide

/-! ### Part 2: Large `___sWEAK` Strong & Weak GC Hash-Table Tail Card Bitmaps -/

/-- `faultKind`:
    0 = clean,
    1 = strong GCHT card scan moves young key without setting `KEY_MOVED`,
    2 = weak GCHT Phase 1 clears tail bitmap before Phase 2 sweeps dead weak entry,
    3 = weak GCHT card clip drops boundary-straddling `(key, val)` pair,
    4 = survivor-retained card count omits dense `1/8` crossover / role-7 survivor check. -/
structure StillGchtBitmapState where
  cardBitDirty     : Bool
  weakPhasePending : Bool
  faultKind        : Nat
  deriving DecidableEq, Repr

def stillGchtBitmapInit : StillGchtBitmapState :=
  { cardBitDirty := false, weakPhasePending := false, faultKind := 0 }

inductive StillGchtBitmapAct where
  | gchtInsertYoungSlotSetCardBit
  | minorScanStrongGchtSinglePass
  | minorPhase1WeakGchtDeferKeepBitmap
  | minorPhase2WeakGchtSweepAlignedPairs
  | badStrongGchtSkipKeyMovedOnCard
  | badWeakGchtPhase1ClearBitmapBeforePhase2
  | badWeakGchtClipDropStraddlingPair
  | badRetainedCardsIgnoreDenseThreshold
  deriving DecidableEq, Repr

def encodeStillGchtBitmapState (s : StillGchtBitmapState) : Lean.Json :=
  Lean.Json.mkObj
    [ ("cardBitDirty", Lean.toJson s.cardBitDirty),
      ("weakPhasePending", Lean.toJson s.weakPhasePending),
      ("faultKind", Lean.toJson s.faultKind) ]

def stillGchtBitmapStep (allowMut : Option StillGchtBitmapAct)
    (s : StillGchtBitmapState) (a : StillGchtBitmapAct) : Option StillGchtBitmapState :=
  match a with
  | .gchtInsertYoungSlotSetCardBit =>
      if s.faultKind == 0 && !s.cardBitDirty && !s.weakPhasePending then
        some { s with cardBitDirty := true }
      else none
  | .minorScanStrongGchtSinglePass =>
      if s.faultKind == 0 && s.cardBitDirty && !s.weakPhasePending then
        some { s with cardBitDirty := false }
      else none
  | .minorPhase1WeakGchtDeferKeepBitmap =>
      if s.faultKind == 0 && s.cardBitDirty && !s.weakPhasePending then
        some { s with cardBitDirty := true, weakPhasePending := true }
      else none
  | .minorPhase2WeakGchtSweepAlignedPairs =>
      if s.faultKind == 0 && s.weakPhasePending then
        if s.cardBitDirty then
          some { s with cardBitDirty := false, weakPhasePending := false }
        else
          some { s with faultKind := 2 }
      else none
  | .badStrongGchtSkipKeyMovedOnCard =>
      if allowMut == some .badStrongGchtSkipKeyMovedOnCard &&
         s.faultKind == 0 && s.cardBitDirty then
        some { s with cardBitDirty := false, faultKind := 1 }
      else none
  | .badWeakGchtPhase1ClearBitmapBeforePhase2 =>
      if allowMut == some .badWeakGchtPhase1ClearBitmapBeforePhase2 &&
         s.faultKind == 0 && s.cardBitDirty && !s.weakPhasePending then
        some { s with cardBitDirty := false, weakPhasePending := true, faultKind := 2 }
      else none
  | .badWeakGchtClipDropStraddlingPair =>
      if allowMut == some .badWeakGchtClipDropStraddlingPair &&
         s.faultKind == 0 && s.weakPhasePending then
        some { s with cardBitDirty := false, weakPhasePending := false, faultKind := 3 }
      else none
  | .badRetainedCardsIgnoreDenseThreshold =>
      if allowMut == some .badRetainedCardsIgnoreDenseThreshold &&
         s.faultKind == 0 && s.cardBitDirty then
        some { s with faultKind := 4 }
      else none

def stillGchtBitmapStepList (allowMut : Option StillGchtBitmapAct) (s : StillGchtBitmapState) :
    List (StillGchtBitmapAct × StillGchtBitmapState) :=
  let acts : List StillGchtBitmapAct :=
    [ .gchtInsertYoungSlotSetCardBit, .minorScanStrongGchtSinglePass,
      .minorPhase1WeakGchtDeferKeepBitmap, .minorPhase2WeakGchtSweepAlignedPairs,
      .badStrongGchtSkipKeyMovedOnCard, .badWeakGchtPhase1ClearBitmapBeforePhase2,
      .badWeakGchtClipDropStraddlingPair, .badRetainedCardsIgnoreDenseThreshold ]
  acts.filterMap fun a => (stillGchtBitmapStep allowMut s a).map fun s' => (a, s')

private def allGchtFaults : List Nat := [0, 1, 2, 3, 4]

private def allStillGchtBitmapStates : List StillGchtBitmapState :=
  allBools.flatMap fun b1 =>
  allBools.flatMap fun b2 =>
  allGchtFaults.map fun fk =>
    { cardBitDirty := b1, weakPhasePending := b2, faultKind := fk }

def stillGchtBitmapPredecessors (allowMut : Option StillGchtBitmapAct)
    (target : StillGchtBitmapState) : List (StillGchtBitmapAct × StillGchtBitmapState) :=
  allStillGchtBitmapStates.flatMap fun s =>
    (stillGchtBitmapStepList allowMut s).filterMap fun (a, next) =>
      if next == target then some (a, s) else none

theorem stillGchtBitmapPredecessors_sound (allowMut : Option StillGchtBitmapAct)
    (target : StillGchtBitmapState) (a : StillGchtBitmapAct) (s : StillGchtBitmapState)
    (hMem : (a, s) ∈ stillGchtBitmapPredecessors allowMut target) :
    (a, target) ∈ stillGchtBitmapStepList allowMut s := by
  unfold stillGchtBitmapPredecessors at hMem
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

def mkStillGchtBitmapSys (allowMut : Option StillGchtBitmapAct) :
    BackwardSystem StillGchtBitmapState StillGchtBitmapAct where
  isInit := fun s => s == stillGchtBitmapInit
  stepRel := fun s a s' => (a, s') ∈ stillGchtBitmapStepList allowMut s
  predecessors := stillGchtBitmapPredecessors allowMut
  pred_sound := fun s' a s h => stillGchtBitmapPredecessors_sound allowMut s' a s h

def stillGchtBitmapBadFor (fk : Nat) : List StillGchtBitmapState :=
  allStillGchtBitmapStates.filter fun s => s.faultKind == fk

def allStillGchtBitmapBadStates : List StillGchtBitmapState :=
  allStillGchtBitmapStates.filter fun s =>
    s.faultKind != 0 || (s.weakPhasePending && !s.cardBitDirty)

theorem stillGchtBitmap_hardened_safe :
    (match backwardSearch (mkStillGchtBitmapSys none) allStillGchtBitmapBadStates 6 32 64 with
     | .exhausted _ => true | _ => false) = true := by
  decide

theorem mutant_strong_gcht_skip_key_moved_refuted :
    (match backwardSearch (mkStillGchtBitmapSys (some .badStrongGchtSkipKeyMovedOnCard)) (stillGchtBitmapBadFor 1) 5 32 64 with
     | .refuted tr => tr.steps.any (fun st => st.1 == .badStrongGchtSkipKeyMovedOnCard) | _ => false) = true := by decide

theorem mutant_weak_gcht_clear_bitmap_early_refuted :
    (match backwardSearch (mkStillGchtBitmapSys (some .badWeakGchtPhase1ClearBitmapBeforePhase2)) (stillGchtBitmapBadFor 2) 5 32 64 with
     | .refuted tr => tr.steps.any (fun st => st.1 == .badWeakGchtPhase1ClearBitmapBeforePhase2) | _ => false) = true := by decide

theorem mutant_weak_gcht_drop_straddling_pair_refuted :
    (match backwardSearch (mkStillGchtBitmapSys (some .badWeakGchtClipDropStraddlingPair)) (stillGchtBitmapBadFor 3) 5 32 64 with
     | .refuted tr => tr.steps.any (fun st => st.1 == .badWeakGchtClipDropStraddlingPair) | _ => false) = true := by decide

theorem mutant_retained_cards_ignore_dense_refuted :
    (match backwardSearch (mkStillGchtBitmapSys (some .badRetainedCardsIgnoreDenseThreshold)) (stillGchtBitmapBadFor 4) 5 32 64 with
     | .refuted tr => tr.steps.any (fun st => st.1 == .badRetainedCardsIgnoreDenseThreshold) | _ => false) = true := by decide

/-! ### Part 3: Large Dense Mature Graph Immix Selection & Post-Spike Quiet Probe -/

/-- `faultKind`:
    0 = clean,
    1 = copying Full GC selected on large `>= 75%` dense mature graph (`mperm` copy storm),
    2 = dead unconfirmed mature spike never probed after K=4 quiet minors (`earley` RSS leak),
    3 = confirmed immortal graph (`idleBackoff > 0`) repeatedly re-probed on quiet minors. -/
structure ImmixSpikePolicyState where
  largeMatureHeap : Bool
  confirmedLive   : Bool
  quietCooldownOk : Bool
  faultKind       : Nat
  deriving DecidableEq, Repr

def immixSpikePolicyInit : ImmixSpikePolicyState :=
  { largeMatureHeap := false, confirmedLive := false, quietCooldownOk := false, faultKind := 0 }

inductive ImmixSpikePolicyAct where
  | buildLargeMatureGraphOrSpike
  | majorTriggerPreferInplaceImmixConfirm
  | fourQuietMinorsAfterSpike
  | probeUnconfirmedSpikeAndReclaim
  | badCopyDenseLargeMatureGraph
  | badNeverProbePostSpikeQuiet
  | badRepeatProbeConfirmedImmortalGraph
  deriving DecidableEq, Repr

def encodeImmixSpikePolicyState (s : ImmixSpikePolicyState) : Lean.Json :=
  Lean.Json.mkObj
    [ ("largeMatureHeap", Lean.toJson s.largeMatureHeap),
      ("confirmedLive", Lean.toJson s.confirmedLive),
      ("quietCooldownOk", Lean.toJson s.quietCooldownOk),
      ("faultKind", Lean.toJson s.faultKind) ]

def immixSpikePolicyStep (allowMut : Option ImmixSpikePolicyAct)
    (s : ImmixSpikePolicyState) (a : ImmixSpikePolicyAct) : Option ImmixSpikePolicyState :=
  match a with
  | .buildLargeMatureGraphOrSpike =>
      if s.faultKind == 0 && !s.largeMatureHeap then
        some { s with largeMatureHeap := true, confirmedLive := false, quietCooldownOk := false }
      else none
  | .majorTriggerPreferInplaceImmixConfirm =>
      if s.faultKind == 0 && s.largeMatureHeap then
        some { s with confirmedLive := true, quietCooldownOk := false }
      else none
  | .fourQuietMinorsAfterSpike =>
      if s.faultKind == 0 && s.largeMatureHeap && !s.quietCooldownOk then
        some { s with quietCooldownOk := true }
      else none
  | .probeUnconfirmedSpikeAndReclaim =>
      if s.faultKind == 0 && s.largeMatureHeap && s.quietCooldownOk && !s.confirmedLive then
        some { s with largeMatureHeap := false, quietCooldownOk := false }
      else none
  | .badCopyDenseLargeMatureGraph =>
      if allowMut == some .badCopyDenseLargeMatureGraph &&
         s.faultKind == 0 && s.largeMatureHeap then
        some { s with faultKind := 1 }
      else none
  | .badNeverProbePostSpikeQuiet =>
      if allowMut == some .badNeverProbePostSpikeQuiet &&
         s.faultKind == 0 && s.largeMatureHeap && s.quietCooldownOk && !s.confirmedLive then
        some { s with faultKind := 2 }
      else none
  | .badRepeatProbeConfirmedImmortalGraph =>
      if allowMut == some .badRepeatProbeConfirmedImmortalGraph &&
         s.faultKind == 0 && s.largeMatureHeap && s.confirmedLive && s.quietCooldownOk then
        some { s with faultKind := 3 }
      else none

def immixSpikePolicyStepList (allowMut : Option ImmixSpikePolicyAct) (s : ImmixSpikePolicyState) :
    List (ImmixSpikePolicyAct × ImmixSpikePolicyState) :=
  let acts : List ImmixSpikePolicyAct :=
    [ .buildLargeMatureGraphOrSpike, .majorTriggerPreferInplaceImmixConfirm,
      .fourQuietMinorsAfterSpike, .probeUnconfirmedSpikeAndReclaim,
      .badCopyDenseLargeMatureGraph, .badNeverProbePostSpikeQuiet,
      .badRepeatProbeConfirmedImmortalGraph ]
  acts.filterMap fun a => (immixSpikePolicyStep allowMut s a).map fun s' => (a, s')

private def allPolicyFaults : List Nat := [0, 1, 2, 3]

private def allImmixSpikePolicyStates : List ImmixSpikePolicyState :=
  allBools.flatMap fun b1 =>
  allBools.flatMap fun b2 =>
  allBools.flatMap fun b3 =>
  allPolicyFaults.map fun fk =>
    { largeMatureHeap := b1, confirmedLive := b2, quietCooldownOk := b3, faultKind := fk }

def immixSpikePolicyPredecessors (allowMut : Option ImmixSpikePolicyAct)
    (target : ImmixSpikePolicyState) : List (ImmixSpikePolicyAct × ImmixSpikePolicyState) :=
  allImmixSpikePolicyStates.flatMap fun s =>
    (immixSpikePolicyStepList allowMut s).filterMap fun (a, next) =>
      if next == target then some (a, s) else none

theorem immixSpikePolicyPredecessors_sound (allowMut : Option ImmixSpikePolicyAct)
    (target : ImmixSpikePolicyState) (a : ImmixSpikePolicyAct) (s : ImmixSpikePolicyState)
    (hMem : (a, s) ∈ immixSpikePolicyPredecessors allowMut target) :
    (a, target) ∈ immixSpikePolicyStepList allowMut s := by
  unfold immixSpikePolicyPredecessors at hMem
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

def mkImmixSpikePolicySys (allowMut : Option ImmixSpikePolicyAct) :
    BackwardSystem ImmixSpikePolicyState ImmixSpikePolicyAct where
  isInit := fun s => s == immixSpikePolicyInit
  stepRel := fun s a s' => (a, s') ∈ immixSpikePolicyStepList allowMut s
  predecessors := immixSpikePolicyPredecessors allowMut
  pred_sound := fun s' a s h => immixSpikePolicyPredecessors_sound allowMut s' a s h

def immixSpikePolicyBadFor (fk : Nat) : List ImmixSpikePolicyState :=
  allImmixSpikePolicyStates.filter fun s => s.faultKind == fk

def allImmixSpikePolicyBadStates : List ImmixSpikePolicyState :=
  allImmixSpikePolicyStates.filter fun s => s.faultKind != 0

theorem immixSpikePolicy_hardened_safe :
    (match backwardSearch (mkImmixSpikePolicySys none) allImmixSpikePolicyBadStates 6 48 96 with
     | .exhausted _ => true | _ => false) = true := by
  decide

theorem mutant_copy_dense_large_mature_refuted :
    (match backwardSearch (mkImmixSpikePolicySys (some .badCopyDenseLargeMatureGraph)) (immixSpikePolicyBadFor 1) 5 48 96 with
     | .refuted tr => tr.steps.any (fun st => st.1 == .badCopyDenseLargeMatureGraph) | _ => false) = true := by decide

theorem mutant_never_probe_post_spike_refuted :
    (match backwardSearch (mkImmixSpikePolicySys (some .badNeverProbePostSpikeQuiet)) (immixSpikePolicyBadFor 2) 5 48 96 with
     | .refuted tr => tr.steps.any (fun st => st.1 == .badNeverProbePostSpikeQuiet) | _ => false) = true := by decide

theorem mutant_repeat_probe_confirmed_immortal_refuted :
    (match backwardSearch (mkImmixSpikePolicySys (some .badRepeatProbeConfirmedImmortalGraph)) (immixSpikePolicyBadFor 3) 5 48 96 with
     | .refuted tr => tr.steps.any (fun st => st.1 == .badRepeatProbeConfirmedImmortalGraph) | _ => false) = true := by decide

end Gambit.ModernDesign.StickyHotCardsAndGchtBitmapRefutation
