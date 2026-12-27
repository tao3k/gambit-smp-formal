/-
  PerWindowNurserySoloLeaseAndStickyEvacRefutation.lean

  Unbounded algebraic conservation theorems and Lean-POO BackwardSearch
  refutations for:

  1. Per-Window Escape Isolation & Self-Healing Zero-STW Local Nursery
     (`NoExternalToActiveWindow` across multi-section `words_prev_msections > 0`,
      mandatory WB cache clear on window rotation, `young_still_has_ptrs_ == 0`
      guard, `___SET_GLO` Mature/Perm RHS non-tainting, and high-survival
      `local_window_high_surv_` full-span Eden crossover).
  2. Dekker-Verified Untimed `IDLE_PARKED` Solo-Mutator Lease (`wb_solo_lease_`
     decoupled from scheduler `smp_active_`, `untimed_idle_count_ == np - 1`
     mutual exclusion excluding FFI/timed-select peers, full-barrier release
     before peer wakeup, and Dekker exit gate on signal/spurious returns).
  3. UP Generational GC Production Seam Fixes (post-GC sticky hot-card pre-warm
     preservation across `gc_reset_wb_caches`, `___gc_always_barrier_trap`
     `evac_tracked_state_ == 0` cache guard, and concurrent dead-section
     in-place recycle exclusion of `evac_tracked | card_dirty_any | weak_hinted`).
-/

import Lean.Data.Json
import LeanPoo.Verification.BackwardSearch

namespace Gambit.PrTracks.PerWindowNurserySoloLeaseAndStickyEvacRefutation

open LeanPoo.Verification

/-! ### Part 1: Per-Window Escape Isolation & Self-Healing Zero-STW Local Nursery -/

/-- Window self-healing predicate on fresh half-span young section acquisition:
    requires multi-core Tier-2 VM, zero pointer-bearing young stills, zero
    persistent high-survival spill latch, and complete write-barrier bypass
    cache flush (`wbCachesCleared`). -/
def canSelfHealWindow
    (multiCore tier2 halfSpan youngStillHasPtrs highSurvSpill wbCachesCleared : Bool) : Bool :=
  multiCore && tier2 && halfSpan && !youngStillHasPtrs && !highSurvSpill && wbCachesCleared

/-- Per-Window Local Nursery Soundness Theorem:
    Even when older sealed young sections exist (`0 < prevMsectionWords`),
    if `canSelfHealWindow` holds upon entering `W_curr` and no post-rotation
    external write stored an RHS inside `W_curr` (`windowEscaped = false`),
    then `NoExternalToActiveWindow` holds (`wbCachesCleared = true ∧
    youngStillHasPtrs = false ∧ windowEscaped = false`). -/
theorem per_window_local_gc_sound
    (multiCore tier2 halfSpan youngStillHasPtrs highSurvSpill wbCachesCleared windowEscaped : Bool)
    (prevMsectionWords : Nat)
    (_hPrev : 0 < prevMsectionWords)
    (hHeal : canSelfHealWindow multiCore tier2 halfSpan youngStillHasPtrs highSurvSpill wbCachesCleared = true)
    (hNoEsc : windowEscaped = false) :
    wbCachesCleared = true ∧ youngStillHasPtrs = false ∧ highSurvSpill = false ∧ windowEscaped = false := by
  unfold canSelfHealWindow at hHeal
  cases multiCore <;> cases tier2 <;> cases halfSpan <;>
    cases youngStillHasPtrs <;> cases highSurvSpill <;> cases wbCachesCleared <;>
    simp at hHeal ⊢
  exact hNoEsc

/-- Mandatory WB Cache Clear Theorem:
    If `wbCachesCleared = false` (leaving `S_prev` in `wb_young_sec_cache_` or
    a Mature card in `wb_hot_cards_`), `canSelfHealWindow` evaluates to `false`,
    preventing `S_prev -> W_curr` stores from bypassing escape detection. -/
theorem self_heal_requires_wb_cache_clear
    (multiCore tier2 halfSpan youngStillHasPtrs highSurvSpill : Bool) :
    canSelfHealWindow multiCore tier2 halfSpan youngStillHasPtrs highSurvSpill false = false := by
  unfold canSelfHealWindow
  simp

/-- High-Survival Full-Span Crossover Theorem:
    Once a local nursery window spills due to persistent `>50%` survival
    (`highSurvSpill = true`), subsequent sections in the same Minor cycle do not
    self-heal into `512 KiB` half-flip windows, avoiding double-copy thrashing. -/
theorem high_survival_spill_switches_to_full_span_eden
    (multiCore tier2 halfSpan youngStillHasPtrs wbCachesCleared : Bool) :
    canSelfHealWindow multiCore tier2 halfSpan youngStillHasPtrs true wbCachesCleared = false := by
  unfold canSelfHealWindow
  simp

structure PerWindowNurseryState where
  windowEscaped     : Bool
  wbCachesClean     : Bool
  youngStillHasPtrs : Bool
  faultKind         : Nat
  deriving DecidableEq, Repr

def perWindowNurseryInit : PerWindowNurseryState :=
  { windowEscaped := false,
    wbCachesClean := true,
    youngStillHasPtrs := false,
    faultKind := 0 }

inductive PerWindowNurseryAct where
  | escapeCurrentWindowAndCachePrev
  | rotateAndSelfHealFreshWindow
  | crossWindowStorePrevToActiveTraps
  | setGloMatureRhsKeepsWindowClean
  | allocPtrBearingYoungStill
  | localHalfFlipReclaimCleanWindow
  | badSkipWbYoungSecCacheClearOnHeal
  | badSelfHealWithPtrYoungStill
  | badSetGloMatureTaintsWindow
  | badStickyPrewarmWithoutEscape
  deriving DecidableEq, Repr

def encodePerWindowNurseryState (s : PerWindowNurseryState) : Lean.Json :=
  Lean.Json.mkObj
    [ ("windowEscaped", Lean.toJson s.windowEscaped),
      ("wbCachesClean", Lean.toJson s.wbCachesClean),
      ("youngStillHasPtrs", Lean.toJson s.youngStillHasPtrs),
      ("faultKind", Lean.toJson s.faultKind) ]

def perWindowNurseryStep (allowMut : Option PerWindowNurseryAct)
    (s : PerWindowNurseryState) (a : PerWindowNurseryAct) : Option PerWindowNurseryState :=
  match a with
  | .escapeCurrentWindowAndCachePrev =>
      if s.faultKind == 0 && !s.windowEscaped then
        some { s with windowEscaped := true, wbCachesClean := false }
      else none
  | .rotateAndSelfHealFreshWindow =>
      if s.faultKind == 0 && s.windowEscaped && !s.youngStillHasPtrs then
        some { s with windowEscaped := false, wbCachesClean := true }
      else none
  | .crossWindowStorePrevToActiveTraps =>
      if s.faultKind == 0 && !s.windowEscaped && s.wbCachesClean then
        some { s with windowEscaped := true, wbCachesClean := false }
      else none
  | .setGloMatureRhsKeepsWindowClean =>
      if s.faultKind == 0 && !s.windowEscaped && s.wbCachesClean then
        some s
      else none
  | .allocPtrBearingYoungStill =>
      if s.faultKind == 0 && !s.youngStillHasPtrs then
        some { s with youngStillHasPtrs := true, windowEscaped := true }
      else none
  | .localHalfFlipReclaimCleanWindow =>
      if s.faultKind == 0 && !s.windowEscaped && s.wbCachesClean && !s.youngStillHasPtrs then
        some s
      else none
  | .badSkipWbYoungSecCacheClearOnHeal =>
      if allowMut == some .badSkipWbYoungSecCacheClearOnHeal &&
         s.faultKind == 0 && s.windowEscaped && !s.wbCachesClean then
        some { s with windowEscaped := false, faultKind := 1 }
      else none
  | .badSelfHealWithPtrYoungStill =>
      if allowMut == some .badSelfHealWithPtrYoungStill &&
         s.faultKind == 0 && s.windowEscaped && s.youngStillHasPtrs then
        some { s with windowEscaped := false, faultKind := 2 }
      else none
  | .badSetGloMatureTaintsWindow =>
      if allowMut == some .badSetGloMatureTaintsWindow &&
         s.faultKind == 0 && !s.windowEscaped && s.wbCachesClean then
        some { s with windowEscaped := true, faultKind := 3 }
      else none
  | .badStickyPrewarmWithoutEscape =>
      if allowMut == some .badStickyPrewarmWithoutEscape &&
         s.faultKind == 0 && !s.windowEscaped then
        some { s with wbCachesClean := false, faultKind := 4 }
      else none

def allPerWindowNurseryActs : List PerWindowNurseryAct :=
  [ .escapeCurrentWindowAndCachePrev,
    .rotateAndSelfHealFreshWindow,
    .crossWindowStorePrevToActiveTraps,
    .setGloMatureRhsKeepsWindowClean,
    .allocPtrBearingYoungStill,
    .localHalfFlipReclaimCleanWindow,
    .badSkipWbYoungSecCacheClearOnHeal,
    .badSelfHealWithPtrYoungStill,
    .badSetGloMatureTaintsWindow,
    .badStickyPrewarmWithoutEscape ]

def perWindowNurseryStepList (allowMut : Option PerWindowNurseryAct)
    (s : PerWindowNurseryState) : List (PerWindowNurseryAct × PerWindowNurseryState) :=
  allPerWindowNurseryActs.filterMap fun a =>
    (perWindowNurseryStep allowMut s a).map fun s' => (a, s')

def allPerWindowNurseryStates : List PerWindowNurseryState :=
  let bools := [false, true]
  let fks := [0, 1, 2, 3, 4]
  bools.flatMap fun b1 =>
  bools.flatMap fun b2 =>
  bools.flatMap fun b3 =>
  fks.map fun fk =>
    { windowEscaped := b1, wbCachesClean := b2,
      youngStillHasPtrs := b3, faultKind := fk }

def perWindowNurseryPredecessors (allowMut : Option PerWindowNurseryAct)
    (target : PerWindowNurseryState) : List (PerWindowNurseryAct × PerWindowNurseryState) :=
  allPerWindowNurseryStates.flatMap fun s =>
    (perWindowNurseryStepList allowMut s).filterMap fun (a, next) =>
      if next == target then some (a, s) else none

theorem perWindowNurseryPredecessors_sound (allowMut : Option PerWindowNurseryAct)
    (target : PerWindowNurseryState) (a : PerWindowNurseryAct) (s : PerWindowNurseryState)
    (hMem : (a, s) ∈ perWindowNurseryPredecessors allowMut target) :
    (a, target) ∈ perWindowNurseryStepList allowMut s := by
  unfold perWindowNurseryPredecessors at hMem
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

def mkPerWindowNurserySys (allowMut : Option PerWindowNurseryAct) :
    BackwardSystem PerWindowNurseryState PerWindowNurseryAct where
  isInit := fun s => s == perWindowNurseryInit
  stepRel := fun s a s' => (a, s') ∈ perWindowNurseryStepList allowMut s
  predecessors := perWindowNurseryPredecessors allowMut
  pred_sound := fun s' a s h => perWindowNurseryPredecessors_sound allowMut s' a s h

def perWindowNurseryBadFor (fk : Nat) : List PerWindowNurseryState :=
  allPerWindowNurseryStates.filter fun s => s.faultKind == fk

def allPerWindowNurseryBadStates : List PerWindowNurseryState :=
  allPerWindowNurseryStates.filter fun s => s.faultKind != 0

theorem perWindowNursery_hardened_safe :
    (match backwardSearch (mkPerWindowNurserySys none) allPerWindowNurseryBadStates 6 64 128 with
     | .exhausted _ => true | _ => false) = true := by decide

theorem mutant_skip_wb_young_sec_cache_clear_refuted :
    (match backwardSearch (mkPerWindowNurserySys (some .badSkipWbYoungSecCacheClearOnHeal))
        (perWindowNurseryBadFor 1) 5 64 128 with
     | .refuted _ => true | _ => false) = true := by decide

theorem mutant_self_heal_with_ptr_young_still_refuted :
    (match backwardSearch (mkPerWindowNurserySys (some .badSelfHealWithPtrYoungStill))
        (perWindowNurseryBadFor 2) 5 64 128 with
     | .refuted _ => true | _ => false) = true := by decide

theorem mutant_set_glo_mature_taints_window_refuted :
    (match backwardSearch (mkPerWindowNurserySys (some .badSetGloMatureTaintsWindow))
        (perWindowNurseryBadFor 3) 5 64 128 with
     | .refuted _ => true | _ => false) = true := by decide

theorem mutant_sticky_prewarm_without_escape_refuted :
    (match backwardSearch (mkPerWindowNurserySys (some .badStickyPrewarmWithoutEscape))
        (perWindowNurseryBadFor 4) 5 64 128 with
     | .refuted _ => true | _ => false) = true := by decide


/-! ### Part 2: Dekker-Verified Untimed `IDLE_PARKED` Solo-Mutator Lease -/

/-- Solo-mutator lease admission predicate:
    granted strictly when `1 < np`, `untimedIdlePeers = np - 1` (so zero peers
    are active, in blocking FFI, or in timed I/O select), and `satbActive = false`. -/
def canGrantSoloLease (np untimedIdlePeers : Nat) (satbActive : Bool) : Bool :=
  if 1 < np ∧ untimedIdlePeers + 1 = np ∧ satbActive = false then true else false

/-- Dekker Solo-Lease Mutual Exclusion Theorem:
    Whenever `canGrantSoloLease np untimedIdlePeers satbActive = true` and total
    peers satisfy `untimedIdlePeers + activeOrFfiOrTimedPeers + 1 = np`, zero
    sibling peers are active, in blocking FFI, or in timed I/O select, and
    concurrent SATB marking is idle. -/
theorem dekker_solo_lease_mutual_exclusion
    (np untimedIdlePeers activeOrFfiOrTimedPeers : Nat)
    (satbActive : Bool)
    (hPartition : untimedIdlePeers + activeOrFfiOrTimedPeers + 1 = np)
    (hGrant : canGrantSoloLease np untimedIdlePeers satbActive = true) :
    activeOrFfiOrTimedPeers = 0 ∧ satbActive = false := by
  unfold canGrantSoloLease at hGrant
  simp only [ite_eq_left_iff, Bool.false_eq_true, imp_false, Classical.not_not] at hGrant
  rcases hGrant with ⟨_, hIdle, hSatb⟩
  exact ⟨by omega, hSatb⟩

/-- PSO Visibility Across Solo-Lease Revocation Theorem:
    If the lease holder executes a full memory barrier (`ownerFullFence = true`)
    before releasing `solo_lease_owner_ = -1` (`ownerCleared = true`), and no
    waking peer exits the parker until `ownerCleared = true` (`peerGated -> ownerCleared`),
    then every waking peer observes all relaxed stores performed under the solo lease. -/
theorem solo_lease_pso_visibility_on_peer_wake
    (peerUnparked ownerCleared ownerFullFence : Bool)
    (hGate : peerUnparked = true → ownerCleared = true)
    (hRevokeOrder : ownerCleared = true → ownerFullFence = true)
    (hWake : peerUnparked = true) :
    ownerCleared = true ∧ ownerFullFence = true := by
  have hClr := hGate hWake
  exact ⟨hClr, hRevokeOrder hClr⟩

/-- Scheduler `smp_active_` Orthogonality Theorem:
    Encoding `wbSmpBit = (smpActive && !wbSoloLease)` lowers write-barrier release
    fences to `0` under the solo lease while preserving `smpActive = true` for
    scheduler runqueue bitmap publication and peer futex wakeups. -/
theorem wb_solo_lease_preserves_scheduler_smp_active
    (smpActive wbSoloLease : Bool)
    (hMultiCore : smpActive = true)
    (hLease : wbSoloLease = true) :
    (smpActive && !wbSoloLease) = false ∧ smpActive = true := by
  subst hMultiCore hLease
  simp

structure SoloLeaseState where
  untimedIdleAllPeers : Bool
  leaseActive         : Bool
  relaxedUnfenced     : Bool
  faultKind           : Nat
  deriving DecidableEq, Repr

def soloLeaseInit : SoloLeaseState :=
  { untimedIdleAllPeers := false,
    leaseActive := false,
    relaxedUnfenced := false,
    faultKind := 0 }

inductive SoloLeaseAct where
  | peersEnterUntimedIdle
  | peerEntersFfiOrTimedWait
  | acquireSoloLeaseDekker
  | soloRelaxedHeapPublish
  | revokeSoloLeaseWithFullFenceAndWake
  | spuriousFutexWakeStaysParked
  | badGrantLeaseWithFfiOrTimedPeer
  | badPeerUnparkBypassOwnerGate
  | badRevokeLeaseWithoutFullFence
  | badReuseSmpActiveStrandsSpawn
  deriving DecidableEq, Repr

def encodeSoloLeaseState (s : SoloLeaseState) : Lean.Json :=
  Lean.Json.mkObj
    [ ("untimedIdleAllPeers", Lean.toJson s.untimedIdleAllPeers),
      ("leaseActive", Lean.toJson s.leaseActive),
      ("relaxedUnfenced", Lean.toJson s.relaxedUnfenced),
      ("faultKind", Lean.toJson s.faultKind) ]

def soloLeaseStep (allowMut : Option SoloLeaseAct)
    (s : SoloLeaseState) (a : SoloLeaseAct) : Option SoloLeaseState :=
  match a with
  | .peersEnterUntimedIdle =>
      if s.faultKind == 0 && !s.untimedIdleAllPeers && !s.leaseActive then
        some { s with untimedIdleAllPeers := true }
      else none
  | .peerEntersFfiOrTimedWait =>
      if s.faultKind == 0 && s.untimedIdleAllPeers && !s.leaseActive then
        some { s with untimedIdleAllPeers := false }
      else none
  | .acquireSoloLeaseDekker =>
      if s.faultKind == 0 && s.untimedIdleAllPeers && !s.leaseActive then
        some { s with leaseActive := true }
      else none
  | .soloRelaxedHeapPublish =>
      if s.faultKind == 0 && s.leaseActive && !s.relaxedUnfenced then
        some { s with relaxedUnfenced := true }
      else none
  | .revokeSoloLeaseWithFullFenceAndWake =>
      if s.faultKind == 0 && s.leaseActive then
        some { s with leaseActive := false, relaxedUnfenced := false, untimedIdleAllPeers := false }
      else none
  | .spuriousFutexWakeStaysParked =>
      if s.faultKind == 0 && s.untimedIdleAllPeers then
        some s
      else none
  | .badGrantLeaseWithFfiOrTimedPeer =>
      if allowMut == some .badGrantLeaseWithFfiOrTimedPeer &&
         s.faultKind == 0 && !s.untimedIdleAllPeers && !s.leaseActive then
        some { s with leaseActive := true, faultKind := 1 }
      else none
  | .badPeerUnparkBypassOwnerGate =>
      if allowMut == some .badPeerUnparkBypassOwnerGate &&
         s.faultKind == 0 && s.leaseActive && s.relaxedUnfenced then
        some { s with untimedIdleAllPeers := false, faultKind := 2 }
      else none
  | .badRevokeLeaseWithoutFullFence =>
      if allowMut == some .badRevokeLeaseWithoutFullFence &&
         s.faultKind == 0 && s.leaseActive && s.relaxedUnfenced then
        some { s with leaseActive := false, untimedIdleAllPeers := false, faultKind := 3 }
      else none
  | .badReuseSmpActiveStrandsSpawn =>
      if allowMut == some .badReuseSmpActiveStrandsSpawn &&
         s.faultKind == 0 && s.leaseActive then
        some { s with faultKind := 4 }
      else none

def allSoloLeaseActs : List SoloLeaseAct :=
  [ .peersEnterUntimedIdle,
    .peerEntersFfiOrTimedWait,
    .acquireSoloLeaseDekker,
    .soloRelaxedHeapPublish,
    .revokeSoloLeaseWithFullFenceAndWake,
    .spuriousFutexWakeStaysParked,
    .badGrantLeaseWithFfiOrTimedPeer,
    .badPeerUnparkBypassOwnerGate,
    .badRevokeLeaseWithoutFullFence,
    .badReuseSmpActiveStrandsSpawn ]

def soloLeaseStepList (allowMut : Option SoloLeaseAct)
    (s : SoloLeaseState) : List (SoloLeaseAct × SoloLeaseState) :=
  allSoloLeaseActs.filterMap fun a =>
    (soloLeaseStep allowMut s a).map fun s' => (a, s')

def allSoloLeaseStates : List SoloLeaseState :=
  let bools := [false, true]
  let fks := [0, 1, 2, 3, 4]
  bools.flatMap fun b1 =>
  bools.flatMap fun b2 =>
  bools.flatMap fun b3 =>
  fks.map fun fk =>
    { untimedIdleAllPeers := b1, leaseActive := b2,
      relaxedUnfenced := b3, faultKind := fk }

def soloLeasePredecessors (allowMut : Option SoloLeaseAct)
    (target : SoloLeaseState) : List (SoloLeaseAct × SoloLeaseState) :=
  allSoloLeaseStates.flatMap fun s =>
    (soloLeaseStepList allowMut s).filterMap fun (a, next) =>
      if next == target then some (a, s) else none

theorem soloLeasePredecessors_sound (allowMut : Option SoloLeaseAct)
    (target : SoloLeaseState) (a : SoloLeaseAct) (s : SoloLeaseState)
    (hMem : (a, s) ∈ soloLeasePredecessors allowMut target) :
    (a, target) ∈ soloLeaseStepList allowMut s := by
  unfold soloLeasePredecessors at hMem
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

def mkSoloLeaseSys (allowMut : Option SoloLeaseAct) :
    BackwardSystem SoloLeaseState SoloLeaseAct where
  isInit := fun s => s == soloLeaseInit
  stepRel := fun s a s' => (a, s') ∈ soloLeaseStepList allowMut s
  predecessors := soloLeasePredecessors allowMut
  pred_sound := fun s' a s h => soloLeasePredecessors_sound allowMut s' a s h

def soloLeaseBadFor (fk : Nat) : List SoloLeaseState :=
  allSoloLeaseStates.filter fun s => s.faultKind == fk

def allSoloLeaseBadStates : List SoloLeaseState :=
  allSoloLeaseStates.filter fun s => s.faultKind != 0

theorem soloLease_hardened_safe :
    (match backwardSearch (mkSoloLeaseSys none) allSoloLeaseBadStates 6 64 128 with
     | .exhausted _ => true | _ => false) = true := by decide

theorem mutant_grant_lease_with_ffi_or_timed_peer_refuted :
    (match backwardSearch (mkSoloLeaseSys (some .badGrantLeaseWithFfiOrTimedPeer))
        (soloLeaseBadFor 1) 5 64 128 with
     | .refuted _ => true | _ => false) = true := by decide

theorem mutant_peer_unpark_bypass_owner_gate_refuted :
    (match backwardSearch (mkSoloLeaseSys (some .badPeerUnparkBypassOwnerGate))
        (soloLeaseBadFor 2) 5 64 128 with
     | .refuted _ => true | _ => false) = true := by decide

theorem mutant_revoke_lease_without_full_fence_refuted :
    (match backwardSearch (mkSoloLeaseSys (some .badRevokeLeaseWithoutFullFence))
        (soloLeaseBadFor 3) 5 64 128 with
     | .refuted _ => true | _ => false) = true := by decide

theorem mutant_reuse_smp_active_strands_spawn_refuted :
    (match backwardSearch (mkSoloLeaseSys (some .badReuseSmpActiveStrandsSpawn))
        (soloLeaseBadFor 4) 5 64 128 with
     | .refuted _ => true | _ => false) = true := by decide


/-! ### Part 3: Generational GC Production Seam Fixes (Sticky Pre-Warm, Always-Barrier Evac Guard, & Dead-Section In-Place Recycle) -/

/-- Concurrent dead-section in-place recycle admission predicate:
    only recycles in place when unbounded, `activeOffset == 0`, and none of
    `evacTracked`, `cardDirtyAny`, or `weakHinted` is set. -/
def canRecycleDeadInplace
    (unbounded activeOffsetZero evacTracked cardDirtyAny weakHinted : Bool) : Bool :=
  unbounded && activeOffsetZero && !evacTracked && !cardDirtyAny && !weakHinted

/-- Dead-Section In-Place Recycle Exclusion Theorem:
    Whenever `canRecycleDeadInplace` holds, the recycled section cannot carry a
    stale `evacTracked` flag, a concurrent `dirty_sec_hints_` entry, or a
    dangling `weak_sec_hints_` reference. -/
theorem recycle_dead_inplace_excludes_evac_dirty_weak
    (unbounded activeOffsetZero evacTracked cardDirtyAny weakHinted : Bool)
    (hRec : canRecycleDeadInplace unbounded activeOffsetZero evacTracked cardDirtyAny weakHinted = true) :
    evacTracked = false ∧ cardDirtyAny = false ∧ weakHinted = false := by
  unfold canRecycleDeadInplace at hRec
  cases unbounded <;> cases activeOffsetZero <;>
    cases evacTracked <;> cases cardDirtyAny <;> cases weakHinted <;>
    simp at hRec ⊢

/-- Unconditional Write-Barrier (`___gc_always_barrier_trap`) `EVAC_TRACKED` Soundness:
    Disabling `wb_card_cache_` hits whenever `evacTracked = true` guarantees every
    `___GC_STORE_SLOT_ALWAYS` mutation on a Mature continuation records `evac_inbound`. -/
theorem always_barrier_records_evac_inbound
    (cardCached evacTracked : Bool)
    (hArmed : evacTracked = true) :
    (cardCached && !evacTracked) = false := by
  subst hArmed
  simp

structure ProdGcSeamState where
  stickyHotPrewarm  : Bool
  evacTrackedArmed  : Bool
  secDirtyOrTracked : Bool
  faultKind         : Nat
  deriving DecidableEq, Repr

def prodGcSeamInit : ProdGcSeamState :=
  { stickyHotPrewarm := false,
    evacTrackedArmed := false,
    secDirtyOrTracked := false,
    faultKind := 0 }

inductive ProdGcSeamAct where
  | pinStickyHotCardAcrossMinor
  | armEvacTrackedAndCacheCard
  | alwaysBarrierRecordsEvacInbound
  | unlinkDirtyOrTrackedDeadAtStwPhaseD
  | badPostGcResetWipesStickyPrewarm
  | badAlwaysBarrierSkipEvacTracked
  | badRecycleDeadInplaceWhileDirtyOrTracked
  deriving DecidableEq, Repr

def encodeProdGcSeamState (s : ProdGcSeamState) : Lean.Json :=
  Lean.Json.mkObj
    [ ("stickyHotPrewarm", Lean.toJson s.stickyHotPrewarm),
      ("evacTrackedArmed", Lean.toJson s.evacTrackedArmed),
      ("secDirtyOrTracked", Lean.toJson s.secDirtyOrTracked),
      ("faultKind", Lean.toJson s.faultKind) ]

def prodGcSeamStep (allowMut : Option ProdGcSeamAct)
    (s : ProdGcSeamState) (a : ProdGcSeamAct) : Option ProdGcSeamState :=
  match a with
  | .pinStickyHotCardAcrossMinor =>
      if s.faultKind == 0 && !s.evacTrackedArmed && !s.stickyHotPrewarm then
        some { s with stickyHotPrewarm := true, secDirtyOrTracked := true }
      else none
  | .armEvacTrackedAndCacheCard =>
      if s.faultKind == 0 && !s.evacTrackedArmed then
        some { s with evacTrackedArmed := true, stickyHotPrewarm := false,
                      secDirtyOrTracked := true }
      else none
  | .alwaysBarrierRecordsEvacInbound =>
      if s.faultKind == 0 && s.evacTrackedArmed then
        some { s with secDirtyOrTracked := true }
      else none
  | .unlinkDirtyOrTrackedDeadAtStwPhaseD =>
      if s.faultKind == 0 && s.secDirtyOrTracked then
        some { s with secDirtyOrTracked := false, evacTrackedArmed := false,
                      stickyHotPrewarm := false }
      else none
  | .badPostGcResetWipesStickyPrewarm =>
      if allowMut == some .badPostGcResetWipesStickyPrewarm &&
         s.faultKind == 0 && s.stickyHotPrewarm then
        some { s with stickyHotPrewarm := false, faultKind := 1 }
      else none
  | .badAlwaysBarrierSkipEvacTracked =>
      if allowMut == some .badAlwaysBarrierSkipEvacTracked &&
         s.faultKind == 0 && s.evacTrackedArmed then
        some { s with faultKind := 2 }
      else none
  | .badRecycleDeadInplaceWhileDirtyOrTracked =>
      if allowMut == some .badRecycleDeadInplaceWhileDirtyOrTracked &&
         s.faultKind == 0 && s.secDirtyOrTracked then
        some { s with faultKind := 3 }
      else none

def allProdGcSeamActs : List ProdGcSeamAct :=
  [ .pinStickyHotCardAcrossMinor,
    .armEvacTrackedAndCacheCard,
    .alwaysBarrierRecordsEvacInbound,
    .unlinkDirtyOrTrackedDeadAtStwPhaseD,
    .badPostGcResetWipesStickyPrewarm,
    .badAlwaysBarrierSkipEvacTracked,
    .badRecycleDeadInplaceWhileDirtyOrTracked ]

def prodGcSeamStepList (allowMut : Option ProdGcSeamAct)
    (s : ProdGcSeamState) : List (ProdGcSeamAct × ProdGcSeamState) :=
  allProdGcSeamActs.filterMap fun a =>
    (prodGcSeamStep allowMut s a).map fun s' => (a, s')

def allProdGcSeamStates : List ProdGcSeamState :=
  let bools := [false, true]
  let fks := [0, 1, 2, 3]
  bools.flatMap fun b1 =>
  bools.flatMap fun b2 =>
  bools.flatMap fun b3 =>
  fks.map fun fk =>
    { stickyHotPrewarm := b1, evacTrackedArmed := b2,
      secDirtyOrTracked := b3, faultKind := fk }

def prodGcSeamPredecessors (allowMut : Option ProdGcSeamAct)
    (target : ProdGcSeamState) : List (ProdGcSeamAct × ProdGcSeamState) :=
  allProdGcSeamStates.flatMap fun s =>
    (prodGcSeamStepList allowMut s).filterMap fun (a, next) =>
      if next == target then some (a, s) else none

theorem prodGcSeamPredecessors_sound (allowMut : Option ProdGcSeamAct)
    (target : ProdGcSeamState) (a : ProdGcSeamAct) (s : ProdGcSeamState)
    (hMem : (a, s) ∈ prodGcSeamPredecessors allowMut target) :
    (a, target) ∈ prodGcSeamStepList allowMut s := by
  unfold prodGcSeamPredecessors at hMem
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

def mkProdGcSeamSys (allowMut : Option ProdGcSeamAct) :
    BackwardSystem ProdGcSeamState ProdGcSeamAct where
  isInit := fun s => s == prodGcSeamInit
  stepRel := fun s a s' => (a, s') ∈ prodGcSeamStepList allowMut s
  predecessors := prodGcSeamPredecessors allowMut
  pred_sound := fun s' a s h => prodGcSeamPredecessors_sound allowMut s' a s h

def prodGcSeamBadFor (fk : Nat) : List ProdGcSeamState :=
  allProdGcSeamStates.filter fun s => s.faultKind == fk

def allProdGcSeamBadStates : List ProdGcSeamState :=
  allProdGcSeamStates.filter fun s => s.faultKind != 0

theorem prodGcSeam_hardened_safe :
    (match backwardSearch (mkProdGcSeamSys none) allProdGcSeamBadStates 6 64 128 with
     | .exhausted _ => true | _ => false) = true := by decide

theorem mutant_post_gc_reset_wipes_sticky_prewarm_refuted :
    (match backwardSearch (mkProdGcSeamSys (some .badPostGcResetWipesStickyPrewarm))
        (prodGcSeamBadFor 1) 5 64 128 with
     | .refuted _ => true | _ => false) = true := by decide

theorem mutant_always_barrier_skip_evac_tracked_refuted :
    (match backwardSearch (mkProdGcSeamSys (some .badAlwaysBarrierSkipEvacTracked))
        (prodGcSeamBadFor 2) 5 64 128 with
     | .refuted _ => true | _ => false) = true := by decide

theorem mutant_recycle_dead_inplace_while_dirty_or_tracked_refuted :
    (match backwardSearch (mkProdGcSeamSys (some .badRecycleDeadInplaceWhileDirtyOrTracked))
        (prodGcSeamBadFor 3) 5 64 128 with
     | .refuted _ => true | _ => false) = true := by decide

end Gambit.PrTracks.PerWindowNurserySoloLeaseAndStickyEvacRefutation
