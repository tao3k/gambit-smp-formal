import PooContracts

/-!
  Top-level reusable LeanPoo `SmpProtocol` classes for the three isolation and
  runtime-boundary bug classes shared by BOTH Official Gambit SMP and Modern Design:

    4. `LeafLockSafepointClass` — strict disjointness between leaf C locks and GC safepoints
       (Official: `global_mem_lock`, `os_db_locks`, `environ_lock`, `dl_list_lock`, `cwd_mut`,
        `mode_save_stack_mut`, `heartbeat_mut`;
        Modern: raw C leaf locks vs asymmetric GC handshake / STW safepoint / FFI pinning).
    5. `SignalAndForkBoundaryClass` — async-signal & post-`fork()` lock-free boundary
       (Official: `___raise_interrupt_from_signal*`, `SIGWINCH`/`SIGCONT` epochs,
        `___os_device_process_fork` alloc-before-mask + locked `d->pid` + post-unmask poll;
        Modern: async OS reactor wakeups & post-fork reset).
    6. `PerOwnerIsolationClass` — owner-indexed state isolation vs shared process-global buffers
       (Official: per-device `alt_seq`, stack-local error/syslog buffers, per-VM `glos`/`global_supply`;
        Modern: per-domain nurseries, per-worker Chase-Lev deques, per-fiber binding snapshots).
-/

namespace Gambit.Common.IsolationAndBoundaryClasses

open LeanPoo.Functional.Transformation
open Gambit.PooContracts

/-! ## Class 4: Leaf-Lock vs GC Safepoint Disjointness -/

structure LeafSafepointState where
  leafHolders  : Nat
  gcInProgress : Bool
  deadlock     : Bool
  deriving DecidableEq, Repr

def leafSafepointInv (s : LeafSafepointState) : Prop :=
  s.deadlock = false ∧
  (s.gcInProgress = true → s.leafHolders = 0)

inductive LeafSafepointEffect where
  | acquireLeafLock
  | releaseLeafLock
  | enterGcSafepoint
  | exitGcSafepoint

@[instance_reducible] def leafLockSafepointProtocol :
    SmpProtocol LeafSafepointState LeafSafepointEffect where
  inv := leafSafepointInv
  authorized := fun s e =>
    match e with
    | .acquireLeafLock  => s.gcInProgress = false
    | .releaseLeafLock  => s.leafHolders > 0
    | .enterGcSafepoint => s.leafHolders = 0 ∧ s.gcInProgress = false
    | .exitGcSafepoint  => s.gcInProgress = true
  transition := fun s e s' =>
    match e with
    | .acquireLeafLock  => s' = { s with leafHolders := s.leafHolders + 1 }
    | .releaseLeafLock  => s' = { s with leafHolders := s.leafHolders - 1 }
    | .enterGcSafepoint => s' = { s with gcInProgress := true }
    | .exitGcSafepoint  => s' = { s with gcInProgress := false }
  step_sound := by
    intro s e s' hInv hAuth hTr
    rcases hInv with ⟨hDead, hDisj⟩
    cases e with
    | acquireLeafLock =>
      dsimp only at hAuth hTr
      subst hTr
      refine ⟨hDead, ?_⟩
      intro hg; dsimp only at hg; rw [hAuth] at hg; cases hg
    | releaseLeafLock =>
      dsimp only at hAuth hTr
      subst hTr
      refine ⟨hDead, ?_⟩
      intro hg
      dsimp only at hg ⊢
      have h0 := hDisj hg
      omega
    | enterGcSafepoint =>
      dsimp only at hAuth hTr
      subst hTr
      exact ⟨hDead, fun _ => hAuth.1⟩
    | exitGcSafepoint =>
      dsimp only at hAuth hTr
      subst hTr
      refine ⟨hDead, ?_⟩
      intro h; cases h

theorem leaf_lock_safepoint_trace_sound
    {s0 s1 : LeafSafepointState} {tr : List LeafSafepointEffect}
    (hInit : leafSafepointInv s0)
    (hTr : AuthorizedTrace leafLockSafepointProtocol.toEffectSystem s0 tr s1) :
    leafSafepointInv s1 :=
  leafLockSafepointProtocol.trace_sound hInit hTr

/-! ## Class 5: Async-Signal & Post-Fork Lock-Free Boundary -/

structure SignalForkState where
  parentLockHeld   : Bool
  signalEpoch      : Nat
  drainedEpoch     : Nat
  forkPidPublished : Bool
  childExited      : Bool
  childReaped      : Bool
  signalLockAcq    : Nat
  forkChildLockAcq : Nat
  lostChildExit    : Bool
  deriving DecidableEq, Repr

def signalForkInv (s : SignalForkState) : Prop :=
  s.signalLockAcq = 0 ∧
  s.forkChildLockAcq = 0 ∧
  s.lostChildExit = false ∧
  s.drainedEpoch ≤ s.signalEpoch ∧
  (s.childReaped = true → s.childExited = true)

inductive SignalForkEffect where
  | toggleParentLock (held : Bool)
  | raiseSignalEpoch
  | drainSignalEpoch
  | forkChildLockFreeReset
  | publishForkPidAndPoll
  | markChildExited
  | reapPublishedChild

@[instance_reducible] def signalForkBoundaryProtocol :
    SmpProtocol SignalForkState SignalForkEffect where
  inv := signalForkInv
  authorized := fun s e =>
    match e with
    | .toggleParentLock _     => True
    | .raiseSignalEpoch       => True
    | .drainSignalEpoch       => s.parentLockHeld = false ∧ s.drainedEpoch < s.signalEpoch
    | .forkChildLockFreeReset => True
    | .publishForkPidAndPoll  => s.forkPidPublished = false
    | .markChildExited        => s.childExited = false
    | .reapPublishedChild     => s.forkPidPublished = true ∧ s.childExited = true ∧ s.childReaped = false
  transition := fun s e s' =>
    match e with
    | .toggleParentLock b =>
        s' = { s with parentLockHeld := b }
    | .raiseSignalEpoch =>
        s' = { s with signalEpoch := s.signalEpoch + 1 }
    | .drainSignalEpoch =>
        s' = { s with drainedEpoch := s.signalEpoch }
    | .forkChildLockFreeReset =>
        s' = s
    | .publishForkPidAndPoll =>
        s' = { s with
               forkPidPublished := true
             , childReaped := if s.childExited then true else s.childReaped }
    | .markChildExited =>
        s' = { s with childExited := true }
    | .reapPublishedChild =>
        s' = { s with childReaped := true }
  step_sound := by
    intro s e s' hInv hAuth hTr
    rcases hInv with ⟨hSig, hFork, hLost, hEp, hReap⟩
    cases e with
    | toggleParentLock b =>
      dsimp only at hTr; subst hTr; exact ⟨hSig, hFork, hLost, hEp, hReap⟩
    | raiseSignalEpoch =>
      dsimp only at hTr; subst hTr; exact ⟨hSig, hFork, hLost, by dsimp only; omega, hReap⟩
    | drainSignalEpoch =>
      dsimp only at hTr; subst hTr; exact ⟨hSig, hFork, hLost, Nat.le_refl _, hReap⟩
    | forkChildLockFreeReset =>
      dsimp only at hTr; subst hTr; exact ⟨hSig, hFork, hLost, hEp, hReap⟩
    | publishForkPidAndPoll =>
      dsimp only at hTr; subst hTr
      refine ⟨hSig, hFork, hLost, hEp, ?_⟩
      intro hr
      dsimp only at hr ⊢
      cases hce : s.childExited with
      | true => rfl
      | false =>
        simp [hce] at hr
        rw [← hce]
        exact hReap hr
    | markChildExited =>
      dsimp only at hTr; subst hTr; exact ⟨hSig, hFork, hLost, hEp, fun _ => rfl⟩
    | reapPublishedChild =>
      dsimp only at hAuth hTr; subst hTr; exact ⟨hSig, hFork, hLost, hEp, fun _ => hAuth.2.1⟩

theorem signal_fork_boundary_trace_sound
    {s0 s1 : SignalForkState} {tr : List SignalForkEffect}
    (hInit : signalForkInv s0)
    (hTr : AuthorizedTrace signalForkBoundaryProtocol.toEffectSystem s0 tr s1) :
    signalForkInv s1 :=
  signalForkBoundaryProtocol.trace_sound hInit hTr

/-! ## Class 6: Per-Owner State Isolation (Zero Cross-Owner Clobber) -/

structure PerOwnerState where
  ownerVal     : Nat → Nat
  expectedVal  : Nat → Nat
  clobberCount : Nat

def perOwnerInv (s : PerOwnerState) : Prop :=
  s.clobberCount = 0 ∧ ∀ o, s.ownerVal o = s.expectedVal o

inductive PerOwnerEffect where
  | writeOwnSlot (owner val : Nat)
  | readOwnSlot  (owner : Nat)

@[instance_reducible] def perOwnerIsolationProtocol :
    SmpProtocol PerOwnerState PerOwnerEffect where
  inv := perOwnerInv
  authorized := fun _ _ => True
  transition := fun s e s' =>
    match e with
    | .writeOwnSlot owner val =>
        s' = { ownerVal     := fun o => if o = owner then val else s.ownerVal o
             , expectedVal  := fun o => if o = owner then val else s.expectedVal o
             , clobberCount := s.clobberCount }
    | .readOwnSlot _ =>
        s' = s
  step_sound := by
    intro s e s' hInv _ hTr
    rcases hInv with ⟨hClob, hEq⟩
    cases e with
    | writeOwnSlot owner val =>
      subst hTr
      refine ⟨hClob, fun o => ?_⟩
      by_cases ho : o = owner
      · simp [ho]
      · simp [ho, hEq o]
    | readOwnSlot _ =>
      subst hTr
      exact ⟨hClob, hEq⟩

theorem per_owner_isolation_trace_sound
    {s0 s1 : PerOwnerState} {tr : List PerOwnerEffect}
    (hInit : perOwnerInv s0)
    (hTr : AuthorizedTrace perOwnerIsolationProtocol.toEffectSystem s0 tr s1) :
    perOwnerInv s1 :=
  perOwnerIsolationProtocol.trace_sound hInit hTr

/-- Distinct owners strictly commute: writing owner `o1` followed by `o2 ≠ o1`
    leaves `o1`'s slot untouched and equals the reversed write order. -/
theorem per_owner_distinct_writes_commute
    (f : Nat → Nat) (o1 o2 v1 v2 : Nat) (hNe : o1 ≠ o2) (q : Nat) :
    (fun o => if o = o2 then v2 else if o = o1 then v1 else f o) q =
    (fun o => if o = o1 then v1 else if o = o2 then v2 else f o) q := by
  by_cases h1 : q = o1
  · subst h1
    simp [hNe]
  · by_cases h2 : q = o2
    · subst h2
      simp [Ne.symm hNe]
    · simp [h1, h2]

end Gambit.Common.IsolationAndBoundaryClasses
