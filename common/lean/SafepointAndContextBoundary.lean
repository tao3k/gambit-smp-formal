import PooContracts

/-!
  Top-Level Runtime Architecture Traits: Safepoint Disjointness, Execution-Context
  Capability Boundaries, and Owner-Partitioned Isolation (`GambitCommon`).

  All traits are purely algebraic and parameterized over arbitrary owner/value
  types (zero hardcoded instance names, core counts, or string tables).
-/

namespace Gambit.Common.SafepointAndContextBoundary

open LeanPoo.Functional.Transformation
open Gambit.PooContracts

/-! ## 1. Leaf-Lock vs GC-Safepoint Disjointness -/

structure SafepointLockState where
  leafLockHolders : Nat
  gcSafepoint     : Bool
  deriving DecidableEq, Repr

def safepointLockInv (s : SafepointLockState) : Prop :=
  s.gcSafepoint = true → s.leafLockHolders = 0

inductive SafepointLockEffect where
  | acquireLeafLock
  | releaseLeafLock
  | enterSafepoint
  | exitSafepoint
  deriving DecidableEq, Repr

@[instance_reducible] def safepointLockProtocol :
    SmpProtocol SafepointLockState SafepointLockEffect where
  inv := safepointLockInv
  authorized := fun s e =>
    match e with
    | .acquireLeafLock => s.gcSafepoint = false
    | .releaseLeafLock => s.leafLockHolders ≥ 1
    | .enterSafepoint  => s.gcSafepoint = false ∧ s.leafLockHolders = 0
    | .exitSafepoint   => s.gcSafepoint = true
  transition := fun s e s' =>
    match e with
    | .acquireLeafLock => s' = { s with leafLockHolders := s.leafLockHolders + 1 }
    | .releaseLeafLock => s' = { s with leafLockHolders := s.leafLockHolders - 1 }
    | .enterSafepoint  => s' = { s with gcSafepoint := true }
    | .exitSafepoint   => s' = { s with gcSafepoint := false }
  step_sound := by
    intro s e s' hInv hAuth hTr
    cases e with
    | acquireLeafLock =>
      dsimp only at hAuth hTr; subst hTr
      intro hG; rw [hAuth] at hG; cases hG
    | releaseLeafLock =>
      dsimp only at hAuth hTr; subst hTr
      intro hG; have hZ := hInv hG; omega
    | enterSafepoint =>
      dsimp only at hAuth hTr; subst hTr
      intro _; exact hAuth.2
    | exitSafepoint =>
      dsimp only at hAuth hTr; subst hTr
      intro hG; cases hG

theorem safepoint_lock_trace_sound
    {s0 s1 : SafepointLockState} {tr : List SafepointLockEffect}
    (hInit : safepointLockInv s0)
    (hTr : AuthorizedTrace safepointLockProtocol.toEffectSystem s0 tr s1) :
    safepointLockInv s1 :=
  safepointLockProtocol.trace_sound hInit hTr

/-! ## 2. Typed Execution-Context Capability Boundary (Mutator / AsyncSignal / PostFork) -/

/-- Runtime execution context defining which low-level operations are sound. -/
inductive ExecContext where
  | mutator
  | asyncSignal
  | postForkChild
  deriving DecidableEq, Repr

/-- Primitive runtime operations gated by execution-context capability. -/
inductive ContextOp where
  | atomicSignalBump
  | acquireRuntimeLock
  | enterGcSafepoint
  | lockFreeReset
  deriving DecidableEq, Repr

/-- Capability predicate: async-signal handlers and post-fork children may ONLY
    perform async-signal-safe / lock-free operations. -/
def ContextOp.permitted : ExecContext → ContextOp → Bool
  | .mutator,       _                   => true
  | .asyncSignal,   .atomicSignalBump   => true
  | .asyncSignal,   _                   => false
  | .postForkChild, .lockFreeReset      => true
  | .postForkChild, _                   => false

theorem async_signal_forbids_lock_and_safepoint :
    ContextOp.permitted .asyncSignal .acquireRuntimeLock = false ∧
    ContextOp.permitted .asyncSignal .enterGcSafepoint = false :=
  ⟨rfl, rfl⟩

theorem post_fork_child_forbids_lock_and_safepoint :
    ContextOp.permitted .postForkChild .acquireRuntimeLock = false ∧
    ContextOp.permitted .postForkChild .enterGcSafepoint = false :=
  ⟨rfl, rfl⟩

structure ContextBoundaryState where
  signalEpoch       : Nat
  drainedEpoch      : Nat
  unsafeOpsObserved : Nat
  deriving DecidableEq, Repr

def contextBoundaryInv (s : ContextBoundaryState) : Prop :=
  s.drainedEpoch ≤ s.signalEpoch ∧ s.unsafeOpsObserved = 0

inductive ContextBoundaryEffect where
  | perform (ctx : ExecContext) (op : ContextOp)
  | drainSignalEpoch
  deriving DecidableEq, Repr

@[instance_reducible] def executionContextProtocol :
    SmpProtocol ContextBoundaryState ContextBoundaryEffect where
  inv := contextBoundaryInv
  authorized := fun _ e =>
    match e with
    | .perform ctx op   => ContextOp.permitted ctx op = true
    | .drainSignalEpoch => True
  transition := fun s e s' =>
    match e with
    | .perform _ .atomicSignalBump =>
        s' = { s with signalEpoch := s.signalEpoch + 1 }
    | .perform _ _ =>
        s' = s
    | .drainSignalEpoch =>
        s' = { s with drainedEpoch := s.signalEpoch }
  step_sound := by
    intro s e s' hInv _ hTr
    rcases hInv with ⟨hEpoch, hSafe⟩
    cases e with
    | perform ctx op =>
      cases op <;> (dsimp only at hTr; subst hTr; exact ⟨by (try dsimp only); omega, hSafe⟩)
    | drainSignalEpoch =>
      dsimp only at hTr; subst hTr
      exact ⟨Nat.le_refl _, hSafe⟩

theorem execution_context_trace_sound
    {s0 s1 : ContextBoundaryState} {tr : List ContextBoundaryEffect}
    (hInit : contextBoundaryInv s0)
    (hTr : AuthorizedTrace executionContextProtocol.toEffectSystem s0 tr s1) :
    contextBoundaryInv s1 :=
  executionContextProtocol.trace_sound hInit hTr

/-! ## 3. Parameterized Owner-Partitioned State Isolation (Arbitrary Owner & Val Types) -/

/-- State partitioned cleanly by owner identity `Owner` (e.g., VM, Processor,
    Domain, Device, Fiber). Distinct owners write disjoint entries with zero
    cross-owner interference. -/
structure OwnerPartitionedState (Owner Val : Type) where
  slot     : Owner → Val
  expected : Owner → Val

def ownerPartitionedInv {Owner Val : Type} (s : OwnerPartitionedState Owner Val) : Prop :=
  ∀ o : Owner, s.slot o = s.expected o

def updateOwner {Owner Val : Type} [DecidableEq Owner]
    (f : Owner → Val) (target : Owner) (v : Val) : Owner → Val :=
  fun o => if o = target then v else f o

/-- Pure algebraic commutativity: writes by any two distinct owners commute
    identically for EVERY `Owner` and `Val` type. -/
theorem partitioned_distinct_owners_commute
    {Owner Val : Type} [DecidableEq Owner]
    (f : Owner → Val) (o1 o2 : Owner) (v1 v2 : Val) (hNe : o1 ≠ o2) :
    updateOwner (updateOwner f o1 v1) o2 v2 =
    updateOwner (updateOwner f o2 v2) o1 v1 := by
  funext o
  unfold updateOwner
  by_cases h1 : o = o1
  · subst h1
    simp [hNe]
  · by_cases h2 : o = o2
    · subst h2
      simp [h1]
    · simp [h1, h2]

inductive OwnerWriteEffect (Owner Val : Type) where
  | write (owner : Owner) (val : Val)

@[instance_reducible] def ownerPartitionedProtocol
    (Owner Val : Type) [DecidableEq Owner] :
    SmpProtocol (OwnerPartitionedState Owner Val) (OwnerWriteEffect Owner Val) where
  inv := ownerPartitionedInv
  authorized := fun _ _ => True
  transition := fun s e s' =>
    match e with
    | .write o v =>
        s' = { slot := updateOwner s.slot o v
             , expected := updateOwner s.expected o v }
  step_sound := by
    intro s e s' hInv _ hTr
    cases e with
    | write o v =>
      dsimp only at hTr
      subst hTr
      intro k
      unfold updateOwner
      by_cases hk : k = o
      · simp [hk]
      · simp [hk, hInv k]

theorem owner_partitioned_trace_sound
    {Owner Val : Type} [DecidableEq Owner]
    {s0 s1 : OwnerPartitionedState Owner Val} {tr : List (OwnerWriteEffect Owner Val)}
    (hInit : ownerPartitionedInv s0)
    (hTr : AuthorizedTrace (ownerPartitionedProtocol Owner Val).toEffectSystem s0 tr s1) :
    ownerPartitionedInv s1 :=
  (ownerPartitionedProtocol Owner Val).trace_sound hInit hTr

end Gambit.Common.SafepointAndContextBoundary
