import PooQuintEvalBridge

/-!
  Complete AST ↔ Unbounded `Protocol` Semantic Simulation Bridge (Traits 3–6).

  Extends `PooQuintEvalBridge` (which proves Traits 1–2 and `gc_safepoint_enter`
  of Trait 4) to cover ALL 6/6 GC-agnostic architectural trait layers in
  `PooQuintTraits`:
  - Trait 3 (`refcountReclamationLayer` ↔ `refcountReclamationProtocol`):
    retain, final base drop, keep-alive borrow drop, and final borrow reclaim.
  - Trait 4 (`safepointLockLayer` ↔ `safepointLockProtocol`):
    leaf-lock acquire, leaf-lock release, and GC safepoint exit (completing
    `safepoint_enter_ast_simulates_protocol` in `PooQuintEvalBridge`).
  - Trait 5 (`executionContextLayer` ↔ `executionContextProtocol`):
    async-signal atomic epoch bump, mutator epoch drain, and post-fork
    lock-free reset.
  - Trait 6 (`ownerPartitionLayer` ↔ `ownerPartitionedProtocol Nat Nat`):
    owner-1 and owner-2 isolated slot writes.

  Zero `sorryAx`, zero `native_decide`, zero `axiom`.
-/

namespace Gambit.Common.PooQuintTraitSimBridge

open LeanPoo.Quint
open Gambit.Common.OwnershipAndPublication
open Gambit.Common.SafepointAndContextBoundary
open Gambit.Common.PooQuintTraits
open Gambit.Common.PooQuintEvalBridge

@[inline] private def v (name : String) : QntExpr := .var name

/-! ## 1. Trait 3: `refcountReclamationLayer` ↔ `refcountReclamationProtocol` -/

/-- State embedding from `RefcountState` (split into `baseAlive` + `borrows`) into `QntEnv`. -/
def embedRefcount (base : QntEnv) (baseAlive : Bool) (borrows : Nat) (s : RefcountState) : QntEnv :=
  let e1 := QntEnv.set base "base_alive" (.bool baseAlive)
  let e2 := QntEnv.set e1 "borrows" (.int borrows)
  let e3 := QntEnv.set e2 "reclaimed" (.bool s.reclaimed)
  let e4 := QntEnv.set e3 "reclaim_count" (.int s.reclaimCount)
  QntEnv.set e4 "uaf" (.bool false)

private def rcRetainAct : QntAction :=
  { name := "refcount_retain_step",
    guards := [(v "reclaimed").not, (v "borrows").lt (.int 2)],
    updates := [("borrows", (v "borrows").add (.int 1))] }

private def rcDropBaseAct : QntAction :=
  { name := "refcount_drop_base_step",
    guards := [v "base_alive"],
    updates :=
      [ ("base_alive", .bool false),
        ("reclaimed", QntExpr.ite ((v "borrows").eq (.int 0)) (.bool true) (v "reclaimed")),
        ("reclaim_count", QntExpr.ite ((v "borrows").eq (.int 0))
          ((v "reclaim_count").add (.int 1)) (v "reclaim_count")) ] }

private def rcDropBorrowAct : QntAction :=
  { name := "refcount_drop_borrow_step",
    guards := [(v "borrows").gt (.int 0)],
    updates :=
      [ ("borrows", (v "borrows").sub (.int 1)),
        ("reclaimed", QntExpr.ite (((v "base_alive").not).and ((v "borrows").eq (.int 1)))
          (.bool true) (v "reclaimed")),
        ("reclaim_count", QntExpr.ite (((v "base_alive").not).and ((v "borrows").eq (.int 1)))
          ((v "reclaim_count").add (.int 1)) (v "reclaim_count")),
        ("uaf", (v "uaf").or (v "reclaimed")) ] }

theorem lifecycle_findAction_rc_steps :
    findAction? lifecyclePositiveSpec "refcount_retain_step" = some rcRetainAct ∧
    findAction? lifecyclePositiveSpec "refcount_drop_base_step" = some rcDropBaseAct ∧
    findAction? lifecyclePositiveSpec "refcount_drop_borrow_step" = some rcDropBorrowAct :=
  ⟨rfl, rfl, rfl⟩

/-- Trait 3 (`retain`): `refcount_retain_step` simulates `refcountReclamationProtocol` `.retain`. -/
theorem refcount_retain_ast_simulates_protocol
    (base : QntEnv) (baseAlive : Bool) (borrows : Nat) (s s' : RefcountState)
    (hBound : borrows < 2)
    (hAuth : refcountReclamationProtocol.toEffectSystem.Authorized s .retain)
    (hTr : refcountReclamationProtocol.toEffectSystem.Transition s .retain s') :
    ∃ env',
      evalNamedAction lifecyclePositiveSpec "refcount_retain_step"
        (embedRefcount base baseAlive borrows s) = some env' ∧
      env' "borrows" = some (.int (borrows + 1 : Nat)) ∧
      env' "reclaimed" = some (.bool s'.reclaimed) ∧
      env' "reclaim_count" = some (.int s'.reclaimCount) ∧
      env' "uaf" = some (.bool false) := by
  dsimp only [Gambit.PooContracts.SmpProtocol.toEffectSystem, LeanPoo.Proof.Protocol.toEffectSystem,
    refcountReclamationProtocol] at hAuth hTr
  rcases hAuth with ⟨_, hNotRec⟩
  subst hTr
  have hLt : (borrows : Int) < 2 := Int.ofNat_lt.mpr hBound
  have hEval :
      evalNamedAction lifecyclePositiveSpec "refcount_retain_step"
        (embedRefcount base baseAlive borrows s) =
        some (QntEnv.set (embedRefcount base baseAlive borrows s)
          "borrows" (.int ((borrows : Int) + 1))) := by
    simp [evalNamedAction, lifecycle_findAction_rc_steps.1,
      evalAction, rcRetainAct, evalGuards, evalExpr, v, QntExpr.not, QntExpr.lt, QntExpr.add,
      QntExpr.int, embedRefcount, QntEnv.set, hNotRec, hLt, applyUpdates, evalBinOp, evalUnOp]
  refine ⟨_, hEval, ?_, ?_, ?_, rfl⟩
  · simp only [QntEnv.set]
    change some (QntVal.int ((borrows : Int) + 1)) = some (QntVal.int ((borrows + 1 : Nat) : Int))
    congr 1
  · simp [QntEnv.set, embedRefcount, hNotRec]
  · simp [QntEnv.set, embedRefcount]

/-- Trait 3 (`releaseFinalReclaim` via base drop): `refcount_drop_base_step` when `borrows = 0`
    simulates `refcountReclamationProtocol` `.releaseFinalReclaim`. -/
theorem refcount_drop_base_final_ast_simulates_protocol
    (base : QntEnv) (s s' : RefcountState)
    (_hAuth : refcountReclamationProtocol.toEffectSystem.Authorized s .releaseFinalReclaim)
    (hTr : refcountReclamationProtocol.toEffectSystem.Transition s .releaseFinalReclaim s') :
    ∃ env',
      evalNamedAction lifecyclePositiveSpec "refcount_drop_base_step"
        (embedRefcount base true 0 s) = some env' ∧
      env' "base_alive" = some (.bool false) ∧
      env' "borrows" = some (.int 0) ∧
      env' "reclaimed" = some (.bool s'.reclaimed) ∧
      env' "reclaim_count" = some (.int s'.reclaimCount) ∧
      env' "uaf" = some (.bool false) := by
  dsimp only [Gambit.PooContracts.SmpProtocol.toEffectSystem, LeanPoo.Proof.Protocol.toEffectSystem,
    refcountReclamationProtocol] at hTr
  subst hTr
  have hEval :
      evalNamedAction lifecyclePositiveSpec "refcount_drop_base_step"
        (embedRefcount base true 0 s) =
        some (QntEnv.set (QntEnv.set (QntEnv.set (embedRefcount base true 0 s)
          "base_alive" (.bool false))
          "reclaimed" (.bool true))
          "reclaim_count" (.int ((s.reclaimCount : Int) + 1))) := by
    simp [evalNamedAction, lifecycle_findAction_rc_steps.2.1,
      evalAction, rcDropBaseAct, evalGuards, evalExpr, v, QntExpr.eq, QntExpr.add, QntExpr.int,
      QntExpr.bool, embedRefcount, QntEnv.set, applyUpdates, evalBinOp]
  refine ⟨_, hEval, rfl, rfl, rfl, ?_, rfl⟩
  · simp only [QntEnv.set]
    change some (QntVal.int ((s.reclaimCount : Int) + 1)) =
      some (QntVal.int ((s.reclaimCount + 1 : Nat) : Int))
    congr 1

/-- Trait 3 (`releaseKeepAlive` via borrow drop): `refcount_drop_borrow_step` when `baseAlive = true`
    and `borrows ≥ 1` simulates `refcountReclamationProtocol` `.releaseKeepAlive`. -/
theorem refcount_drop_borrow_keep_ast_simulates_protocol
    (base : QntEnv) (borrows : Nat) (s s' : RefcountState)
    (hPos : borrows ≥ 1)
    (hAuth : refcountReclamationProtocol.toEffectSystem.Authorized s .releaseKeepAlive)
    (hTr : refcountReclamationProtocol.toEffectSystem.Transition s .releaseKeepAlive s') :
    ∃ env',
      evalNamedAction lifecyclePositiveSpec "refcount_drop_borrow_step"
        (embedRefcount base true borrows s) = some env' ∧
      env' "borrows" = some (.int ((borrows - 1 : Nat) : Int)) ∧
      env' "reclaimed" = some (.bool s'.reclaimed) ∧
      env' "reclaim_count" = some (.int s'.reclaimCount) ∧
      env' "uaf" = some (.bool false) := by
  dsimp only [Gambit.PooContracts.SmpProtocol.toEffectSystem, LeanPoo.Proof.Protocol.toEffectSystem,
    refcountReclamationProtocol] at hAuth hTr
  rcases hAuth with ⟨_, hNotRec⟩
  subst hTr
  have hGt : 0 < borrows := by omega
  have hEval :
      evalNamedAction lifecyclePositiveSpec "refcount_drop_borrow_step"
        (embedRefcount base true borrows s) =
        some (QntEnv.set (QntEnv.set (QntEnv.set (QntEnv.set (embedRefcount base true borrows s)
          "borrows" (.int ((borrows : Int) - 1)))
          "reclaimed" (.bool false))
          "reclaim_count" (.int s.reclaimCount))
          "uaf" (.bool false)) := by
    simp [evalNamedAction, lifecycle_findAction_rc_steps.2.2,
      evalAction, rcDropBorrowAct, evalGuards, evalExpr, v, QntExpr.gt, QntExpr.sub, QntExpr.eq,
      QntExpr.not, QntExpr.and, QntExpr.or, QntExpr.add, QntExpr.int, QntExpr.bool,
      embedRefcount, QntEnv.set, hNotRec, hGt, applyUpdates, evalBinOp, evalUnOp]
  refine ⟨_, hEval, ?_, ?_, ?_, rfl⟩
  · simp only [QntEnv.set]
    change some (QntVal.int ((borrows : Int) - 1)) = some (QntVal.int ((borrows - 1 : Nat) : Int))
    congr 2; exact (Int.ofNat_sub hPos).symm
  · simp [QntEnv.set, hNotRec]
  · rfl

/-- Trait 3 (`releaseFinalReclaim` via last borrow drop): `refcount_drop_borrow_step` when
    `baseAlive = false` and `borrows = 1` simulates `refcountReclamationProtocol` `.releaseFinalReclaim`. -/
theorem refcount_drop_borrow_final_ast_simulates_protocol
    (base : QntEnv) (s s' : RefcountState)
    (hAuth : refcountReclamationProtocol.toEffectSystem.Authorized s .releaseFinalReclaim)
    (hTr : refcountReclamationProtocol.toEffectSystem.Transition s .releaseFinalReclaim s') :
    ∃ env',
      evalNamedAction lifecyclePositiveSpec "refcount_drop_borrow_step"
        (embedRefcount base false 1 s) = some env' ∧
      env' "borrows" = some (.int 0) ∧
      env' "reclaimed" = some (.bool s'.reclaimed) ∧
      env' "reclaim_count" = some (.int s'.reclaimCount) ∧
      env' "uaf" = some (.bool false) := by
  dsimp only [Gambit.PooContracts.SmpProtocol.toEffectSystem, LeanPoo.Proof.Protocol.toEffectSystem,
    refcountReclamationProtocol] at hAuth hTr
  rcases hAuth with ⟨_, hNotRec⟩
  subst hTr
  have hEval :
      evalNamedAction lifecyclePositiveSpec "refcount_drop_borrow_step"
        (embedRefcount base false 1 s) =
        some (QntEnv.set (QntEnv.set (QntEnv.set (QntEnv.set (embedRefcount base false 1 s)
          "borrows" (.int 0))
          "reclaimed" (.bool true))
          "reclaim_count" (.int ((s.reclaimCount : Int) + 1)))
          "uaf" (.bool false)) := by
    simp [evalNamedAction, lifecycle_findAction_rc_steps.2.2,
      evalAction, rcDropBorrowAct, evalGuards, evalExpr, v, QntExpr.gt, QntExpr.sub, QntExpr.eq,
      QntExpr.not, QntExpr.and, QntExpr.or, QntExpr.add, QntExpr.int, QntExpr.bool,
      embedRefcount, QntEnv.set, hNotRec, applyUpdates, evalBinOp, evalUnOp]
  refine ⟨_, hEval, rfl, rfl, ?_, rfl⟩
  · simp only [QntEnv.set]
    change some (QntVal.int ((s.reclaimCount : Int) + 1)) =
      some (QntVal.int ((s.reclaimCount + 1 : Nat) : Int))
    congr 1

/-! ## 2. Trait 4 Completion: `safepointLockLayer` ↔ `safepointLockProtocol` -/

private def leafAcquireAct : QntAction :=
  { name := "leaf_lock_acquire",
    guards := [(v "gc_active").not, (v "leaf_holders").lt (.int 2)],
    updates := [("leaf_holders", (v "leaf_holders").add (.int 1))] }

private def leafReleaseAct : QntAction :=
  { name := "leaf_lock_release",
    guards := [(v "leaf_holders").gt (.int 0)],
    updates := [("leaf_holders", (v "leaf_holders").sub (.int 1))] }

private def safepointExitAct : QntAction :=
  { name := "gc_safepoint_exit",
    guards := [v "gc_active"],
    updates := [("gc_active", .bool false)] }

theorem boundary_findAction_safepoint_rest :
    findAction? boundaryPositiveSpec "leaf_lock_acquire" = some leafAcquireAct ∧
    findAction? boundaryPositiveSpec "leaf_lock_release" = some leafReleaseAct ∧
    findAction? boundaryPositiveSpec "gc_safepoint_exit" = some safepointExitAct :=
  ⟨rfl, rfl, rfl⟩

/-- Trait 4 (`acquireLeafLock`): `leaf_lock_acquire` simulates `safepointLockProtocol`. -/
theorem leaf_lock_acquire_ast_simulates_protocol
    (base : QntEnv) (s s' : SafepointLockState)
    (hBound : s.leafLockHolders < 2)
    (hAuth : safepointLockProtocol.toEffectSystem.Authorized s .acquireLeafLock)
    (hTr : safepointLockProtocol.toEffectSystem.Transition s .acquireLeafLock s') :
    ∃ env',
      evalNamedAction boundaryPositiveSpec "leaf_lock_acquire" (embedSafepoint base s) = some env' ∧
      env' "leaf_holders" = some (.int s'.leafLockHolders) ∧
      env' "gc_active" = some (.bool s'.gcSafepoint) := by
  dsimp only [Gambit.PooContracts.SmpProtocol.toEffectSystem, LeanPoo.Proof.Protocol.toEffectSystem,
    safepointLockProtocol] at hAuth hTr
  subst hTr
  have hLt : (s.leafLockHolders : Int) < 2 := Int.ofNat_lt.mpr hBound
  have hEval :
      evalNamedAction boundaryPositiveSpec "leaf_lock_acquire" (embedSafepoint base s) =
        some (QntEnv.set (embedSafepoint base s)
          "leaf_holders" (.int ((s.leafLockHolders : Int) + 1))) := by
    simp [evalNamedAction, boundary_findAction_safepoint_rest.1,
      evalAction, leafAcquireAct, evalGuards, evalExpr, v, QntExpr.not, QntExpr.lt, QntExpr.add,
      QntExpr.int, embedSafepoint, QntEnv.set, hAuth, hLt, applyUpdates, evalBinOp, evalUnOp]
  refine ⟨_, hEval, ?_, ?_⟩
  · simp only [QntEnv.set]
    change some (QntVal.int ((s.leafLockHolders : Int) + 1)) =
      some (QntVal.int ((s.leafLockHolders + 1 : Nat) : Int))
    congr 1
  · simp [QntEnv.set, embedSafepoint]

/-- Trait 4 (`releaseLeafLock`): `leaf_lock_release` simulates `safepointLockProtocol`. -/
theorem leaf_lock_release_ast_simulates_protocol
    (base : QntEnv) (s s' : SafepointLockState)
    (hAuth : safepointLockProtocol.toEffectSystem.Authorized s .releaseLeafLock)
    (hTr : safepointLockProtocol.toEffectSystem.Transition s .releaseLeafLock s') :
    ∃ env',
      evalNamedAction boundaryPositiveSpec "leaf_lock_release" (embedSafepoint base s) = some env' ∧
      env' "leaf_holders" = some (.int s'.leafLockHolders) ∧
      env' "gc_active" = some (.bool s'.gcSafepoint) := by
  dsimp only [Gambit.PooContracts.SmpProtocol.toEffectSystem, LeanPoo.Proof.Protocol.toEffectSystem,
    safepointLockProtocol] at hAuth hTr
  subst hTr
  have hGt : 0 < s.leafLockHolders := by omega
  have hEval :
      evalNamedAction boundaryPositiveSpec "leaf_lock_release" (embedSafepoint base s) =
        some (QntEnv.set (embedSafepoint base s)
          "leaf_holders" (.int ((s.leafLockHolders : Int) - 1))) := by
    simp [evalNamedAction, boundary_findAction_safepoint_rest.2.1,
      evalAction, leafReleaseAct, evalGuards, evalExpr, v, QntExpr.gt, QntExpr.sub,
      QntExpr.int, embedSafepoint, QntEnv.set, hGt, applyUpdates, evalBinOp]
  refine ⟨_, hEval, ?_, ?_⟩
  · simp only [QntEnv.set]
    change some (QntVal.int ((s.leafLockHolders : Int) - 1)) =
      some (QntVal.int ((s.leafLockHolders - 1 : Nat) : Int))
    congr 2; exact (Int.ofNat_sub hAuth).symm
  · simp [QntEnv.set, embedSafepoint]

/-- Trait 4 (`exitSafepoint`): `gc_safepoint_exit` simulates `safepointLockProtocol`. -/
theorem gc_safepoint_exit_ast_simulates_protocol
    (base : QntEnv) (s s' : SafepointLockState)
    (hAuth : safepointLockProtocol.toEffectSystem.Authorized s .exitSafepoint)
    (hTr : safepointLockProtocol.toEffectSystem.Transition s .exitSafepoint s') :
    ∃ env',
      evalNamedAction boundaryPositiveSpec "gc_safepoint_exit" (embedSafepoint base s) = some env' ∧
      env' "gc_active" = some (.bool s'.gcSafepoint) ∧
      env' "leaf_holders" = some (.int s'.leafLockHolders) := by
  dsimp only [Gambit.PooContracts.SmpProtocol.toEffectSystem, LeanPoo.Proof.Protocol.toEffectSystem,
    safepointLockProtocol] at hAuth hTr
  subst hTr
  have hEval :
      evalNamedAction boundaryPositiveSpec "gc_safepoint_exit" (embedSafepoint base s) =
        some (QntEnv.set (embedSafepoint base s) "gc_active" (.bool false)) := by
    simp [evalNamedAction, boundary_findAction_safepoint_rest.2.2,
      evalAction, safepointExitAct, evalGuards, evalExpr, v, QntExpr.bool,
      embedSafepoint, QntEnv.set, hAuth, applyUpdates]
  exact ⟨_, hEval, rfl, by simp [QntEnv.set, embedSafepoint]⟩

/-! ## 3. Trait 5: `executionContextLayer` ↔ `executionContextProtocol` -/

/-- State embedding from `ContextBoundaryState` into `QntEnv`. -/
def embedContext (base : QntEnv) (lockHeld : Bool) (s : ContextBoundaryState) : QntEnv :=
  let e1 := QntEnv.set base "parent_lock_held" (.bool lockHeld)
  let e2 := QntEnv.set e1 "signal_epoch" (.int s.signalEpoch)
  let e3 := QntEnv.set e2 "drained_epoch" (.int s.drainedEpoch)
  QntEnv.set e3 "unsafe_ops" (.int s.unsafeOpsObserved)

private def sigBumpAct : QntAction :=
  { name := "signal_atomic_bump",
    guards := [(v "signal_epoch").lt (.int 2)],
    updates := [("signal_epoch", (v "signal_epoch").add (.int 1))] }

private def mutDrainAct : QntAction :=
  { name := "mutator_drain_epoch",
    guards := [(v "parent_lock_held").not],
    updates := [("drained_epoch", v "signal_epoch")] }

private def postforkResetAct : QntAction :=
  { name := "postfork_lockfree_reset",
    guards := [],
    updates := [("parent_lock_held", .bool false)] }

theorem boundary_findAction_context_steps :
    findAction? boundaryPositiveSpec "signal_atomic_bump" = some sigBumpAct ∧
    findAction? boundaryPositiveSpec "mutator_drain_epoch" = some mutDrainAct ∧
    findAction? boundaryPositiveSpec "postfork_lockfree_reset" = some postforkResetAct :=
  ⟨rfl, rfl, rfl⟩

/-- Trait 5 (`asyncSignal` `.atomicSignalBump`): `signal_atomic_bump` simulates `executionContextProtocol`. -/
theorem signal_atomic_bump_ast_simulates_protocol
    (base : QntEnv) (lockHeld : Bool) (s s' : ContextBoundaryState)
    (hBound : s.signalEpoch < 2)
    (hTr : executionContextProtocol.toEffectSystem.Transition s
      (.perform .asyncSignal .atomicSignalBump) s') :
    ∃ env',
      evalNamedAction boundaryPositiveSpec "signal_atomic_bump" (embedContext base lockHeld s) = some env' ∧
      env' "signal_epoch" = some (.int s'.signalEpoch) ∧
      env' "drained_epoch" = some (.int s'.drainedEpoch) ∧
      env' "unsafe_ops" = some (.int s'.unsafeOpsObserved) := by
  dsimp only [Gambit.PooContracts.SmpProtocol.toEffectSystem, LeanPoo.Proof.Protocol.toEffectSystem,
    executionContextProtocol] at hTr
  subst hTr
  have hLt : (s.signalEpoch : Int) < 2 := Int.ofNat_lt.mpr hBound
  have hEval :
      evalNamedAction boundaryPositiveSpec "signal_atomic_bump" (embedContext base lockHeld s) =
        some (QntEnv.set (embedContext base lockHeld s)
          "signal_epoch" (.int ((s.signalEpoch : Int) + 1))) := by
    simp [evalNamedAction, boundary_findAction_context_steps.1,
      evalAction, sigBumpAct, evalGuards, evalExpr, v, QntExpr.lt, QntExpr.add, QntExpr.int,
      embedContext, QntEnv.set, hLt, applyUpdates, evalBinOp]
  refine ⟨_, hEval, ?_, ?_, ?_⟩
  · simp only [QntEnv.set]
    change some (QntVal.int ((s.signalEpoch : Int) + 1)) =
      some (QntVal.int ((s.signalEpoch + 1 : Nat) : Int))
    congr 1
  · simp [QntEnv.set, embedContext]
  · simp [QntEnv.set, embedContext]

/-- Trait 5 (`drainSignalEpoch`): `mutator_drain_epoch` simulates `executionContextProtocol`. -/
theorem mutator_drain_epoch_ast_simulates_protocol
    (base : QntEnv) (s s' : ContextBoundaryState)
    (hTr : executionContextProtocol.toEffectSystem.Transition s .drainSignalEpoch s') :
    ∃ env',
      evalNamedAction boundaryPositiveSpec "mutator_drain_epoch" (embedContext base false s) = some env' ∧
      env' "signal_epoch" = some (.int s'.signalEpoch) ∧
      env' "drained_epoch" = some (.int s'.drainedEpoch) ∧
      env' "unsafe_ops" = some (.int s'.unsafeOpsObserved) := by
  dsimp only [Gambit.PooContracts.SmpProtocol.toEffectSystem, LeanPoo.Proof.Protocol.toEffectSystem,
    executionContextProtocol] at hTr
  subst hTr
  have hEval :
      evalNamedAction boundaryPositiveSpec "mutator_drain_epoch" (embedContext base false s) =
        some (QntEnv.set (embedContext base false s) "drained_epoch" (.int s.signalEpoch)) := by
    simp [evalNamedAction, boundary_findAction_context_steps.2.1,
      evalAction, mutDrainAct, evalGuards, evalExpr, v, QntExpr.not,
      embedContext, QntEnv.set, applyUpdates, evalUnOp]
  exact ⟨_, hEval, by simp [QntEnv.set, embedContext], rfl, by simp [QntEnv.set, embedContext]⟩

/-- Trait 5 (`postForkChild` `.lockFreeReset`): `postfork_lockfree_reset` simulates `executionContextProtocol`. -/
theorem postfork_lockfree_reset_ast_simulates_protocol
    (base : QntEnv) (lockHeld : Bool) (s s' : ContextBoundaryState)
    (hTr : executionContextProtocol.toEffectSystem.Transition s
      (.perform .postForkChild .lockFreeReset) s') :
    ∃ env',
      evalNamedAction boundaryPositiveSpec "postfork_lockfree_reset" (embedContext base lockHeld s) = some env' ∧
      env' "parent_lock_held" = some (.bool false) ∧
      env' "signal_epoch" = some (.int s'.signalEpoch) ∧
      env' "unsafe_ops" = some (.int s'.unsafeOpsObserved) := by
  dsimp only [Gambit.PooContracts.SmpProtocol.toEffectSystem, LeanPoo.Proof.Protocol.toEffectSystem,
    executionContextProtocol] at hTr
  rcases hTr with rfl
  have hEval :
      evalNamedAction boundaryPositiveSpec "postfork_lockfree_reset" (embedContext base lockHeld s') =
        some (QntEnv.set (embedContext base lockHeld s') "parent_lock_held" (.bool false)) := by
    simp [evalNamedAction, boundary_findAction_context_steps.2.2,
      evalAction, postforkResetAct, evalGuards, evalExpr, QntExpr.bool,
      embedContext, applyUpdates]
  exact ⟨_, hEval, rfl, by simp [QntEnv.set, embedContext], by simp [QntEnv.set, embedContext]⟩

/-! ## 4. Trait 6: `ownerPartitionLayer` ↔ `ownerPartitionedProtocol Nat Nat` -/

/-- State embedding from `OwnerPartitionedState Nat Nat` (owners 1 & 2) into `QntEnv`. -/
def embedOwnerPartition (base : QntEnv) (s : OwnerPartitionedState Nat Nat) : QntEnv :=
  let e1 := QntEnv.set base "slot1" (.int (s.slot 1))
  let e2 := QntEnv.set e1 "slot2" (.int (s.slot 2))
  let e3 := QntEnv.set e2 "exp1" (.int (s.expected 1))
  QntEnv.set e3 "exp2" (.int (s.expected 2))

private def owner1WriteAct : QntAction :=
  { name := "owner1_write_step",
    guards := [(v "slot1").lt (.int 2)],
    updates :=
      [ ("slot1", (v "slot1").add (.int 1)),
        ("exp1", (v "exp1").add (.int 1)) ] }

private def owner2WriteAct : QntAction :=
  { name := "owner2_write_step",
    guards := [(v "slot2").lt (.int 2)],
    updates :=
      [ ("slot2", (v "slot2").add (.int 1)),
        ("exp2", (v "exp2").add (.int 1)) ] }

theorem boundary_findAction_owner_steps :
    findAction? boundaryPositiveSpec "owner1_write_step" = some owner1WriteAct ∧
    findAction? boundaryPositiveSpec "owner2_write_step" = some owner2WriteAct :=
  ⟨rfl, rfl⟩

/-- Trait 6 (`owner1_write_step`): simulates `ownerPartitionedProtocol Nat Nat` `.write 1 (s.slot 1 + 1)`
    while leaving owner 2's slot and expected value completely untouched. -/
theorem owner1_write_ast_simulates_protocol
    (base : QntEnv) (s s' : OwnerPartitionedState Nat Nat)
    (hInv : ownerPartitionedInv s)
    (hBound : s.slot 1 < 2)
    (hTr : (ownerPartitionedProtocol Nat Nat).toEffectSystem.Transition s (.write 1 (s.slot 1 + 1)) s') :
    ∃ env',
      evalNamedAction boundaryPositiveSpec "owner1_write_step" (embedOwnerPartition base s) = some env' ∧
      env' "slot1" = some (.int (s'.slot 1)) ∧
      env' "exp1" = some (.int (s'.expected 1)) ∧
      env' "slot2" = some (.int (s'.slot 2)) ∧
      env' "exp2" = some (.int (s'.expected 2)) := by
  dsimp only [Gambit.PooContracts.SmpProtocol.toEffectSystem, LeanPoo.Proof.Protocol.toEffectSystem,
    ownerPartitionedProtocol] at hTr
  subst hTr
  have hEq1 : s.slot 1 = s.expected 1 := hInv 1
  have hLt : (s.slot 1 : Int) < 2 := Int.ofNat_lt.mpr hBound
  have hEval :
      evalNamedAction boundaryPositiveSpec "owner1_write_step" (embedOwnerPartition base s) =
        some (QntEnv.set (QntEnv.set (embedOwnerPartition base s)
          "slot1" (.int ((s.slot 1 : Int) + 1)))
          "exp1" (.int ((s.expected 1 : Int) + 1))) := by
    simp [evalNamedAction, boundary_findAction_owner_steps.1,
      evalAction, owner1WriteAct, evalGuards, evalExpr, v, QntExpr.lt, QntExpr.add, QntExpr.int,
      embedOwnerPartition, QntEnv.set, hLt, applyUpdates, evalBinOp]
  refine ⟨_, hEval, ?_, ?_, ?_, ?_⟩
  · simp only [QntEnv.set, updateOwner]
    change some (QntVal.int ((s.slot 1 : Int) + 1)) = some (QntVal.int ((s.slot 1 + 1 : Nat) : Int))
    congr 1
  · simp only [QntEnv.set, updateOwner, ← hEq1]
    change some (QntVal.int ((s.slot 1 : Int) + 1)) = some (QntVal.int ((s.slot 1 + 1 : Nat) : Int))
    congr 1
  · simp [QntEnv.set, embedOwnerPartition, updateOwner]
  · simp [QntEnv.set, embedOwnerPartition, updateOwner]

/-- Trait 6 (`owner2_write_step`): simulates `ownerPartitionedProtocol Nat Nat` `.write 2 (s.slot 2 + 1)`
    while leaving owner 1's slot and expected value completely untouched. -/
theorem owner2_write_ast_simulates_protocol
    (base : QntEnv) (s s' : OwnerPartitionedState Nat Nat)
    (hInv : ownerPartitionedInv s)
    (hBound : s.slot 2 < 2)
    (hTr : (ownerPartitionedProtocol Nat Nat).toEffectSystem.Transition s (.write 2 (s.slot 2 + 1)) s') :
    ∃ env',
      evalNamedAction boundaryPositiveSpec "owner2_write_step" (embedOwnerPartition base s) = some env' ∧
      env' "slot2" = some (.int (s'.slot 2)) ∧
      env' "exp2" = some (.int (s'.expected 2)) ∧
      env' "slot1" = some (.int (s'.slot 1)) ∧
      env' "exp1" = some (.int (s'.expected 1)) := by
  dsimp only [Gambit.PooContracts.SmpProtocol.toEffectSystem, LeanPoo.Proof.Protocol.toEffectSystem,
    ownerPartitionedProtocol] at hTr
  subst hTr
  have hEq2 : s.slot 2 = s.expected 2 := hInv 2
  have hLt : (s.slot 2 : Int) < 2 := Int.ofNat_lt.mpr hBound
  have hEval :
      evalNamedAction boundaryPositiveSpec "owner2_write_step" (embedOwnerPartition base s) =
        some (QntEnv.set (QntEnv.set (embedOwnerPartition base s)
          "slot2" (.int ((s.slot 2 : Int) + 1)))
          "exp2" (.int ((s.expected 2 : Int) + 1))) := by
    simp [evalNamedAction, boundary_findAction_owner_steps.2,
      evalAction, owner2WriteAct, evalGuards, evalExpr, v, QntExpr.lt, QntExpr.add, QntExpr.int,
      embedOwnerPartition, QntEnv.set, hLt, applyUpdates, evalBinOp]
  refine ⟨_, hEval, ?_, ?_, ?_, ?_⟩
  · simp only [QntEnv.set, updateOwner]
    change some (QntVal.int ((s.slot 2 : Int) + 1)) = some (QntVal.int ((s.slot 2 + 1 : Nat) : Int))
    congr 1
  · simp only [QntEnv.set, updateOwner, ← hEq2]
    change some (QntVal.int ((s.slot 2 : Int) + 1)) = some (QntVal.int ((s.slot 2 + 1 : Nat) : Int))
    congr 1
  · simp [QntEnv.set, embedOwnerPartition, updateOwner]
  · simp [QntEnv.set, embedOwnerPartition, updateOwner]

end Gambit.Common.PooQuintTraitSimBridge
