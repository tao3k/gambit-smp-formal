import PooQuintTraits

/-!
  POO-Managed Split PR Tracks Domain Quint Specification (`GambitProductionQuint`):
  Evented SMP I/O Reactor, Persistent FD-Generation Custody, Blocking-FFI
  Park/Unpark, Full-Sync Wakeup, and Mature Atomic-Box Barrier.

  Migrates `evented_io_reactor_park_contracts` onto `LeanPoo.Quint` as a 3-layer
  C4-MOP prototype with automatic frame synthesis and 8 POO-derived negative
  mutants (verified exhaustively by TLC + Lean kernel `rfl`).
-/

namespace Gambit.Common.PooQuintModernIoReactor

open LeanPoo.Prototype
open LeanPoo.Object
open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open LeanPoo.Quint
open Gambit.Common.OwnershipAndPublication
open Gambit.Common.SafepointAndContextBoundary
open Gambit.Common.PooQuintTraits

@[inline] private def v (name : String) : QntExpr := .var name

inductive IoReactorSuite
  | eventedIoReactorPark
  deriving DecidableEq

instance : C4Dispatch IoReactorSuite where
  precedence
    | .eventedIoReactorPark =>
        ["srfi230_atomic_box_barrier", "stw_gc_full_sync", "reactor_fd_custody"]

/-! ## 1. `evented_io_reactor_park_contracts` (3 POO Layers + 8 Mutants) -/

def reactorFdCustodyLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_no_borrow_on_closed_or_reused",
            expr := ((v "borrowers").eq (.int 0)).or
              (((v "fd_state").ne (.str "CLOSED_KERNEL")).and
                ((v "borrowed_gen").eq (v "fd_gen"))) },
          { name := "inv_parked_valid_kernel_reg",
            expr := ((v "reactor").ne (.str "PARKED_KEVENT")).or
              ((v "kernel_registered").and ((v "reg_gen").eq (v "fd_gen"))) },
          { name := "inv_custody_no_bugs",
            expr := ((v "close_starvation_admit_bug").not).and
              (((v "heap_access_while_parked_bug").not).and
                ((v "lost_wakeup_bug").not)) } ],
      QntSpec.addActions
        [ { name := "safe_acquire_fd_and_park",
            guards :=
              [ (v "reactor").eq (.str "ACTIVE_SCHEME"),
                (v "fd_state").eq (.str "OPEN"),
                (v "full_sync_waiting").not,
                (v "borrowers").lt (.int 2) ],
            updates :=
              [ ("reactor", .str "PARKED_KEVENT"),
                ("borrowers", (v "borrowers").add (.int 1)),
                ("borrowed_gen", v "fd_gen"),
                ("kernel_registered", .bool true),
                ("reg_gen", v "fd_gen") ] },
          { name := "safe_peer_borrow_open_fd",
            guards := [(v "fd_state").eq (.str "OPEN"), (v "borrowers").lt (.int 2)],
            updates :=
              [ ("borrowers", (v "borrowers").add (.int 1)),
                ("borrowed_gen", v "fd_gen") ] },
          { name := "safe_peer_release_fd_borrow",
            guards :=
              [ (v "borrowers").gt
                  (QntExpr.ite ((v "reactor").eq (.str "PARKED_KEVENT")) (.int 1) (.int 0)) ],
            updates := [("borrowers", (v "borrowers").sub (.int 1))] },
          { name := "safe_peer_begin_close_fd",
            guards := [(v "fd_state").eq (.str "OPEN")],
            updates :=
              [ ("fd_state", .str "CLOSING_DRAIN"),
                ("wake_requested", .bool true),
                ("wake_pending_in_kernel", .bool true) ] },
          { name := "safe_reactor_wake_and_unpark",
            guards :=
              [ (v "reactor").eq (.str "PARKED_KEVENT"),
                (v "borrowers").ge (.int 1) ],
            updates :=
              [ ("reactor", .str "ACTIVE_SCHEME"),
                ("borrowers", (v "borrowers").sub (.int 1)),
                ("wake_pending_in_kernel", .bool false),
                ("reactor_epoch", v "gc_epoch") ] },
          { name := "safe_peer_complete_kernel_close",
            guards :=
              [ (v "fd_state").eq (.str "CLOSING_DRAIN"),
                (v "borrowers").eq (.int 0) ],
            updates :=
              [ ("fd_state", .str "CLOSED_KERNEL"),
                ("borrowed_gen", .int 0),
                ("kernel_registered", .bool false) ] },
          { name := "safe_os_reuse_fd_new_gen",
            guards :=
              [ (v "fd_state").eq (.str "CLOSED_KERNEL"),
                (v "fd_gen").lt (.int 3) ],
            updates :=
              [ ("fd_state", .str "OPEN"),
                ("fd_gen", (v "fd_gen").add (.int 1)),
                ("wake_requested", .bool false) ] } ],
      QntSpec.addVars
        [ { name := "reactor", ty := .str, init := .str "ACTIVE_SCHEME" },
          { name := "fd_state", ty := .str, init := .str "OPEN" },
          { name := "fd_gen", ty := .int, init := .int 1 },
          { name := "borrowers", ty := .int, init := .int 0 },
          { name := "borrowed_gen", ty := .int, init := .int 0 },
          { name := "wake_requested", ty := .bool, init := .bool false },
          { name := "wake_pending_in_kernel", ty := .bool, init := .bool false },
          { name := "kernel_registered", ty := .bool, init := .bool false },
          { name := "reg_gen", ty := .int, init := .int 0 },
          { name := "close_starvation_admit_bug", ty := .bool, init := .bool false },
          { name := "heap_access_while_parked_bug", ty := .bool, init := .bool false },
          { name := "lost_wakeup_bug", ty := .bool, init := .bool false } ] ]

def stwGcFullSyncLayer : QntSpec.Mixin :=
  let barrierOk := ((v "mature_atomic_box_has_young").not).or (v "atomic_box_card_marked")
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_active_epoch_consistent",
            expr := ((v "reactor").ne (.str "ACTIVE_SCHEME")).or
              ((v "reactor_epoch").eq (v "gc_epoch")) },
          { name := "inv_full_sync_always_wakes_parked",
            expr := (((v "full_sync_waiting").and
              ((v "reactor").eq (.str "PARKED_KEVENT"))).not).or
              (v "wake_pending_in_kernel") } ],
      QntSpec.addActions
        [ { name := "safe_peer_run_stw_gc_while_parked",
            guards :=
              [ (v "reactor").eq (.str "PARKED_KEVENT"),
                (v "gc_count_while_parked").lt (.int 2) ],
            updates :=
              [ ("gc_epoch", (v "gc_epoch").add (.int 1)),
                ("gc_count_while_parked", (v "gc_count_while_parked").add (.int 1)),
                ("atomic_box_missed_barrier_bug",
                  (v "atomic_box_missed_barrier_bug").or barrierOk.not),
                ("mature_atomic_box_has_young", .bool false),
                ("atomic_box_card_marked", .bool false) ] },
          { name := "safe_full_sync_request_and_wake",
            guards :=
              [ (v "full_sync_waiting").not,
                (v "reactor").eq (.str "PARKED_KEVENT") ],
            updates :=
              [ ("full_sync_waiting", .bool true),
                ("wake_requested", .bool true),
                ("wake_pending_in_kernel", .bool true) ] },
          { name := "safe_full_sync_complete",
            guards :=
              [ v "full_sync_waiting",
                (v "reactor").eq (.str "ACTIVE_SCHEME") ],
            updates := [("full_sync_waiting", .bool false)] },
          { name := "stutter", guards := [], updates := [] } ],
      QntSpec.addVars
        [ { name := "reactor_epoch", ty := .int, init := .int 1 },
          { name := "gc_epoch", ty := .int, init := .int 1 },
          { name := "gc_count_while_parked", ty := .int, init := .int 0 },
          { name := "full_sync_waiting", ty := .bool, init := .bool false } ] ]

def srfi230AtomicBoxBarrierLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_atomic_box_barrier_clean",
            expr := (v "atomic_box_missed_barrier_bug").not } ],
      QntSpec.addActions
        [ { name := "safe_srfi230_atomic_box_set_young",
            guards := [(v "mature_atomic_box_has_young").not],
            updates :=
              [ ("mature_atomic_box_has_young", .bool true),
                ("atomic_box_card_marked", .bool true) ] } ],
      QntSpec.addVars
        [ { name := "mature_atomic_box_has_young", ty := .bool, init := .bool false },
          { name := "atomic_box_card_marked", ty := .bool, init := .bool false },
          { name := "atomic_box_missed_barrier_bug", ty := .bool, init := .bool false } ] ]

private def ioReactorRegistry : List (String × QntSpec.Mixin) :=
  [ ("reactor_fd_custody", reactorFdCustodyLayer),
    ("stw_gc_full_sync", stwGcFullSyncLayer),
    ("srfi230_atomic_box_barrier", srfi230AtomicBoxBarrierLayer) ]

def eventedIoReactorSpec : QntSpec :=
  composeSpecByC4 ioReactorRegistry IoReactorSuite.eventedIoReactorPark
    (QntSpec.empty "evented_io_reactor_park_contracts")

/-! ## 2. Eight Surgical POO-Derived Red-Team Mutants -/

def negIorCloseWithoutDrain : QntSpec :=
  QntSpec.deriveMutant eventedIoReactorSpec "neg_ior_close_without_drain"
    [QntSpec.dropActionGuard "safe_peer_complete_kernel_close" 1]

def negIorAdmitDuringClosing : QntSpec :=
  QntSpec.deriveMutant eventedIoReactorSpec "neg_ior_admit_during_closing"
    [ QntSpec.overrideAction "safe_peer_borrow_open_fd" fun a =>
        { a with
          guards :=
            [ ((v "fd_state").eq (.str "OPEN")).or ((v "fd_state").eq (.str "CLOSING_DRAIN")),
              (v "borrowers").lt (.int 2) ],
          updates := a.updates ++
            [ ("close_starvation_admit_bug",
                (v "close_starvation_admit_bug").or ((v "fd_state").eq (.str "CLOSING_DRAIN"))) ] } ]

def negIorHeapAccessWhileParked : QntSpec :=
  QntSpec.deriveMutant eventedIoReactorSpec "neg_ior_heap_access_while_parked"
    [ QntSpec.injectAction
        { name := "buggy_touch_heap_while_parked",
          guards := [(v "reactor").eq (.str "PARKED_KEVENT")],
          updates := [("heap_access_while_parked_bug", .bool true)] } ]

def negIorUnparkWithoutEpochReload : QntSpec :=
  QntSpec.deriveMutant eventedIoReactorSpec "neg_ior_unpark_without_epoch_reload"
    [ QntSpec.replaceActionUpdate "safe_reactor_wake_and_unpark" "reactor_epoch"
        (v "reactor_epoch") ]

def negIorCloseWithoutWakeup : QntSpec :=
  QntSpec.deriveMutant eventedIoReactorSpec "neg_ior_close_without_wakeup"
    [ QntSpec.overrideAction "safe_peer_begin_close_fd" fun a =>
        { a with updates :=
            [ ("fd_state", .str "CLOSING_DRAIN"),
              ("wake_requested", .bool true),
              ("wake_pending_in_kernel", .bool false),
              ("lost_wakeup_bug",
                (v "lost_wakeup_bug").or ((v "reactor").eq (.str "PARKED_KEVENT"))) ] } ]

def negIorAtomicBoxMissingBarrier : QntSpec :=
  QntSpec.deriveMutant eventedIoReactorSpec "neg_ior_atomic_box_missing_barrier"
    [ QntSpec.replaceActionUpdate "safe_srfi230_atomic_box_set_young"
        "atomic_box_card_marked" (.bool false) ]

def negIorStaleKernelInterestOnReuse : QntSpec :=
  QntSpec.deriveMutant eventedIoReactorSpec "neg_ior_stale_kernel_interest_on_reuse"
    [ QntSpec.overrideAction "safe_acquire_fd_and_park" fun a =>
        { a with updates :=
            [ ("reactor", .str "PARKED_KEVENT"),
              ("borrowers", (v "borrowers").add (.int 1)),
              ("borrowed_gen", v "fd_gen") ] } ]

def negIorFullSyncWithoutWakeup : QntSpec :=
  QntSpec.deriveMutant eventedIoReactorSpec "neg_ior_full_sync_without_wakeup"
    [ QntSpec.replaceActionUpdate "safe_full_sync_request_and_wake"
        "wake_pending_in_kernel" (v "wake_pending_in_kernel") ]

def eventedIoReactorProjection :
    BoundedQuintProjection SafepointLockState SafepointLockEffect where
  protocol := safepointLockProtocol
  positiveSpec := eventedIoReactorSpec
  mutants :=
    [ negIorCloseWithoutDrain,
      negIorAdmitDuringClosing,
      negIorHeapAccessWhileParked,
      negIorUnparkWithoutEpochReload,
      negIorCloseWithoutWakeup,
      negIorAtomicBoxMissingBarrier,
      negIorStaleKernelInterestOnReuse,
      negIorFullSyncWithoutWakeup ]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintModernIoReactor.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Evented SMP I/O Reactor + Persistent FD-Generation Custody + Blocking-FFI Park/Unpark\n" ++
    "// + Full-Sync Wakeup + Mature Atomic-Box Barrier (8 POO-derived mutants, zero `sed`)."

/-! ## 3. Kernel-Checked Frame Coverage & Mutant Oracle-Preservation Proofs -/

theorem io_reactor_frames_sound :
    ∀ act ∈ eventedIoReactorSpec.actions, ∀ s,
      s ∈ eventedIoReactorSpec.frameVars act → s ∉ act.updatedVars :=
  fun act _ s hv => frameVars_disjoint_updates eventedIoReactorSpec act s hv

theorem io_reactor_mutants_preserve_oracles :
    negIorCloseWithoutDrain.invariants = eventedIoReactorSpec.invariants ∧
    negIorAdmitDuringClosing.invariants = eventedIoReactorSpec.invariants ∧
    negIorHeapAccessWhileParked.invariants = eventedIoReactorSpec.invariants ∧
    negIorUnparkWithoutEpochReload.invariants = eventedIoReactorSpec.invariants ∧
    negIorCloseWithoutWakeup.invariants = eventedIoReactorSpec.invariants ∧
    negIorAtomicBoxMissingBarrier.invariants = eventedIoReactorSpec.invariants ∧
    negIorStaleKernelInterestOnReuse.invariants = eventedIoReactorSpec.invariants ∧
    negIorFullSyncWithoutWakeup.invariants = eventedIoReactorSpec.invariants := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (QntSpec.deriveMutant_preserves_oracle eventedIoReactorSpec _ _
      (by simp [QntSpec.dropActionGuard_oraclePreserving])).2
  · exact (QntSpec.deriveMutant_preserves_oracle eventedIoReactorSpec _ _
      (by simp [QntSpec.overrideAction_oraclePreserving])).2
  · exact (QntSpec.deriveMutant_preserves_oracle eventedIoReactorSpec _ _
      (by simp [QntSpec.injectAction_oraclePreserving])).2
  · exact (QntSpec.deriveMutant_preserves_oracle eventedIoReactorSpec _ _
      (by simp [QntSpec.replaceActionUpdate_oraclePreserving])).2
  · exact (QntSpec.deriveMutant_preserves_oracle eventedIoReactorSpec _ _
      (by simp [QntSpec.overrideAction_oraclePreserving])).2
  · exact (QntSpec.deriveMutant_preserves_oracle eventedIoReactorSpec _ _
      (by simp [QntSpec.replaceActionUpdate_oraclePreserving])).2
  · exact (QntSpec.deriveMutant_preserves_oracle eventedIoReactorSpec _ _
      (by simp [QntSpec.overrideAction_oraclePreserving])).2
  · exact (QntSpec.deriveMutant_preserves_oracle eventedIoReactorSpec _ _
      (by simp [QntSpec.replaceActionUpdate_oraclePreserving])).2

end Gambit.Common.PooQuintModernIoReactor
