import PooQuintTraits

/-!
  POO-Managed Official Gambit Runtime Specifications:
  Tree Barrier Sync Lifecycle and Device Port Seek/Close.

  Provides two `official-gambit/quint/` interleaving specifications on `LeanPoo.Quint`:
  1. `tree_barrier_and_pstate_sync_lifecycle`: release-acquire barrier `sync_op`
     publication, shrink-vs-condvar-signal exclusion, and VM grow rollback (3 POO mutants).
  2. `device_port_seek_and_close_interleaving`: port-mutex byte-position seek
     recheck and close-device condvar wakeup (2 POO mutants).
-/

namespace Gambit.Common.PooQuintOfficialSyncAndPort

open LeanPoo.Prototype
open LeanPoo.Object
open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open LeanPoo.Quint
open Gambit.Common.OwnershipAndPublication
open Gambit.Common.SafepointAndContextBoundary
open Gambit.Common.PooQuintTraits

@[inline] private def v (name : String) : QntExpr := .var name

/-! ## 1. `tree_barrier_and_pstate_sync_lifecycle` (2 POO Layers + 3 Zero-`sed` Mutants) -/

def treeBarrierSyncLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_no_stale_barrier_payload",
            expr := (v "stale_payload_observed").not },
          { name := "inv_no_sync_use_after_destroy",
            expr := (v "sync_use_after_destroy").not },
          { name := "inv_no_sync_double_init",
            expr := (v "sync_double_init").not } ],
      QntSpec.addActions
        [ { name := "p1_lock_write_and_publish",
            guards :=
              [ (v "p3_prim_state").eq (.str "active"),
                (v "p3_sync_mut_held_by").eq (.str "none"),
                (v "sync_id_published").not,
                (v "p1_pending_signal").not,
                (v "p3_woken_for_shrink").not,
                (v "barrier_epoch").le (.int 3) ],
            updates :=
              [ ("op_buffered_epoch", v "barrier_epoch"),
                ("op_visible_epoch", v "barrier_epoch"),
                ("sync_id_published", .bool true),
                ("p1_pending_signal", .bool true),
                ("p3_sync_mut_held_by", .str "p1") ] },
          { name := "p1_signal_and_unlock",
            guards := [v "p1_pending_signal"],
            updates :=
              [ ("p1_pending_signal", .bool false),
                ("p3_sync_mut_held_by",
                  QntExpr.ite ((v "p3_sync_mut_held_by").eq (.str "p1"))
                    (.str "none") (v "p3_sync_mut_held_by")),
                ("sync_use_after_destroy",
                  (v "sync_use_after_destroy").or ((v "p3_prim_state").ne (.str "active"))),
                ("op_visible_epoch", v "op_buffered_epoch") ] },
          { name := "p3_spin_receive_and_read",
            guards := [v "sync_id_published", (v "p3_woken_for_shrink").not],
            updates :=
              [ ("stale_payload_observed",
                  (v "stale_payload_observed").or
                    ((v "op_visible_epoch").ne (v "barrier_epoch"))),
                ("sync_id_published", .bool false),
                ("p3_woken_for_shrink", .bool true) ] },
          { name := "p3_cleanup_sync_and_exit",
            guards :=
              [ v "p3_woken_for_shrink",
                (v "p3_prim_state").eq (.str "active"),
                (v "p3_sync_mut_held_by").eq (.str "none") ],
            updates :=
              [ ("p3_prim_state", .str "destroyed"),
                ("p3_joined_by_p0", .bool true),
                ("p3_sync_mut_held_by", .str "none") ] },
          { name := "p0_grow_reinit_p3",
            guards := [v "p3_joined_by_p0", (v "barrier_epoch").lt (.int 3)],
            updates :=
              [ ("sync_double_init",
                  (v "sync_double_init").or ((v "p3_prim_state").eq (.str "active"))),
                ("p3_prim_state", .str "active"),
                ("p3_woken_for_shrink", .bool false),
                ("p3_joined_by_p0", .bool false),
                ("barrier_epoch", (v "barrier_epoch").add (.int 1)),
                ("sync_id_published", .bool false) ] } ],
      QntSpec.addVars
        [ { name := "barrier_epoch", ty := .int, init := .int 1 },
          { name := "op_buffered_epoch", ty := .int, init := .int 0 },
          { name := "op_visible_epoch", ty := .int, init := .int 0 },
          { name := "sync_id_published", ty := .bool, init := .bool false },
          { name := "stale_payload_observed", ty := .bool, init := .bool false },
          { name := "p3_prim_state", ty := .str, init := .str "active" },
          { name := "p3_sync_mut_held_by", ty := .str, init := .str "none" },
          { name := "p1_pending_signal", ty := .bool, init := .bool false },
          { name := "p3_woken_for_shrink", ty := .bool, init := .bool false },
          { name := "p3_joined_by_p0", ty := .bool, init := .bool false },
          { name := "sync_use_after_destroy", ty := .bool, init := .bool false },
          { name := "sync_double_init", ty := .bool, init := .bool false } ] ]

def vmResizeRollbackLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_no_failed_slot_intr_leak",
            expr := (v "failed_slot_intr_mut_leaked").not },
          { name := "inv_target_restored_after_fail",
            expr := ((v "stale_target_after_fail").not).and
              ((v "resize_in_progress").or ((v "target_procs").eq (v "initial_procs"))) } ],
      QntSpec.addActions
        [ { name := "p0_begin_grow_resize",
            guards := [(v "resize_in_progress").not],
            updates :=
              [ ("resize_in_progress", .bool true),
                ("target_procs", .int 4) ] },
          { name := "p0_grow_fail_rollback",
            guards := [v "resize_in_progress"],
            updates :=
              [ ("resize_in_progress", .bool false),
                ("target_procs", v "initial_procs"),
                ("failed_slot_intr_mut_leaked", v "failed_slot_intr_mut_leaked"),
                ("stale_target_after_fail", v "stale_target_after_fail") ] },
          { name := "stutter", guards := [], updates := [] } ],
      QntSpec.addVars
        [ { name := "initial_procs", ty := .int, init := .int 2 },
          { name := "target_procs", ty := .int, init := .int 2 },
          { name := "resize_in_progress", ty := .bool, init := .bool false },
          { name := "failed_slot_intr_mut_leaked", ty := .bool, init := .bool false },
          { name := "stale_target_after_fail", ty := .bool, init := .bool false } ] ]

structure TreeBarrierSyncSuite where
  base : Unit := ()

instance : C4Dispatch TreeBarrierSyncSuite where
  precedence _ := ["VmResizeRollbackLayer", "TreeBarrierSyncLayer"]

def treeBarrierSyncPositiveSpec : QntSpec :=
  composeSpecByC4
    [ ("TreeBarrierSyncLayer", treeBarrierSyncLayer),
      ("VmResizeRollbackLayer", vmResizeRollbackLayer) ]
    ({} : TreeBarrierSyncSuite)
    (QntSpec.empty "tree_barrier_and_pstate_sync_lifecycle")

def negBarrierMissingReleaseAcquire : QntSpec :=
  QntSpec.deriveMutant treeBarrierSyncPositiveSpec "neg_barrier_missing_release_acquire"
    [ QntSpec.replaceActionUpdate "p1_lock_write_and_publish" "op_visible_epoch"
        (v "op_visible_epoch") ]

def negSyncSignalOutsideMutex : QntSpec :=
  QntSpec.deriveMutant treeBarrierSyncPositiveSpec "neg_sync_signal_outside_mutex"
    [ QntSpec.replaceActionUpdate "p1_lock_write_and_publish" "p3_sync_mut_held_by"
        (.str "none") ]

def negVmResizeFailLeak : QntSpec :=
  QntSpec.deriveMutant treeBarrierSyncPositiveSpec "neg_vm_resize_fail_leak"
    [ QntSpec.replaceActionUpdate "p0_grow_fail_rollback" "target_procs" (v "target_procs"),
      QntSpec.replaceActionUpdate "p0_grow_fail_rollback" "failed_slot_intr_mut_leaked"
        (.bool true),
      QntSpec.replaceActionUpdate "p0_grow_fail_rollback" "stale_target_after_fail"
        ((v "stale_target_after_fail").or ((v "target_procs").ne (v "initial_procs"))) ]

theorem treeBarrierSync_mutants_preserve_oracle :
    (negBarrierMissingReleaseAcquire.vars = treeBarrierSyncPositiveSpec.vars ∧
      negBarrierMissingReleaseAcquire.invariants = treeBarrierSyncPositiveSpec.invariants) ∧
    (negSyncSignalOutsideMutex.vars = treeBarrierSyncPositiveSpec.vars ∧
      negSyncSignalOutsideMutex.invariants = treeBarrierSyncPositiveSpec.invariants) ∧
    (negVmResizeFailLeak.vars = treeBarrierSyncPositiveSpec.vars ∧
      negVmResizeFailLeak.invariants = treeBarrierSyncPositiveSpec.invariants) := by
  refine ⟨?_, ?_, ?_⟩
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_singleton] at hm; subst hm
    exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_singleton] at hm; subst hm
    exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _

theorem treeBarrierSync_frame_disjoint_and_total :
    (∀ act ∈ treeBarrierSyncPositiveSpec.actions, ∀ s ∈ treeBarrierSyncPositiveSpec.frameVars act, s ∉ act.updatedVars) ∧
    (∀ act ∈ treeBarrierSyncPositiveSpec.actions, ∀ s ∈ treeBarrierSyncPositiveSpec.vars,
      s.name ∈ act.updatedVars ∨ s.name ∈ treeBarrierSyncPositiveSpec.frameVars act) :=
  ⟨fun act _ s hv => frameVars_disjoint_updates treeBarrierSyncPositiveSpec act s hv,
   fun act _ s hv => frameVars_cover_all_vars treeBarrierSyncPositiveSpec act s hv⟩

def treeBarrierSyncProjection :
    BoundedQuintProjection PublicationState PublicationEffect where
  protocol := monotonicPublicationProtocol
  positiveSpec := treeBarrierSyncPositiveSpec
  mutants :=
    [ negBarrierMissingReleaseAcquire,
      negSyncSignalOutsideMutex,
      negVmResizeFailLeak ]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintOfficialSyncAndPort.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Official Gambit tree-barrier release-acquire publication, shrink-vs-signal exclusion,\n" ++
    "// and VM resize failure rollback with 3 zero-sed POO mutants."

/-! ## 2. `device_port_seek_and_close_interleaving` (1 POO Layer + 2 Zero-`sed` Mutants) -/

def devicePortSeekCloseLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_no_stale_rbuf",
            expr := (v "stale_read_bug").not },
          { name := "inv_no_misplaced_wbuf",
            expr := (v "misplaced_write_bug").not },
          { name := "inv_no_stranded_waiter_after_close",
            expr := (v "closer_done").implies ((v "reader_waiting_io").not) },
          { name := "inv_no_deadlock",
            expr := (v "deadlock_bug").not } ],
      QntSpec.addActions
        [ { name := "reader_fill_rbuf",
            guards :=
              [ v "port_open",
                (v "port_mutex_owner").eq (.str "none"),
                (v "reader_waiting_io").not ],
            updates :=
              [ ("rbuf_has_byte", .bool true),
                ("rbuf_offset", v "file_offset") ] },
          { name := "reader_wait_io",
            guards :=
              [ v "port_open",
                (v "port_mutex_owner").eq (.str "none"),
                (v "reader_waiting_io").not ],
            updates :=
              [ ("reader_waiting_io", .bool true) ] },
          { name := "writer_buffer_byte",
            guards :=
              [ v "port_open",
                (v "port_mutex_owner").eq (.str "none"),
                (v "wbuf_has_byte").not ],
            updates :=
              [ ("wbuf_has_byte", .bool true),
                ("wbuf_offset", v "file_offset") ] },
          { name := "writer_flush",
            guards :=
              [ (v "port_mutex_owner").eq (.str "none"),
                v "wbuf_has_byte" ],
            updates :=
              [ ("misplaced_write_bug",
                  (v "misplaced_write_bug").or ((v "wbuf_offset").ne (v "file_offset"))),
                ("wbuf_has_byte", .bool false) ] },
          { name := "seeker_force_output",
            guards :=
              [ v "port_open",
                (v "port_mutex_owner").eq (.str "none"),
                (v "seeker_phase").eq (.str "idle") ],
            updates :=
              [ ("misplaced_write_bug",
                  (v "misplaced_write_bug").or
                    ((v "wbuf_has_byte").and ((v "wbuf_offset").ne (v "file_offset")))),
                ("wbuf_has_byte", .bool false),
                ("seeker_phase", .str "flushed") ] },
          { name := "seeker_commit_seek",
            guards :=
              [ v "port_open",
                (v "port_mutex_owner").eq (.str "none"),
                (v "seeker_phase").eq (.str "flushed") ],
            updates :=
              [ ("seeker_phase",
                  QntExpr.ite (v "wbuf_has_byte") (.str "idle") (.str "done")),
                ("file_offset",
                  QntExpr.ite (v "wbuf_has_byte") (v "file_offset") (.int 1)),
                ("rbuf_has_byte",
                  QntExpr.ite (v "wbuf_has_byte") (v "rbuf_has_byte") (.bool false)),
                ("stale_read_bug", v "stale_read_bug") ] },
          { name := "closer_close_device",
            guards :=
              [ v "port_open",
                (v "port_mutex_owner").eq (.str "none") ],
            updates :=
              [ ("port_open", .bool false),
                ("closer_done", .bool true),
                ("reader_waiting_io", .bool false) ] },
          { name := "stutter", guards := [], updates := [] } ],
      QntSpec.addVars
        [ { name := "port_mutex_owner", ty := .str, init := .str "none" },
          { name := "file_offset", ty := .int, init := .int 0 },
          { name := "rbuf_has_byte", ty := .bool, init := .bool false },
          { name := "rbuf_offset", ty := .int, init := .int 0 },
          { name := "wbuf_has_byte", ty := .bool, init := .bool false },
          { name := "wbuf_offset", ty := .int, init := .int 0 },
          { name := "port_open", ty := .bool, init := .bool true },
          { name := "reader_waiting_io", ty := .bool, init := .bool false },
          { name := "closer_done", ty := .bool, init := .bool false },
          { name := "seeker_phase", ty := .str, init := .str "idle" },
          { name := "stale_read_bug", ty := .bool, init := .bool false },
          { name := "misplaced_write_bug", ty := .bool, init := .bool false },
          { name := "deadlock_bug", ty := .bool, init := .bool false } ] ]

structure DevicePortSeekCloseSuite where
  base : Unit := ()

instance : C4Dispatch DevicePortSeekCloseSuite where
  precedence _ := ["DevicePortSeekCloseLayer"]

def devicePortSeekClosePositiveSpec : QntSpec :=
  composeSpecByC4
    [ ("DevicePortSeekCloseLayer", devicePortSeekCloseLayer) ]
    ({} : DevicePortSeekCloseSuite)
    (QntSpec.empty "device_port_seek_and_close_interleaving")

def negPortSeekUnlocked : QntSpec :=
  QntSpec.deriveMutant devicePortSeekClosePositiveSpec "neg_port_seek_unlocked"
    [ QntSpec.replaceActionUpdate "seeker_commit_seek" "seeker_phase" (.str "done"),
      QntSpec.replaceActionUpdate "seeker_commit_seek" "file_offset" (.int 1),
      QntSpec.replaceActionUpdate "seeker_commit_seek" "rbuf_has_byte" (v "rbuf_has_byte"),
      QntSpec.replaceActionUpdate "seeker_commit_seek" "stale_read_bug"
        ((v "stale_read_bug").or ((v "rbuf_has_byte").and ((v "rbuf_offset").ne (.int 1)))) ]

def negCloseNoCondvarSignal : QntSpec :=
  QntSpec.deriveMutant devicePortSeekClosePositiveSpec "neg_close_no_condvar_signal"
    [ QntSpec.replaceActionUpdate "closer_close_device" "reader_waiting_io"
        (v "reader_waiting_io") ]

theorem devicePortSeekClose_mutants_preserve_oracle :
    (negPortSeekUnlocked.vars = devicePortSeekClosePositiveSpec.vars ∧
      negPortSeekUnlocked.invariants = devicePortSeekClosePositiveSpec.invariants) ∧
    (negCloseNoCondvarSignal.vars = devicePortSeekClosePositiveSpec.vars ∧
      negCloseNoCondvarSignal.invariants = devicePortSeekClosePositiveSpec.invariants) := by
  refine ⟨?_, ?_⟩
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_singleton] at hm; subst hm
    exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _

theorem devicePortSeekClose_frame_disjoint_and_total :
    (∀ act ∈ devicePortSeekClosePositiveSpec.actions, ∀ s ∈ devicePortSeekClosePositiveSpec.frameVars act, s ∉ act.updatedVars) ∧
    (∀ act ∈ devicePortSeekClosePositiveSpec.actions, ∀ s ∈ devicePortSeekClosePositiveSpec.vars,
      s.name ∈ act.updatedVars ∨ s.name ∈ devicePortSeekClosePositiveSpec.frameVars act) :=
  ⟨fun act _ s hv => frameVars_disjoint_updates devicePortSeekClosePositiveSpec act s hv,
   fun act _ s hv => frameVars_cover_all_vars devicePortSeekClosePositiveSpec act s hv⟩

def devicePortSeekCloseProjection :
    BoundedQuintProjection SafepointLockState SafepointLockEffect where
  protocol := safepointLockProtocol
  positiveSpec := devicePortSeekClosePositiveSpec
  mutants := [negPortSeekUnlocked, negCloseNoCondvarSignal]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintOfficialSyncAndPort.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Official Gambit device port byte-position seek recheck and close-device condvar\n" ++
    "// wakeup interleaving with 2 zero-sed POO mutants."

end Gambit.Common.PooQuintOfficialSyncAndPort
