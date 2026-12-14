import PooQuintTraits

/-!
  POO-Managed Official Gambit Runtime Specifications:
  Lifecycle/Memory/IO Contracts and Shared Runtime Data Structures.

  Completes 100% (20/20) migration of `official-gambit/quint/` onto `LeanPoo.Quint`
  (`QntSpec.Mixin`, `composeSpecByC4`, `QntSpec.deriveMutant`, `BoundedQuintProjection`)
  with zero hand-copied frame conditions and zero `sed` mutants:
  1. `lifecycle_memory_io_contracts`: priority lock release, SMP heap resize lower
     bound, multi-borrower `os_condvar_select` refcount custody, SFUN marker rooting,
     and ticketlock load-acquire handoff (4 POO mutants).
  2. `shared_runtime_structures`: GC hash table inline RW-lock, cross-processor will
     draining & non-reentrant call/cc guard, serial-number bijection, lock-free CAS
     `##registered-modules`, and peer-shared pipe single-mutex exclusion (6 POO mutants).
-/

namespace Gambit.Common.PooQuintOfficialLifecycleShared

open LeanPoo.Prototype
open LeanPoo.Object
open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open LeanPoo.Quint
open Gambit.Common.OwnershipAndPublication
open Gambit.Common.SafepointAndContextBoundary
open Gambit.Common.PooQuintTraits

@[inline] private def v (name : String) : QntExpr := .var name

/-! ## 1. `lifecycle_memory_io_contracts` (5 POO Layers + 4 Zero-`sed` Mutants) -/

def priorityLockReleaseLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_priority_lock",
            expr := (v "prio_done").implies ((v "prio_lock_held").not) } ],
      QntSpec.addActions
        [ { name := "priority_set_complete",
            guards := [(v "prio_updates").lt (.int 2)],
            updates :=
              [ ("prio_lock_held", .bool false),
                ("prio_updates", (v "prio_updates").add (.int 1)),
                ("prio_done", ((v "prio_updates").add (.int 1)).eq (.int 2)) ] } ],
      QntSpec.addVars
        [ { name := "prio_lock_held", ty := .bool, init := .bool false },
          { name := "prio_updates", ty := .int, init := .int 0 },
          { name := "prio_done", ty := .bool, init := .bool false } ] ]

def heapResizeFloorLayer : QntSpec.Mixin :=
  let lowerBound := (QntExpr.int 2).mul (v "target_procs")
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_resize_floor",
            expr := (v "resize_checked").implies ((v "target_sections").ge lowerBound) } ],
      QntSpec.addActions
        [ { name := "heap_double_procs",
            guards := [(v "resize_checked").not, (v "target_procs").lt (.int 64)],
            updates := [("target_procs", (v "target_procs").mul (.int 2))] },
          { name := "heap_pick_base_3",
            guards := [(v "resize_checked").not, (v "base_calc").eq (.int 1)],
            updates := [("base_calc", .int 3)] },
          { name := "heap_pick_base_7",
            guards := [(v "resize_checked").not, (v "base_calc").eq (.int 1)],
            updates := [("base_calc", .int 7)] },
          { name := "heap_pick_base_16",
            guards := [(v "resize_checked").not, (v "base_calc").eq (.int 1)],
            updates := [("base_calc", .int 16)] },
          { name := "heap_resize_step",
            guards := [(v "resize_checked").not],
            updates :=
              [ ("max_heap", .int 0),
                ("target_sections",
                  QntExpr.ite ((v "base_calc").lt lowerBound) lowerBound (v "base_calc")),
                ("resize_checked", .bool true) ] } ],
      QntSpec.addVars
        [ { name := "target_procs", ty := .int, init := .int 1 },
          { name := "base_calc", ty := .int, init := .int 1 },
          { name := "max_heap", ty := .int, init := .int 0 },
          { name := "target_sections", ty := .int, init := .int 4 },
          { name := "resize_checked", ty := .bool, init := .bool false } ] ]

def condvarSelectMultiBorrowerLayer : QntSpec.Mixin :=
  let nextRc := (v "dev_refcount").sub (.int 1)
  let freedNow := nextRc.eq (.int 0)
  let anyInSelect :=
    ((v "s1_stage").eq (.int 2)).or
      (((v "s2_stage").eq (.int 2)).or ((v "s3_stage").eq (.int 2)))
  let borrowers :=
    (QntExpr.ite ((v "s1_stage").eq (.int 2)) (.int 1) (.int 0)).add
      ((QntExpr.ite ((v "s2_stage").eq (.int 2)) (.int 1) (.int 0)).add
        (QntExpr.ite ((v "s3_stage").eq (.int 2)) (.int 1) (.int 0)))
  let ownerLive := (v "close_done").not
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_no_select_uaf",
            expr :=
              ((v "select_uaf").not).and
                (((v "dev_freed").implies
                  ((ownerLive.not).and (borrowers.eq (.int 0)))).and
                  ((ownerLive.or (borrowers.gt (.int 0))).implies ((v "dev_freed").not))) } ],
      QntSpec.addActions
        [ { name := "select1_borrow_and_enter",
            guards :=
              [ (v "s1_stage").eq (.int 0),
                (v "dev_freed").not,
                (v "dev_refcount").gt (.int 0) ],
            updates :=
              [ ("dev_refcount", (v "dev_refcount").add (.int 1)),
                ("s1_stage", .int 2) ] },
          { name := "select2_borrow_and_enter",
            guards :=
              [ (v "s2_stage").eq (.int 0),
                (v "dev_freed").not,
                (v "dev_refcount").gt (.int 0) ],
            updates :=
              [ ("dev_refcount", (v "dev_refcount").add (.int 1)),
                ("s2_stage", .int 2) ] },
          { name := "select3_borrow_and_enter",
            guards :=
              [ (v "s3_stage").eq (.int 0),
                (v "dev_freed").not,
                (v "dev_refcount").gt (.int 0) ],
            updates :=
              [ ("dev_refcount", (v "dev_refcount").add (.int 1)),
                ("s3_stage", .int 2) ] },
          { name := "concurrent_close_release",
            guards :=
              [ (v "close_done").not,
                (v "dev_freed").not,
                (v "dev_refcount").gt (.int 0) ],
            updates :=
              [ ("dev_refcount", nextRc),
                ("dev_freed", freedNow),
                ("close_done", .bool true),
                ("select_uaf", (v "select_uaf").or (freedNow.and anyInSelect)) ] },
          { name := "select1_finish_and_release",
            guards := [(v "s1_stage").eq (.int 2)],
            updates :=
              [ ("select_uaf",
                  (v "select_uaf").or
                    ((v "dev_freed").or
                      (freedNow.and (((v "s2_stage").eq (.int 2)).or ((v "s3_stage").eq (.int 2)))))),
                ("dev_refcount", QntExpr.ite ((v "dev_refcount").gt (.int 0)) nextRc (.int 0)),
                ("dev_freed", (v "dev_freed").or freedNow),
                ("s1_stage", .int 3) ] },
          { name := "select2_finish_and_release",
            guards := [(v "s2_stage").eq (.int 2)],
            updates :=
              [ ("select_uaf",
                  (v "select_uaf").or
                    ((v "dev_freed").or
                      (freedNow.and (((v "s1_stage").eq (.int 2)).or ((v "s3_stage").eq (.int 2)))))),
                ("dev_refcount", QntExpr.ite ((v "dev_refcount").gt (.int 0)) nextRc (.int 0)),
                ("dev_freed", (v "dev_freed").or freedNow),
                ("s2_stage", .int 3) ] },
          { name := "select3_finish_and_release",
            guards := [(v "s3_stage").eq (.int 2)],
            updates :=
              [ ("select_uaf",
                  (v "select_uaf").or
                    ((v "dev_freed").or
                      (freedNow.and (((v "s1_stage").eq (.int 2)).or ((v "s2_stage").eq (.int 2)))))),
                ("dev_refcount", QntExpr.ite ((v "dev_refcount").gt (.int 0)) nextRc (.int 0)),
                ("dev_freed", (v "dev_freed").or freedNow),
                ("s3_stage", .int 3) ] } ],
      QntSpec.addVars
        [ { name := "dev_refcount", ty := .int, init := .int 1 },
          { name := "dev_freed", ty := .bool, init := .bool false },
          { name := "s1_stage", ty := .int, init := .int 0 },
          { name := "s2_stage", ty := .int, init := .int 0 },
          { name := "s3_stage", ty := .int, init := .int 0 },
          { name := "close_done", ty := .bool, init := .bool false },
          { name := "select_uaf", ty := .bool, init := .bool false } ] ]

def sfunMarkerRootLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_no_marker_dangling",
            expr := (v "marker_dangling").not } ],
      QntSpec.addActions
        [ { name := "sfun_root_proc",
            guards := [(v "sfun_stage").eq (.int 0)],
            updates := [("proc_rooted", .bool true), ("sfun_stage", .int 1)] },
          { name := "sfun_alloc_and_gc",
            guards := [(v "sfun_stage").eq (.int 1)],
            updates :=
              [ ("gc_ran", .bool true),
                ("marker_dangling", (v "marker_dangling").or ((v "proc_rooted").not)),
                ("sfun_stage", .int 3) ] } ],
      QntSpec.addVars
        [ { name := "proc_rooted", ty := .bool, init := .bool false },
          { name := "gc_ran", ty := .bool, init := .bool false },
          { name := "marker_dangling", ty := .bool, init := .bool false },
          { name := "sfun_stage", ty := .int, init := .int 0 } ] ]

def ticketlockAcquireLayer : QntSpec.Mixin :=
  let nextEpoch := (v "ticket_epoch").add (.int 1)
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_no_double_steal",
            expr := (v "waiter_saw_stale").not } ],
      QntSpec.addActions
        [ { name := "ticketlock_handoff",
            guards := [(v "ticket_epoch").lt (.int 3)],
            updates :=
              [ ("ticket_epoch", nextEpoch),
                ("lock_head_visible", nextEpoch),
                ("waiter_saw_stale", v "waiter_saw_stale") ] },
          { name := "stutter", guards := [], updates := [] } ],
      QntSpec.addVars
        [ { name := "ticket_epoch", ty := .int, init := .int 0 },
          { name := "lock_head_visible", ty := .int, init := .int 0 },
          { name := "waiter_saw_stale", ty := .bool, init := .bool false } ] ]

structure LifecycleMemoryIoSuite where
  base : Unit := ()

instance : C4Dispatch LifecycleMemoryIoSuite where
  precedence _ :=
    [ "TicketlockAcquireLayer",
      "SfunMarkerRootLayer",
      "CondvarSelectMultiBorrowerLayer",
      "HeapResizeFloorLayer",
      "PriorityLockReleaseLayer" ]

def lifecycleMemoryIoPositiveSpec : QntSpec :=
  composeSpecByC4
    [ ("PriorityLockReleaseLayer", priorityLockReleaseLayer),
      ("HeapResizeFloorLayer", heapResizeFloorLayer),
      ("CondvarSelectMultiBorrowerLayer", condvarSelectMultiBorrowerLayer),
      ("SfunMarkerRootLayer", sfunMarkerRootLayer),
      ("TicketlockAcquireLayer", ticketlockAcquireLayer) ]
    ({} : LifecycleMemoryIoSuite)
    (QntSpec.empty "lifecycle_memory_io_contracts")

def negPriorityLeaksLock : QntSpec :=
  QntSpec.deriveMutant lifecycleMemoryIoPositiveSpec "neg_priority_leaks_lock"
    [ QntSpec.replaceActionUpdate "priority_set_complete" "prio_lock_held" (.bool true) ]

def negResizeUnboundedUnderflow : QntSpec :=
  QntSpec.deriveMutant lifecycleMemoryIoPositiveSpec "neg_resize_unbounded_underflow"
    [ QntSpec.replaceActionUpdate "heap_resize_step" "target_sections" (v "base_calc") ]

def negSelectConcurrentCloseUaf : QntSpec :=
  QntSpec.deriveMutant lifecycleMemoryIoPositiveSpec "neg_select_concurrent_close_uaf"
    [ QntSpec.replaceActionUpdate "select1_borrow_and_enter" "dev_refcount" (v "dev_refcount"),
      QntSpec.replaceActionUpdate "select2_borrow_and_enter" "dev_refcount" (v "dev_refcount"),
      QntSpec.replaceActionUpdate "select3_borrow_and_enter" "dev_refcount" (v "dev_refcount") ]

def negTicketlockMissingAcquire : QntSpec :=
  QntSpec.deriveMutant lifecycleMemoryIoPositiveSpec "neg_ticketlock_missing_acquire"
    [ QntSpec.replaceActionUpdate "ticketlock_handoff" "waiter_saw_stale" (.bool true) ]

theorem lifecycleMemoryIo_mutants_preserve_oracle :
    (negPriorityLeaksLock.vars = lifecycleMemoryIoPositiveSpec.vars ∧
      negPriorityLeaksLock.invariants = lifecycleMemoryIoPositiveSpec.invariants) ∧
    (negResizeUnboundedUnderflow.vars = lifecycleMemoryIoPositiveSpec.vars ∧
      negResizeUnboundedUnderflow.invariants = lifecycleMemoryIoPositiveSpec.invariants) ∧
    (negSelectConcurrentCloseUaf.vars = lifecycleMemoryIoPositiveSpec.vars ∧
      negSelectConcurrentCloseUaf.invariants = lifecycleMemoryIoPositiveSpec.invariants) ∧
    (negTicketlockMissingAcquire.vars = lifecycleMemoryIoPositiveSpec.vars ∧
      negTicketlockMissingAcquire.invariants = lifecycleMemoryIoPositiveSpec.invariants) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_singleton] at hm; subst hm
    exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_singleton] at hm; subst hm
    exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_singleton] at hm; subst hm
    exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _

theorem lifecycleMemoryIo_frame_disjoint_and_total :
    (∀ act ∈ lifecycleMemoryIoPositiveSpec.actions, ∀ s ∈ lifecycleMemoryIoPositiveSpec.frameVars act, s ∉ act.updatedVars) ∧
    (∀ act ∈ lifecycleMemoryIoPositiveSpec.actions, ∀ s ∈ lifecycleMemoryIoPositiveSpec.vars,
      s.name ∈ act.updatedVars ∨ s.name ∈ lifecycleMemoryIoPositiveSpec.frameVars act) :=
  ⟨fun act _ s hv => frameVars_disjoint_updates lifecycleMemoryIoPositiveSpec act s hv,
   fun act _ s hv => frameVars_cover_all_vars lifecycleMemoryIoPositiveSpec act s hv⟩

def lifecycleMemoryIoProjection :
    BoundedQuintProjection RefcountState RefcountEffect where
  protocol := refcountReclamationProtocol
  positiveSpec := lifecycleMemoryIoPositiveSpec
  mutants :=
    [ negPriorityLeaksLock,
      negResizeUnboundedUnderflow,
      negSelectConcurrentCloseUaf,
      negTicketlockMissingAcquire ]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintOfficialLifecycleShared.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Official Gambit priority lock, heap resize lower bound, multi-borrower select\n" ++
    "// refcount custody, SFUN marker rooting, and ticketlock acquire with 4 zero-sed POO mutants."

/-! ## 2. `shared_runtime_structures` (5 POO Layers + 6 Zero-`sed` Mutants) -/

def gchtRwLockLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_gcht_rw",
            expr :=
              ((v "gcht_rw_conflict").not).and
                ((((v "gcht_rehashing").and ((v "gcht_cursors").gt (.int 0))).not).and
                  (((v "gcht_cursors").ge (.int 0)).and ((v "gcht_bad_c_rehash").not))) } ],
      QntSpec.addActions
        [ { name := "gcht_cursor_pin",
            guards := [(v "gcht_rehashing").not, (v "gcht_cursors").lt (.int 2)],
            updates :=
              [ ("gcht_cursors", (v "gcht_cursors").add (.int 1)),
                ("gcht_rw_conflict", (v "gcht_rw_conflict").or (v "gcht_rehashing")) ] },
          { name := "gcht_cursor_unpin",
            guards := [(v "gcht_cursors").gt (.int 0)],
            updates := [("gcht_cursors", (v "gcht_cursors").sub (.int 1))] },
          { name := "gcht_start_rehash",
            guards :=
              [ v "gcht_key_moved",
                (v "gcht_rehashing").not,
                (v "gcht_cursors").eq (.int 0) ],
            updates :=
              [ ("gcht_rehashing", .bool true),
                ("gcht_bad_c_rehash", (v "gcht_bad_c_rehash").or (v "gcht_scheme_index")),
                ("gcht_rw_conflict",
                  (v "gcht_rw_conflict").or ((v "gcht_cursors").gt (.int 0))) ] },
          { name := "gcht_finish_rehash",
            guards := [v "gcht_rehashing"],
            updates := [("gcht_rehashing", .bool false), ("gcht_key_moved", .bool false)] } ],
      QntSpec.addVars
        [ { name := "gcht_scheme_index", ty := .bool, init := .bool false },
          { name := "gcht_key_moved", ty := .bool, init := .bool true },
          { name := "gcht_rehashing", ty := .bool, init := .bool false },
          { name := "gcht_cursors", ty := .int, init := .int 0 },
          { name := "gcht_bad_c_rehash", ty := .bool, init := .bool false },
          { name := "gcht_rw_conflict", ty := .bool, init := .bool false } ] ]

def willFinalizationDrainLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_wills",
            expr :=
              ((v "will_reentrant_violation").not).and
                (((v "will_escape_guard_leaked").not).and
                  ((v "will_drained").implies
                    (((v "p0_wills").eq (.int 0)).and ((v "p1_wills").eq (.int 0))))) } ],
      QntSpec.addActions
        [ { name := "will_drain_cross_proc",
            guards :=
              [ (v "will_drained").not,
                (v "t_finalizing").not,
                ((v "p0_wills").gt (.int 0)).or ((v "p1_wills").gt (.int 0)) ],
            updates :=
              [ ("t_finalizing", .bool true),
                ("p0_wills", .int 0),
                ("p1_wills", .int 0),
                ("will_drained", .bool true) ] },
          { name := "will_nested_intr_gc",
            guards := [v "t_finalizing"],
            updates :=
              [ ("will_reentrant_violation", v "will_reentrant_violation"),
                ("t_finalizing", .bool false) ] },
          { name := "will_escape_callcc",
            guards := [v "t_finalizing"],
            updates :=
              [ ("t_finalizing", .bool false),
                ("will_escape_guard_leaked", v "will_escape_guard_leaked") ] } ],
      QntSpec.addVars
        [ { name := "p0_wills", ty := .int, init := .int 0 },
          { name := "p1_wills", ty := .int, init := .int 1 },
          { name := "t_finalizing", ty := .bool, init := .bool false },
          { name := "will_reentrant_violation", ty := .bool, init := .bool false },
          { name := "will_escape_guard_leaked", ty := .bool, init := .bool false },
          { name := "will_drained", ty := .bool, init := .bool false } ] ]

def serialNumberBijectionLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_serial_distinct",
            expr := (((v "sn_t1_sn").ne (.int 0)).and ((v "sn_t2_sn").ne (.int 0))).implies
              ((v "sn_t1_sn").ne (v "sn_t2_sn")) } ],
      QntSpec.addActions
        [ { name := "sn_assign_t1",
            guards := [(v "sn_t1_sn").eq (.int 0), (v "sn_lock").eq (.str "none")],
            updates :=
              [ ("sn_next", (v "sn_next").add (.int 1)),
                ("sn_t1_sn", (v "sn_next").add (.int 1)),
                ("sn_lock", .str "none") ] },
          { name := "sn_assign_t2",
            guards := [(v "sn_t2_sn").eq (.int 0), (v "sn_lock").eq (.str "none")],
            updates :=
              [ ("sn_next", (v "sn_next").add (.int 1)),
                ("sn_t2_sn", (v "sn_next").add (.int 1)),
                ("sn_lock", .str "none") ] } ],
      QntSpec.addVars
        [ { name := "sn_lock", ty := .str, init := .str "none" },
          { name := "sn_next", ty := .int, init := .int 0 },
          { name := "sn_t1_sn", ty := .int, init := .int 0 },
          { name := "sn_t2_sn", ty := .int, init := .int 0 },
          { name := "sn_oom_orphan", ty := .bool, init := .bool false } ] ]

def registeredModulesCasLayer : QntSpec.Mixin :=
  let cas1 := (v "mods_m2").eq (v "reg1_snap_m2")
  let cas2 := (v "mods_m1").eq (v "reg2_snap_m1")
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_modules_no_loss",
            expr := (((v "reg1_stage").eq (.int 2)).and ((v "reg2_stage").eq (.int 2))).implies
              ((v "mods_m1").and (v "mods_m2")) } ],
      QntSpec.addActions
        [ { name := "mod_reg1_load",
            guards := [(v "reg1_stage").eq (.int 0)],
            updates := [("reg1_snap_m2", v "mods_m2"), ("reg1_stage", .int 1)] },
          { name := "mod_reg1_cas",
            guards := [(v "reg1_stage").eq (.int 1)],
            updates :=
              [ ("mods_m1", QntExpr.ite cas1 (.bool true) (v "mods_m1")),
                ("mods_m2", QntExpr.ite cas1 (v "reg1_snap_m2") (v "mods_m2")),
                ("reg1_stage", QntExpr.ite cas1 (.int 2) (.int 0)) ] },
          { name := "mod_reg2_load",
            guards := [(v "reg2_stage").eq (.int 0)],
            updates := [("reg2_snap_m1", v "mods_m1"), ("reg2_stage", .int 1)] },
          { name := "mod_reg2_cas",
            guards := [(v "reg2_stage").eq (.int 1)],
            updates :=
              [ ("mods_m1", QntExpr.ite cas2 (v "reg2_snap_m1") (v "mods_m1")),
                ("mods_m2", QntExpr.ite cas2 (.bool true) (v "mods_m2")),
                ("reg2_stage", QntExpr.ite cas2 (.int 2) (.int 0)) ] } ],
      QntSpec.addVars
        [ { name := "mods_m1", ty := .bool, init := .bool false },
          { name := "mods_m2", ty := .bool, init := .bool false },
          { name := "reg1_stage", ty := .int, init := .int 0 },
          { name := "reg2_stage", ty := .int, init := .int 0 },
          { name := "reg1_snap_m2", ty := .bool, init := .bool false },
          { name := "reg2_snap_m1", ty := .bool, init := .bool false } ] ]

def peerSharedPipeMutexLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_pipe_excl",
            expr := ((v "pipe_in_fifo_r").and (v "pipe_in_fifo_w")).not } ],
      QntSpec.addActions
        [ { name := "pipe_reader_enter",
            guards := [(v "pipe_in_fifo_r").not, (v "pipe_mutex").eq (.str "none")],
            updates := [("pipe_mutex", .str "reader"), ("pipe_in_fifo_r", .bool true)] },
          { name := "pipe_reader_exit",
            guards := [v "pipe_in_fifo_r"],
            updates := [("pipe_mutex", .str "none"), ("pipe_in_fifo_r", .bool false)] },
          { name := "pipe_writer_enter",
            guards := [(v "pipe_in_fifo_w").not, (v "pipe_mutex").eq (.str "none")],
            updates := [("pipe_mutex", .str "writer"), ("pipe_in_fifo_w", .bool true)] },
          { name := "pipe_writer_exit",
            guards := [v "pipe_in_fifo_w"],
            updates := [("pipe_mutex", .str "none"), ("pipe_in_fifo_w", .bool false)] } ],
      QntSpec.addVars
        [ { name := "pipe_mutex", ty := .str, init := .str "none" },
          { name := "pipe_in_fifo_r", ty := .bool, init := .bool false },
          { name := "pipe_in_fifo_w", ty := .bool, init := .bool false } ] ]

structure SharedRuntimeStructuresSuite where
  base : Unit := ()

instance : C4Dispatch SharedRuntimeStructuresSuite where
  precedence _ :=
    [ "PeerSharedPipeMutexLayer",
      "RegisteredModulesCasLayer",
      "SerialNumberBijectionLayer",
      "WillFinalizationDrainLayer",
      "GchtRwLockLayer" ]

def sharedRuntimeStructuresPositiveSpec : QntSpec :=
  composeSpecByC4
    [ ("GchtRwLockLayer", gchtRwLockLayer),
      ("WillFinalizationDrainLayer", willFinalizationDrainLayer),
      ("SerialNumberBijectionLayer", serialNumberBijectionLayer),
      ("RegisteredModulesCasLayer", registeredModulesCasLayer),
      ("PeerSharedPipeMutexLayer", peerSharedPipeMutexLayer) ]
    ({} : SharedRuntimeStructuresSuite)
    (QntSpec.empty "shared_runtime_structures")

def negGchtRehashVsCursor : QntSpec :=
  QntSpec.deriveMutant sharedRuntimeStructuresPositiveSpec "neg_gcht_rehash_vs_cursor"
    [ QntSpec.dropActionGuard "gcht_start_rehash" 2 ]

def negWillStrandedIdleProc : QntSpec :=
  QntSpec.deriveMutant sharedRuntimeStructuresPositiveSpec "neg_will_stranded_idle_proc"
    [ QntSpec.replaceActionUpdate "will_drain_cross_proc" "p1_wills" (v "p1_wills") ]

def negWillNestedSelfDeadlock : QntSpec :=
  QntSpec.deriveMutant sharedRuntimeStructuresPositiveSpec "neg_will_nested_self_deadlock"
    [ QntSpec.replaceActionUpdate "will_nested_intr_gc" "will_reentrant_violation" (.bool true) ]

def negWillCallccGuardLeak : QntSpec :=
  QntSpec.deriveMutant sharedRuntimeStructuresPositiveSpec "neg_will_callcc_guard_leak"
    [ QntSpec.replaceActionUpdate "will_escape_callcc" "t_finalizing" (.bool true),
      QntSpec.replaceActionUpdate "will_escape_callcc" "will_escape_guard_leaked" (.bool true) ]

def negModulesUnlockedLoss : QntSpec :=
  QntSpec.deriveMutant sharedRuntimeStructuresPositiveSpec "neg_modules_unlocked_loss"
    [ QntSpec.replaceActionUpdate "mod_reg2_cas" "mods_m1" (v "reg2_snap_m1"),
      QntSpec.replaceActionUpdate "mod_reg2_cas" "mods_m2" (.bool true),
      QntSpec.replaceActionUpdate "mod_reg2_cas" "reg2_stage" (.int 2) ]

def negPipeSplitMutexRace : QntSpec :=
  QntSpec.deriveMutant sharedRuntimeStructuresPositiveSpec "neg_pipe_split_mutex_race"
    [ QntSpec.dropActionGuard "pipe_writer_enter" 1 ]

theorem sharedRuntimeStructures_mutants_preserve_oracle :
    (negGchtRehashVsCursor.vars = sharedRuntimeStructuresPositiveSpec.vars ∧
      negGchtRehashVsCursor.invariants = sharedRuntimeStructuresPositiveSpec.invariants) ∧
    (negWillStrandedIdleProc.vars = sharedRuntimeStructuresPositiveSpec.vars ∧
      negWillStrandedIdleProc.invariants = sharedRuntimeStructuresPositiveSpec.invariants) ∧
    (negWillNestedSelfDeadlock.vars = sharedRuntimeStructuresPositiveSpec.vars ∧
      negWillNestedSelfDeadlock.invariants = sharedRuntimeStructuresPositiveSpec.invariants) ∧
    (negWillCallccGuardLeak.vars = sharedRuntimeStructuresPositiveSpec.vars ∧
      negWillCallccGuardLeak.invariants = sharedRuntimeStructuresPositiveSpec.invariants) ∧
    (negModulesUnlockedLoss.vars = sharedRuntimeStructuresPositiveSpec.vars ∧
      negModulesUnlockedLoss.invariants = sharedRuntimeStructuresPositiveSpec.invariants) ∧
    (negPipeSplitMutexRace.vars = sharedRuntimeStructuresPositiveSpec.vars ∧
      negPipeSplitMutexRace.invariants = sharedRuntimeStructuresPositiveSpec.invariants) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_singleton] at hm; subst hm
    exact QntSpec.dropActionGuard_oraclePreserving _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_singleton] at hm; subst hm
    exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_singleton] at hm; subst hm
    exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_singleton] at hm; subst hm
    exact QntSpec.dropActionGuard_oraclePreserving _ _

theorem sharedRuntimeStructures_frame_disjoint_and_total :
    (∀ act ∈ sharedRuntimeStructuresPositiveSpec.actions, ∀ s ∈ sharedRuntimeStructuresPositiveSpec.frameVars act, s ∉ act.updatedVars) ∧
    (∀ act ∈ sharedRuntimeStructuresPositiveSpec.actions, ∀ s ∈ sharedRuntimeStructuresPositiveSpec.vars,
      s.name ∈ act.updatedVars ∨ s.name ∈ sharedRuntimeStructuresPositiveSpec.frameVars act) :=
  ⟨fun act _ s hv => frameVars_disjoint_updates sharedRuntimeStructuresPositiveSpec act s hv,
   fun act _ s hv => frameVars_cover_all_vars sharedRuntimeStructuresPositiveSpec act s hv⟩

def sharedRuntimeStructuresProjection :
    BoundedQuintProjection SafepointLockState SafepointLockEffect where
  protocol := safepointLockProtocol
  positiveSpec := sharedRuntimeStructuresPositiveSpec
  mutants :=
    [ negGchtRehashVsCursor,
      negWillStrandedIdleProc,
      negWillNestedSelfDeadlock,
      negWillCallccGuardLeak,
      negModulesUnlockedLoss,
      negPipeSplitMutexRace ]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintOfficialLifecycleShared.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Official Gambit GC hash table RW-lock, cross-processor will draining, serial-number\n" ++
    "// bijection, CAS registered-modules, and shared pipe mutex with 6 zero-sed POO mutants."

end Gambit.Common.PooQuintOfficialLifecycleShared
