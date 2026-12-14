import PooQuintTraits

/-!
  POO-Managed Official Gambit Runtime Specifications:
  Will/Cleanup/User-Interrupt, Cache/Handler/OS-DB, and Process-Reap/Multi-VM-GC.

  Migrates three `official-gambit/quint/` specifications onto `LeanPoo.Quint`
  (`QntSpec.Mixin`, `composeSpecByC4`, `QntSpec.deriveMutant`, `BoundedQuintProjection`)
  with zero hand-copied frame conditions and zero `sed` mutants:
  1. `will_cleanup_and_user_intr_contracts`: atomic will claim, CAS final-will registry
     compaction vs exit drain, single-execution exit cleanup, and user-interrupt CAS swap
     (4 POO mutants).
  2. `cache_handler_and_os_db_contracts`: reciprocal-cache dynwind-armed CAS ownership
     and monotonic precision, handler-table CAS spinlock, and OS user-DB leaf mutex
     (4 POO mutants).
  3. `process_reap_and_multivm_gc_contracts`: per-PID child reaping across fork/register
     gap, async-signal-safe SIGCHLD, multi-VM GC global count snapshot, and shell environ
     lock release before STW GC (4 POO mutants).
-/

namespace Gambit.Common.PooQuintOfficialWillCacheReap

open LeanPoo.Prototype
open LeanPoo.Object
open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open LeanPoo.Quint
open Gambit.Common.OwnershipAndPublication
open Gambit.Common.SafepointAndContextBoundary
open Gambit.Common.PooQuintTraits

@[inline] private def v (name : String) : QntExpr := .var name

/-! ## 1. `will_cleanup_and_user_intr_contracts` (4 POO Layers + 4 Zero-`sed` Mutants) -/

def willExecuteCasLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_will_once",
            expr :=
              ((v "will_exec_count").le (.int 1)).and
                (((v "will_action_live").implies
                  (((v "will_exec_count").eq (.int 0)).and (v "will_testator_live"))).and
                  ((v "will_corrupt_testator").not)) } ],
      QntSpec.addActions
        [ { name := "w1_read",
            guards := [(v "w1_pc").eq (.int 0)],
            updates :=
              [ ("w1_pc", QntExpr.ite (v "will_action_live") (.int 1) (.int 2)),
                ("w1_saw_testator",
                  QntExpr.ite (v "will_action_live")
                    (v "will_testator_live") (v "w1_saw_testator")) ] },
          { name := "w1_claim_and_run",
            guards := [(v "w1_pc").eq (.int 1)],
            updates :=
              [ ("w1_pc", .int 2),
                ("will_action_live",
                  QntExpr.ite (v "will_action_live") (.bool false) (v "will_action_live")),
                ("will_testator_live",
                  QntExpr.ite (v "will_action_live") (.bool false) (v "will_testator_live")),
                ("will_exec_count",
                  QntExpr.ite (v "will_action_live")
                    ((v "will_exec_count").add (.int 1)) (v "will_exec_count")),
                ("will_corrupt_testator",
                  (v "will_corrupt_testator").or
                    ((v "will_action_live").and ((v "w1_saw_testator").not))) ] },
          { name := "w2_read",
            guards := [(v "w2_pc").eq (.int 0)],
            updates :=
              [ ("w2_pc", QntExpr.ite (v "will_action_live") (.int 1) (.int 2)),
                ("w2_saw_testator",
                  QntExpr.ite (v "will_action_live")
                    (v "will_testator_live") (v "w2_saw_testator")) ] },
          { name := "w2_claim_and_run",
            guards := [(v "w2_pc").eq (.int 1)],
            updates :=
              [ ("w2_pc", .int 2),
                ("will_action_live",
                  QntExpr.ite (v "will_action_live") (.bool false) (v "will_action_live")),
                ("will_testator_live",
                  QntExpr.ite (v "will_action_live") (.bool false) (v "will_testator_live")),
                ("will_exec_count",
                  QntExpr.ite (v "will_action_live")
                    ((v "will_exec_count").add (.int 1)) (v "will_exec_count")),
                ("will_corrupt_testator",
                  (v "will_corrupt_testator").or
                    ((v "will_action_live").and ((v "w2_saw_testator").not))) ] } ],
      QntSpec.addVars
        [ { name := "will_action_live", ty := .bool, init := .bool true },
          { name := "will_testator_live", ty := .bool, init := .bool true },
          { name := "w1_pc", ty := .int, init := .int 0 },
          { name := "w2_pc", ty := .int, init := .int 0 },
          { name := "w1_saw_testator", ty := .bool, init := .bool false },
          { name := "w2_saw_testator", ty := .bool, init := .bool false },
          { name := "will_exec_count", ty := .int, init := .int 0 },
          { name := "will_corrupt_testator", ty := .bool, init := .bool false } ] ]

def finalWillRegistryCasLayer : QntSpec.Mixin :=
  let casOk := ((v "reg_version").eq (v "gc_snap_ver")).and ((v "exit_drained").not)
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_final_will_no_loss",
            expr := ((v "exit_drained").implies ((v "exit_executed_live").eq (.int 1))).and
              ((v "reg_resurrected").not) } ],
      QntSpec.addActions
        [ { name := "gc_compact_start",
            guards := [(v "gc_compacting").not, (v "reg_dead").gt (.int 0)],
            updates :=
              [ ("gc_compacting", .bool true),
                ("gc_snap_ver", v "reg_version"),
                ("gc_snap_live", v "reg_live"),
                ("reg_live", v "reg_live"),
                ("reg_dead", v "reg_dead"),
                ("reg_version", v "reg_version") ] },
          { name := "gc_compact_finish",
            guards := [v "gc_compacting"],
            updates :=
              [ ("gc_compacting", .bool false),
                ("reg_live", QntExpr.ite casOk (v "gc_snap_live") (v "reg_live")),
                ("reg_dead", QntExpr.ite casOk (.int 0) (v "reg_dead")),
                ("reg_version",
                  QntExpr.ite (casOk.and ((v "reg_version").lt (.int 3)))
                    ((v "reg_version").add (.int 1)) (v "reg_version")),
                ("reg_resurrected", v "reg_resurrected") ] },
          { name := "exit_drain_final_wills",
            guards := [(v "exit_drained").not],
            updates :=
              [ ("exit_drained", .bool true),
                ("exit_executed_live", v "reg_live"),
                ("reg_live", .int 0),
                ("reg_dead", .int 0),
                ("reg_version",
                  QntExpr.ite ((v "reg_version").lt (.int 3))
                    ((v "reg_version").add (.int 1)) (.int 3)) ] } ],
      QntSpec.addVars
        [ { name := "reg_live", ty := .int, init := .int 1 },
          { name := "reg_dead", ty := .int, init := .int 1 },
          { name := "reg_version", ty := .int, init := .int 0 },
          { name := "gc_compacting", ty := .bool, init := .bool false },
          { name := "gc_snap_ver", ty := .int, init := .int 0 },
          { name := "gc_snap_live", ty := .int, init := .int 0 },
          { name := "exit_drained", ty := .bool, init := .bool false },
          { name := "exit_executed_live", ty := .int, init := .int 0 },
          { name := "reg_resurrected", ty := .bool, init := .bool false } ] ]

def exitCleanupOnceLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_cleanup_once",
            expr :=
              ((v "cleanup_runs").le (.int 1)).and
                (((v "cleaning_up").not).implies ((v "cleanup_runs").eq (.int 0))) } ],
      QntSpec.addActions
        [ { name := "e1_read",
            guards := [(v "e1_pc").eq (.int 0)],
            updates := [("e1_pc", QntExpr.ite ((v "cleaning_up").not) (.int 1) (.int 2))] },
          { name := "e1_claim",
            guards := [(v "e1_pc").eq (.int 1)],
            updates :=
              [ ("e1_pc", .int 2),
                ("cleaning_up", .bool true),
                ("cleanup_runs",
                  QntExpr.ite ((v "cleaning_up").not)
                    ((v "cleanup_runs").add (.int 1)) (v "cleanup_runs")) ] },
          { name := "e2_read",
            guards := [(v "e2_pc").eq (.int 0)],
            updates := [("e2_pc", QntExpr.ite ((v "cleaning_up").not) (.int 1) (.int 2))] },
          { name := "e2_claim",
            guards := [(v "e2_pc").eq (.int 1)],
            updates :=
              [ ("e2_pc", .int 2),
                ("cleaning_up", .bool true),
                ("cleanup_runs",
                  QntExpr.ite ((v "cleaning_up").not)
                    ((v "cleanup_runs").add (.int 1)) (v "cleanup_runs")) ] } ],
      QntSpec.addVars
        [ { name := "cleaning_up", ty := .bool, init := .bool false },
          { name := "e1_pc", ty := .int, init := .int 0 },
          { name := "e2_pc", ty := .int, init := .int 0 },
          { name := "cleanup_runs", ty := .int, init := .int 0 } ] ]

def userInterruptCasSwapLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_user_intr_no_loss",
            expr := ((v "user_intr_lost").not).and ((v "user_intr_delivered").le (.int 1)) } ],
      QntSpec.addActions
        [ { name := "user_intr_defer",
            guards := [(v "user_intr_deferred").not],
            updates :=
              [ ("user_intr_deferred", .bool true),
                ("user_intr_pending", .bool true) ] },
          { name := "user_intr_swap_begin",
            guards := [(v "u_swap_pc").eq (.int 0)],
            updates :=
              [ ("u_swap_pc", QntExpr.ite (v "user_intr_pending") (.int 2) (.int 1)),
                ("user_intr_pending",
                  QntExpr.ite (v "user_intr_pending") (.bool false) (v "user_intr_pending")),
                ("user_intr_delivered",
                  QntExpr.ite (v "user_intr_pending")
                    ((v "user_intr_delivered").add (.int 1)) (v "user_intr_delivered")) ] },
          { name := "user_intr_swap_finish_after_false",
            guards := [(v "u_swap_pc").eq (.int 1)],
            updates :=
              [ ("u_swap_pc", .int 2),
                ("user_intr_pending", v "user_intr_pending"),
                ("user_intr_lost", v "user_intr_lost") ] },
          { name := "stutter", guards := [], updates := [] } ],
      QntSpec.addVars
        [ { name := "user_intr_pending", ty := .bool, init := .bool false },
          { name := "u_swap_pc", ty := .int, init := .int 0 },
          { name := "user_intr_deferred", ty := .bool, init := .bool false },
          { name := "user_intr_delivered", ty := .int, init := .int 0 },
          { name := "user_intr_lost", ty := .bool, init := .bool false } ] ]

structure WillCleanupUserIntrSuite where
  base : Unit := ()

instance : C4Dispatch WillCleanupUserIntrSuite where
  precedence _ :=
    [ "UserInterruptCasSwapLayer",
      "ExitCleanupOnceLayer",
      "FinalWillRegistryCasLayer",
      "WillExecuteCasLayer" ]

def willCleanupUserIntrPositiveSpec : QntSpec :=
  composeSpecByC4
    [ ("WillExecuteCasLayer", willExecuteCasLayer),
      ("FinalWillRegistryCasLayer", finalWillRegistryCasLayer),
      ("ExitCleanupOnceLayer", exitCleanupOnceLayer),
      ("UserInterruptCasSwapLayer", userInterruptCasSwapLayer) ]
    ({} : WillCleanupUserIntrSuite)
    (QntSpec.empty "will_cleanup_and_user_intr_contracts")

def negWillExecNonatomic : QntSpec :=
  QntSpec.deriveMutant willCleanupUserIntrPositiveSpec "neg_will_exec_nonatomic"
    [ QntSpec.replaceActionUpdate "w1_claim_and_run" "will_exec_count"
        ((v "will_exec_count").add (.int 1)),
      QntSpec.replaceActionUpdate "w2_claim_and_run" "will_exec_count"
        ((v "will_exec_count").add (.int 1)) ]

def negFinalWillTakeAllGap : QntSpec :=
  QntSpec.deriveMutant willCleanupUserIntrPositiveSpec "neg_final_will_take_all_gap"
    [ QntSpec.replaceActionUpdate "gc_compact_start" "reg_live" (.int 0),
      QntSpec.replaceActionUpdate "gc_compact_start" "reg_dead" (.int 0),
      QntSpec.replaceActionUpdate "gc_compact_finish" "reg_live" (v "gc_snap_live"),
      QntSpec.replaceActionUpdate "gc_compact_finish" "reg_dead" (.int 0),
      QntSpec.replaceActionUpdate "gc_compact_finish" "reg_resurrected"
        ((v "reg_resurrected").or ((v "exit_drained").and ((v "gc_snap_live").gt (.int 0)))) ]

def negExitCleanupNonatomic : QntSpec :=
  QntSpec.deriveMutant willCleanupUserIntrPositiveSpec "neg_exit_cleanup_nonatomic"
    [ QntSpec.replaceActionUpdate "e1_claim" "cleanup_runs" ((v "cleanup_runs").add (.int 1)),
      QntSpec.replaceActionUpdate "e2_claim" "cleanup_runs" ((v "cleanup_runs").add (.int 1)) ]

def negUserIntrBlindClear : QntSpec :=
  QntSpec.deriveMutant willCleanupUserIntrPositiveSpec "neg_user_intr_blind_clear"
    [ QntSpec.replaceActionUpdate "user_intr_swap_finish_after_false" "user_intr_pending"
        (.bool false),
      QntSpec.replaceActionUpdate "user_intr_swap_finish_after_false" "user_intr_lost"
        ((v "user_intr_lost").or (v "user_intr_pending")) ]

theorem willCleanupUserIntr_mutants_preserve_oracle :
    (negWillExecNonatomic.vars = willCleanupUserIntrPositiveSpec.vars ∧
      negWillExecNonatomic.invariants = willCleanupUserIntrPositiveSpec.invariants) ∧
    (negFinalWillTakeAllGap.vars = willCleanupUserIntrPositiveSpec.vars ∧
      negFinalWillTakeAllGap.invariants = willCleanupUserIntrPositiveSpec.invariants) ∧
    (negExitCleanupNonatomic.vars = willCleanupUserIntrPositiveSpec.vars ∧
      negExitCleanupNonatomic.invariants = willCleanupUserIntrPositiveSpec.invariants) ∧
    (negUserIntrBlindClear.vars = willCleanupUserIntrPositiveSpec.vars ∧
      negUserIntrBlindClear.invariants = willCleanupUserIntrPositiveSpec.invariants) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl <;>
      exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _

theorem willCleanupUserIntr_frame_disjoint_and_total :
    (∀ act ∈ willCleanupUserIntrPositiveSpec.actions, ∀ s ∈ willCleanupUserIntrPositiveSpec.frameVars act, s ∉ act.updatedVars) ∧
    (∀ act ∈ willCleanupUserIntrPositiveSpec.actions, ∀ s ∈ willCleanupUserIntrPositiveSpec.vars,
      s.name ∈ act.updatedVars ∨ s.name ∈ willCleanupUserIntrPositiveSpec.frameVars act) :=
  ⟨fun act _ s hv => frameVars_disjoint_updates willCleanupUserIntrPositiveSpec act s hv,
   fun act _ s hv => frameVars_cover_all_vars willCleanupUserIntrPositiveSpec act s hv⟩

def willCleanupUserIntrProjection :
    BoundedQuintProjection OwnershipTransferState OwnershipTransferEffect where
  protocol := ownershipTransferProtocol
  positiveSpec := willCleanupUserIntrPositiveSpec
  mutants :=
    [ negWillExecNonatomic,
      negFinalWillTakeAllGap,
      negExitCleanupNonatomic,
      negUserIntrBlindClear ]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintOfficialWillCacheReap.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Official Gambit will-execute CAS, final-will registry compaction, exit cleanup,\n" ++
    "// and deferred user-interrupt CAS handoff with 4 zero-sed POO mutants."

/-! ## 2. `cache_handler_and_os_db_contracts` (3 POO Layers + 4 Zero-`sed` Mutants) -/

def reciprocalCacheLayer : QntSpec.Mixin :=
  let storeUpdates (bits : Int) : List (String × QntExpr) :=
    let w := QntExpr.ite ((QntExpr.int bits).le (v "rcache_bits")) (v "rcache_bits") (QntExpr.int bits)
    let m := QntExpr.ite ((QntExpr.int bits).gt (v "rcache_max_bits")) (QntExpr.int bits) (v "rcache_max_bits")
    [ ("rcache_bits", w),
      ("rcache_max_bits", m),
      ("rcache_downgraded", (v "rcache_downgraded").or (w.lt m)) ]
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_rcache",
            expr :=
              ((v "rcache_leaked").not).and
                (((v "rcache_downgraded").not).and
                  ((((v "rcache_bits").ge (.int 0)).and ((v "rcache_max_bits").ge (.int 0))).and
                    ((QntExpr.ite (v "rcache_box_present") (.int 1) (.int 0)).eq
                      (QntExpr.ite ((v "rcache_owner").eq (.str "none")) (.int 1) (.int 0))))) } ],
      QntSpec.addActions
        [ { name := "rcache_t1_acquire",
            guards := [(v "rcache_box_present").eq (.bool true), (v "rcache_owner").eq (.str "none")],
            updates :=
              [ ("rcache_box_present", .bool false),
                ("rcache_owner", .str "t1"),
                ("rcache_t1_armed", .bool true) ] },
          { name := "rcache_t2_acquire",
            guards := [(v "rcache_box_present").eq (.bool true), (v "rcache_owner").eq (.str "none")],
            updates :=
              [ ("rcache_box_present", .bool false),
                ("rcache_owner", .str "t2"),
                ("rcache_t2_armed", .bool true) ] },
          { name := "rcache_t1_store_20",
            guards := [(v "rcache_owner").eq (.str "t1")],
            updates := storeUpdates 20 },
          { name := "rcache_t1_store_10",
            guards := [(v "rcache_owner").eq (.str "t1")],
            updates := storeUpdates 10 },
          { name := "rcache_t1_abort_or_release",
            guards := [(v "rcache_owner").eq (.str "t1")],
            updates :=
              [ ("rcache_box_present", v "rcache_t1_armed"),
                ("rcache_owner", .str "none"),
                ("rcache_t1_armed", .bool false),
                ("rcache_leaked", (v "rcache_leaked").or ((v "rcache_t1_armed").not)) ] },
          { name := "rcache_t2_release",
            guards := [(v "rcache_owner").eq (.str "t2")],
            updates :=
              [ ("rcache_box_present", .bool true),
                ("rcache_owner", .str "none"),
                ("rcache_t2_armed", .bool false) ] } ],
      QntSpec.addVars
        [ { name := "rcache_box_present", ty := .bool, init := .bool true },
          { name := "rcache_owner", ty := .str, init := .str "none" },
          { name := "rcache_t1_armed", ty := .bool, init := .bool false },
          { name := "rcache_t2_armed", ty := .bool, init := .bool false },
          { name := "rcache_bits", ty := .int, init := .int 0 },
          { name := "rcache_max_bits", ty := .int, init := .int 0 },
          { name := "rcache_leaked", ty := .bool, init := .bool false },
          { name := "rcache_downgraded", ty := .bool, init := .bool false } ] ]

def handlerTableSpinlockLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_htbl",
            expr := (((v "htbl_t1_in_table").and (v "htbl_t2_in_table")).not).and
              ((v "htbl_race").not) } ],
      QntSpec.addActions
        [ { name := "htbl_t1_enter",
            guards := [(v "htbl_t1_in_table").not, (v "htbl_lock").eq (.str "none")],
            updates :=
              [ ("htbl_lock", .str "t1"),
                ("htbl_t1_in_table", .bool true),
                ("htbl_race", (v "htbl_race").or (v "htbl_t2_in_table")) ] },
          { name := "htbl_t2_enter",
            guards := [(v "htbl_t2_in_table").not, (v "htbl_lock").eq (.str "none")],
            updates :=
              [ ("htbl_lock", .str "t2"),
                ("htbl_t2_in_table", .bool true),
                ("htbl_race", (v "htbl_race").or (v "htbl_t1_in_table")) ] },
          { name := "htbl_t1_exit",
            guards := [v "htbl_t1_in_table"],
            updates :=
              [ ("htbl_lock",
                  QntExpr.ite ((v "htbl_lock").eq (.str "t1")) (.str "none") (v "htbl_lock")),
                ("htbl_t1_in_table", .bool false) ] },
          { name := "htbl_t2_exit",
            guards := [v "htbl_t2_in_table"],
            updates :=
              [ ("htbl_lock",
                  QntExpr.ite ((v "htbl_lock").eq (.str "t2")) (.str "none") (v "htbl_lock")),
                ("htbl_t2_in_table", .bool false) ] } ],
      QntSpec.addVars
        [ { name := "htbl_lock", ty := .str, init := .str "none" },
          { name := "htbl_t1_in_table", ty := .bool, init := .bool false },
          { name := "htbl_t2_in_table", ty := .bool, init := .bool false },
          { name := "htbl_race", ty := .bool, init := .bool false } ] ]

def osUserDbMutexLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_os_db",
            expr := (((v "uinfo_reading_buf").and (v "uname_reading_buf")).not).and
              ((v "passwd_buf_race").not) } ],
      QntSpec.addActions
        [ { name := "os_uinfo_enter",
            guards := [(v "uinfo_reading_buf").not, (v "user_db_lock").eq (.str "none")],
            updates :=
              [ ("user_db_lock", .str "uinfo"),
                ("uinfo_reading_buf", .bool true),
                ("passwd_buf_race", (v "passwd_buf_race").or (v "uname_reading_buf")) ] },
          { name := "os_uinfo_done_unlock",
            guards := [v "uinfo_reading_buf"],
            updates :=
              [ ("user_db_lock",
                  QntExpr.ite ((v "user_db_lock").eq (.str "uinfo")) (.str "none") (v "user_db_lock")),
                ("uinfo_reading_buf", .bool false) ] },
          { name := "os_uname_enter",
            guards := [(v "uname_reading_buf").not, (v "user_db_lock").eq (.str "none")],
            updates :=
              [ ("user_db_lock", .str "uname"),
                ("uname_reading_buf", .bool true),
                ("passwd_buf_race", (v "passwd_buf_race").or (v "uinfo_reading_buf")) ] },
          { name := "os_uname_done_unlock",
            guards := [v "uname_reading_buf"],
            updates :=
              [ ("user_db_lock",
                  QntExpr.ite ((v "user_db_lock").eq (.str "uname")) (.str "none") (v "user_db_lock")),
                ("uname_reading_buf", .bool false) ] } ],
      QntSpec.addVars
        [ { name := "user_db_lock", ty := .str, init := .str "none" },
          { name := "uinfo_reading_buf", ty := .bool, init := .bool false },
          { name := "uname_reading_buf", ty := .bool, init := .bool false },
          { name := "passwd_buf_race", ty := .bool, init := .bool false } ] ]

structure CacheHandlerOsDbSuite where
  base : Unit := ()

instance : C4Dispatch CacheHandlerOsDbSuite where
  precedence _ :=
    [ "OsUserDbMutexLayer",
      "HandlerTableSpinlockLayer",
      "ReciprocalCacheLayer" ]

def cacheHandlerOsDbPositiveSpec : QntSpec :=
  composeSpecByC4
    [ ("ReciprocalCacheLayer", reciprocalCacheLayer),
      ("HandlerTableSpinlockLayer", handlerTableSpinlockLayer),
      ("OsUserDbMutexLayer", osUserDbMutexLayer) ]
    ({} : CacheHandlerOsDbSuite)
    (QntSpec.empty "cache_handler_and_os_db_contracts")

def negRcacheCasBeforeDynwind : QntSpec :=
  QntSpec.deriveMutant cacheHandlerOsDbPositiveSpec "neg_rcache_cas_before_dynwind"
    [ QntSpec.replaceActionUpdate "rcache_t1_acquire" "rcache_t1_armed" (.bool false) ]

def negRcachePrecisionDowngrade : QntSpec :=
  let m10 := QntExpr.ite ((QntExpr.int 10).gt (v "rcache_max_bits")) (QntExpr.int 10) (v "rcache_max_bits")
  QntSpec.deriveMutant cacheHandlerOsDbPositiveSpec "neg_rcache_precision_downgrade"
    [ QntSpec.replaceActionUpdate "rcache_t1_store_10" "rcache_bits" (.int 10),
      QntSpec.replaceActionUpdate "rcache_t1_store_10" "rcache_downgraded"
        ((v "rcache_downgraded").or ((QntExpr.int 10).lt m10)) ]

def negHandlerTableUnlocked : QntSpec :=
  QntSpec.deriveMutant cacheHandlerOsDbPositiveSpec "neg_handler_table_unlocked"
    [ QntSpec.dropActionGuard "htbl_t1_enter" 1,
      QntSpec.dropActionGuard "htbl_t2_enter" 1 ]

def negOsUnameUnlocked : QntSpec :=
  QntSpec.deriveMutant cacheHandlerOsDbPositiveSpec "neg_os_uname_unlocked"
    [ QntSpec.dropActionGuard "os_uname_enter" 1,
      QntSpec.replaceActionUpdate "os_uname_enter" "user_db_lock" (v "user_db_lock") ]

theorem cacheHandlerOsDb_mutants_preserve_oracle :
    (negRcacheCasBeforeDynwind.vars = cacheHandlerOsDbPositiveSpec.vars ∧
      negRcacheCasBeforeDynwind.invariants = cacheHandlerOsDbPositiveSpec.invariants) ∧
    (negRcachePrecisionDowngrade.vars = cacheHandlerOsDbPositiveSpec.vars ∧
      negRcachePrecisionDowngrade.invariants = cacheHandlerOsDbPositiveSpec.invariants) ∧
    (negHandlerTableUnlocked.vars = cacheHandlerOsDbPositiveSpec.vars ∧
      negHandlerTableUnlocked.invariants = cacheHandlerOsDbPositiveSpec.invariants) ∧
    (negOsUnameUnlocked.vars = cacheHandlerOsDbPositiveSpec.vars ∧
      negOsUnameUnlocked.invariants = cacheHandlerOsDbPositiveSpec.invariants) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_singleton] at hm; subst hm
    exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> exact QntSpec.dropActionGuard_oraclePreserving _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact QntSpec.dropActionGuard_oraclePreserving _ _
    · exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _

theorem cacheHandlerOsDb_frame_disjoint_and_total :
    (∀ act ∈ cacheHandlerOsDbPositiveSpec.actions, ∀ s ∈ cacheHandlerOsDbPositiveSpec.frameVars act, s ∉ act.updatedVars) ∧
    (∀ act ∈ cacheHandlerOsDbPositiveSpec.actions, ∀ s ∈ cacheHandlerOsDbPositiveSpec.vars,
      s.name ∈ act.updatedVars ∨ s.name ∈ cacheHandlerOsDbPositiveSpec.frameVars act) :=
  ⟨fun act _ s hv => frameVars_disjoint_updates cacheHandlerOsDbPositiveSpec act s hv,
   fun act _ s hv => frameVars_cover_all_vars cacheHandlerOsDbPositiveSpec act s hv⟩

def cacheHandlerOsDbProjection :
    BoundedQuintProjection SafepointLockState SafepointLockEffect where
  protocol := safepointLockProtocol
  positiveSpec := cacheHandlerOsDbPositiveSpec
  mutants :=
    [ negRcacheCasBeforeDynwind,
      negRcachePrecisionDowngrade,
      negHandlerTableUnlocked,
      negOsUnameUnlocked ]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintOfficialWillCacheReap.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Official Gambit reciprocal-cache CAS ownership, handler-table spinlock, and OS\n" ++
    "// user-DB leaf mutex contracts with 4 zero-sed POO mutants."

/-! ## 3. `process_reap_and_multivm_gc_contracts` (3 POO Layers + 4 Zero-`sed` Mutants) -/

def perPidReapAndSigchldLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_no_lost_child_status",
            expr := (v "status_lost").not },
          { name := "inv_signal_handler_async_safe",
            expr := (v "handler_took_mutex").not } ],
      QntSpec.addActions
        [ { name := "proc_fork",
            guards := [(v "proc_stage").eq (.int 0)],
            updates := [("proc_stage", .int 1)] },
          { name := "proc_child_exits",
            guards := [(v "proc_stage").ge (.int 1), (v "child_exited").not],
            updates := [("child_exited", .bool true)] },
          { name := "proc_sigchld_fires",
            guards := [v "child_exited", (v "proc_stage").lt (.int 3)],
            updates :=
              [ ("status_lost", v "status_lost"),
                ("handler_took_mutex", v "handler_took_mutex") ] },
          { name := "proc_register_device",
            guards := [(v "proc_stage").eq (.int 1)],
            updates := [("proc_stage", .int 2)] },
          { name := "proc_poll_reap",
            guards := [(v "proc_stage").eq (.int 2), v "child_exited", (v "status_lost").not],
            updates := [("proc_stage", .int 3)] } ],
      QntSpec.addVars
        [ { name := "proc_stage", ty := .int, init := .int 0 },
          { name := "child_exited", ty := .bool, init := .bool false },
          { name := "status_lost", ty := .bool, init := .bool false },
          { name := "handler_took_mutex", ty := .bool, init := .bool false } ] ]

def multiVmGcGloSnapshotLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_multivm_gc_contiguous_partition",
            expr := (((v "w0_hi").ne (.int (-1))).and ((v "w1_lo").ne (.int (-1)))).implies
              ((v "w0_hi").eq (v "w1_lo")) } ],
      QntSpec.addActions
        [ { name := "gc_take_glo_snapshot",
            guards := [(v "gc_glo_snapshot").eq (.int 0)],
            updates := [("gc_glo_snapshot", v "live_glo_count")] },
          { name := "peer_vm_alloc_glo",
            guards := [(v "live_glo_count").eq (.int 5)],
            updates := [("live_glo_count", .int 6)] },
          { name := "gc_worker0_mark",
            guards := [(v "gc_glo_snapshot").gt (.int 0), (v "w0_hi").eq (.int (-1))],
            updates := [("w0_hi", .bin .div (v "gc_glo_snapshot") (.int 2))] },
          { name := "gc_worker1_mark",
            guards := [(v "gc_glo_snapshot").gt (.int 0), (v "w1_lo").eq (.int (-1))],
            updates := [("w1_lo", .bin .div (v "gc_glo_snapshot") (.int 2))] } ],
      QntSpec.addVars
        [ { name := "live_glo_count", ty := .int, init := .int 5 },
          { name := "gc_glo_snapshot", ty := .int, init := .int 0 },
          { name := "w0_hi", ty := .int, init := .int (-1) },
          { name := "w1_lo", ty := .int, init := .int (-1) } ] ]

def shellEnvironGcSafeLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_shell_env_no_stw_deadlock",
            expr := ((((v "env_stage").eq (.int 1)).and (v "gc_requested")).not).and
              ((v "env_stw_deadlock").not) } ],
      QntSpec.addActions
        [ { name := "env_lock_and_copy",
            guards := [(v "env_stage").eq (.int 0)],
            updates := [("env_stage", .int 1)] },
          { name := "env_enter_scm_alloc",
            guards := [(v "env_stage").eq (.int 1)],
            updates :=
              [ ("env_stage", .int 2),
                ("env_stw_deadlock", v "env_stw_deadlock"),
                ("gc_requested", .bool true) ] },
          { name := "env_done",
            guards := [(v "env_stage").eq (.int 2)],
            updates := [("env_stage", .int 3)] },
          { name := "stutter", guards := [], updates := [] } ],
      QntSpec.addVars
        [ { name := "env_stage", ty := .int, init := .int 0 },
          { name := "gc_requested", ty := .bool, init := .bool false },
          { name := "env_stw_deadlock", ty := .bool, init := .bool false } ] ]

structure ProcessReapMultiVmGcSuite where
  base : Unit := ()

instance : C4Dispatch ProcessReapMultiVmGcSuite where
  precedence _ :=
    [ "ShellEnvironGcSafeLayer",
      "MultiVmGcGloSnapshotLayer",
      "PerPidReapAndSigchldLayer" ]

def processReapMultiVmGcPositiveSpec : QntSpec :=
  composeSpecByC4
    [ ("PerPidReapAndSigchldLayer", perPidReapAndSigchldLayer),
      ("MultiVmGcGloSnapshotLayer", multiVmGcGloSnapshotLayer),
      ("ShellEnvironGcSafeLayer", shellEnvironGcSafeLayer) ]
    ({} : ProcessReapMultiVmGcSuite)
    (QntSpec.empty "process_reap_and_multivm_gc_contracts")

def negSigchldStealsUnregistered : QntSpec :=
  QntSpec.deriveMutant processReapMultiVmGcPositiveSpec "neg_sigchld_steals_unregistered"
    [ QntSpec.replaceActionUpdate "proc_sigchld_fires" "status_lost"
        ((v "status_lost").or ((v "proc_stage").eq (.int 1))) ]

def negSigchldTakesMutex : QntSpec :=
  QntSpec.deriveMutant processReapMultiVmGcPositiveSpec "neg_sigchld_takes_mutex"
    [ QntSpec.replaceActionUpdate "proc_sigchld_fires" "handler_took_mutex" (.bool true) ]

def negMultivmGcLiveGloCount : QntSpec :=
  QntSpec.deriveMutant processReapMultiVmGcPositiveSpec "neg_multivm_gc_live_glo_count"
    [ QntSpec.replaceActionUpdate "gc_worker0_mark" "w0_hi"
        (.bin .div (v "live_glo_count") (.int 2)),
      QntSpec.replaceActionUpdate "gc_worker1_mark" "w1_lo"
        (.bin .div (v "live_glo_count") (.int 2)) ]

def negShellEnvLockAcrossGc : QntSpec :=
  QntSpec.deriveMutant processReapMultiVmGcPositiveSpec "neg_shell_env_lock_across_gc"
    [ QntSpec.replaceActionUpdate "env_enter_scm_alloc" "env_stw_deadlock" (.bool true) ]

theorem processReapMultiVmGc_mutants_preserve_oracle :
    (negSigchldStealsUnregistered.vars = processReapMultiVmGcPositiveSpec.vars ∧
      negSigchldStealsUnregistered.invariants = processReapMultiVmGcPositiveSpec.invariants) ∧
    (negSigchldTakesMutex.vars = processReapMultiVmGcPositiveSpec.vars ∧
      negSigchldTakesMutex.invariants = processReapMultiVmGcPositiveSpec.invariants) ∧
    (negMultivmGcLiveGloCount.vars = processReapMultiVmGcPositiveSpec.vars ∧
      negMultivmGcLiveGloCount.invariants = processReapMultiVmGcPositiveSpec.invariants) ∧
    (negShellEnvLockAcrossGc.vars = processReapMultiVmGcPositiveSpec.vars ∧
      negShellEnvLockAcrossGc.invariants = processReapMultiVmGcPositiveSpec.invariants) := by
  refine ⟨?_, ?_, ?_, ?_⟩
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
    simp only [List.mem_singleton] at hm; subst hm
    exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _

theorem processReapMultiVmGc_frame_disjoint_and_total :
    (∀ act ∈ processReapMultiVmGcPositiveSpec.actions, ∀ s ∈ processReapMultiVmGcPositiveSpec.frameVars act, s ∉ act.updatedVars) ∧
    (∀ act ∈ processReapMultiVmGcPositiveSpec.actions, ∀ s ∈ processReapMultiVmGcPositiveSpec.vars,
      s.name ∈ act.updatedVars ∨ s.name ∈ processReapMultiVmGcPositiveSpec.frameVars act) :=
  ⟨fun act _ s hv => frameVars_disjoint_updates processReapMultiVmGcPositiveSpec act s hv,
   fun act _ s hv => frameVars_cover_all_vars processReapMultiVmGcPositiveSpec act s hv⟩

def processReapMultiVmGcProjection :
    BoundedQuintProjection ContextBoundaryState ContextBoundaryEffect where
  protocol := executionContextProtocol
  positiveSpec := processReapMultiVmGcPositiveSpec
  mutants :=
    [ negSigchldStealsUnregistered,
      negSigchldTakesMutex,
      negMultivmGcLiveGloCount,
      negShellEnvLockAcrossGc ]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintOfficialWillCacheReap.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Official Gambit per-PID child reaping, async-signal-safe SIGCHLD, multi-VM GC\n" ++
    "// global snapshot, and shell environ STW-GC safety with 4 zero-sed POO mutants."

end Gambit.Common.PooQuintOfficialWillCacheReap
