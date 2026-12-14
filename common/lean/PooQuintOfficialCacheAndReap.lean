import PooQuintTraits

/-!
  POO-Managed Official Gambit Cache/Handler/OS-DB and Process-Reap/Multi-VM-GC Specs.

  Provides two `official-gambit/quint/` specifications on `LeanPoo.Quint`:
  1. `cache_handler_and_os_db_contracts`: reciprocal-cache dynwind-armed CAS ownership
     and monotonic precision, handler-table CAS spinlock, and OS user-DB leaf mutex
     (4 POO mutants).
  2. `process_reap_and_multivm_gc_contracts`: per-PID child reaping across fork/register
     gap, async-signal-safe SIGCHLD, multi-VM GC global count snapshot, and shell environ
     lock release before STW GC (4 POO mutants).
-/

namespace Gambit.Common.PooQuintOfficialCacheAndReap

open LeanPoo.Prototype
open LeanPoo.Object
open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open LeanPoo.Quint
open Gambit.Common.SafepointAndContextBoundary
open Gambit.Common.PooQuintTraits

@[inline] private def v (name : String) : QntExpr := .var name

/-! ## 1. `cache_handler_and_os_db_contracts` (3 POO Layers + 4 Zero-`sed` Mutants) -/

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
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintOfficialCacheAndReap.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Official Gambit reciprocal-cache CAS ownership, handler-table spinlock, and OS\n" ++
    "// user-DB leaf mutex contracts with 4 zero-sed POO mutants."

/-! ## 2. `process_reap_and_multivm_gc_contracts` (3 POO Layers + 4 Zero-`sed` Mutants) -/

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
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintOfficialCacheAndReap.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Official Gambit per-PID child reaping, async-signal-safe SIGCHLD, multi-VM GC\n" ++
    "// global snapshot, and shell environ STW-GC safety with 4 zero-sed POO mutants."

end Gambit.Common.PooQuintOfficialCacheAndReap
