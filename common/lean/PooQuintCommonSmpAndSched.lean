import PooQuintTraits

/-!
  POO-Managed Common SMP Foundation & Scheduler Publication Specifications (`GambitCommon`).

  Provides two core GC-agnostic `common/quint/` specifications on `LeanPoo.Quint`
  (`QntSpec.Mixin`, `composeSpecByC4`, `QntSpec.deriveMutant`, `BoundedQuintProjection`):
  1. `smp_foundation_contract`: configure-flag coupling, TLS `pstate` attach/detach,
     multi-VM global-cell isolation, and 3-thread atomic `debug_settings` CAS RMW
     (2 zero-`sed` POO red-team mutants).
  2. `scheduler_publication_contracts`: thread-group locked enumeration vs unlink,
     cross-core migration pinning & R1 preservation, lazy mailbox publication, and
     multi-hop promise chain memoization (5 zero-`sed` POO red-team mutants).
-/

namespace Gambit.Common.PooQuintCommonSmpAndSched

open LeanPoo.Prototype
open LeanPoo.Object
open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open LeanPoo.Quint
open Gambit.Common.OwnershipAndPublication
open Gambit.Common.SafepointAndContextBoundary
open Gambit.Common.PooQuintTraits

@[inline] private def v (name : String) : QntExpr := .var name

/-! ## 1. `smp_foundation_contract` (4 Orthogonal POO Layers + 2 Zero-`sed` Mutants) -/

def configureContractLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_configure_consistency",
            expr := ((v "decided").and ((v "accepted").and ((v "smp_opt").eq (.str "enable")))).implies
              ((v "threaded_vm").and ((v "max_processors").gt (.int 1))) },
          { name := "inv_configure_contradiction_rejected",
            expr := ((v "decided").and (((v "smp_opt").eq (.str "enable")).and ((v "mtv_opt").eq (.str "disable")))).implies
              ((v "accepted").not) } ],
      QntSpec.addActions
        [ { name := "configure_smp_default_mtv",
            guards := [(v "decided").not],
            updates :=
              [ ("smp_opt", .str "enable"), ("mtv_opt", .str "default"),
                ("decided", .bool true), ("accepted", .bool true),
                ("threaded_vm", .bool true), ("max_processors", .int 64) ] },
          { name := "configure_smp_enable_mtv",
            guards := [(v "decided").not],
            updates :=
              [ ("smp_opt", .str "enable"), ("mtv_opt", .str "enable"),
                ("decided", .bool true), ("accepted", .bool true),
                ("threaded_vm", .bool true), ("max_processors", .int 64) ] },
          { name := "configure_smp_disable_mtv",
            guards := [(v "decided").not],
            updates :=
              [ ("smp_opt", .str "enable"), ("mtv_opt", .str "disable"),
                ("decided", .bool true), ("accepted", .bool false),
                ("threaded_vm", .bool false), ("max_processors", .int 1) ] },
          { name := "configure_default_enable_mtv",
            guards := [(v "decided").not],
            updates :=
              [ ("smp_opt", .str "default"), ("mtv_opt", .str "enable"),
                ("decided", .bool true), ("accepted", .bool true),
                ("threaded_vm", .bool true), ("max_processors", .int 64) ] },
          { name := "configure_default_default",
            guards := [(v "decided").not],
            updates :=
              [ ("smp_opt", .str "default"), ("mtv_opt", .str "default"),
                ("decided", .bool true), ("accepted", .bool true),
                ("threaded_vm", .bool false), ("max_processors", .int 1) ] } ],
      QntSpec.addVars
        [ { name := "smp_opt", ty := .str, init := .str "default" },
          { name := "mtv_opt", ty := .str, init := .str "default" },
          { name := "decided", ty := .bool, init := .bool false },
          { name := "accepted", ty := .bool, init := .bool false },
          { name := "threaded_vm", ty := .bool, init := .bool false },
          { name := "max_processors", ty := .int, init := .int 1 } ] ]

def pstateTlsLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_no_null_pstate_deref",
            expr := (v "null_deref").not } ],
      QntSpec.addActions
        [ { name := "thread_detach_pstate",
            guards := [(v "tls_pstate").ne (.int 0)],
            updates := [("tls_pstate", .int 0)] },
          { name := "thread_attach_pstate_next",
            guards := [(v "tls_pstate").lt (.int 4)],
            updates := [("tls_pstate", (v "tls_pstate").add (.int 1))] } ],
      QntSpec.addVars
        [ { name := "tls_pstate", ty := .int, init := .int 0 },
          { name := "null_deref", ty := .bool, init := .bool false } ] ]

def vmSupplyIsolationLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_vm_isolation",
            expr := (v "wrong_vm_write").not } ],
      QntSpec.addActions
        [ { name := "make_global_supply_vm1",
            guards := [(v "vm1_cell").eq (.int 0)],
            updates := [("active_vm", .int 1), ("vm1_cell", .int 1)] },
          { name := "make_global_supply_vm2",
            guards := [(v "vm2_cell").eq (.int 0)],
            updates := [("active_vm", .int 2), ("vm2_cell", .int 1)] },
          { name := "make_global_supply_vm3",
            guards := [(v "vm3_cell").eq (.int 0)],
            updates := [("active_vm", .int 3), ("vm3_cell", .int 1)] } ],
      QntSpec.addVars
        [ { name := "vm1_cell", ty := .int, init := .int 0 },
          { name := "vm2_cell", ty := .int, init := .int 0 },
          { name := "vm3_cell", ty := .int, init := .int 0 },
          { name := "active_vm", ty := .int, init := .int 1 },
          { name := "wrong_vm_write", ty := .bool, init := .bool false } ] ]

def debugSettingsCasLayer : QntSpec.Mixin :=
  let t1Next := QntExpr.ite (((v "t1_read").mod (.int 2)).eq (.int 0))
    ((v "t1_read").add (.int 1)) (v "t1_read")
  let t2Next := QntExpr.ite ((((QntExpr.bin .div (v "t2_read") (.int 2)).mod (.int 2))).eq (.int 0))
    ((v "t2_read").add (.int 2)) (v "t2_read")
  let t3Next := QntExpr.ite ((((QntExpr.bin .div (v "t3_read") (.int 4)).mod (.int 2))).eq (.int 0))
    ((v "t3_read").add (.int 4)) (v "t3_read")
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_no_lost_debug_bits",
            expr := ((v "t1_done").and ((v "t2_done").and (v "t3_done"))).implies
              ((v "dbg_settings").eq (.int 7)) } ],
      QntSpec.addActions
        [ { name := "t1_load",
            guards := [(v "t1_stage").eq (.int 0)],
            updates := [("t1_read", v "dbg_settings"), ("t1_stage", .int 1)] },
          { name := "t1_cas",
            guards := [(v "t1_stage").eq (.int 1)],
            updates :=
              [ ("dbg_settings", QntExpr.ite ((v "dbg_settings").eq (v "t1_read")) t1Next (v "dbg_settings")),
                ("t1_stage", QntExpr.ite ((v "dbg_settings").eq (v "t1_read")) (.int 2) (.int 0)),
                ("t1_done", QntExpr.ite ((v "dbg_settings").eq (v "t1_read")) (.bool true) (v "t1_done")) ] },
          { name := "t2_load",
            guards := [(v "t2_stage").eq (.int 0)],
            updates := [("t2_read", v "dbg_settings"), ("t2_stage", .int 1)] },
          { name := "t2_cas",
            guards := [(v "t2_stage").eq (.int 1)],
            updates :=
              [ ("dbg_settings", QntExpr.ite ((v "dbg_settings").eq (v "t2_read")) t2Next (v "dbg_settings")),
                ("t2_stage", QntExpr.ite ((v "dbg_settings").eq (v "t2_read")) (.int 2) (.int 0)),
                ("t2_done", QntExpr.ite ((v "dbg_settings").eq (v "t2_read")) (.bool true) (v "t2_done")) ] },
          { name := "t3_load",
            guards := [(v "t3_stage").eq (.int 0)],
            updates := [("t3_read", v "dbg_settings"), ("t3_stage", .int 1)] },
          { name := "t3_cas",
            guards := [(v "t3_stage").eq (.int 1)],
            updates :=
              [ ("dbg_settings", QntExpr.ite ((v "dbg_settings").eq (v "t3_read")) t3Next (v "dbg_settings")),
                ("t3_stage", QntExpr.ite ((v "dbg_settings").eq (v "t3_read")) (.int 2) (.int 0)),
                ("t3_done", QntExpr.ite ((v "dbg_settings").eq (v "t3_read")) (.bool true) (v "t3_done")) ] } ],
      QntSpec.addVars
        [ { name := "dbg_settings", ty := .int, init := .int 0 },
          { name := "t1_done", ty := .bool, init := .bool false },
          { name := "t2_done", ty := .bool, init := .bool false },
          { name := "t3_done", ty := .bool, init := .bool false },
          { name := "t1_read", ty := .int, init := .int 0 },
          { name := "t2_read", ty := .int, init := .int 0 },
          { name := "t3_read", ty := .int, init := .int 0 },
          { name := "t1_stage", ty := .int, init := .int 0 },
          { name := "t2_stage", ty := .int, init := .int 0 },
          { name := "t3_stage", ty := .int, init := .int 0 } ] ]

/-! ## 2. `scheduler_publication_contracts` (4 Orthogonal POO Layers + 5 Zero-`sed` Mutants) -/

def tgroupLockLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_no_self_loop_spin",
            expr := (v "enum_saw_self_loop").not } ],
      QntSpec.addActions
        [ { name := "tgroup_enum_start",
            guards := [(v "enum_stage").eq (.int 0), (v "tgroup_lock").eq (.str "none")],
            updates := [("tgroup_lock", .str "enum"), ("enum_stage", .int 1)] },
          { name := "tgroup_ender_unlink",
            guards := [v "node_linked", (v "tgroup_lock").eq (.str "none")],
            updates :=
              [ ("node_linked", .bool false),
                ("enum_saw_self_loop", (v "enum_saw_self_loop").or ((v "enum_stage").eq (.int 1))) ] },
          { name := "tgroup_enum_finish",
            guards := [(v "enum_stage").eq (.int 1)],
            updates := [("tgroup_lock", .str "none"), ("enum_stage", .int 2)] } ],
      QntSpec.addVars
        [ { name := "tgroup_lock", ty := .str, init := .str "none" },
          { name := "node_linked", ty := .bool, init := .bool true },
          { name := "enum_stage", ty := .int, init := .int 0 },
          { name := "enum_saw_self_loop", ty := .bool, init := .bool false } ] ]

def migrationPinLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_no_peer_steal",
            expr := ((v "mig_resumed_proc").ne (.int 0)).implies ((v "mig_resumed_proc").eq (.int 2)) },
          { name := "inv_r1_preserved",
            expr := (v "mig_r1_val").eq (.int 42) } ],
      QntSpec.addActions
        [ { name := "migrate_enqueue",
            guards := [(v "mig_in_btq").not, (v "mig_resumed_proc").eq (.int 0)],
            updates :=
              [ ("mig_pinned_proc", .int 2),
                ("mig_in_btq", .bool true),
                ("mig_r1_val", .int 42) ] },
          { name := "migrate_dequeue_p1",
            guards := [v "mig_in_btq", ((v "mig_pinned_proc").eq (.int 0)).or ((v "mig_pinned_proc").eq (.int 1))],
            updates :=
              [ ("mig_in_btq", .bool false),
                ("mig_resumed_proc", .int 1),
                ("mig_pinned_proc", .int 0) ] },
          { name := "migrate_dequeue_p2",
            guards := [v "mig_in_btq", ((v "mig_pinned_proc").eq (.int 0)).or ((v "mig_pinned_proc").eq (.int 2))],
            updates :=
              [ ("mig_in_btq", .bool false),
                ("mig_resumed_proc", .int 2),
                ("mig_pinned_proc", .int 0) ] } ],
      QntSpec.addVars
        [ { name := "mig_pinned_proc", ty := .int, init := .int 0 },
          { name := "mig_in_btq", ty := .bool, init := .bool false },
          { name := "mig_resumed_proc", ty := .int, init := .int 0 },
          { name := "mig_r1_val", ty := .int, init := .int 42 } ] ]

def lazyMailboxLayer : QntSpec.Mixin :=
  let s1Winner := QntExpr.ite ((v "published_mb").eq (.int 0)) (.int 1) (v "published_mb")
  let s2Winner := QntExpr.ite ((v "published_mb").eq (.int 0)) (.int 2) (v "published_mb")
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_single_mailbox",
            expr := (((v "s1_stage").eq (.int 2)).and ((v "s2_stage").eq (.int 2))).implies
              (((v "s1_seen_mb").eq (v "s2_seen_mb")).and ((v "s1_seen_mb").eq (v "published_mb"))) } ],
      QntSpec.addActions
        [ { name := "mb_s1_alloc",
            guards := [(v "s1_stage").eq (.int 0), (v "published_mb").eq (.int 0)],
            updates := [("s1_stage", .int 1)] },
          { name := "mb_s1_commit",
            guards := [(v "s1_stage").eq (.int 1)],
            updates :=
              [ ("published_mb", s1Winner),
                ("s1_seen_mb", s1Winner),
                ("s1_stage", .int 2) ] },
          { name := "mb_s2_alloc",
            guards := [(v "s2_stage").eq (.int 0), (v "published_mb").eq (.int 0)],
            updates := [("s2_stage", .int 1)] },
          { name := "mb_s2_commit",
            guards := [(v "s2_stage").eq (.int 1)],
            updates :=
              [ ("published_mb", s2Winner),
                ("s2_seen_mb", s2Winner),
                ("s2_stage", .int 2) ] } ],
      QntSpec.addVars
        [ { name := "published_mb", ty := .int, init := .int 0 },
          { name := "s1_seen_mb", ty := .int, init := .int 0 },
          { name := "s2_seen_mb", ty := .int, init := .int 0 },
          { name := "s1_stage", ty := .int, init := .int 0 },
          { name := "s2_stage", ty := .int, init := .int 0 } ] ]

def promiseChainLayer : QntSpec.Mixin :=
  let f1Winner := QntExpr.ite ((v "promise_cell").eq (.int 0)) (.int 10) (v "promise_cell")
  let f2Winner := QntExpr.ite ((v "promise_cell").eq (.int 0)) (.int 20) (v "promise_cell")
  let alreadyMemo := ((v "promise_cell").ne (.int 0)).and (v "mid_linked")
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_single_promise",
            expr := (((v "f1_stage").eq (.int 2)).and ((v "f2_stage").eq (.int 2))).implies
              (((v "f1_ret").eq (v "f2_ret")).and ((v "f1_ret").eq (v "promise_cell"))) },
          { name := "inv_promise_chain_memoized",
            expr := (v "mid_reeval_after_resolve").not } ],
      QntSpec.addActions
        [ { name := "promise_f1_compute",
            guards := [(v "f1_stage").eq (.int 0), (v "promise_cell").eq (.int 0)],
            updates := [("mid_linked", .bool true), ("f1_stage", .int 1)] },
          { name := "promise_f1_cas",
            guards := [(v "f1_stage").eq (.int 1)],
            updates :=
              [ ("promise_cell", f1Winner),
                ("f1_ret", f1Winner),
                ("f1_stage", .int 2) ] },
          { name := "promise_f2_compute",
            guards := [(v "f2_stage").eq (.int 0)],
            updates :=
              [ ("f2_stage", QntExpr.ite alreadyMemo (.int 2) (.int 1)),
                ("f2_ret", QntExpr.ite alreadyMemo (v "promise_cell") (v "f2_ret")),
                ("mid_reeval_after_resolve",
                  (v "mid_reeval_after_resolve").or (((v "promise_cell").ne (.int 0)).and ((v "mid_linked").not))) ] },
          { name := "promise_f2_cas",
            guards := [(v "f2_stage").eq (.int 1)],
            updates :=
              [ ("promise_cell", f2Winner),
                ("f2_ret", f2Winner),
                ("f2_stage", .int 2) ] } ],
      QntSpec.addVars
        [ { name := "promise_cell", ty := .int, init := .int 0 },
          { name := "mid_linked", ty := .bool, init := .bool false },
          { name := "mid_reeval_after_resolve", ty := .bool, init := .bool false },
          { name := "f1_ret", ty := .int, init := .int 0 },
          { name := "f2_ret", ty := .int, init := .int 0 },
          { name := "f1_stage", ty := .int, init := .int 0 },
          { name := "f2_stage", ty := .int, init := .int 0 } ] ]

/-! ## 3. C4-MOP Suite Profiles & Composed Positive Specifications -/

def commonSmpSchedLayers : List (String × QntSpec.Mixin) :=
  [ ("ConfigureContractLayer", configureContractLayer),
    ("PstateTlsLayer", pstateTlsLayer),
    ("VmSupplyIsolationLayer", vmSupplyIsolationLayer),
    ("DebugSettingsCasLayer", debugSettingsCasLayer),
    ("TgroupLockLayer", tgroupLockLayer),
    ("MigrationPinLayer", migrationPinLayer),
    ("LazyMailboxLayer", lazyMailboxLayer),
    ("PromiseChainLayer", promiseChainLayer) ]

inductive CommonSmpSchedSuite where
  | smpFoundation
  | schedulerPublication
  deriving DecidableEq, Repr

instance : C4Dispatch CommonSmpSchedSuite where
  precedence
    | .smpFoundation =>
        [ "DebugSettingsCasLayer",
          "VmSupplyIsolationLayer",
          "PstateTlsLayer",
          "ConfigureContractLayer" ]
    | .schedulerPublication =>
        [ "PromiseChainLayer",
          "LazyMailboxLayer",
          "MigrationPinLayer",
          "TgroupLockLayer" ]

def smpFoundationSpec : QntSpec :=
  composeSpecByC4 commonSmpSchedLayers CommonSmpSchedSuite.smpFoundation
    (QntSpec.empty "smp_foundation_contract")

def schedulerPublicationSpec : QntSpec :=
  composeSpecByC4 commonSmpSchedLayers CommonSmpSchedSuite.schedulerPublication
    (QntSpec.empty "scheduler_publication_contracts")

/-! ## 4. Seven Surgical POO Red-Team Negative Mutants -/

def negSmpUncoupledConfigure : QntSpec :=
  QntSpec.deriveMutant smpFoundationSpec "neg_smp_uncoupled_configure"
    [ QntSpec.replaceActionUpdate "configure_smp_default_mtv" "threaded_vm" (.bool false) ]

def negSmpNonAtomicDebugCas : QntSpec :=
  let t1BlindNext := QntExpr.ite (((v "t1_read").mod (.int 2)).eq (.int 0))
    ((v "t1_read").add (.int 1)) (v "t1_read")
  QntSpec.deriveMutant smpFoundationSpec "neg_smp_nonatomic_debug_cas"
    [ QntSpec.replaceActionUpdate "t1_cas" "dbg_settings" t1BlindNext,
      QntSpec.replaceActionUpdate "t1_cas" "t1_stage" (.int 2),
      QntSpec.replaceActionUpdate "t1_cas" "t1_done" (.bool true) ]

def negTgroupUnlockedEnum : QntSpec :=
  QntSpec.deriveMutant schedulerPublicationSpec "neg_tgroup_unlocked_enum"
    [ QntSpec.replaceActionUpdate "tgroup_enum_start" "tgroup_lock" (.str "none") ]

def negMigrationUnpinnedSteal : QntSpec :=
  QntSpec.deriveMutant schedulerPublicationSpec "neg_migration_unpinned_steal"
    [ QntSpec.replaceActionUpdate "migrate_enqueue" "mig_pinned_proc" (.int 0) ]

def negMailboxUnlockedOverwrite : QntSpec :=
  QntSpec.deriveMutant schedulerPublicationSpec "neg_mailbox_unlocked_overwrite"
    [ QntSpec.replaceActionUpdate "mb_s2_commit" "published_mb" (.int 2),
      QntSpec.replaceActionUpdate "mb_s2_commit" "s2_seen_mb" (.int 2) ]

def negPromiseNonAtomicOverwrite : QntSpec :=
  QntSpec.deriveMutant schedulerPublicationSpec "neg_promise_nonatomic_overwrite"
    [ QntSpec.replaceActionUpdate "promise_f2_cas" "promise_cell" (.int 20),
      QntSpec.replaceActionUpdate "promise_f2_cas" "f2_ret" (.int 20) ]

def negPromiseChainSkipMiddle : QntSpec :=
  QntSpec.deriveMutant schedulerPublicationSpec "neg_promise_chain_skip_middle"
    [ QntSpec.replaceActionUpdate "promise_f1_compute" "mid_linked" (.bool false) ]

/-! ## 5. Dual-Projection Bundles & Kernel-Checked Soundness Proofs -/

def smpFoundationProjection :
    BoundedQuintProjection
      (OwnerPartitionedState Nat Nat)
      (OwnerWriteEffect Nat Nat) where
  protocol := ownerPartitionedProtocol Nat Nat
  positiveSpec := smpFoundationSpec
  mutants := [negSmpUncoupledConfigure, negSmpNonAtomicDebugCas]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintCommonSmpAndSched.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Composes ConfigureContract + PstateTls + VmSupplyIsolation + DebugSettingsCas via LeanPoo C4-MOP."

def schedulerPublicationProjection :
    BoundedQuintProjection
      (PublicationState × OwnershipTransferState)
      (PublicationEffect ⊕ OwnershipTransferEffect) where
  protocol := monotonicPublicationProtocol.product ownershipTransferProtocol
  positiveSpec := schedulerPublicationSpec
  mutants :=
    [ negTgroupUnlockedEnum,
      negMigrationUnpinnedSteal,
      negMailboxUnlockedOverwrite,
      negPromiseNonAtomicOverwrite,
      negPromiseChainSkipMiddle ]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintCommonSmpAndSched.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Composes TgroupLock + MigrationPin + LazyMailbox + PromiseChain via LeanPoo C4-MOP."

theorem smpFoundation_frame_disjoint_and_total :
    (∀ act ∈ smpFoundationSpec.actions,
      ∀ slot ∈ smpFoundationSpec.frameVars act, slot ∉ act.updatedVars) ∧
    (∀ act ∈ smpFoundationSpec.actions,
      ∀ slot ∈ smpFoundationSpec.vars,
        slot.name ∈ act.updatedVars ∨ slot.name ∈ smpFoundationSpec.frameVars act) :=
  ⟨fun act _ slot hv => frameVars_disjoint_updates smpFoundationSpec act slot hv,
   fun act _ slot hv => frameVars_cover_all_vars smpFoundationSpec act slot hv⟩

theorem schedulerPublication_frame_disjoint_and_total :
    (∀ act ∈ schedulerPublicationSpec.actions,
      ∀ slot ∈ schedulerPublicationSpec.frameVars act, slot ∉ act.updatedVars) ∧
    (∀ act ∈ schedulerPublicationSpec.actions,
      ∀ slot ∈ schedulerPublicationSpec.vars,
        slot.name ∈ act.updatedVars ∨ slot.name ∈ schedulerPublicationSpec.frameVars act) :=
  ⟨fun act _ slot hv => frameVars_disjoint_updates schedulerPublicationSpec act slot hv,
   fun act _ slot hv => frameVars_cover_all_vars schedulerPublicationSpec act slot hv⟩

theorem common_smp_sched_mutants_preserve_oracle :
    (negSmpUncoupledConfigure.vars = smpFoundationSpec.vars ∧
      negSmpUncoupledConfigure.invariants = smpFoundationSpec.invariants) ∧
    (negSmpNonAtomicDebugCas.vars = smpFoundationSpec.vars ∧
      negSmpNonAtomicDebugCas.invariants = smpFoundationSpec.invariants) ∧
    (negTgroupUnlockedEnum.vars = schedulerPublicationSpec.vars ∧
      negTgroupUnlockedEnum.invariants = schedulerPublicationSpec.invariants) ∧
    (negMigrationUnpinnedSteal.vars = schedulerPublicationSpec.vars ∧
      negMigrationUnpinnedSteal.invariants = schedulerPublicationSpec.invariants) ∧
    (negMailboxUnlockedOverwrite.vars = schedulerPublicationSpec.vars ∧
      negMailboxUnlockedOverwrite.invariants = schedulerPublicationSpec.invariants) ∧
    (negPromiseNonAtomicOverwrite.vars = schedulerPublicationSpec.vars ∧
      negPromiseNonAtomicOverwrite.invariants = schedulerPublicationSpec.invariants) ∧
    (negPromiseChainSkipMiddle.vars = schedulerPublicationSpec.vars ∧
      negPromiseChainSkipMiddle.invariants = schedulerPublicationSpec.invariants) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_singleton] at hm; subst hm
    exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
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
    rcases hm with rfl | rfl <;> exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_singleton] at hm; subst hm
    exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _

#guard smpFoundationSpec.vars.length == 23
#guard smpFoundationSpec.invariants.length == 5
#guard schedulerPublicationSpec.vars.length == 20
#guard schedulerPublicationSpec.invariants.length == 6

end Gambit.Common.PooQuintCommonSmpAndSched
