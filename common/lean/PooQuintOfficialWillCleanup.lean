import PooQuintTraits

/-!
  POO-Managed Official Gambit Will/Cleanup/User-Interrupt Specification.

  Provides `will_cleanup_and_user_intr_contracts`: atomic will claim, CAS final-will
  registry compaction vs exit drain, single-execution exit cleanup, and user-interrupt
  CAS swap (4 zero-`sed` POO mutants).
-/

namespace Gambit.Common.PooQuintOfficialWillCleanup

open LeanPoo.Prototype
open LeanPoo.Object
open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open LeanPoo.Quint
open Gambit.Common.OwnershipAndPublication
open Gambit.Common.PooQuintTraits

@[inline] private def v (name : String) : QntExpr := .var name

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
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintOfficialWillCleanup.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Official Gambit will-execute CAS, final-will registry compaction, exit cleanup,\n" ++
    "// and deferred user-interrupt CAS handoff with 4 zero-sed POO mutants."

end Gambit.Common.PooQuintOfficialWillCleanup
