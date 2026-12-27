import PooQuintTraits

/-!
  POO-Managed Split PR Tracks Domain Quint Specification (`GambitProductionQuint`):
  Algebraic Effect Handler Dynamic-Environment, Tail-Resume, and Stack-Span
  Contracts (`effect_handlers_contracts`).

  Composed via C4-MOP from 2 decoupled protocol layers (deep scoped handlers +
  direct top-level tail-resumptive handlers) using pure-scalar zero-param
  actions so both TLC/Apalache AND `PooQuintEvalBridge` (`rfl`) execute the
  exact same AST (3 exhaustive TLC POO mutants).
-/

namespace Gambit.Common.PooQuintModernEffectHandlers

open LeanPoo.Prototype
open LeanPoo.Object
open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open LeanPoo.Quint
open Gambit.Common.OwnershipAndPublication
open Gambit.Common.PooQuintTraits

@[inline] private def v (name : String) : QntExpr := .var name

inductive EffectHandlersSuite
  | effectHandlers
  deriving DecidableEq

instance : C4Dispatch EffectHandlersSuite where
  precedence
    | .effectHandlers => ["tail_resumptive_handler", "deep_scoped_handler"]

-- Denv codes: 0=OUTER, 1=TRAMP, 2=TAIL_CLEANUP, 3=PARAM_REBOUND.

def deepScopedHandlerLayer : QntSpec.Mixin :=
  let nextVerExpr : QntExpr :=
    QntExpr.ite ((v "local_param_ver").lt (.int 3))
      ((v "local_param_ver").add (.int 1)) (v "local_param_ver")
  let canDirectTailExpr : QntExpr :=
    (v "in_exact_tail_pos").and ((v "local_param_ver").eq (v "ec_subk_local_ver"))
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_denv_restored_exact",
            expr := ((v "denv_mismatch").eq (.int 0)).and
              ((((v "deep_active").not).and ((v "tail_active").not)).implies
                ((v "thread_denv").eq (.int 0))) },
          { name := "inv_param_cache_coherent",
            expr := (v "cache_param_ver").eq (v "local_param_ver") },
          { name := "inv_no_memset_thrash_on_effect",
            expr := (v "memset_thrashes").eq (.int 0) },
          { name := "inv_tail_resume_sound",
            expr := ((v "unsafe_tail_resumes").eq (.int 0)).and
              ((v "rewind_frame_writes").eq (.int 0)) } ],
      QntSpec.addActions
        [ { name := "gc_evacuate_active_section",
            guards := [],
            updates := [("raw_live_spans", .int 0)] },
          { name := "enter_scoped_deep_handler",
            guards :=
              [ (v "deep_active").not,
                (v "tail_active").not,
                (v "in_handler_clause").not ],
            updates :=
              [ ("deep_active", .bool true),
                ("deep_saved_denv", v "thread_denv"),
                ("deep_non_destructive", .bool true),
                ("thread_denv", .int 1),
                ("raw_live_spans",
                  QntExpr.ite ((v "raw_live_spans").lt (.int 4))
                    ((v "raw_live_spans").add (.int 1)) (.int 4)),
                ("ec_live", .bool false),
                ("in_handler_clause", .bool false),
                ("in_exact_tail_pos", .bool false) ] },
          { name := "perform_suspend_exact_tail",
            guards := [v "deep_active", (v "in_handler_clause").not, (v "ec_live").not],
            updates :=
              [ ("in_handler_clause", .bool true),
                ("in_exact_tail_pos", .bool true),
                ("ec_live", .bool true),
                ("ec_subk_denv", v "thread_denv"),
                ("ec_subk_local_ver", v "local_param_ver"),
                ("raw_live_spans",
                  QntExpr.ite ((v "raw_live_spans").lt (.int 4))
                    ((v "raw_live_spans").add (.int 1)) (.int 4)),
                ("thread_denv", v "deep_saved_denv") ] },
          { name := "perform_suspend_non_tail",
            guards := [v "deep_active", (v "in_handler_clause").not, (v "ec_live").not],
            updates :=
              [ ("in_handler_clause", .bool true),
                ("in_exact_tail_pos", .bool false),
                ("ec_live", .bool true),
                ("ec_subk_denv", v "thread_denv"),
                ("ec_subk_local_ver", v "local_param_ver"),
                ("raw_live_spans",
                  QntExpr.ite ((v "raw_live_spans").lt (.int 4))
                    ((v "raw_live_spans").add (.int 1)) (.int 4)),
                ("thread_denv", v "deep_saved_denv") ] },
          { name := "perform_suspend_param_rebound",
            guards := [v "deep_active", (v "in_handler_clause").not, (v "ec_live").not],
            updates :=
              [ ("in_handler_clause", .bool true),
                ("in_exact_tail_pos", .bool false),
                ("ec_live", .bool true),
                ("ec_subk_denv", v "thread_denv"),
                ("ec_subk_local_ver", v "local_param_ver"),
                ("raw_live_spans",
                  QntExpr.ite ((v "raw_live_spans").lt (.int 4))
                    ((v "raw_live_spans").add (.int 1)) (.int 4)),
                ("thread_denv", .int 3),
                ("local_param_ver", nextVerExpr),
                ("cache_param_ver", nextVerExpr) ] },
          { name := "resume_effect",
            guards := [v "deep_active", v "in_handler_clause", v "ec_live"],
            updates :=
              [ ("ec_live", .bool false),
                ("in_handler_clause", .bool false),
                ("in_exact_tail_pos", .bool false),
                ("thread_denv", QntExpr.ite canDirectTailExpr (v "ec_subk_denv") (.int 1)),
                ("raw_live_spans",
                  QntExpr.ite canDirectTailExpr (v "raw_live_spans")
                    (QntExpr.ite ((v "raw_live_spans").lt (.int 4))
                      ((v "raw_live_spans").add (.int 1)) (.int 4))) ] },
          { name := "clause_return_abort",
            guards := [v "deep_active", v "in_handler_clause"],
            updates :=
              [ ("deep_active", .bool false),
                ("in_handler_clause", .bool false),
                ("in_exact_tail_pos", .bool false),
                ("ec_live", .bool false),
                ("thread_denv", v "deep_saved_denv"),
                ("local_param_ver", v "ec_subk_local_ver"),
                ("cache_param_ver", v "ec_subk_local_ver"),
                ("denv_mismatch",
                  QntExpr.ite ((v "deep_saved_denv").ne (.int 0))
                    ((v "denv_mismatch").add (.int 1)) (v "denv_mismatch")) ] },
          { name := "normal_return_deep_handler",
            guards := [v "deep_active", (v "in_handler_clause").not],
            updates :=
              [ ("deep_active", .bool false),
                ("ec_live", .bool false),
                ("thread_denv", v "deep_saved_denv"),
                ("memset_thrashes",
                  QntExpr.ite (((v "deep_non_destructive").not).and ((v "raw_live_spans").eq (.int 1)))
                    ((v "memset_thrashes").add (.int 1)) (v "memset_thrashes")),
                ("denv_mismatch",
                  QntExpr.ite ((v "deep_saved_denv").ne (.int 0))
                    ((v "denv_mismatch").add (.int 1)) (v "denv_mismatch")),
                ("in_handler_clause", .bool false),
                ("in_exact_tail_pos", .bool false) ] },
          { name := "escaping_exception_deep_handler",
            guards := [v "deep_active", (v "in_handler_clause").not],
            updates :=
              [ ("deep_active", .bool false),
                ("ec_live", .bool false),
                ("thread_denv", v "deep_saved_denv"),
                ("denv_mismatch",
                  QntExpr.ite ((v "deep_saved_denv").ne (.int 0))
                    ((v "denv_mismatch").add (.int 1)) (v "denv_mismatch")),
                ("in_handler_clause", .bool false),
                ("in_exact_tail_pos", .bool false) ] } ],
      QntSpec.addVars
        [ { name := "thread_denv", ty := .int, init := .int 0 },
          { name := "local_param_ver", ty := .int, init := .int 1 },
          { name := "cache_param_ver", ty := .int, init := .int 1 },
          { name := "raw_live_spans", ty := .int, init := .int 0 },
          { name := "in_handler_clause", ty := .bool, init := .bool false },
          { name := "in_exact_tail_pos", ty := .bool, init := .bool false },
          { name := "deep_active", ty := .bool, init := .bool false },
          { name := "deep_saved_denv", ty := .int, init := .int 0 },
          { name := "deep_non_destructive", ty := .bool, init := .bool true },
          { name := "ec_live", ty := .bool, init := .bool false },
          { name := "ec_subk_denv", ty := .int, init := .int 0 },
          { name := "ec_subk_local_ver", ty := .int, init := .int 1 },
          { name := "denv_mismatch", ty := .int, init := .int 0 },
          { name := "memset_thrashes", ty := .int, init := .int 0 },
          { name := "unsafe_tail_resumes", ty := .int, init := .int 0 },
          { name := "rewind_frame_writes", ty := .int, init := .int 0 } ] ]

def tailResumptiveHandlerLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_tail_handler_exception_safe",
            expr := ((v "leaked_tail_handler").eq (.int 0)).and
              (((v "lost_continuable_handler").eq (.int 0)).and
                (((v "tail_active").not).implies ((v "tail_handler_pushed").not))) } ],
      QntSpec.addActions
        [ { name := "enter_tail_handler_direct",
            guards :=
              [ (v "deep_active").not,
                (v "tail_active").not,
                (v "in_handler_clause").not ],
            updates :=
              [ ("tail_active", .bool true),
                ("tail_saved_denv", v "thread_denv"),
                ("tail_handler_pushed", .bool true),
                ("thread_denv", .int 2),
                ("in_handler_clause", .bool false),
                ("in_exact_tail_pos", .bool false) ] },
          { name := "continuable_exception_in_tail_handler",
            guards := [v "tail_active", v "tail_handler_pushed"],
            updates := [("tail_handler_pushed", .bool true)] },
          { name := "escaping_exception_in_tail_handler",
            guards := [v "tail_active"],
            updates :=
              [ ("tail_active", .bool false),
                ("tail_handler_pushed", .bool false),
                ("thread_denv", v "tail_saved_denv"),
                ("denv_mismatch",
                  QntExpr.ite ((v "tail_saved_denv").ne (.int 0))
                    ((v "denv_mismatch").add (.int 1)) (v "denv_mismatch")) ] },
          { name := "exit_tail_handler_direct",
            guards := [v "tail_active"],
            updates :=
              [ ("tail_active", .bool false),
                ("tail_handler_pushed", .bool false),
                ("thread_denv", v "tail_saved_denv"),
                ("denv_mismatch",
                  QntExpr.ite ((v "tail_saved_denv").ne (.int 0))
                    ((v "denv_mismatch").add (.int 1)) (v "denv_mismatch")) ] } ],
      QntSpec.addVars
        [ { name := "tail_active", ty := .bool, init := .bool false },
          { name := "tail_saved_denv", ty := .int, init := .int 0 },
          { name := "tail_handler_pushed", ty := .bool, init := .bool false },
          { name := "leaked_tail_handler", ty := .int, init := .int 0 },
          { name := "lost_continuable_handler", ty := .int, init := .int 0 } ] ]

def effectHandlersLayers : List (String × QntSpec.Mixin) :=
  [ ("deep_scoped_handler", deepScopedHandlerLayer),
    ("tail_resumptive_handler", tailResumptiveHandlerLayer) ]

def effectHandlersSpec : QntSpec :=
  composeSpecByC4 effectHandlersLayers EffectHandlersSuite.effectHandlers
    (QntSpec.empty "effect_handlers_contracts")

def negEhExitTailWithoutDenvRestore : QntSpec :=
  QntSpec.deriveMutant effectHandlersSpec "neg_eh_exit_tail_without_denv_restore"
    [QntSpec.overrideAction "exit_tail_handler_direct" (fun a =>
      { a with
        updates :=
          [ ("tail_active", .bool false),
            ("tail_handler_pushed", .bool false),
            ("denv_mismatch", (v "denv_mismatch").add (.int 1)) ] })]

def negEhDestructiveReclaimOnReturn : QntSpec :=
  QntSpec.deriveMutant effectHandlersSpec "neg_eh_destructive_reclaim_on_return"
    [QntSpec.overrideAction "normal_return_deep_handler" (fun a =>
      { a with
        guards := [v "deep_active", (v "in_handler_clause").not, (v "raw_live_spans").eq (.int 1)],
        updates :=
          [ ("deep_active", .bool false),
            ("ec_live", .bool false),
            ("thread_denv", v "deep_saved_denv"),
            ("memset_thrashes", (v "memset_thrashes").add (.int 1)),
            ("raw_live_spans", .int 0),
            ("deep_non_destructive", .bool false) ] })]

def negEhUnsafeTailResumeMismatch : QntSpec :=
  QntSpec.deriveMutant effectHandlersSpec "neg_eh_unsafe_tail_resume_mismatch"
    [QntSpec.overrideAction "resume_effect" (fun a =>
      { a with
        updates :=
          [ ("ec_live", .bool false),
            ("in_handler_clause", .bool false),
            ("in_exact_tail_pos", .bool false),
            ("thread_denv", v "ec_subk_denv"),
            ("unsafe_tail_resumes",
              QntExpr.ite
                (((v "in_exact_tail_pos").not).or
                  ((v "local_param_ver").ne (v "ec_subk_local_ver")))
                ((v "unsafe_tail_resumes").add (.int 1)) (v "unsafe_tail_resumes")) ] })]

def effectHandlersProjection :
    BoundedQuintProjection OwnershipTransferState OwnershipTransferEffect where
  protocol := ownershipTransferProtocol
  positiveSpec := effectHandlersSpec
  mutants :=
    [ negEhExitTailWithoutDenvRestore,
      negEhDestructiveReclaimOnReturn,
      negEhUnsafeTailResumeMismatch ]
  header :=
    "// AUTO-GENERATED BY `lake exe gambit-quint-emit` FROM `LeanPoo.Quint`.\n// Algebraic effect handlers, denv restoration & tail-resume contracts (3 POO mutants)."

theorem effect_handlers_frames_sound :
    ∀ a ∈ effectHandlersSpec.actions, ∀ vr ∈ effectHandlersSpec.vars,
      vr.name ∈ a.updatedVars ∨ vr.name ∈ effectHandlersSpec.frameVars a :=
  fun a _ vr hv => frameVars_cover_all_vars effectHandlersSpec a vr hv

theorem effect_handlers_mutants_preserve_oracles :
    ∀ m ∈ effectHandlersProjection.mutants,
      m.vars = effectHandlersSpec.vars ∧ m.invariants = effectHandlersSpec.invariants := by
  intro m hm
  simp only [effectHandlersProjection, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

end Gambit.Common.PooQuintModernEffectHandlers
