import PooQuintTraits

/-!
  POO-Managed Split PR Tracks Domain Quint Specification (`GambitProductionQuint`):
  Structured Fiber Nurseries (`fiber_nursery_contracts`) with cooperative
  cancellation, automatic cancellation on first error, strict `active == 0`
  quiescence before nursery exit, and scheduler/context guards.
  Upgrades all negative mutants from single-path TypeScript `run` tests to
  exhaustive TLC POO-derived negative modules (3 POO mutants).
-/

namespace Gambit.Common.PooQuintModernFiberNursery

open LeanPoo.Prototype
open LeanPoo.Object
open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open LeanPoo.Quint
open Gambit.Common.OwnershipAndPublication
open Gambit.Common.PooQuintTraits

@[inline] private def v (name : String) : QntExpr := .var name

def fiberNurserySpec : QntSpec :=
  let children := QntExpr.var "CHILDREN"
  let cParam : QntParam := { name := "c", ty := .int, domain := children }
  let boolParam (nm : String) : QntParam :=
    { name := nm, ty := .bool, domain := .setLit [.bool false, .bool true] }
  let layer : QntSpec.Mixin :=
    composeMixins
      [ QntSpec.addConsts
          [ { name := "CHILDREN", value := .setLit [.int 0, .int 1, .int 2] } ],
        QntSpec.addInvariants
          [ { name := "inv_error_implies_cancelled",
              expr := (v "has_err").implies (v "cancelled") },
            { name := "inv_no_exit_with_active_children",
              expr := (v "exited_with_active_children").not },
            { name := "inv_exit_implies_all_children_done",
              expr := (v "nursery_exited").implies
                (((v "active").eq (.int 0)).and
                  (children.forall1 "c" (((v "child_state").get (v "c")).ne (.int 0)))) },
            { name := "inv_error_preserved",
              expr := (v "lost_error_on_cancel").not },
            { name := "inv_guards_clean",
              expr := ((v "crashed_null_ctx").not).and ((v "corrupted_foreign_sched").not) } ],
        QntSpec.addActions
          [ { name := "cancel_nursery",
              guards := [(v "nursery_exited").not],
              updates := [("cancelled", .bool true)] },
            { name := "child_complete_normal",
              params := [cParam],
              guards := [((v "child_state").get (v "c")).eq (.int 0)],
              updates :=
                [ ("child_state", (v "child_state").set (v "c") (.int 1)),
                  ("active", (v "active").sub (.int 1)) ] },
            { name := "child_observe_cancel_and_exit",
              params := [cParam],
              guards := [((v "child_state").get (v "c")).eq (.int 0), v "cancelled"],
              updates :=
                [ ("child_state", (v "child_state").set (v "c") (.int 2)),
                  ("active", (v "active").sub (.int 1)) ] },
            { name := "child_abort_with_error",
              params := [cParam],
              guards := [((v "child_state").get (v "c")).eq (.int 0)],
              updates :=
                [ ("child_state", (v "child_state").set (v "c") (.int 3)),
                  ("active", (v "active").sub (.int 1)),
                  ("cancelled", .bool true),
                  ("has_err", .bool true),
                  ("first_err_child",
                    QntExpr.ite ((v "has_err").not) (v "c") (v "first_err_child")) ] },
            { name := "parent_finish_body",
              guards := [(v "parent_body_done").not],
              updates :=
                [ ("parent_body_done", .bool true),
                  ("active", (v "active").sub (.int 1)) ] },
            { name := "nursery_exit",
              guards :=
                [ v "parent_body_done",
                  (v "nursery_exited").not,
                  (v "active").eq (.int 0) ],
              updates :=
                [ ("nursery_exited", .bool true),
                  ("exited_with_active_children",
                    (v "exited_with_active_children").or ((v "active").ne (.int 0))),
                  ("lost_error_on_cancel",
                    (v "lost_error_on_cancel").or
                      ((v "has_err").and ((v "first_err_child").eq (.int (-1))))) ] },
            { name := "guarded_yield",
              params := [boolParam "callerInFiber"],
              guards := [],
              updates := [("crashed_null_ctx", v "crashed_null_ctx")] },
            { name := "guarded_spawn",
              params := [boolParam "sameSched"],
              guards := [],
              updates := [("corrupted_foreign_sched", v "corrupted_foreign_sched")] } ],
        QntSpec.addVars
          [ { name := "child_state", ty := .map .int .int,
              init := children.mapBy1 "_" (.int 0) },
            { name := "active", ty := .int, init := .int 4 },
            { name := "cancelled", ty := .bool, init := .bool false },
            { name := "has_err", ty := .bool, init := .bool false },
            { name := "first_err_child", ty := .int, init := .int (-1) },
            { name := "parent_body_done", ty := .bool, init := .bool false },
            { name := "nursery_exited", ty := .bool, init := .bool false },
            { name := "exited_with_active_children", ty := .bool, init := .bool false },
            { name := "lost_error_on_cancel", ty := .bool, init := .bool false },
            { name := "crashed_null_ctx", ty := .bool, init := .bool false },
            { name := "corrupted_foreign_sched", ty := .bool, init := .bool false } ] ]
  QntSpec.stack [layer] (QntSpec.empty "fiber_nursery_contracts")

def negFnChildAbortNoCancel : QntSpec :=
  QntSpec.deriveMutant fiberNurserySpec "neg_fn_child_abort_no_cancel"
    [QntSpec.overrideAction "child_abort_with_error" (fun a =>
      { a with
        updates :=
          [ ("child_state", (v "child_state").set (v "c") (.int 3)),
            ("active", (v "active").sub (.int 1)),
            ("has_err", .bool true),
            ("first_err_child",
              QntExpr.ite ((v "has_err").not) (v "c") (v "first_err_child")) ] })]

def negFnExitEarlyOnCancel : QntSpec :=
  QntSpec.deriveMutant fiberNurserySpec "neg_fn_exit_early_on_cancel"
    [QntSpec.overrideAction "nursery_exit" (fun a =>
      { a with
        guards := [v "cancelled", (v "active").gt (.int 0)],
        updates :=
          [ ("nursery_exited", .bool true),
            ("exited_with_active_children", .bool true) ] })]

def negFnYieldOutsideFiberNullCtx : QntSpec :=
  QntSpec.deriveMutant fiberNurserySpec "neg_fn_yield_outside_fiber_null_ctx"
    [QntSpec.overrideAction "guarded_yield" (fun a =>
      { a with
        guards := [(v "callerInFiber").not],
        updates := [("crashed_null_ctx", .bool true)] })]

def fiberNurseryProjection :
    BoundedQuintProjection OwnershipTransferState OwnershipTransferEffect where
  protocol := ownershipTransferProtocol
  positiveSpec := fiberNurserySpec
  mutants := [negFnChildAbortNoCancel, negFnExitEarlyOnCancel, negFnYieldOutsideFiberNullCtx]
  header :=
    "// AUTO-GENERATED BY `lake exe gambit-quint-emit` FROM `LeanPoo.Quint`.\n// Structured fiber nurseries, cooperative cancel & unwind guards (3 POO mutants)."

theorem fiber_nursery_frames_sound :
    ∀ a ∈ fiberNurserySpec.actions, ∀ vr ∈ fiberNurserySpec.vars,
      vr.name ∈ a.updatedVars ∨ vr.name ∈ fiberNurserySpec.frameVars a :=
  fun a _ vr hv => frameVars_cover_all_vars fiberNurserySpec a vr hv

theorem fiber_nursery_mutants_preserve_oracles :
    ∀ m ∈ fiberNurseryProjection.mutants,
      m.vars = fiberNurserySpec.vars ∧ m.invariants = fiberNurserySpec.invariants := by
  intro m hm
  simp only [fiberNurseryProjection, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

end Gambit.Common.PooQuintModernFiberNursery
