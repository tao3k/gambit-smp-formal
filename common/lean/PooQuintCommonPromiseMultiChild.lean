import PooQuintTraits

/-!
  POO-Managed Common Multi-Child Promise Specification (`GambitCommon`).

  Provides `promise_multi_child_contracts`: multi-child concurrent promise forwarding
  isolation and compiled `___FORCE1` acquire-load visibility (2 zero-`sed` POO
  red-team mutants) composed via `LeanPoo.Quint` (`QntSpec.Mixin`, `composeSpecByC4`,
  `QntSpec.deriveMutant`, `BoundedQuintProjection`).
-/

namespace Gambit.Common.PooQuintCommonPromiseMultiChild

open LeanPoo.Prototype
open LeanPoo.Object
open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open LeanPoo.Quint
open Gambit.Common.OwnershipAndPublication
open Gambit.Common.PooQuintTraits

@[inline] private def v (name : String) : QntExpr := .var name

/-! ## 1. `promise_multi_child_contracts` (2 Composable POO Layers + 2 Zero-`sed` Mutants) -/

def promiseMultiChildLayer : QntSpec.Mixin :=
  let resolvedRoot :=
    QntExpr.ite ((v "root_slot1").eq (.str "fwd_a")) (v "a_val")
      (QntExpr.ite ((v "root_slot1").eq (.str "fwd_b")) (v "b_val") (v "root_val"))
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_independent_a",
            expr := ((v "a_val").eq (.int 0)).or ((v "a_val").eq (.int 10)) },
          { name := "inv_independent_b",
            expr := ((v "b_val").eq (.int 0)).or ((v "b_val").eq (.int 20)) },
          { name := "inv_root_agreement",
            expr := (((v "t1_stage").eq (.int 3)).and ((v "t2_stage").eq (.int 3))).implies
              ((v "t1_ret").eq (v "t2_ret")) } ],
      QntSpec.addActions
        [ { name := "t1_enter_root",
            guards := [(v "t1_stage").eq (.int 0), (v "root_slot1").eq (.str "t_root")],
            updates := [("t1_stage", .int 1)] },
          { name := "t2_enter_root",
            guards := [(v "t2_stage").eq (.int 0), (v "root_slot1").eq (.str "t_root")],
            updates := [("t2_stage", .int 1)] },
          { name := "t1_return_a",
            guards := [(v "t1_stage").eq (.int 1)],
            updates :=
              [ ("t1_stage", .int 2),
                ("root_slot1", QntExpr.ite ((v "root_slot1").eq (.str "t_root")) (.str "fwd_a") (v "root_slot1")),
                ("mid_slot1", QntExpr.ite ((v "root_slot1").eq (.str "t_root")) (.str "fwd_a") (v "mid_slot1")) ] },
          { name := "t2_return_b",
            guards := [(v "t2_stage").eq (.int 1)],
            updates :=
              [ ("t2_stage", .int 2),
                ("root_slot1", QntExpr.ite ((v "root_slot1").eq (.str "t_root")) (.str "fwd_b") (v "root_slot1")) ] },
          { name := "resolve_a",
            guards := [(v "a_val").eq (.int 0), (v "a_slot1").eq (.str "thunk")],
            updates :=
              [ ("a_payload_ready", .bool true),
                ("a_val", .int 10),
                ("a_slot1", .str "resolved"),
                ("root_val", QntExpr.ite (((v "root_slot1").eq (.str "fwd_a")).and ((v "root_val").eq (.int 0)))
                  (.int 10) (v "root_val")) ] },
          { name := "resolve_b",
            guards :=
              [ (v "b_val").eq (.int 0),
                ((v "b_slot1").eq (.str "thunk")).or ((v "b_slot1").eq (.str "fwd_root")) ],
            updates :=
              [ ("b_payload_ready", .bool true),
                ("b_val", .int 20),
                ("b_slot1", .str "resolved"),
                ("root_val", QntExpr.ite
                  ((((v "root_slot1").eq (.str "fwd_b")).or ((v "b_slot1").eq (.str "fwd_root"))).and
                    ((v "root_val").eq (.int 0)))
                  (.int 20) (v "root_val")),
                ("a_val", QntExpr.ite
                  (((v "a_slot1").eq (.str "fwd_root")).and ((v "b_slot1").eq (.str "fwd_root")))
                  (.int 20) (v "a_val")) ] },
          { name := "t1_finish",
            guards := [(v "t1_stage").eq (.int 2), resolvedRoot.ne (.int 0)],
            updates := [("t1_ret", resolvedRoot), ("t1_stage", .int 3)] },
          { name := "t2_finish",
            guards := [(v "t2_stage").eq (.int 2), resolvedRoot.ne (.int 0)],
            updates := [("t2_ret", resolvedRoot), ("t2_stage", .int 3)] } ],
      QntSpec.addVars
        [ { name := "root_slot1", ty := .str, init := .str "t_root" },
          { name := "a_slot1", ty := .str, init := .str "thunk" },
          { name := "b_slot1", ty := .str, init := .str "thunk" },
          { name := "a_val", ty := .int, init := .int 0 },
          { name := "b_val", ty := .int, init := .int 0 },
          { name := "root_val", ty := .int, init := .int 0 },
          { name := "a_payload_ready", ty := .bool, init := .bool false },
          { name := "b_payload_ready", ty := .bool, init := .bool false },
          { name := "mid_slot1", ty := .str, init := .str "t_mid" },
          { name := "mid_reeval", ty := .bool, init := .bool false },
          { name := "t1_stage", ty := .int, init := .int 0 },
          { name := "t2_stage", ty := .int, init := .int 0 },
          { name := "t1_ret", ty := .int, init := .int 0 },
          { name := "t2_ret", ty := .int, init := .int 0 } ] ]

def force1AcquireLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_force1_visibility",
            expr := (v "fast_reader_saw_uninit").not } ],
      QntSpec.addActions
        [ { name := "force1_fast_read",
            guards := [((v "a_val").ne (.int 0)).or ((v "b_val").ne (.int 0))],
            updates := [("fast_reader_saw_uninit", v "fast_reader_saw_uninit")] } ],
      QntSpec.addVars
        [ { name := "fast_reader_saw_uninit", ty := .bool, init := .bool false } ] ]

structure PromiseMultiChildSuite where
  base : Unit := ()

instance : C4Dispatch PromiseMultiChildSuite where
  precedence _ := ["Force1AcquireLayer", "PromiseMultiChildLayer"]

def promiseMultiChildSpec : QntSpec :=
  composeSpecByC4
    [ ("PromiseMultiChildLayer", promiseMultiChildLayer),
      ("Force1AcquireLayer", force1AcquireLayer) ]
    ({} : PromiseMultiChildSuite)
    (QntSpec.empty "promise_multi_child_contracts")

def negPromiseDestructiveChildMerge : QntSpec :=
  QntSpec.deriveMutant promiseMultiChildSpec "neg_promise_destructive_child_merge"
    [ QntSpec.replaceActionUpdate "t1_return_a" "root_slot1" (v "root_slot1"),
      QntSpec.replaceActionUpdate "t1_return_a" "a_slot1"
        (QntExpr.ite ((v "a_slot1").eq (.str "thunk")) (.str "fwd_root") (v "a_slot1")),
      QntSpec.replaceActionUpdate "t2_return_b" "root_slot1" (v "root_slot1"),
      QntSpec.replaceActionUpdate "t2_return_b" "b_slot1"
        (QntExpr.ite ((v "b_slot1").eq (.str "thunk")) (.str "fwd_root") (v "b_slot1")) ]

def negPromiseForce1PlainLoad : QntSpec :=
  QntSpec.deriveMutant promiseMultiChildSpec "neg_promise_force1_plain_load"
    [ QntSpec.replaceActionUpdate "force1_fast_read" "fast_reader_saw_uninit" (.bool true) ]

def promiseMultiChildProjection :
    BoundedQuintProjection PublicationState PublicationEffect where
  protocol := monotonicPublicationProtocol
  positiveSpec := promiseMultiChildSpec
  mutants := [negPromiseDestructiveChildMerge, negPromiseForce1PlainLoad]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintCommonPromiseMultiChild.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Composes PromiseMultiChild + Force1Acquire via LeanPoo C4-MOP."

theorem promiseMultiChild_frame_disjoint_and_total :
    (∀ act ∈ promiseMultiChildSpec.actions,
      ∀ slot ∈ promiseMultiChildSpec.frameVars act, slot ∉ act.updatedVars) ∧
    (∀ act ∈ promiseMultiChildSpec.actions,
      ∀ slot ∈ promiseMultiChildSpec.vars,
        slot.name ∈ act.updatedVars ∨ slot.name ∈ promiseMultiChildSpec.frameVars act) :=
  ⟨fun act _ slot hv => frameVars_disjoint_updates promiseMultiChildSpec act slot hv,
   fun act _ slot hv => frameVars_cover_all_vars promiseMultiChildSpec act slot hv⟩

theorem promiseMultiChild_mutants_preserve_oracle :
    (negPromiseDestructiveChildMerge.vars = promiseMultiChildSpec.vars ∧
      negPromiseDestructiveChildMerge.invariants = promiseMultiChildSpec.invariants) ∧
    (negPromiseForce1PlainLoad.vars = promiseMultiChildSpec.vars ∧
      negPromiseForce1PlainLoad.invariants = promiseMultiChildSpec.invariants) := by
  refine ⟨?_, ?_⟩
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_singleton] at hm; subst hm
    exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _

#guard promiseMultiChildSpec.vars.length == 15
#guard promiseMultiChildSpec.invariants.length == 4

end Gambit.Common.PooQuintCommonPromiseMultiChild
