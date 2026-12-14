import PooQuintTraits

/-!
  POO-Managed Thread Abandonment & Lock-Order Specification (`GambitCommon`).

  Provides `thread_abandonment_lock_order`: three-stage thread termination visibility
  (`cont=#t` barrier -> `btq` abandonment -> `end-condvar` clear), concurrent peer
  termination, late joiners, and canonical mutex-signal handoff across 3 threads
  (`1 < 2 < 3`) with 4 zero-`sed` POO red-team mutants.
-/

namespace Gambit.Common.PooQuintCommonAbandonLockOrder

open LeanPoo.Prototype
open LeanPoo.Object
open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open LeanPoo.Quint
open Gambit.Common.OwnershipAndPublication
open Gambit.Common.PooQuintTraits

@[inline] private def v (name : String) : QntExpr := .var name

private def tAliveOf (tid : QntExpr) : QntExpr :=
  .ite (tid.eq (.int 1)) (v "t1_alive")
    (.ite (tid.eq (.int 2)) (v "t2_alive") (v "t3_alive"))

private def tExitingOf (tid : QntExpr) : QntExpr :=
  .ite (tid.eq (.int 1)) (v "t1_exiting")
    (.ite (tid.eq (.int 2)) (v "t2_exiting") (v "t3_exiting"))

private def tHolderOf (tid : QntExpr) : QntExpr :=
  .ite (tid.eq (.int 1)) (v "t1_holder")
    (.ite (tid.eq (.int 2)) (v "t2_holder") (v "t3_holder"))

def abandonScenarioLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addActions
        [ { name := "choose_waiter_1",
            guards := [(v "waiter_picked").not],
            updates := [("m_waiter", .int 1), ("waiter_picked", .bool true)] },
          { name := "choose_waiter_3",
            guards := [(v "waiter_picked").not],
            updates := [("m_waiter", .int 3), ("waiter_picked", .bool true)] },
          { name := "choose_new_owner_0",
            guards := [v "waiter_picked", (v "configured").not],
            updates := [("waiter_new_owner", .int 0), ("configured", .bool true)] },
          { name := "choose_new_owner_1",
            guards := [v "waiter_picked", (v "configured").not],
            updates := [("waiter_new_owner", .int 1), ("configured", .bool true)] },
          { name := "choose_new_owner_2",
            guards := [v "waiter_picked", (v "configured").not],
            updates := [("waiter_new_owner", .int 2), ("configured", .bool true)] },
          { name := "choose_new_owner_3",
            guards := [v "waiter_picked", (v "configured").not],
            updates := [("waiter_new_owner", .int 3), ("configured", .bool true)] },
          { name := "peer_t1_terminates",
            guards :=
              [ v "configured", (v "peer_ender_done").not,
                (v "m_owner").ne (.int 1),
                (v "t1_holder").eq (.str "none"),
                (v "btq_holder").eq (.str "none") ],
            updates :=
              [ ("t1_alive", .bool false), ("t1_exiting", .bool true),
                ("peer_ender_done", .bool true) ] },
          { name := "peer_t3_terminates",
            guards :=
              [ v "configured", (v "peer_ender_done").not,
                (v "m_owner").ne (.int 3),
                (v "t3_holder").eq (.str "none"),
                (v "btq_holder").eq (.str "none") ],
            updates :=
              [ ("t3_alive", .bool false), ("t3_exiting", .bool true),
                ("peer_ender_done", .bool true) ] } ],
      QntSpec.addVars
        [ { name := "t1_alive", ty := .bool, init := .bool true },
          { name := "t2_alive", ty := .bool, init := .bool true },
          { name := "t3_alive", ty := .bool, init := .bool true },
          { name := "t1_exiting", ty := .bool, init := .bool false },
          { name := "t2_exiting", ty := .bool, init := .bool false },
          { name := "t3_exiting", ty := .bool, init := .bool false },
          { name := "m_owner", ty := .int, init := .int 2 },
          { name := "m2_owner", ty := .int, init := .int 0 },
          { name := "m_waiter", ty := .int, init := .int 1 },
          { name := "waiter_new_owner", ty := .int, init := .int 2 },
          { name := "waiter_picked", ty := .bool, init := .bool false },
          { name := "configured", ty := .bool, init := .bool false },
          { name := "btq_holder", ty := .str, init := .str "none" },
          { name := "t1_holder", ty := .str, init := .str "none" },
          { name := "t2_holder", ty := .str, init := .str "none" },
          { name := "t3_holder", ty := .str, init := .str "none" },
          { name := "peer_ender_done", ty := .bool, init := .bool false } ] ]

def abandonThreeStageLayer : QntSpec.Mixin :=
  let stillOwner := (v "m_owner").eq (.int 2)
  let noCanOwn :=
    ((v "waiter_new_owner").ne (.int 0)).and
      ((tAliveOf (v "waiter_new_owner")).and ((tExitingOf (v "waiter_new_owner")).not))
  let newMOwner :=
    .ite stillOwner.not (v "m_owner")
      (.ite ((v "m_waiter").eq (.int 0)) (.int 0)
        (.ite noCanOwn (v "waiter_new_owner") (.int 0)))
  let holdsAnyThread :=
    ((v "t1_holder").eq (.str "ender")).or
      (((v "t2_holder").eq (.str "ender")).or ((v "t3_holder").eq (.str "ender")))
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_lock_hierarchy",
            expr := (v "lock_hierarchy_violation").not },
          { name := "inv_no_self_deadlock",
            expr := (v "self_deadlock_violation").not },
          { name := "inv_live_or_abandoned_owner",
            expr := ((v "ender_stage").eq (.int 4)).implies
              ((((v "m_owner").eq (.int 0)).or (tAliveOf (v "m_owner"))).and
                (((v "m2_owner").eq (.int 0)).or (tAliveOf (v "m2_owner")))) },
          { name := "inv_late_joiner_sees_all_abandoned",
            expr := (v "join_saw_unabandoned").not } ],
      QntSpec.addActions
        [ { name := "ender_begin_end",
            guards :=
              [ v "configured", (v "ender_stage").eq (.int 0),
                (v "t2_holder").eq (.str "none") ],
            updates :=
              [ ("t2_exiting", .bool true), ("ender_stage", .int 1) ] },
          { name := "ender_lock_btq",
            guards :=
              [ (v "ender_stage").eq (.int 1),
                (v "btq_holder").eq (.str "none") ],
            updates :=
              [ ("btq_holder", .str "ender"),
                ("lock_hierarchy_violation", (v "lock_hierarchy_violation").or holdsAnyThread),
                ("ender_stage", .int 2) ] },
          { name := "ender_abandon_transfer",
            guards :=
              [ (v "ender_stage").eq (.int 2),
                (v "btq_holder").eq (.str "ender"),
                (v "t1_holder").eq (.str "none"),
                (v "t2_holder").eq (.str "none"),
                (v "t3_holder").eq (.str "none") ],
            updates :=
              [ ("m_owner", newMOwner),
                ("m_waiter", .ite stillOwner (.int 0) (v "m_waiter")),
                ("btq_holder", .str "none"),
                ("ender_stage", .int 3) ] },
          { name := "ender_publish_end_cv",
            guards :=
              [ (v "ender_stage").eq (.int 3),
                (v "t2_holder").eq (.str "none") ],
            updates :=
              [ ("t2_alive", .bool false), ("ender_stage", .int 4) ] },
          { name := "concurrent_mutex_link_m2",
            guards :=
              [ v "configured", (v "ender_stage").ge (.int 3),
                (v "late_link_done").not ],
            updates :=
              [ ("m2_owner", .ite ((v "t2_alive").and ((v "t2_exiting").not)) (.int 2) (.int 0)),
                ("late_link_done", .bool true) ] },
          { name := "late_joiner_observe",
            guards :=
              [ v "configured", (v "late_join_done").not,
                (v "t2_alive").not ],
            updates :=
              [ ("late_join_done", .bool true),
                ("join_saw_unabandoned", ((v "m_owner").eq (.int 2)).or ((v "m2_owner").eq (.int 2))) ] } ],
      QntSpec.addVars
        [ { name := "lock_hierarchy_violation", ty := .bool, init := .bool false },
          { name := "self_deadlock_violation", ty := .bool, init := .bool false },
          { name := "join_saw_unabandoned", ty := .bool, init := .bool false },
          { name := "late_link_done", ty := .bool, init := .bool false },
          { name := "late_join_done", ty := .bool, init := .bool false },
          { name := "ender_stage", ty := .int, init := .int 0 } ] ]

def signalerCanonicalHandoffLayer : QntSpec.Mixin :=
  let needTwo :=
    ((v "waiter_new_owner").ne (.int 0)).and ((v "waiter_new_owner").ne (v "m_waiter"))
  let noCanOwn :=
    ((v "waiter_new_owner").ne (.int 0)).and
      ((tAliveOf (v "waiter_new_owner")).and ((tExitingOf (v "waiter_new_owner")).not))
  let noUnlocked :=
    .ite needTwo ((tHolderOf (v "waiter_new_owner")).eq (.str "none")) (.bool true)
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_canonical_order",
            expr := (v "canonical_order_violation").not } ],
      QntSpec.addActions
        [ { name := "signaler_lock_btq",
            guards :=
              [ v "configured", (v "sig_stage").eq (.int 0),
                (v "btq_holder").eq (.str "none"),
                (v "m_waiter").ne (.int 0),
                (tHolderOf (v "m_waiter")).eq (.str "none") ],
            updates :=
              [ ("btq_holder", .str "signaler"),
                ("t1_holder", .ite ((v "m_waiter").eq (.int 1)) (.str "signaler") (v "t1_holder")),
                ("t2_holder", .ite ((v "m_waiter").eq (.int 2)) (.str "signaler") (v "t2_holder")),
                ("t3_holder", .ite ((v "m_waiter").eq (.int 3)) (.str "signaler") (v "t3_holder")),
                ("sig_stage", .int 1) ] },
          { name := "signaler_canonical_handoff",
            guards :=
              [ (v "sig_stage").eq (.int 1),
                (v "btq_holder").eq (.str "signaler"),
                (tHolderOf (v "m_waiter")).eq (.str "signaler"),
                noUnlocked ],
            updates :=
              [ ("m_owner", .ite noCanOwn (v "waiter_new_owner") (.int 0)),
                ("m_waiter", .int 0),
                ("btq_holder", .str "none"),
                ("t1_holder", .str "none"),
                ("t2_holder", .str "none"),
                ("t3_holder", .str "none"),
                ("sig_stage", .int 3) ] },
          { name := "done_stutter",
            guards :=
              [ v "configured", (v "ender_stage").eq (.int 4),
                ((v "sig_stage").eq (.int 3)).or
                  (((v "sig_stage").eq (.int 0)).and ((v "m_waiter").eq (.int 0))) ],
            updates := [] } ],
      QntSpec.addVars
        [ { name := "canonical_order_violation", ty := .bool, init := .bool false },
          { name := "sig_stage", ty := .int, init := .int 0 } ] ]

structure ThreadAbandonmentSuite where
  base : Unit := ()

instance : C4Dispatch ThreadAbandonmentSuite where
  precedence _ := ["SignalerCanonicalHandoffLayer", "AbandonThreeStageLayer", "AbandonScenarioLayer"]

def abandonLayers : List (String × QntSpec.Mixin) :=
  [ ("AbandonScenarioLayer", abandonScenarioLayer),
    ("AbandonThreeStageLayer", abandonThreeStageLayer),
    ("SignalerCanonicalHandoffLayer", signalerCanonicalHandoffLayer) ]

def threadAbandonmentSpec : QntSpec :=
  composeSpecByC4 abandonLayers ({} : ThreadAbandonmentSuite)
    (QntSpec.empty "thread_abandonment_lock_order")

def negAbandonLockOrderInversion : QntSpec :=
  QntSpec.deriveMutant threadAbandonmentSpec "neg_abandon_lock_order_inversion"
    [ QntSpec.replaceActionUpdate "ender_begin_end" "t2_holder" (.str "ender") ]

def negAbandonEarlyEndCvClear : QntSpec :=
  QntSpec.deriveMutant threadAbandonmentSpec "neg_abandon_early_end_cv_clear"
    [ QntSpec.replaceActionUpdate "ender_begin_end" "t2_alive" (.bool false) ]

def negAbandonMissingContBarrier : QntSpec :=
  QntSpec.deriveMutant threadAbandonmentSpec "neg_abandon_missing_cont_barrier"
    [ QntSpec.replaceActionUpdate "ender_begin_end" "t2_exiting" (.bool false) ]

def negAbandonNoncanonicalHandoff : QntSpec :=
  let needTwo :=
    ((v "waiter_new_owner").ne (.int 0)).and ((v "waiter_new_owner").ne (v "m_waiter"))
  QntSpec.deriveMutant threadAbandonmentSpec "neg_abandon_noncanonical_handoff"
    [ QntSpec.replaceActionUpdate "signaler_canonical_handoff" "canonical_order_violation"
        ((v "canonical_order_violation").or (needTwo.and ((v "waiter_new_owner").lt (v "m_waiter")))) ]

def threadAbandonmentProjection :
    BoundedQuintProjection OwnershipTransferState OwnershipTransferEffect where
  protocol := ownershipTransferProtocol
  positiveSpec := threadAbandonmentSpec
  mutants :=
    [ negAbandonLockOrderInversion,
      negAbandonEarlyEndCvClear,
      negAbandonMissingContBarrier,
      negAbandonNoncanonicalHandoff ]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintCommonAbandonLockOrder.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Composes AbandonScenario + AbandonThreeStage + SignalerCanonicalHandoff via LeanPoo C4-MOP."

theorem threadAbandonment_frame_disjoint_and_total :
    (∀ act ∈ threadAbandonmentSpec.actions,
      ∀ slot ∈ threadAbandonmentSpec.frameVars act, slot ∉ act.updatedVars) ∧
    (∀ act ∈ threadAbandonmentSpec.actions,
      ∀ slot ∈ threadAbandonmentSpec.vars,
        slot.name ∈ act.updatedVars ∨ slot.name ∈ threadAbandonmentSpec.frameVars act) :=
  ⟨fun act _ slot hv => frameVars_disjoint_updates threadAbandonmentSpec act slot hv,
   fun act _ slot hv => frameVars_cover_all_vars threadAbandonmentSpec act slot hv⟩

theorem threadAbandonment_mutants_preserve_oracle :
    (negAbandonLockOrderInversion.vars = threadAbandonmentSpec.vars ∧
      negAbandonLockOrderInversion.invariants = threadAbandonmentSpec.invariants) ∧
    (negAbandonEarlyEndCvClear.vars = threadAbandonmentSpec.vars ∧
      negAbandonEarlyEndCvClear.invariants = threadAbandonmentSpec.invariants) ∧
    (negAbandonMissingContBarrier.vars = threadAbandonmentSpec.vars ∧
      negAbandonMissingContBarrier.invariants = threadAbandonmentSpec.invariants) ∧
    (negAbandonNoncanonicalHandoff.vars = threadAbandonmentSpec.vars ∧
      negAbandonNoncanonicalHandoff.invariants = threadAbandonmentSpec.invariants) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_singleton] at hm; subst hm
    exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_singleton] at hm; subst hm
    exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_singleton] at hm; subst hm
    exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_singleton] at hm; subst hm
    exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _

#guard threadAbandonmentSpec.vars.length == 25
#guard threadAbandonmentSpec.invariants.length == 5

end Gambit.Common.PooQuintCommonAbandonLockOrder
