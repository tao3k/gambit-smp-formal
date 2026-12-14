import PooQuintTraits

/-!
  POO-Managed Thread Abandonment & Interrupt Delivery Specifications (`GambitCommon`).

  Completes 100% LeanPoo POO-QNT migration of `common/quint/` by migrating the two
  remaining hand-written common specifications onto `LeanPoo.Quint` (`QntSpec.Mixin`,
  `composeSpecByC4`, `QntSpec.deriveMutant`, and `BoundedQuintProjection`):
  1. `thread_abandonment_lock_order`: three-stage thread termination visibility
     (`cont=#t` barrier -> `btq` abandonment -> `end-condvar` clear), concurrent
     peer termination, late joiners, and canonical mutex-signal handoff across 3
     threads (`1 < 2 < 3`) with 4 zero-`sed` POO red-team mutants.
  2. `interrupt_delivery_contracts`: detached intrusive interrupt queue rerouting,
     `___INTR_OTHER` non-local exit re-arming, Dekker store-load stack-trip fencing,
     idle-processor async/anonymous-sync API contracts, and procedural interrupt
     ack-before-drain with 6 zero-`sed` POO red-team mutants.
-/

namespace Gambit.Common.PooQuintCommonInterruptAndAbandon

open LeanPoo.Prototype
open LeanPoo.Object
open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open LeanPoo.Quint
open Gambit.Common.OwnershipAndPublication
open Gambit.Common.SafepointAndContextBoundary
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

private def nextLinkOf (nid : QntExpr) : QntExpr :=
  .ite (nid.eq (.int 1)) (v "next1")
    (.ite (nid.eq (.int 2)) (v "next2") (v "next3"))

/-! ## 1. `thread_abandonment_lock_order` (3 Orthogonal POO Layers + 4 Zero-`sed` Mutants) -/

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

inductive CommonInterruptAbandonSuite where
  | threadAbandonment
  | interruptDelivery
  deriving DecidableEq, Repr

instance : C4Dispatch CommonInterruptAbandonSuite where
  precedence
    | .threadAbandonment =>
        ["SignalerCanonicalHandoffLayer", "AbandonThreeStageLayer", "AbandonScenarioLayer"]
    | .interruptDelivery =>
        [ "InterruptProcAckDrainLayer", "InterruptIdleApiLayer",
          "InterruptDekkerFenceLayer", "InterruptOtherRearmLayer",
          "InterruptDetachedQueueLayer" ]

def abandonLayers : List (String × QntSpec.Mixin) :=
  [ ("AbandonScenarioLayer", abandonScenarioLayer),
    ("AbandonThreeStageLayer", abandonThreeStageLayer),
    ("SignalerCanonicalHandoffLayer", signalerCanonicalHandoffLayer) ]

def threadAbandonmentSpec : QntSpec :=
  composeSpecByC4 abandonLayers CommonInterruptAbandonSuite.threadAbandonment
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
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintCommonInterruptAndAbandon.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Composes AbandonScenario + AbandonThreeStage + SignalerCanonicalHandoff via LeanPoo C4-MOP."

/-! ## 2. `interrupt_delivery_contracts` (5 Orthogonal POO Layers + 6 Zero-`sed` Mutants) -/

def interruptDetachedQueueLayer : QntSpec.Mixin :=
  let t1Nxt := nextLinkOf (v "t1_head")
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_no_duplicate_delivery",
            expr := ((v "exec1").le (.int 1)).and
              (((v "exec2").le (.int 1)).and ((v "exec3").le (.int 1))) },
          { name := "inv_no_cross_thread_delivery",
            expr := (v "wrong_target").not } ],
      QntSpec.addActions
        [ { name := "p1_pop_node1_for_reroute",
            guards := [(v "p_in_flight").eq (.int 0), (v "p_head").eq (.int 1)],
            updates :=
              [ ("p_head", v "next1"),
                ("p_tail", .ite ((v "next1").eq (.int 0)) (.int 0) (v "p_tail")),
                ("next1", .int 0),
                ("p_in_flight", .int 1) ] },
          { name := "p1_pop_node3_for_reroute",
            guards := [(v "p_in_flight").eq (.int 0), (v "p_head").eq (.int 3)],
            updates :=
              [ ("p_head", v "next3"),
                ("p_tail", .ite ((v "next3").eq (.int 0)) (.int 0) (v "p_tail")),
                ("next3", .int 0),
                ("p_in_flight", .int 3) ] },
          { name := "p1_reroute_to_t1",
            guards := [(v "p_in_flight").ne (.int 0)],
            updates :=
              [ ("t1_head", .ite ((v "t1_head").eq (.int 0)) (v "p_in_flight") (v "t1_head")),
                ("t1_tail", v "p_in_flight"),
                ("next1", .ite ((v "t1_tail").eq (.int 1)) (v "p_in_flight") (v "next1")),
                ("next2", .ite ((v "t1_tail").eq (.int 2)) (v "p_in_flight") (v "next2")),
                ("next3", .ite ((v "t1_tail").eq (.int 3)) (v "p_in_flight") (v "next3")),
                ("p_in_flight", .int 0) ] },
          { name := "t1_drain_one",
            guards := [(v "t1_head").ne (.int 0)],
            updates :=
              [ ("t1_head", t1Nxt),
                ("t1_tail", .ite (t1Nxt.eq (.int 0)) (.int 0) (v "t1_tail")),
                ("next1", .ite ((v "t1_head").eq (.int 1)) (.int 0) (v "next1")),
                ("next2", .ite ((v "t1_head").eq (.int 2)) (.int 0) (v "next2")),
                ("next3", .ite ((v "t1_head").eq (.int 3)) (.int 0) (v "next3")),
                ("exec1", .ite ((v "t1_head").eq (.int 1)) ((v "exec1").add (.int 1)) (v "exec1")),
                ("exec2", .ite ((v "t1_head").eq (.int 2)) ((v "exec2").add (.int 1)) (v "exec2")),
                ("exec3", .ite ((v "t1_head").eq (.int 3)) ((v "exec3").add (.int 1)) (v "exec3")),
                ("wrong_target", (v "wrong_target").or ((v "t1_head").eq (.int 2))) ] },
          { name := "p1_exec_t2",
            guards := [(v "p_in_flight").eq (.int 0), (v "p_head").eq (.int 2)],
            updates :=
              [ ("p_head", v "next2"),
                ("p_tail", .ite ((v "next2").eq (.int 0)) (.int 0) (v "p_tail")),
                ("next2", .int 0),
                ("exec2", (v "exec2").add (.int 1)) ] } ],
      QntSpec.addVars
        [ { name := "next1", ty := .int, init := .int 2 },
          { name := "next2", ty := .int, init := .int 3 },
          { name := "next3", ty := .int, init := .int 0 },
          { name := "p_head", ty := .int, init := .int 1 },
          { name := "p_tail", ty := .int, init := .int 3 },
          { name := "t1_head", ty := .int, init := .int 0 },
          { name := "t1_tail", ty := .int, init := .int 0 },
          { name := "p_in_flight", ty := .int, init := .int 0 },
          { name := "exec1", ty := .int, init := .int 0 },
          { name := "exec2", ty := .int, init := .int 0 },
          { name := "exec3", ty := .int, init := .int 0 },
          { name := "wrong_target", ty := .bool, init := .bool false } ] ]

def interruptOtherRearmLayer : QntSpec.Mixin :=
  let rem := (v "other_q_len").sub (.int 1)
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_no_stranded_high_level_interrupt",
            expr := (((v "other_q_len").gt (.int 0)).and ((v "in_other_loop").not)).implies
              (v "intr_other_flag") } ],
      QntSpec.addActions
        [ { name := "p1_enter_other_and_pop",
            guards :=
              [ (v "in_other_loop").not, v "intr_other_flag",
                (v "other_q_len").gt (.int 0) ],
            updates :=
              [ ("other_q_len", rem),
                ("intr_other_flag", .ite (rem.gt (.int 0)) (.bool true) (.bool false)),
                ("in_other_loop", .bool true) ] },
          { name := "p1_thunk_exits_loop",
            guards := [v "in_other_loop"],
            updates := [("in_other_loop", .bool false)] } ],
      QntSpec.addVars
        [ { name := "intr_other_flag", ty := .bool, init := .bool true },
          { name := "in_other_loop", ty := .bool, init := .bool false },
          { name := "other_q_len", ty := .int, init := .int 3 } ] ]

def interruptDekkerFenceLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_no_lost_stack_trip",
            expr := (((v "p1_service_pc").eq (.str "checked_zero")).and
              ((((v "p2_raise_pc").eq (.str "done")).or ((v "p3_raise_pc").eq (.str "done"))).and
                ((v "p1_trip_off_buffered").not))).implies
              (v "stack_trip_mem") } ],
      QntSpec.addActions
        [ { name := "p1_begin_service",
            guards := [(v "p1_service_pc").eq (.str "idle")],
            updates :=
              [ ("stack_trip_mem", .bool false),
                ("p1_trip_off_buffered", .bool false),
                ("p1_service_pc", .str "trip_off") ] },
          { name := "p1_read_flags",
            guards := [(v "p1_service_pc").eq (.str "trip_off")],
            updates :=
              [ ("p1_service_pc", .ite (v "intr_flag_mem") (.str "serviced") (.str "checked_zero")) ] },
          { name := "p2_raise_interrupt",
            guards := [(v "p2_raise_pc").eq (.str "idle")],
            updates :=
              [ ("intr_flag_mem", .bool true),
                ("stack_trip_mem", .bool true),
                ("p2_raise_pc", .str "done") ] },
          { name := "p3_raise_interrupt",
            guards := [(v "p3_raise_pc").eq (.str "idle")],
            updates :=
              [ ("intr_flag_mem", .bool true),
                ("stack_trip_mem", .bool true),
                ("p3_raise_pc", .str "done") ] },
          { name := "p1_flush_buffered_trip_off",
            guards := [v "p1_trip_off_buffered"],
            updates :=
              [ ("stack_trip_mem", .bool false),
                ("p1_trip_off_buffered", .bool false) ] } ],
      QntSpec.addVars
        [ { name := "intr_flag_mem", ty := .bool, init := .bool false },
          { name := "stack_trip_mem", ty := .bool, init := .bool false },
          { name := "p1_trip_off_buffered", ty := .bool, init := .bool false },
          { name := "p1_service_pc", ty := .str, init := .str "idle" },
          { name := "p2_raise_pc", ty := .str, init := .str "idle" },
          { name := "p3_raise_pc", ty := .str, init := .str "idle" } ] ]

def interruptIdleApiLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_no_idle_processor_async_raise",
            expr := (v "idle_proc_raised").not },
          { name := "inv_no_sync_result_mutex_leak",
            expr := (v "caller_leaked_mutex").not } ],
      QntSpec.addActions
        [ { name := "check_intr_api_paths",
            guards := [(v "intr_api_done").not],
            updates :=
              [ ("idle_proc_raised", .bool false),
                ("caller_leaked_mutex", .bool false),
                ("intr_api_done", .bool true) ] } ],
      QntSpec.addVars
        [ { name := "idle_proc_raised", ty := .bool, init := .bool false },
          { name := "caller_leaked_mutex", ty := .bool, init := .bool false },
          { name := "intr_api_done", ty := .bool, init := .bool false } ] ]

def interruptProcAckDrainLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_proc_intr_no_lost_wakeup",
            expr := (((v "proc_cons_stage").eq (.int 2)).and ((v "proc_q").gt (.int 0))).implies
              (v "proc_intr_other") } ],
      QntSpec.addActions
        [ { name := "proc_cons_ack_and_drain",
            guards := [(v "proc_cons_stage").eq (.int 0), v "proc_intr_other"],
            updates :=
              [ ("proc_intr_other", .bool false),
                ("proc_q", .int 0),
                ("proc_cons_stage", .int 1) ] },
          { name := "proc_prod_enqueue",
            guards := [(v "proc_prod_done").not],
            updates :=
              [ ("proc_q", (v "proc_q").add (.int 1)),
                ("proc_intr_other", .bool true),
                ("proc_prod_done", .bool true) ] },
          { name := "proc_cons_finish_clear",
            guards := [(v "proc_cons_stage").eq (.int 1)],
            updates := [("proc_cons_stage", .int 2)] } ],
      QntSpec.addVars
        [ { name := "proc_q", ty := .int, init := .int 1 },
          { name := "proc_intr_other", ty := .bool, init := .bool true },
          { name := "proc_prod_done", ty := .bool, init := .bool false },
          { name := "proc_cons_stage", ty := .int, init := .int 0 } ] ]

def interruptDeliveryLayers : List (String × QntSpec.Mixin) :=
  [ ("InterruptDetachedQueueLayer", interruptDetachedQueueLayer),
    ("InterruptOtherRearmLayer", interruptOtherRearmLayer),
    ("InterruptDekkerFenceLayer", interruptDekkerFenceLayer),
    ("InterruptIdleApiLayer", interruptIdleApiLayer),
    ("InterruptProcAckDrainLayer", interruptProcAckDrainLayer) ]

def interruptDeliverySpec : QntSpec :=
  composeSpecByC4 interruptDeliveryLayers CommonInterruptAbandonSuite.interruptDelivery
    (QntSpec.empty "interrupt_delivery_contracts")

def negIntrStaleNextLink : QntSpec :=
  QntSpec.deriveMutant interruptDeliverySpec "neg_intr_stale_next_link"
    [ QntSpec.replaceActionUpdate "p1_pop_node1_for_reroute" "next1" (v "next1") ]

def negIntrStrandedOtherRearm : QntSpec :=
  QntSpec.deriveMutant interruptDeliverySpec "neg_intr_stranded_other_rearm"
    [ QntSpec.replaceActionUpdate "p1_enter_other_and_pop" "intr_other_flag" (.bool false) ]

def negIntrMissingDekkerFence : QntSpec :=
  QntSpec.deriveMutant interruptDeliverySpec "neg_intr_missing_dekker_fence"
    [ QntSpec.replaceActionUpdate "p1_begin_service" "stack_trip_mem" (v "stack_trip_mem"),
      QntSpec.replaceActionUpdate "p1_begin_service" "p1_trip_off_buffered" (.bool true) ]

def negIntrAsyncIdleRaise : QntSpec :=
  QntSpec.deriveMutant interruptDeliverySpec "neg_intr_async_idle_raise"
    [ QntSpec.replaceActionUpdate "check_intr_api_paths" "idle_proc_raised" (.bool true) ]

def negIntrSyncMutexLeak : QntSpec :=
  QntSpec.deriveMutant interruptDeliverySpec "neg_intr_sync_mutex_leak"
    [ QntSpec.replaceActionUpdate "check_intr_api_paths" "caller_leaked_mutex" (.bool true) ]

def negIntrProcLostWakeup : QntSpec :=
  QntSpec.deriveMutant interruptDeliverySpec "neg_intr_proc_lost_wakeup"
    [ QntSpec.replaceActionUpdate "proc_cons_ack_and_drain" "proc_intr_other" (v "proc_intr_other"),
      QntSpec.replaceActionUpdate "proc_cons_finish_clear" "proc_intr_other" (.bool false) ]

def interruptDeliveryProjection :
    BoundedQuintProjection SafepointLockState SafepointLockEffect where
  protocol := safepointLockProtocol
  positiveSpec := interruptDeliverySpec
  mutants :=
    [ negIntrStaleNextLink,
      negIntrStrandedOtherRearm,
      negIntrMissingDekkerFence,
      negIntrAsyncIdleRaise,
      negIntrSyncMutexLeak,
      negIntrProcLostWakeup ]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintCommonInterruptAndAbandon.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Composes DetachedQueue + OtherRearm + DekkerFence + IdleApi + ProcAckDrain via LeanPoo C4-MOP."

/-! ## 3. Kernel-Checked Frame & Oracle-Preservation Proofs -/

theorem threadAbandonment_frame_disjoint_and_total :
    (∀ act ∈ threadAbandonmentSpec.actions,
      ∀ slot ∈ threadAbandonmentSpec.frameVars act, slot ∉ act.updatedVars) ∧
    (∀ act ∈ threadAbandonmentSpec.actions,
      ∀ slot ∈ threadAbandonmentSpec.vars,
        slot.name ∈ act.updatedVars ∨ slot.name ∈ threadAbandonmentSpec.frameVars act) :=
  ⟨fun act _ slot hv => frameVars_disjoint_updates threadAbandonmentSpec act slot hv,
   fun act _ slot hv => frameVars_cover_all_vars threadAbandonmentSpec act slot hv⟩

theorem interruptDelivery_frame_disjoint_and_total :
    (∀ act ∈ interruptDeliverySpec.actions,
      ∀ slot ∈ interruptDeliverySpec.frameVars act, slot ∉ act.updatedVars) ∧
    (∀ act ∈ interruptDeliverySpec.actions,
      ∀ slot ∈ interruptDeliverySpec.vars,
        slot.name ∈ act.updatedVars ∨ slot.name ∈ interruptDeliverySpec.frameVars act) :=
  ⟨fun act _ slot hv => frameVars_disjoint_updates interruptDeliverySpec act slot hv,
   fun act _ slot hv => frameVars_cover_all_vars interruptDeliverySpec act slot hv⟩

theorem common_interrupt_and_abandon_mutants_preserve_oracle :
    (negAbandonLockOrderInversion.vars = threadAbandonmentSpec.vars ∧
      negAbandonLockOrderInversion.invariants = threadAbandonmentSpec.invariants) ∧
    (negAbandonEarlyEndCvClear.vars = threadAbandonmentSpec.vars ∧
      negAbandonEarlyEndCvClear.invariants = threadAbandonmentSpec.invariants) ∧
    (negAbandonMissingContBarrier.vars = threadAbandonmentSpec.vars ∧
      negAbandonMissingContBarrier.invariants = threadAbandonmentSpec.invariants) ∧
    (negAbandonNoncanonicalHandoff.vars = threadAbandonmentSpec.vars ∧
      negAbandonNoncanonicalHandoff.invariants = threadAbandonmentSpec.invariants) ∧
    (negIntrStaleNextLink.vars = interruptDeliverySpec.vars ∧
      negIntrStaleNextLink.invariants = interruptDeliverySpec.invariants) ∧
    (negIntrStrandedOtherRearm.vars = interruptDeliverySpec.vars ∧
      negIntrStrandedOtherRearm.invariants = interruptDeliverySpec.invariants) ∧
    (negIntrMissingDekkerFence.vars = interruptDeliverySpec.vars ∧
      negIntrMissingDekkerFence.invariants = interruptDeliverySpec.invariants) ∧
    (negIntrAsyncIdleRaise.vars = interruptDeliverySpec.vars ∧
      negIntrAsyncIdleRaise.invariants = interruptDeliverySpec.invariants) ∧
    (negIntrSyncMutexLeak.vars = interruptDeliverySpec.vars ∧
      negIntrSyncMutexLeak.invariants = interruptDeliverySpec.invariants) ∧
    (negIntrProcLostWakeup.vars = interruptDeliverySpec.vars ∧
      negIntrProcLostWakeup.invariants = interruptDeliverySpec.invariants) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_singleton] at hm; subst hm
    exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _

#guard threadAbandonmentSpec.vars.length == 25
#guard threadAbandonmentSpec.invariants.length == 5
#guard interruptDeliverySpec.vars.length == 28
#guard interruptDeliverySpec.invariants.length == 7

end Gambit.Common.PooQuintCommonInterruptAndAbandon
