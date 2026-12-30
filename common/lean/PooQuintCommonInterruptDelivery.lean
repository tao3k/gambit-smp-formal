import PooQuintTraits

/-!
  POO-Managed Interrupt Delivery Specification (`GambitCommon`).

  Provides `interrupt_delivery_contracts`: detached intrusive interrupt queue rerouting,
  `___INTR_OTHER` non-local exit re-arming, Dekker store-load stack-trip fencing,
  idle-processor async/anonymous-sync API contracts, and procedural interrupt
  ack-before-drain with 6 zero-`sed` POO red-team mutants.
-/

namespace Gambit.Common.PooQuintCommonInterruptDelivery

open LeanPoo.Prototype
open LeanPoo.Object
open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open LeanPoo.Quint
open Gambit.Common.SafepointAndContextBoundary
open Gambit.Common.PooQuintTraits

@[inline] private def v (name : String) : QntExpr := .var name

private def nextLinkOf (nid : QntExpr) : QntExpr :=
  .ite (nid.eq (.int 1)) (v "next1")
    (.ite (nid.eq (.int 2)) (v "next2") (v "next3"))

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

def interruptTerminateExitLatchLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_terminate_no_false_thread_deref",
            expr := (((v "term_p1_phase").ne (.str "deref_false_thread")).and
              ((v "term_exit_mutex_owner").ne (.int (-2)))) },
          { name := "inv_terminate_single_winner",
            expr := (((v "term_p0_phase").eq (.str "won_exit")).and
              ((v "term_p1_phase").eq (.str "won_exit"))).not } ],
      QntSpec.addActions
        [ { name := "term_p0_cas_win",
            guards := [(v "term_p0_phase").eq (.str "running"), (v "term_exiting_owner").eq (.int 0)],
            updates :=
              [ ("term_exiting_owner", .int 1),
                ("term_p0_phase", .str "won_exit"),
                ("term_exit_mutex_owner", .int 1) ] },
          { name := "term_p0_cas_lose",
            guards := [(v "term_p0_phase").eq (.str "running"), (v "term_exiting_owner").ne (.int 0)],
            updates :=
              [ ("term_p0_phase", .str "parked") ] },
          { name := "term_p1_idle_cas_win",
            guards := [(v "term_p1_phase").eq (.str "idle"), (v "term_exiting_owner").eq (.int 0)],
            updates :=
              [ ("term_exiting_owner", .int 2),
                ("term_p1_phase", .str "won_exit"),
                ("term_exit_mutex_owner", .int (-1)) ] },
          { name := "term_p1_idle_cas_lose",
            guards := [(v "term_p1_phase").eq (.str "idle"), (v "term_exiting_owner").ne (.int 0)],
            updates :=
              [ ("term_p1_phase", .str "idle_returned") ] } ],
      QntSpec.addVars
        [ { name := "term_exiting_owner", ty := .int, init := .int 0 },
          { name := "term_p0_phase", ty := .str, init := .str "running" },
          { name := "term_p1_phase", ty := .str, init := .str "idle" },
          { name := "term_exit_mutex_owner", ty := .int, init := .int 0 } ] ]

structure InterruptDeliverySuite where
  base : Unit := ()

instance : C4Dispatch InterruptDeliverySuite where
  precedence _ :=
    [ "InterruptTerminateExitLatchLayer",
      "InterruptProcAckDrainLayer", "InterruptIdleApiLayer",
      "InterruptDekkerFenceLayer", "InterruptOtherRearmLayer",
      "InterruptDetachedQueueLayer" ]

def interruptDeliveryLayers : List (String × QntSpec.Mixin) :=
  [ ("InterruptDetachedQueueLayer", interruptDetachedQueueLayer),
    ("InterruptOtherRearmLayer", interruptOtherRearmLayer),
    ("InterruptDekkerFenceLayer", interruptDekkerFenceLayer),
    ("InterruptIdleApiLayer", interruptIdleApiLayer),
    ("InterruptProcAckDrainLayer", interruptProcAckDrainLayer),
    ("InterruptTerminateExitLatchLayer", interruptTerminateExitLatchLayer) ]

def interruptDeliverySpec : QntSpec :=
  composeSpecByC4 interruptDeliveryLayers ({} : InterruptDeliverySuite)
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

def negIntrIdleCasLoserLocksFalse : QntSpec :=
  QntSpec.deriveMutant interruptDeliverySpec "neg_intr_idle_cas_loser_locks_false"
    [ QntSpec.replaceActionUpdate "term_p1_idle_cas_lose" "term_p1_phase" (.str "deref_false_thread"),
      QntSpec.replaceActionUpdate "term_p1_idle_cas_lose" "term_exit_mutex_owner" (.int (-2)) ]

def negIntrIdleWinnerLocksFalse : QntSpec :=
  QntSpec.deriveMutant interruptDeliverySpec "neg_intr_idle_winner_locks_false"
    [ QntSpec.replaceActionUpdate "term_p1_idle_cas_win" "term_exit_mutex_owner" (.int (-2)) ]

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
      negIntrProcLostWakeup,
      negIntrIdleCasLoserLocksFalse,
      negIntrIdleWinnerLocksFalse ]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintCommonInterruptDelivery.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Composes DetachedQueue + OtherRearm + DekkerFence + IdleApi + ProcAckDrain + TerminateExitLatch via LeanPoo C4-MOP."

theorem interruptDelivery_frame_disjoint_and_total :
    (∀ act ∈ interruptDeliverySpec.actions,
      ∀ slot ∈ interruptDeliverySpec.frameVars act, slot ∉ act.updatedVars) ∧
    (∀ act ∈ interruptDeliverySpec.actions,
      ∀ slot ∈ interruptDeliverySpec.vars,
        slot.name ∈ act.updatedVars ∨ slot.name ∈ interruptDeliverySpec.frameVars act) :=
  ⟨fun act _ slot hv => frameVars_disjoint_updates interruptDeliverySpec act slot hv,
   fun act _ slot hv => frameVars_cover_all_vars interruptDeliverySpec act slot hv⟩

theorem interruptDelivery_mutants_preserve_oracle :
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
      negIntrProcLostWakeup.invariants = interruptDeliverySpec.invariants) ∧
    (negIntrIdleCasLoserLocksFalse.vars = interruptDeliverySpec.vars ∧
      negIntrIdleCasLoserLocksFalse.invariants = interruptDeliverySpec.invariants) ∧
    (negIntrIdleWinnerLocksFalse.vars = interruptDeliverySpec.vars ∧
      negIntrIdleWinnerLocksFalse.invariants = interruptDeliverySpec.invariants) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_singleton] at hm; subst hm
    exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _

#guard interruptDeliverySpec.vars.length == 32
#guard interruptDeliverySpec.invariants.length == 9

end Gambit.Common.PooQuintCommonInterruptDelivery
