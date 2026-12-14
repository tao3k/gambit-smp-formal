import PooQuintTraits

/-!
  POO-Managed Official Gambit Processor-Deq Ring & Thread-Start-On Specification.

  Provides `processor_deq_and_start_on_interleaving`: 4-node concrete intrusive circular
  doubly-linked `vm.processor-deq` ring bijection & reachability, atomic pop in
  `##wake-up-one-processor`, and `##thread-start-on!` processor lock (3 zero-`sed`
  POO mutants).
-/

namespace Gambit.Common.PooQuintOfficialProcessorDeq

open LeanPoo.Prototype
open LeanPoo.Object
open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open LeanPoo.Quint
open Gambit.Common.SafepointAndContextBoundary
open Gambit.Common.PooQuintTraits

@[inline] private def v (name : String) : QntExpr := .var name

private def nextSlotName (k : Nat) : String := s!"deq_next_{k}"
private def prevSlotName (k : Nat) : String := s!"deq_prev_{k}"
private def procStateName (p : Nat) : String := s!"proc_state_{p}"
private def claimedName (p : Nat) : String := s!"sleep_claimed_{p}"

private def nextAt (i : QntExpr) : QntExpr :=
  QntExpr.ite (i.eq (.int 0)) (v "deq_next_0")
    (QntExpr.ite (i.eq (.int 1)) (v "deq_next_1")
      (QntExpr.ite (i.eq (.int 2)) (v "deq_next_2") (v "deq_next_3")))

private def prevAt (i : QntExpr) : QntExpr :=
  QntExpr.ite (i.eq (.int 0)) (v "deq_prev_0")
    (QntExpr.ite (i.eq (.int 1)) (v "deq_prev_1")
      (QntExpr.ite (i.eq (.int 2)) (v "deq_prev_2") (v "deq_prev_3")))

private def claimedAt (p : QntExpr) : QntExpr :=
  QntExpr.ite (p.eq (.int 1)) (v "sleep_claimed_1")
    (QntExpr.ite (p.eq (.int 2)) (v "sleep_claimed_2") (v "sleep_claimed_3"))

private def ringContains (target : Int) : QntExpr :=
  let n1 := v "deq_next_0"
  let n2 := nextAt n1
  let n3 := nextAt n2
  (n1.eq (.int target)).or
    ((((n1.ne (.int 0)).and (n2.eq (.int target)))).or
      (((n1.ne (.int 0)).and ((n2.ne (.int 0)).and (n3.eq (.int target))))))

private def removeRingUpdates (x : QntExpr) (resetLinks : Bool) : List (String × QntExpr) :=
  let nx := nextAt x
  let pv := prevAt x
  let updNext (k : Nat) : String × QntExpr :=
    let base := QntExpr.ite (pv.eq (.int k)) nx (v (nextSlotName k))
    (nextSlotName k,
      if resetLinks then QntExpr.ite (x.eq (.int k)) (.int k) base else base)
  let updPrev (k : Nat) : String × QntExpr :=
    let base := QntExpr.ite (nx.eq (.int k)) pv (v (prevSlotName k))
    (prevSlotName k,
      if resetLinks then QntExpr.ite (x.eq (.int k)) (.int k) base else base)
  [ updNext 0, updNext 1, updNext 2, updNext 3,
    updPrev 0, updPrev 1, updPrev 2, updPrev 3 ]

private def insertTailUpdates (p : Nat) : List (String × QntExpr) :=
  let last := v "deq_prev_0"
  let updNext (k : Nat) : String × QntExpr :=
    (nextSlotName k,
      if k == p then .int 0
      else QntExpr.ite (last.eq (.int k)) (.int p) (v (nextSlotName k)))
  let updPrev (k : Nat) : String × QntExpr :=
    (prevSlotName k,
      if k == 0 then .int p
      else if k == p then last
      else v (prevSlotName k))
  [ updNext 0, updNext 1, updNext 2, updNext 3,
    updPrev 0, updPrev 1, updPrev 2, updPrev 3 ]

private def markHeadWokenUpdates (h : QntExpr) : List (String × QntExpr) :=
  let upd (p : Nat) : String × QntExpr :=
    let st := v (procStateName p)
    (procStateName p,
      QntExpr.ite ((h.eq (.int p)).and (st.eq (.str "sleeping_in_deq")))
        (.str "woken_pending_exit") st)
  [upd 1, upd 2, upd 3]

private def markHeadClaimedUpdates (h : QntExpr) : List (String × QntExpr) :=
  let upd (p : Nat) : String × QntExpr :=
    (claimedName p, QntExpr.ite (h.eq (.int p)) (.bool true) (v (claimedName p)))
  [upd 1, upd 2, upd 3]

private def waitEnterAction (p : Nat) : QntAction :=
  { name := s!"wait_enter_p{p}",
    guards := [(v (procStateName p)).eq (.str "running")],
    updates :=
      insertTailUpdates p ++
        [ (procStateName p, .str "sleeping_in_deq"),
          (claimedName p, .bool false) ] }

private def waitAbortAction (p : Nat) : QntAction :=
  { name := s!"wait_abort_p{p}",
    guards := [],
    updates :=
      removeRingUpdates (.int p) true ++
        [ (procStateName p,
            QntExpr.ite ((v (procStateName p)).eq (.str "sleeping_in_deq"))
              (.str "woken_pending_exit") (v (procStateName p))) ] }

private def waitExitAction (p : Nat) : QntAction :=
  { name := s!"wait_exit_p{p}",
    guards :=
      [ ((v (procStateName p)).eq (.str "sleeping_in_deq")).or
          ((v (procStateName p)).eq (.str "woken_pending_exit")) ],
    updates :=
      removeRingUpdates (.int p) true ++
        [ (procStateName p, .str "running") ] }

private def invBijectionNode (u : Nat) : QntExpr :=
  ((nextAt (v (prevSlotName u))).eq (.int u)).and
    ((prevAt (v (nextSlotName u))).eq (.int u))

private def invWaitingProc (p : Nat) : QntExpr :=
  QntExpr.ite ((v (procStateName p)).eq (.str "sleeping_in_deq"))
    (ringContains p)
    (((ringContains p).not).and
      (((v (nextSlotName p)).eq (.int p)).and ((v (prevSlotName p)).eq (.int p))))

def processorDeqRingLayer : QntSpec.Mixin :=
  let h := v "deq_next_0"
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_ring_bijection",
            expr := (invBijectionNode 0).and
              ((invBijectionNode 1).and ((invBijectionNode 2).and (invBijectionNode 3))) },
          { name := "inv_waiting_exact",
            expr := (invWaitingProc 1).and ((invWaitingProc 2).and (invWaitingProc 3)) },
          { name := "inv_no_duplicate_wake",
            expr := (v "dup_wake_fault").not } ],
      QntSpec.addActions
        [ waitEnterAction 1, waitEnterAction 2, waitEnterAction 3,
          waitAbortAction 1, waitAbortAction 2, waitAbortAction 3,
          waitExitAction 1, waitExitAction 2, waitExitAction 3,
          { name := "claim_idle_head",
            guards := [h.ne (.int 0)],
            updates := removeRingUpdates h true ++ markHeadWokenUpdates h },
          { name := "wakeup_one",
            guards := [h.ne (.int 0)],
            updates :=
              removeRingUpdates h true ++
                markHeadWokenUpdates h ++
                [ ("dup_wake_fault", (v "dup_wake_fault").or (claimedAt h)) ] ++
                markHeadClaimedUpdates h } ],
      QntSpec.addVars
        [ { name := "deq_next_0", ty := .int, init := .int 0 },
          { name := "deq_next_1", ty := .int, init := .int 1 },
          { name := "deq_next_2", ty := .int, init := .int 2 },
          { name := "deq_next_3", ty := .int, init := .int 3 },
          { name := "deq_prev_0", ty := .int, init := .int 0 },
          { name := "deq_prev_1", ty := .int, init := .int 1 },
          { name := "deq_prev_2", ty := .int, init := .int 2 },
          { name := "deq_prev_3", ty := .int, init := .int 3 },
          { name := "proc_state_1", ty := .str, init := .str "running" },
          { name := "proc_state_2", ty := .str, init := .str "running" },
          { name := "proc_state_3", ty := .str, init := .str "running" },
          { name := "sleep_claimed_1", ty := .bool, init := .bool false },
          { name := "sleep_claimed_2", ty := .bool, init := .bool false },
          { name := "sleep_claimed_3", ty := .bool, init := .bool false },
          { name := "dup_wake_fault", ty := .bool, init := .bool false } ] ]

def threadStartOnBtqLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_no_btq_race",
            expr := (v "btq_race_fault").not } ],
      QntSpec.addActions
        [ { name := "p1_sched_btq_enter",
            guards := [(v "p1_btq_lock").not],
            updates := [("p1_btq_lock", .bool true), ("p1_sched_in_btq", .bool true)] },
          { name := "p1_sched_btq_exit",
            guards := [v "p1_sched_in_btq"],
            updates := [("p1_btq_lock", .bool false), ("p1_sched_in_btq", .bool false)] },
          { name := "thread_start_on_p1",
            guards := [(v "p1_btq_lock").not],
            updates := [("btq_race_fault", (v "btq_race_fault").or (v "p1_sched_in_btq"))] },
          { name := "stutter", guards := [], updates := [] } ],
      QntSpec.addVars
        [ { name := "p1_btq_lock", ty := .bool, init := .bool false },
          { name := "p1_sched_in_btq", ty := .bool, init := .bool false },
          { name := "btq_race_fault", ty := .bool, init := .bool false } ] ]

structure ProcessorDeqStartOnSuite where
  base : Unit := ()

instance : C4Dispatch ProcessorDeqStartOnSuite where
  precedence _ := ["ThreadStartOnBtqLayer", "ProcessorDeqRingLayer"]

def processorDeqStartOnPositiveSpec : QntSpec :=
  composeSpecByC4
    [ ("ProcessorDeqRingLayer", processorDeqRingLayer),
      ("ThreadStartOnBtqLayer", threadStartOnBtqLayer) ]
    ({} : ProcessorDeqStartOnSuite)
    (QntSpec.empty "processor_deq_and_start_on_interleaving")

private def staleRemoveMixins (actName : String) (x : QntExpr) : List QntSpec.Mixin :=
  (removeRingUpdates x false).map (fun (k, rhs) => QntSpec.replaceActionUpdate actName k rhs)

def negDeqStaleLinks : QntSpec :=
  QntSpec.deriveMutant processorDeqStartOnPositiveSpec "neg_deq_stale_links"
    (staleRemoveMixins "wait_abort_p1" (.int 1) ++
     staleRemoveMixins "wait_abort_p2" (.int 2) ++
     staleRemoveMixins "wait_abort_p3" (.int 3) ++
     staleRemoveMixins "wait_exit_p1" (.int 1) ++
     staleRemoveMixins "wait_exit_p2" (.int 2) ++
     staleRemoveMixins "wait_exit_p3" (.int 3) ++
     staleRemoveMixins "claim_idle_head" (v "deq_next_0") ++
     staleRemoveMixins "wakeup_one" (v "deq_next_0"))

def negWakeupOneToctou : QntSpec :=
  let keepRing : List QntSpec.Mixin :=
    [0, 1, 2, 3].flatMap fun k =>
      [ QntSpec.replaceActionUpdate "wakeup_one" (nextSlotName k) (v (nextSlotName k)),
        QntSpec.replaceActionUpdate "wakeup_one" (prevSlotName k) (v (prevSlotName k)) ]
  let keepStates : List QntSpec.Mixin :=
    [1, 2, 3].map fun p =>
      QntSpec.replaceActionUpdate "wakeup_one" (procStateName p) (v (procStateName p))
  QntSpec.deriveMutant processorDeqStartOnPositiveSpec "neg_wakeup_one_toctou"
    (keepRing ++ keepStates)

def negStartOnUnlockedBtq : QntSpec :=
  QntSpec.deriveMutant processorDeqStartOnPositiveSpec "neg_start_on_unlocked_btq"
    [ QntSpec.dropActionGuard "thread_start_on_p1" 0 ]

private theorem staleRemoveMixins_oraclePreserving (actName : String) (x : QntExpr) :
    ∀ m ∈ staleRemoveMixins actName x, QntSpec.OraclePreserving m := by
  intro m hm
  unfold staleRemoveMixins at hm
  rw [List.mem_map] at hm
  rcases hm with ⟨⟨k, rhs⟩, _, rfl⟩
  exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _

theorem processorDeqStartOn_mutants_preserve_oracle :
    (negDeqStaleLinks.vars = processorDeqStartOnPositiveSpec.vars ∧
      negDeqStaleLinks.invariants = processorDeqStartOnPositiveSpec.invariants) ∧
    (negWakeupOneToctou.vars = processorDeqStartOnPositiveSpec.vars ∧
      negWakeupOneToctou.invariants = processorDeqStartOnPositiveSpec.invariants) ∧
    (negStartOnUnlockedBtq.vars = processorDeqStartOnPositiveSpec.vars ∧
      negStartOnUnlockedBtq.invariants = processorDeqStartOnPositiveSpec.invariants) := by
  refine ⟨?_, ?_, ?_⟩
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_append] at hm
    rcases hm with (((((((h | h) | h) | h) | h) | h) | h) | h) <;>
      exact staleRemoveMixins_oraclePreserving _ _ _ h
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false] at hm
    rcases hm with ⟨k, _, h | h⟩ | ⟨p, _, rfl⟩
    · subst h; exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
    · subst h; exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
    · exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_singleton] at hm; subst hm
    exact QntSpec.dropActionGuard_oraclePreserving _ _

theorem processorDeqStartOn_frame_disjoint_and_total :
    (∀ act ∈ processorDeqStartOnPositiveSpec.actions, ∀ s ∈ processorDeqStartOnPositiveSpec.frameVars act, s ∉ act.updatedVars) ∧
    (∀ act ∈ processorDeqStartOnPositiveSpec.actions, ∀ s ∈ processorDeqStartOnPositiveSpec.vars,
      s.name ∈ act.updatedVars ∨ s.name ∈ processorDeqStartOnPositiveSpec.frameVars act) :=
  ⟨fun act _ s hv => frameVars_disjoint_updates processorDeqStartOnPositiveSpec act s hv,
   fun act _ s hv => frameVars_cover_all_vars processorDeqStartOnPositiveSpec act s hv⟩

def processorDeqStartOnProjection :
    BoundedQuintProjection SafepointLockState SafepointLockEffect where
  protocol := safepointLockProtocol
  positiveSpec := processorDeqStartOnPositiveSpec
  mutants :=
    [ negDeqStaleLinks,
      negWakeupOneToctou,
      negStartOnUnlockedBtq ]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintOfficialProcessorDeq.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Official Gambit 4-node concrete intrusive `vm.processor-deq` ring bijection,\n" ++
    "// atomic wakeup pop, and `##thread-start-on!` BTQ lock with 3 zero-sed POO mutants."

end Gambit.Common.PooQuintOfficialProcessorDeq
