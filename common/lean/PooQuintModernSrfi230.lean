import PooQuintTraits

/-!
  POO-Managed Split PR Tracks Domain Quint Specification (`GambitProductionQuint`):
  SRFI-230 GC-Barriered Pointer Atomics (`atomic-box`, `atomic-pair`) &
  Chase-Lev Work-Stealing Deque (`srfi230_and_chase_lev_contracts`).

  Composed via C4-MOP from 2 decoupled protocol layers with automatic frame
  synthesis and 7 exhaustive TLC POO-derived negative mutants.
-/

namespace Gambit.Common.PooQuintModernSrfi230

open LeanPoo.Prototype
open LeanPoo.Object
open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open LeanPoo.Quint
open Gambit.Common.OwnershipAndPublication
open Gambit.Common.PooQuintTraits

@[inline] private def v (name : String) : QntExpr := .var name
@[inline] private def subseteq (a b : QntExpr) : QntExpr := .method a "subseteq" [b]

inductive Srfi230Suite
  | srfi230AndChaseLev
  deriving DecidableEq

instance : C4Dispatch Srfi230Suite where
  precedence
    | .srfi230AndChaseLev => ["chase_lev_deque", "srfi230_atomic_box_pair"]

def srfi230AtomicBoxPairLayer : QntSpec.Mixin :=
  let initMature := QntExpr.var "INITIAL_MATURE"
  let newValParam : QntParam :=
    { name := "newVal", ty := .int, domain := .setLit [.int 0, .int 2, .int 4] }
  let expParam : QntParam :=
    { name := "expected", ty := .int, domain := .setLit [.int 1, .int 2] }
  let desParam : QntParam :=
    { name := "desired", ty := .int, domain := .setLit [.int 0, .int 4] }
  composeMixins
    [ QntSpec.addConsts
        [ { name := "INITIAL_MATURE", value := .setLit [.int 1, .int 2] } ],
      QntSpec.addInvariants
        [ { name := "inv_srfi230_gc_barriers",
            expr := ((v "satb_lost_object").not).and
              (((v "young_lost_in_minor").not).and
                (((v "pair_torn_observed").not).and
                  ((v "pair_car").eq (v "pair_cdr")))) } ],
      QntSpec.addActions
        [ { name := "start_major_mark",
            guards := [(v "major_phase").eq (.int 0)],
            updates :=
              [ ("major_phase", .int 1),
                ("shaded", .setLit [.int 2]),
                ("swept", .emptySet),
                ("live_roots", .setLit [.int 2]) ] },
          { name := "atomic_box_exchange",
            params := [newValParam],
            lets :=
              [ ("oldVal", v "box_slot"),
                ("nextDirty", QntExpr.ite ((v "newVal").eq (.int 4)) (.bool true) (v "box_card_dirty")),
                ("nextShaded",
                  QntExpr.ite (((v "major_phase").eq (.int 1)).and ((v "oldVal").inSet initMature))
                    ((v "shaded").union (.setLit [v "oldVal"])) (v "shaded")),
                ("nextRoots",
                  QntExpr.ite ((v "oldVal").inSet initMature)
                    ((v "live_roots").union (.setLit [v "oldVal"])) (v "live_roots")) ],
            guards := [],
            updates :=
              [ ("box_slot", v "newVal"),
                ("box_card_dirty", v "nextDirty"),
                ("shaded", v "nextShaded"),
                ("live_roots", v "nextRoots") ] },
          { name := "atomic_box_cas_hit",
            params := [expParam, desParam],
            lets := [("cur", v "box_slot")],
            guards := [(v "cur").eq (v "expected")],
            updates :=
              [ ("box_slot", v "desired"),
                ("box_card_dirty",
                  QntExpr.ite ((v "desired").eq (.int 4)) (.bool true) (v "box_card_dirty")),
                ("shaded",
                  QntExpr.ite (((v "major_phase").eq (.int 1)).and ((v "cur").inSet initMature))
                    ((v "shaded").union (.setLit [v "cur"])) (v "shaded")),
                ("live_roots",
                  QntExpr.ite ((v "cur").inSet initMature)
                    ((v "live_roots").union (.setLit [v "cur"])) (v "live_roots")) ] },
          { name := "minor_gc_check",
            lets := [("missed", ((v "box_slot").eq (.int 4)).and ((v "box_card_dirty").not))],
            guards := [],
            updates :=
              [ ("young_lost_in_minor", (v "young_lost_in_minor").or (v "missed")),
                ("box_slot",
                  QntExpr.ite (((v "box_slot").eq (.int 4)).and (v "box_card_dirty"))
                    (.int 2) (v "box_slot")),
                ("box_card_dirty", .bool false) ] },
          { name := "remark_and_sweep",
            lets :=
              [ ("finalShaded",
                  QntExpr.ite ((v "box_slot").inSet initMature)
                    ((v "shaded").union (.setLit [v "box_slot"])) (v "shaded")),
                ("newlySwept", initMature.exclude (v "finalShaded")),
                ("uaf", (((v "newlySwept").intersect (v "live_roots")).size).gt (.int 0)) ],
            guards := [(v "major_phase").eq (.int 1)],
            updates :=
              [ ("major_phase", .int 0),
                ("shaded", v "finalShaded"),
                ("swept", v "newlySwept"),
                ("satb_lost_object", (v "satb_lost_object").or (v "uaf")) ] },
          { name := "atomic_pair_set",
            lets := [("nextEp", (v "pair_epoch").add (.int 1))],
            guards := [(v "pair_epoch").lt (.int 3)],
            updates :=
              [ ("pair_epoch", v "nextEp"),
                ("pair_car", v "nextEp"),
                ("pair_cdr", v "nextEp") ] } ],
      QntSpec.addVars
        [ { name := "major_phase", ty := .int, init := .int 0 },
          { name := "box_slot", ty := .int, init := .int 1 },
          { name := "box_card_dirty", ty := .bool, init := .bool false },
          { name := "shaded", ty := .set .int, init := .emptySet },
          { name := "swept", ty := .set .int, init := .emptySet },
          { name := "live_roots", ty := .set .int, init := .setLit [.int 1, .int 2] },
          { name := "satb_lost_object", ty := .bool, init := .bool false },
          { name := "young_lost_in_minor", ty := .bool, init := .bool false },
          { name := "pair_epoch", ty := .int, init := .int 1 },
          { name := "pair_car", ty := .int, init := .int 1 },
          { name := "pair_cdr", ty := .int, init := .int 1 },
          { name := "pair_torn_observed", ty := .bool, init := .bool false } ] ]

def chaseLevDequeLayer : QntSpec.Mixin :=
  let ringSlots := QntExpr.var "RING_SLOTS"
  let taskIdxs := QntExpr.var "TASK_IDXS"
  let ringAfterGrowExpr : QntExpr :=
    QntExpr.ite (v "needGrow")
      (ringSlots.mapBy1 "slot"
        (.letIn "matching"
          (taskIdxs.filter1 "idx"
            (((v "idx").ge (v "cl_top")).and
              (((v "idx").lt (v "cl_bottom")).and
                (((v "idx").mod (v "nextCap")).eq (v "slot")))))
          (QntExpr.ite (((v "slot").lt (v "nextCap")).and (((v "matching").size).eq (.int 1)))
            ((v "cl_ring").get
              (((v "matching").fold2 (.int 0) "a" "x" (v "x")).mod (v "cl_cap")))
            (.int 0))))
      (v "cl_ring")
  composeMixins
    [ QntSpec.addConsts
        [ { name := "RING_SLOTS",
            value := .setLit [.int 0, .int 1, .int 2, .int 3, .int 4, .int 5, .int 6, .int 7] },
          { name := "TASK_IDXS",
            value := .setLit [.int 0, .int 1, .int 2, .int 3] } ],
      QntSpec.addInvariants
        [ { name := "inv_chase_lev_deque",
            expr := ((v "cl_top").le (v "cl_bottom")).and
              ((((v "cl_bottom").sub (v "cl_top")).le (v "cl_cap")).and
                (((v "cl_duplicate_taken").not).and
                  (((v "cl_lost_task").not).and
                    ((subseteq (v "cl_taken") (v "cl_pushed")).and
                      (((v "cl_pushed").size).eq
                        (((v "cl_taken").size).add ((v "cl_bottom").sub (v "cl_top")))))))) } ],
      QntSpec.addActions
        [ { name := "cl_push_bottom",
            lets :=
              [ ("needGrow", ((v "cl_bottom").sub (v "cl_top")).ge (v "cl_cap")),
                ("nextCap", QntExpr.ite (v "needGrow") ((v "cl_cap").mul (.int 2)) (v "cl_cap")),
                ("tid", v "cl_next_task"),
                ("ringAfterGrow", ringAfterGrowExpr) ],
            guards :=
              [ (v "cl_next_task").le (.int 4),
                ((v "cl_bottom").sub (v "cl_top")).lt (.int 4) ],
            updates :=
              [ ("cl_cap", v "nextCap"),
                ("cl_ring", (v "ringAfterGrow").set ((v "cl_bottom").mod (v "nextCap")) (v "tid")),
                ("cl_bottom", (v "cl_bottom").add (.int 1)),
                ("cl_next_task", (v "tid").add (.int 1)),
                ("cl_pushed", (v "cl_pushed").union (.setLit [v "tid"])) ] },
          { name := "cl_pop_bottom_last",
            lets :=
              [ ("b", (v "cl_bottom").sub (.int 1)),
                ("tid", (v "cl_ring").get ((v "b").mod (v "cl_cap"))),
                ("dup", ((v "tid").eq (.int 0)).or ((v "tid").inSet (v "cl_taken"))),
                ("nextTaken", (v "cl_taken").union (.setLit [v "tid"])) ],
            guards := [(v "cl_top").eq (v "b")],
            updates :=
              [ ("cl_top", (v "cl_top").add (.int 1)),
                ("cl_bottom", (v "b").add (.int 1)),
                ("cl_taken", v "nextTaken"),
                ("cl_duplicate_taken", (v "cl_duplicate_taken").or (v "dup")),
                ("cl_lost_task", (v "cl_lost_task").or ((v "cl_pushed").ne (v "nextTaken"))) ] },
          { name := "cl_pop_bottom_multi",
            lets :=
              [ ("b", (v "cl_bottom").sub (.int 1)),
                ("tid", (v "cl_ring").get ((v "b").mod (v "cl_cap"))),
                ("dup", ((v "tid").eq (.int 0)).or ((v "tid").inSet (v "cl_taken"))) ],
            guards := [(v "cl_top").lt (v "b")],
            updates :=
              [ ("cl_bottom", v "b"),
                ("cl_taken", (v "cl_taken").union (.setLit [v "tid"])),
                ("cl_duplicate_taken", (v "cl_duplicate_taken").or (v "dup")) ] },
          { name := "cl_steal",
            lets :=
              [ ("tid", (v "cl_ring").get ((v "cl_top").mod (v "cl_cap"))),
                ("dup", ((v "tid").eq (.int 0)).or ((v "tid").inSet (v "cl_taken"))),
                ("nextTop", (v "cl_top").add (.int 1)),
                ("nextTaken", (v "cl_taken").union (.setLit [v "tid"])) ],
            guards := [(v "cl_top").lt (v "cl_bottom")],
            updates :=
              [ ("cl_top", v "nextTop"),
                ("cl_taken", v "nextTaken"),
                ("cl_duplicate_taken", (v "cl_duplicate_taken").or (v "dup")),
                ("cl_lost_task",
                  (v "cl_lost_task").or
                    (((v "nextTop").eq (v "cl_bottom")).and ((v "cl_pushed").ne (v "nextTaken")))) ] } ],
      QntSpec.addVars
        [ { name := "cl_top", ty := .int, init := .int 0 },
          { name := "cl_bottom", ty := .int, init := .int 0 },
          { name := "cl_cap", ty := .int, init := .int 2 },
          { name := "cl_ring", ty := .map .int .int,
            init := .mapLit
              [ (.int 0, .int 0), (.int 1, .int 0), (.int 2, .int 0), (.int 3, .int 0),
                (.int 4, .int 0), (.int 5, .int 0), (.int 6, .int 0), (.int 7, .int 0) ] },
          { name := "cl_next_task", ty := .int, init := .int 1 },
          { name := "cl_pushed", ty := .set .int, init := .emptySet },
          { name := "cl_taken", ty := .set .int, init := .emptySet },
          { name := "cl_duplicate_taken", ty := .bool, init := .bool false },
          { name := "cl_lost_task", ty := .bool, init := .bool false } ] ]

def srfi230Layers : List (String × QntSpec.Mixin) :=
  [ ("srfi230_atomic_box_pair", srfi230AtomicBoxPairLayer),
    ("chase_lev_deque", chaseLevDequeLayer) ]

def srfi230AndChaseLevSpec : QntSpec :=
  composeSpecByC4 srfi230Layers Srfi230Suite.srfi230AndChaseLev
    (QntSpec.empty "srfi230_and_chase_lev_contracts")

private def addBugMutant (mutName : String) (bugAction : QntAction) : QntSpec :=
  QntSpec.stack [QntSpec.renameModule mutName, QntSpec.addActions [bugAction]] srfi230AndChaseLevSpec

def negSrfi230NonAtomicSetSkipsSatb : QntSpec :=
  addBugMutant "neg_srfi230_non_atomic_set_skips_satb"
    { name := "bug_non_atomic_set_skips_satb",
      guards := [(v "major_phase").eq (.int 1), (v "box_slot").eq (.int 1)],
      updates :=
        [ ("box_slot", .int 0),
          ("live_roots", (v "live_roots").union (.setLit [.int 1])) ] }

def negSrfi230CasSkipsCardBarrier : QntSpec :=
  addBugMutant "neg_srfi230_cas_skips_card_barrier"
    { name := "bug_cas_skips_card_barrier",
      guards := [(v "box_slot").eq (.int 1)],
      updates := [("box_slot", .int 4), ("box_card_dirty", .bool false)] }

def negSrfi230CasSkipsSatb : QntSpec :=
  addBugMutant "neg_srfi230_cas_skips_satb"
    { name := "bug_cas_skips_satb",
      guards := [(v "major_phase").eq (.int 1), (v "box_slot").eq (.int 1)],
      updates :=
        [ ("box_slot", .int 0),
          ("live_roots", (v "live_roots").union (.setLit [.int 1])) ] }

def negSrfi230TornAtomicPair : QntSpec :=
  addBugMutant "neg_srfi230_torn_atomic_pair"
    { name := "bug_torn_atomic_pair",
      guards := [(v "pair_epoch").lt (.int 3)],
      updates :=
        [ ("pair_car", (v "pair_epoch").add (.int 1)),
          ("pair_epoch", (v "pair_epoch").add (.int 1)),
          ("pair_torn_observed", .bool true) ] }

def negChaseLevPopWithoutDekkerFence : QntSpec :=
  addBugMutant "neg_chase_lev_pop_without_dekker_fence"
    { name := "bug_pop_without_dekker_fence",
      lets := [("tid", (v "cl_ring").get ((v "cl_top").mod (v "cl_cap")))],
      guards := [((v "cl_top").add (.int 1)).eq (v "cl_bottom")],
      updates :=
        [ ("cl_top", (v "cl_top").add (.int 1)),
          ("cl_bottom", (v "cl_bottom").sub (.int 1)),
          ("cl_taken", (v "cl_taken").union (.setLit [v "tid"])),
          ("cl_duplicate_taken", .bool true) ] }

def negChaseLevStealWithoutCas : QntSpec :=
  addBugMutant "neg_chase_lev_steal_without_cas"
    { name := "bug_steal_without_cas",
      lets := [("tid", (v "cl_ring").get ((v "cl_top").mod (v "cl_cap")))],
      guards := [(v "cl_top").lt (v "cl_bottom")],
      updates :=
        [ ("cl_taken", (v "cl_taken").union (.setLit [v "tid"])),
          ("cl_duplicate_taken", .bool true) ] }

def negChaseLevResizeDropsWrappedItem : QntSpec :=
  addBugMutant "neg_chase_lev_resize_drops_wrapped_item"
    { name := "bug_resize_drops_wrapped_item",
      lets := [("nextCap", (v "cl_cap").mul (.int 2)), ("tid", v "cl_next_task")],
      guards :=
        [ ((v "cl_bottom").sub (v "cl_top")).eq (v "cl_cap"),
          (v "cl_top").gt (.int 0),
          (v "cl_next_task").le (.int 4) ],
      updates :=
        [ ("cl_cap", v "nextCap"),
          ("cl_ring", (v "cl_ring").set ((v "cl_bottom").mod (v "nextCap")) (v "tid")),
          ("cl_bottom", (v "cl_bottom").add (.int 1)),
          ("cl_next_task", (v "tid").add (.int 1)),
          ("cl_pushed", (v "cl_pushed").union (.setLit [v "tid"])) ] }

def srfi230AndChaseLevProjection :
    BoundedQuintProjection OwnershipTransferState OwnershipTransferEffect where
  protocol := ownershipTransferProtocol
  positiveSpec := srfi230AndChaseLevSpec
  mutants :=
    [ negSrfi230NonAtomicSetSkipsSatb, negSrfi230CasSkipsCardBarrier,
      negSrfi230CasSkipsSatb, negSrfi230TornAtomicPair,
      negChaseLevPopWithoutDekkerFence, negChaseLevStealWithoutCas,
      negChaseLevResizeDropsWrappedItem ]
  header :=
    "// AUTO-GENERATED BY `lake exe gambit-quint-emit` FROM `LeanPoo.Quint`.\n// SRFI-230 GC-barriered pointer atomics & Chase-Lev work-stealing deque (7 POO mutants)."

theorem srfi230_chase_lev_frames_sound :
    ∀ a ∈ srfi230AndChaseLevSpec.actions, ∀ vr ∈ srfi230AndChaseLevSpec.vars,
      vr.name ∈ a.updatedVars ∨ vr.name ∈ srfi230AndChaseLevSpec.frameVars a :=
  fun a _ vr hv => frameVars_cover_all_vars srfi230AndChaseLevSpec a vr hv

theorem srfi230_chase_lev_mutants_preserve_oracles :
    ∀ m ∈ srfi230AndChaseLevProjection.mutants,
      m.vars = srfi230AndChaseLevSpec.vars ∧ m.invariants = srfi230AndChaseLevSpec.invariants := by
  intro m hm
  simp only [srfi230AndChaseLevProjection, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

end Gambit.Common.PooQuintModernSrfi230
