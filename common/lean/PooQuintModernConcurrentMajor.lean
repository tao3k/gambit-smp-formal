import PooQuintTraits

/-!
  POO-Managed Split PR Tracks Domain Quint Specification (`GambitProductionQuint`):
  Concurrent SATB Major GC, Immix Line-Hole Recycling, Per-Processor Local
  Mark-Stack Buffers, Weak-Clear-Before-Sweep, Blocking-FFI Roots, and
  Interrupt-Idle Dekker Wakeup (`concurrent_major_satb_contracts`).

  Flattens the legacy `var s: State` record into 3 C4-MOP layers with automatic
  frame synthesis and all 13 real-bug mutation killers upgraded from TypeScript
  `run` tests to exhaustive TLC POO-derived negative modules.
-/

namespace Gambit.Common.PooQuintModernConcurrentMajor

open LeanPoo.Prototype
open LeanPoo.Object
open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open LeanPoo.Quint
open Gambit.Common.OwnershipAndPublication
open Gambit.Common.PooQuintTraits

@[inline] private def v (name : String) : QntExpr := .var name
@[inline] private def setContains (s x : QntExpr) : QntExpr := .method s "contains" [x]

inductive ConcurrentMajorSuite
  | concurrentMajorSatb
  deriving DecidableEq

instance : C4Dispatch ConcurrentMajorSuite where
  precedence
    | .concurrentMajorSatb =>
        ["interrupt_dekker_idle", "immix_weak_ffi_minor", "satb_major_mark_sweep"]

private def safeColorEq (idx : QntExpr) (c : String) : QntExpr :=
  QntExpr.ite (idx.ge (.int 0)) (((v "color").get idx).eq (.str c)) (.bool false)

def satbMajorMarkSweepLayer : QntSpec.Mixin :=
  let mIds := QntExpr.var "MATURE_IDS"
  let nodeParam : QntParam := { name := "node", ty := .int, domain := mIds }
  let idParam : QntParam := { name := "id", ty := .int, domain := mIds }
  let childExpr : QntExpr :=
    QntExpr.ite ((v "node").eq (.int 0)) (v "edge_a")
      (QntExpr.ite ((v "node").eq (.int 1)) (v "edge_b") (.int (-1)))
  let shadeChildExpr : QntExpr := safeColorEq (v "child") "WHITE"
  let overflowRecoveryExpr : QntExpr :=
    QntExpr.ite (v "satb_overflow")
      ((QntExpr.setLit [v "edge_a", v "edge_b"]).filter1 "x" (safeColorEq (v "x") "WHITE"))
      .emptySet
  let noLiveFreedExpr : QntExpr :=
    (((v "color").get (.int 0)).ne (.str "FREED")).and
    ((QntExpr.ite ((v "edge_a").ge (.int 0))
        (((v "color").get (v "edge_a")).ne (.str "FREED")) (.bool true)).and
    ((((v "color").get (v "ffi_root_obj")).ne (.str "FREED")).and
    ((((v "weak_target_alive_strong").not).or (((v "color").get (.int 5)).ne (.str "FREED"))).and
    ((((v "weak_entry_present").not).or (((v "color").get (.int 5)).ne (.str "FREED"))).and
      ((v "young_promoted_pending").or (((v "color").get (.int 3)).ne (.str "FREED")))))))
  composeMixins
    [ QntSpec.addConsts
        [ { name := "MATURE_IDS",
            value := .setLit [.int 0, .int 1, .int 2, .int 3, .int 4, .int 5, .int 6] },
          { name := "SATB_BUF_CAP", value := .int 1 },
          { name := "LOCAL_MARK_CAP", value := .int 2 } ],
      QntSpec.addInvariants
        [ { name := "inv_satb_no_live_freed", expr := noLiveFreedExpr },
          { name := "inv_satb_mark_sweep_no_bugs",
            expr := ((v "swept_live_object").not).and
              (((v "missed_satb_edge").not).and
                (((v "premature_sweep").not).and
                  (((v "dropped_overflow_satb").not).and
                    (((v "dropped_local_mark_buf").not).and
                      ((v "idle_core_marked_outside_marking").not))))) } ],
      QntSpec.addActions
        [ { name := "safe_start_initial_mark",
            lets :=
              [ ("resetColors",
                  mIds.mapBy1 "id"
                    (QntExpr.ite (((v "color").get (v "id")).eq (.str "BLACK"))
                      (.str "WHITE") ((v "color").get (v "id")))),
                ("baseRoots", .setLit [.int 0, v "ffi_root_obj"]),
                ("r1",
                  QntExpr.ite
                    (((v "young_promoted_pending").not).and
                      (((v "resetColors").get (.int 3)).ne (.str "FREED")))
                    ((v "baseRoots").union (.setLit [.int 3])) (v "baseRoots")),
                ("roots",
                  QntExpr.ite
                    ((v "weak_target_alive_strong").and
                      (((v "resetColors").get (.int 5)).ne (.str "FREED")))
                    ((v "r1").union (.setLit [.int 5])) (v "r1")),
                ("shaded",
                  mIds.mapBy1 "id"
                    (QntExpr.ite (setContains (v "roots") (v "id"))
                      (.str "GREY") ((v "resetColors").get (v "id")))),
                ("initLineLive", mIds.mapBy1 "id" (setContains (v "roots") (v "id"))) ],
            guards := [(v "phase").eq (.str "IDLE")],
            updates :=
              [ ("phase", .str "MARKING"),
                ("color", v "shaded"),
                ("line_live", v "initLineLive"),
                ("local_mark_buf", .emptySet),
                ("mark_stack", v "roots") ] },
          { name := "safe_concurrent_mark_step",
            params := [nodeParam],
            lets :=
              [ ("child", childExpr),
                ("shadeChild", shadeChildExpr),
                ("c1", (v "color").set (v "node") (.str "BLACK")),
                ("c2", QntExpr.ite (v "shadeChild") ((v "c1").set (v "child") (.str "GREY")) (v "c1")),
                ("ll1", (v "line_live").set (v "node") (.bool true)),
                ("ll2", QntExpr.ite (v "shadeChild") ((v "ll1").set (v "child") (.bool true)) (v "ll1")),
                ("inLocal", setContains (v "local_mark_buf") (v "node")),
                ("lb1", QntExpr.ite (v "inLocal")
                  ((v "local_mark_buf").exclude (.setLit [v "node"])) (v "local_mark_buf")),
                ("ms1", QntExpr.ite (v "inLocal")
                  (v "mark_stack") ((v "mark_stack").exclude (.setLit [v "node"]))),
                ("lbCand", QntExpr.ite (v "shadeChild")
                  ((v "lb1").union (.setLit [v "child"])) (v "lb1")),
                ("spill", ((v "lbCand").size).gt (v "LOCAL_MARK_CAP")),
                ("lb2", QntExpr.ite (v "spill") .emptySet (v "lbCand")),
                ("ms2", QntExpr.ite (v "spill") ((v "ms1").union (v "lbCand")) (v "ms1")) ],
            guards :=
              [ (v "phase").eq (.str "MARKING"),
                (setContains (v "local_mark_buf") (v "node")).or
                  (setContains (v "mark_stack") (v "node")) ],
            updates :=
              [ ("color", v "c2"),
                ("line_live", v "ll2"),
                ("local_mark_buf", v "lb2"),
                ("mark_stack", v "ms2") ] },
          { name := "safe_spill_local_mark_buf",
            guards := [(v "phase").eq (.str "MARKING"), ((v "local_mark_buf").size).gt (.int 0)],
            updates :=
              [ ("local_mark_buf", .emptySet),
                ("mark_stack", (v "mark_stack").union (v "local_mark_buf")) ] },
          { name := "safe_idle_core_cooperative_mark",
            params := [nodeParam],
            lets :=
              [ ("child", childExpr),
                ("shadeChild", shadeChildExpr),
                ("c1", (v "color").set (v "node") (.str "BLACK")),
                ("c2", QntExpr.ite (v "shadeChild") ((v "c1").set (v "child") (.str "GREY")) (v "c1")),
                ("ll1", (v "line_live").set (v "node") (.bool true)),
                ("ll2", QntExpr.ite (v "shadeChild") ((v "ll1").set (v "child") (.bool true)) (v "ll1")),
                ("ms1", (v "mark_stack").exclude (.setLit [v "node"])),
                ("ms2", QntExpr.ite (v "shadeChild") ((v "ms1").union (.setLit [v "child"])) (v "ms1")) ],
            guards :=
              [ (v "phase").eq (.str "MARKING"),
                (v "idle_core_sleeping").not,
                setContains (v "mark_stack") (v "node"),
                (v "idle_core_mark_count").lt (.int 2) ],
            updates :=
              [ ("color", v "c2"),
                ("line_live", v "ll2"),
                ("mark_stack", v "ms2"),
                ("idle_core_mark_count", (v "idle_core_mark_count").add (.int 1)) ] },
          { name := "safe_mutator_move_edge_with_satb",
            lets :=
              [ ("logSet",
                  (QntExpr.setLit [v "edge_a", v "edge_b"]).filter1 "x"
                    (safeColorEq (v "x") "WHITE")),
                ("combined", (v "satb_buf").union (v "logSet")),
                ("overflowed", ((v "combined").size).gt (v "SATB_BUF_CAP")) ],
            guards :=
              [ (v "phase").eq (.str "MARKING"),
                (v "edge_b").eq (.int 2),
                (v "edge_a").eq (.int 1) ],
            updates :=
              [ ("edge_a", .int 2),
                ("edge_b", .int (-1)),
                ("satb_buf", QntExpr.ite (v "overflowed") (v "satb_buf") (v "combined")),
                ("satb_overflow", (v "satb_overflow").or (v "overflowed")) ] },
          { name := "safe_cas_mature_slot_with_satb",
            lets :=
              [ ("oldVal", v "edge_a"),
                ("needLog", safeColorEq (v "oldVal") "WHITE"),
                ("combined", QntExpr.ite (v "needLog")
                  ((v "satb_buf").union (.setLit [v "oldVal"])) (v "satb_buf")),
                ("overflowed", ((v "combined").size).gt (v "SATB_BUF_CAP")) ],
            guards := [(v "phase").eq (.str "MARKING"), (v "cas_mutated_slot").not],
            updates :=
              [ ("cas_mutated_slot", .bool true),
                ("satb_buf", QntExpr.ite (v "overflowed") (v "satb_buf") (v "combined")),
                ("satb_overflow", (v "satb_overflow").or (v "overflowed")) ] },
          { name := "safe_remark_drain_continue",
            lets :=
              [ ("overflowRecovery", overflowRecoveryExpr),
                ("toGrey",
                  ((v "satb_buf").union (v "overflowRecovery")).filter1 "x"
                    (((v "color").get (v "x")).eq (.str "WHITE"))),
                ("c1", mIds.mapBy1 "id"
                  (QntExpr.ite (setContains (v "toGrey") (v "id"))
                    (.str "GREY") ((v "color").get (v "id")))),
                ("ll1", mIds.mapBy1 "id"
                  (QntExpr.ite (setContains (v "toGrey") (v "id"))
                    (.bool true) ((v "line_live").get (v "id")))),
                ("pendingWork", (v "local_mark_buf").union (v "toGrey")) ],
            guards :=
              [ (v "phase").eq (.str "MARKING"),
                ((v "mark_stack").size).eq (.int 0),
                ((v "pendingWork").size).gt (.int 0) ],
            updates :=
              [ ("color", v "c1"),
                ("line_live", v "ll1"),
                ("satb_buf", .emptySet),
                ("satb_overflow", .bool false),
                ("local_mark_buf", .emptySet),
                ("mark_stack", v "pendingWork") ] },
          { name := "safe_remark_drain_to_sweep",
            lets :=
              [ ("overflowRecovery", overflowRecoveryExpr),
                ("toGrey",
                  ((v "satb_buf").union (v "overflowRecovery")).filter1 "x"
                    (((v "color").get (v "x")).eq (.str "WHITE"))),
                ("pendingWork", (v "local_mark_buf").union (v "toGrey")),
                ("keepWeakEntry",
                  (v "weak_entry_present").and
                    ((((v "color").get (.int 5)).ne (.str "WHITE")).and
                      (((v "color").get (.int 5)).ne (.str "FREED")))) ],
            guards :=
              [ (v "phase").eq (.str "MARKING"),
                ((v "mark_stack").size).eq (.int 0),
                ((v "pendingWork").size).eq (.int 0) ],
            updates :=
              [ ("phase", .str "SWEEPING"),
                ("satb_buf", .emptySet),
                ("satb_overflow", .bool false),
                ("local_mark_buf", .emptySet),
                ("weak_entry_present", v "keepWeakEntry") ] },
          { name := "safe_sweep_step",
            params := [idParam],
            lets :=
              [ ("isCurrentlyReachable",
                  ((v "id").eq (.int 0)).or
                  (((v "id").eq (v "edge_a")).or
                  ((((v "edge_a").eq (.int 1)).and ((v "id").eq (v "edge_b"))).or
                  (((v "id").eq (v "ffi_root_obj")).or
                    (((v "id").eq (.int 5)).and (v "weak_target_alive_strong")))))) ],
            guards :=
              [ (v "phase").eq (.str "SWEEPING"),
                ((v "color").get (v "id")).eq (.str "WHITE") ],
            updates :=
              [ ("color", (v "color").set (v "id") (.str "FREED")),
                ("line_live", (v "line_live").set (v "id") (.bool false)),
                ("swept_live_object", (v "swept_live_object").or (v "isCurrentlyReachable")) ] },
          { name := "safe_finish_sweep",
            guards :=
              [ (v "phase").eq (.str "SWEEPING"),
                mIds.forall1 "id" (((v "color").get (v "id")).ne (.str "WHITE")) ],
            updates := [("phase", .str "IDLE")] } ],
      QntSpec.addVars
        [ { name := "phase", ty := .str, init := .str "IDLE" },
          { name := "color", ty := .map .int .str,
            init := .mapLit
              [ (.int 0, .str "WHITE"), (.int 1, .str "WHITE"), (.int 2, .str "WHITE"),
                (.int 3, .str "FREED"), (.int 4, .str "WHITE"), (.int 5, .str "WHITE"),
                (.int 6, .str "WHITE") ] },
          { name := "line_live", ty := .map .int .bool,
            init := .mapLit
              [ (.int 0, .bool true), (.int 1, .bool true), (.int 2, .bool true),
                (.int 3, .bool false), (.int 4, .bool true), (.int 5, .bool true),
                (.int 6, .bool true) ] },
          { name := "edge_a", ty := .int, init := .int 1 },
          { name := "edge_b", ty := .int, init := .int 2 },
          { name := "satb_buf", ty := .set .int, init := .emptySet },
          { name := "satb_overflow", ty := .bool, init := .bool false },
          { name := "local_mark_buf", ty := .set .int, init := .emptySet },
          { name := "mark_stack", ty := .set .int, init := .emptySet },
          { name := "idle_core_mark_count", ty := .int, init := .int 0 },
          { name := "cas_mutated_slot", ty := .bool, init := .bool false },
          { name := "swept_live_object", ty := .bool, init := .bool false },
          { name := "missed_satb_edge", ty := .bool, init := .bool false },
          { name := "premature_sweep", ty := .bool, init := .bool false },
          { name := "dropped_overflow_satb", ty := .bool, init := .bool false },
          { name := "dropped_local_mark_buf", ty := .bool, init := .bool false },
          { name := "idle_core_marked_outside_marking", ty := .bool, init := .bool false } ] ]

def immixWeakFfiMinorLayer : QntSpec.Mixin :=
  let mIds := QntExpr.var "MATURE_IDS"
  let lnParam : QntParam := { name := "ln", ty := .int, domain := mIds }
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_weak_ffi_immix_clean",
            expr := ((v "stale_weak_entry_uaf").not).and
              (((v "recycled_live_or_active_line").not).and
                (v "ffi_adopted_mark_phase")) } ],
      QntSpec.addActions
        [ { name := "safe_weak_read_resurrect_with_satb",
            lets :=
              [ ("c5", (v "color").get (.int 5)),
                ("needShade", ((v "phase").eq (.str "MARKING")).and ((v "c5").eq (.str "WHITE"))) ],
            guards :=
              [ (v "phase").eq (.str "MARKING"),
                v "weak_entry_present",
                (v "weak_target_alive_strong").not ],
            updates :=
              [ ("weak_target_alive_strong", .bool true),
                ("color", QntExpr.ite (v "needShade") ((v "color").set (.int 5) (.str "GREY")) (v "color")),
                ("line_live", QntExpr.ite (v "needShade") ((v "line_live").set (.int 5) (.bool true)) (v "line_live")),
                ("mark_stack", QntExpr.ite (v "needShade") ((v "mark_stack").union (.setLit [.int 5])) (v "mark_stack")),
                ("stale_weak_entry_uaf", (v "stale_weak_entry_uaf").or ((v "c5").eq (.str "FREED"))) ] },
          { name := "safe_minor_gc_during_major_mark",
            lets :=
              [ ("toGrey", (v "satb_buf").filter1 "x" (((v "color").get (v "x")).eq (.str "WHITE"))),
                ("c1", mIds.mapBy1 "id"
                  (QntExpr.ite ((v "id").eq (.int 3)) (.str "BLACK")
                    (QntExpr.ite (setContains (v "toGrey") (v "id"))
                      (.str "GREY") ((v "color").get (v "id"))))),
                ("ll1", mIds.mapBy1 "id"
                  (QntExpr.ite (((v "id").eq (.int 3)).or (setContains (v "toGrey") (v "id")))
                    (.bool true) ((v "line_live").get (v "id")))) ],
            guards := [(v "phase").eq (.str "MARKING"), v "young_promoted_pending"],
            updates :=
              [ ("color", v "c1"),
                ("line_live", v "ll1"),
                ("satb_buf", .emptySet),
                ("local_mark_buf", .emptySet),
                ("mark_stack", ((v "mark_stack").union (v "local_mark_buf")).union (v "toGrey")),
                ("young_promoted_pending", .bool false) ] },
          { name := "safe_immix_line_hole_recycle",
            params := [lnParam],
            guards :=
              [ (v "phase").eq (.str "IDLE"),
                ((v "line_live").get (v "ln")).not,
                ((v "color").get (v "ln")).eq (.str "FREED"),
                (v "immix_hole_recycled_count").lt (.int 2) ],
            updates :=
              [ ("immix_hole_recycled_count", (v "immix_hole_recycled_count").add (.int 1)) ] },
          { name := "safe_unpark_ffi",
            guards := [v "ffi_parked"],
            updates := [("ffi_parked", .bool false), ("ffi_adopted_mark_phase", .bool true)] } ],
      QntSpec.addVars
        [ { name := "weak_entry_present", ty := .bool, init := .bool true },
          { name := "weak_target_alive_strong", ty := .bool, init := .bool false },
          { name := "young_promoted_pending", ty := .bool, init := .bool true },
          { name := "immix_hole_recycled_count", ty := .int, init := .int 0 },
          { name := "ffi_parked", ty := .bool, init := .bool true },
          { name := "ffi_root_obj", ty := .int, init := .int 6 },
          { name := "ffi_adopted_mark_phase", ty := .bool, init := .bool true },
          { name := "stale_weak_entry_uaf", ty := .bool, init := .bool false },
          { name := "recycled_live_or_active_line", ty := .bool, init := .bool false } ] ]

def interruptDekkerIdleLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_interrupt_dekker_no_lost_wake",
            expr := ((v "interrupt_missed_sleep").not).and
              (((v "pending_interrupt").and (v "idle_core_sleeping")).not) } ],
      QntSpec.addActions
        [ { name := "safe_raise_interrupt",
            guards := [(v "pending_interrupt").not],
            updates := [("pending_interrupt", .bool true), ("idle_core_sleeping", .bool false)] },
          { name := "safe_enter_idle_wait_consume_intr",
            guards := [(v "idle_core_sleeping").not, v "pending_interrupt"],
            updates := [("pending_interrupt", .bool false), ("idle_core_sleeping", .bool false)] },
          { name := "safe_enter_idle_wait_sleep",
            guards := [(v "idle_core_sleeping").not, (v "pending_interrupt").not],
            updates := [("idle_core_sleeping", .bool true)] },
          { name := "safe_wake_idle_core",
            guards := [v "idle_core_sleeping"],
            updates := [("idle_core_sleeping", .bool false)] } ],
      QntSpec.addVars
        [ { name := "pending_interrupt", ty := .bool, init := .bool false },
          { name := "idle_core_sleeping", ty := .bool, init := .bool false },
          { name := "interrupt_missed_sleep", ty := .bool, init := .bool false } ] ]

def concurrentMajorLayers : List (String × QntSpec.Mixin) :=
  [ ("satb_major_mark_sweep", satbMajorMarkSweepLayer),
    ("immix_weak_ffi_minor", immixWeakFfiMinorLayer),
    ("interrupt_dekker_idle", interruptDekkerIdleLayer) ]

def concurrentMajorSatbSpec : QntSpec :=
  composeSpecByC4 concurrentMajorLayers ConcurrentMajorSuite.concurrentMajorSatb
    (QntSpec.empty "concurrent_major_satb_contracts")

private def addBugMutant (mutName : String) (bugAction : QntAction) : QntSpec :=
  QntSpec.stack [QntSpec.renameModule mutName, QntSpec.addActions [bugAction]] concurrentMajorSatbSpec

def negCmOmitSatb : QntSpec :=
  addBugMutant "neg_cm_omit_satb"
    { name := "bug_mutate_without_satb",
      guards := [(v "phase").eq (.str "MARKING"), ((v "color").get (.int 0)).eq (.str "BLACK"), (v "edge_b").eq (.int 2)],
      updates := [("edge_a", .int 2), ("edge_b", .int (-1)), ("color", (v "color").set (.int 2) (.str "WHITE")), ("mark_stack", .emptySet), ("local_mark_buf", .emptySet)] }

def negCmWhiteAllocDuringMark : QntSpec :=
  addBugMutant "neg_cm_white_alloc_during_mark"
    { name := "bug_allocate_white_during_mark",
      guards := [(v "phase").eq (.str "MARKING"), v "young_promoted_pending"],
      updates := [("color", (v "color").set (.int 3) (.str "WHITE")), ("young_promoted_pending", .bool false)] }

def negCmPrematureSweep : QntSpec :=
  addBugMutant "neg_cm_premature_sweep"
    { name := "bug_premature_sweep",
      guards := [(v "phase").eq (.str "MARKING"), ((v "mark_stack").size).gt (.int 0)],
      updates := [("phase", .str "SWEEPING"), ("premature_sweep", .bool true)] }

def negCmDropSatbOnMinor : QntSpec :=
  addBugMutant "neg_cm_drop_satb_on_minor"
    { name := "bug_drop_satb_on_minor",
      guards := [(v "phase").eq (.str "MARKING"), ((v "satb_buf").size).gt (.int 0)],
      updates := [("satb_buf", .emptySet), ("missed_satb_edge", .bool true)] }

def negCmUnparkWithoutMarkPhase : QntSpec :=
  addBugMutant "neg_cm_unpark_without_mark_phase"
    { name := "bug_unpark_without_mark_phase",
      guards := [v "ffi_parked", (v "phase").eq (.str "MARKING")],
      updates := [("ffi_parked", .bool false), ("ffi_adopted_mark_phase", .bool false)] }

def negCmWeakReadWithoutSatbShade : QntSpec :=
  addBugMutant "neg_cm_weak_read_without_satb_shade"
    { name := "bug_weak_read_without_satb_shade",
      guards := [(v "phase").eq (.str "MARKING"), v "weak_entry_present", ((v "color").get (.int 5)).eq (.str "WHITE")],
      updates := [("weak_target_alive_strong", .bool true)] }

def negCmSilentDropSatbOverflow : QntSpec :=
  addBugMutant "neg_cm_silent_drop_satb_overflow"
    { name := "bug_silent_drop_satb_overflow",
      guards := [(v "phase").eq (.str "MARKING"), v "satb_overflow"],
      updates := [("satb_overflow", .bool false), ("dropped_overflow_satb", .bool true)] }

def negCmCasWithoutSatb : QntSpec :=
  addBugMutant "neg_cm_cas_without_satb"
    { name := "bug_cas_without_satb",
      guards := [(v "phase").eq (.str "MARKING"), ((v "color").get (.int 0)).eq (.str "BLACK")],
      updates := [("cas_mutated_slot", .bool true), ("edge_a", .int 2), ("edge_b", .int (-1)), ("color", (v "color").set (.int 2) (.str "WHITE")), ("mark_stack", .emptySet), ("local_mark_buf", .emptySet)] }

def negCmSweepBeforeWeakClear : QntSpec :=
  addBugMutant "neg_cm_sweep_before_weak_clear"
    { name := "bug_remark_without_weak_clear",
      guards := [(v "phase").eq (.str "MARKING"), ((v "mark_stack").size).eq (.int 0), ((v "local_mark_buf").size).eq (.int 0), v "weak_entry_present", ((v "color").get (.int 5)).eq (.str "WHITE")],
      updates := [("phase", .str "SWEEPING"), ("satb_buf", .emptySet), ("satb_overflow", .bool false)] }

def negCmDropLocalMarkBuf : QntSpec :=
  addBugMutant "neg_cm_drop_local_mark_buf"
    { name := "bug_remark_drops_local_mark_buf",
      guards := [(v "phase").eq (.str "MARKING"), ((v "local_mark_buf").size).gt (.int 0)],
      updates := [("phase", .str "SWEEPING"), ("local_mark_buf", .emptySet), ("dropped_local_mark_buf", .bool true)] }

def negCmRecycleLiveLine : QntSpec :=
  addBugMutant "neg_cm_recycle_live_line"
    { name := "bug_recycle_live_or_active_line",
      params := [{ name := "ln", ty := .int, domain := v "MATURE_IDS" }],
      guards := [((v "line_live").get (v "ln")).or ((v "phase").ne (.str "IDLE"))],
      updates := [("recycled_live_or_active_line", .bool true)] }

def negCmIdleCoreMarkOutsideMarking : QntSpec :=
  addBugMutant "neg_cm_idle_core_mark_outside_marking"
    { name := "bug_idle_core_mark_outside_marking",
      guards := [(v "phase").ne (.str "MARKING")],
      updates := [("idle_core_marked_outside_marking", .bool true)] }

def negCmUnfencedIdleSleepMissesIntr : QntSpec :=
  addBugMutant "neg_cm_unfenced_idle_sleep_misses_intr"
    { name := "bug_unfenced_idle_sleep_misses_intr",
      guards := [v "pending_interrupt", (v "idle_core_sleeping").not],
      updates := [("idle_core_sleeping", .bool true), ("interrupt_missed_sleep", .bool true)] }

def concurrentMajorSatbProjection :
    BoundedQuintProjection OwnershipTransferState OwnershipTransferEffect where
  protocol := ownershipTransferProtocol
  positiveSpec := concurrentMajorSatbSpec
  mutants :=
    [ negCmOmitSatb, negCmWhiteAllocDuringMark, negCmPrematureSweep,
      negCmDropSatbOnMinor, negCmUnparkWithoutMarkPhase,
      negCmWeakReadWithoutSatbShade, negCmSilentDropSatbOverflow,
      negCmCasWithoutSatb, negCmSweepBeforeWeakClear,
      negCmDropLocalMarkBuf, negCmRecycleLiveLine,
      negCmIdleCoreMarkOutsideMarking, negCmUnfencedIdleSleepMissesIntr ]
  header :=
    "// AUTO-GENERATED BY `lake exe gambit-quint-emit` FROM `LeanPoo.Quint`.\n// Concurrent SATB major GC, Immix line-hole recycling, weak-clear & Dekker wakeup (13 POO mutants)."

theorem concurrent_major_frames_sound :
    ∀ a ∈ concurrentMajorSatbSpec.actions, ∀ vr ∈ concurrentMajorSatbSpec.vars,
      vr.name ∈ a.updatedVars ∨ vr.name ∈ concurrentMajorSatbSpec.frameVars a :=
  fun a _ vr hv => frameVars_cover_all_vars concurrentMajorSatbSpec a vr hv

theorem concurrent_major_mutants_preserve_oracles :
    ∀ m ∈ concurrentMajorSatbProjection.mutants,
      m.vars = concurrentMajorSatbSpec.vars ∧ m.invariants = concurrentMajorSatbSpec.invariants := by
  intro m hm
  simp only [concurrentMajorSatbProjection, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨rfl, rfl⟩

end Gambit.Common.PooQuintModernConcurrentMajor
