import PooQuintTraits

/-!
  POO-Managed Official Gambit Runtime Specifications: Device Condvar, TLS/ErrFmt & CTE/Trace/ModuleConfig.

  Migrates three pure-scalar `official-gambit/quint/` interleaving specifications onto
  `LeanPoo.Quint` (`QntSpec.Mixin`, `composeSpecByC4`, `QntSpec.deriveMutant`, and
  `BoundedQuintProjection`) with zero hand-copied frame conditions and zero `sed` mutants:
  1. `device_condvar_btq_deq_interleaving`: weak-memory device condvar `btq-deq`
     detach + broadcast locking under `condvar -> processor` order (3 POO mutants).
  2. `tls_want_op_and_err_buf_interleaving`: OpenSSL TCP select atomic `want_op` CAS
     reset and stack-buffer OS/TLS error formatting (2 POO mutants).
  3. `cte_cas_trace_and_module_config_interleaving`: lock-free `##vector-cas!` CTE
     macro updates, serialized trace/break hooks, and module-config RMW (3 POO mutants).
-/

namespace Gambit.Common.PooQuintOfficialIoAndCte

open LeanPoo.Prototype
open LeanPoo.Object
open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open LeanPoo.Quint
open Gambit.Common.OwnershipAndPublication
open Gambit.Common.SafepointAndContextBoundary
open Gambit.Common.PooQuintTraits

@[inline] private def v (name : String) : QntExpr := .var name

/-! ## 1. `device_condvar_btq_deq_interleaving` (1 POO Layer + 3 Zero-`sed` Mutants) -/

def deviceCondvarBtqDeqLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_no_unlocked_deq_mutation",
            expr := (v "unlocked_deq_mutation").not },
          { name := "inv_no_torn_p1_deq",
            expr := ((v "torn_link_observed").not).and
              ((v "p1_has_cv").implies (((v "cv_next").eq (.str "p1")).and ((v "cv_prev").eq (.str "p1")))) },
          { name := "inv_unique_processor_owner",
            expr := ((v "p0_has_cv").and (v "p1_has_cv")).not },
          { name := "inv_lock_order",
            expr := (v "lock_order_inverted").not },
          { name := "inv_no_lost_or_racy_wakeup",
            expr := ((v "lost_wakeup_observed").not).and
              ((((v "p0_pc").eq (.str "done")).and (((v "p1_pc").eq (.str "done")).and (v "waiter_b_waiting"))).implies
                ((v "p0_has_cv").or (v "p1_has_cv"))) } ],
      QntSpec.addActions
        [ { name := "p0_enter_broadcast",
            guards := [(v "p0_pc").eq (.str "idle"), (v "cv_lock").eq (.str "none")],
            updates :=
              [ ("cv_lock", .str "p0"),
                ("lock_order_inverted", (v "lock_order_inverted").or ((v "p0_lock").eq (.str "p0"))),
                ("p0_pc", .str "locked_cv") ] },
          { name := "p0_detach_step1",
            guards := [(v "p0_pc").eq (.str "locked_cv"), (v "p0_lock").eq (.str "none")],
            updates :=
              [ ("p0_lock", .str "p0"),
                ("p0_has_cv", .bool false),
                ("cv_prev", .str "self"),
                ("p0_pc", .str "detaching_1") ] },
          { name := "p0_detach_step2",
            guards := [(v "p0_pc").eq (.str "detaching_1")],
            updates :=
              [ ("torn_link_observed", (v "torn_link_observed").or (v "p1_has_cv")),
                ("cv_next", .str "self"),
                ("p0_lock", .str "none"),
                ("p0_pc", .str "signaling") ] },
          { name := "p0_signal_all",
            guards := [(v "p0_pc").eq (.str "signaling"), (v "cv_lock").eq (.str "p0")],
            updates :=
              [ ("waiter_a_waiting", .bool false),
                ("waiter_b_waiting", .bool false),
                ("waiter_b_done", (v "waiter_b_done").or (v "waiter_b_waiting")),
                ("cv_lock", .str "none"),
                ("p0_pc", .str "done") ] },
          { name := "p1_wait_for_io_enter",
            guards :=
              [ (v "p1_pc").eq (.str "idle"),
                (v "cv_lock").eq (.str "none"),
                (v "p1_lock").eq (.str "none") ],
            updates :=
              [ ("cv_lock", .str "p1"),
                ("p1_lock", .str "p1"),
                ("waiter_b_waiting", .bool true),
                ("p1_saw_detached", (v "cv_prev").eq (.str "self")),
                ("p1_pc", .str "checked_prev") ] },
          { name := "p1_wait_for_io_commit",
            guards := [(v "p1_pc").eq (.str "checked_prev")],
            updates :=
              [ ("p1_has_cv", QntExpr.ite (v "p1_saw_detached") (.bool true) (v "p1_has_cv")),
                ("cv_next", QntExpr.ite (v "p1_saw_detached") (.str "p1") (v "cv_next")),
                ("cv_prev", QntExpr.ite (v "p1_saw_detached") (.str "p1") (v "cv_prev")),
                ("lost_wakeup_observed",
                  (v "lost_wakeup_observed").or ((v "p1_saw_detached").and ((v "p0_pc").eq (.str "signaling")))),
                ("p1_lock", .str "none"),
                ("cv_lock", .str "none"),
                ("p1_pc", .str "done") ] },
          { name := "stutter",
            guards := [(v "p0_pc").eq (.str "done"), (v "p1_pc").eq (.str "done")],
            updates := [] } ],
      QntSpec.addVars
        [ { name := "cv_lock", ty := .str, init := .str "none" },
          { name := "p0_lock", ty := .str, init := .str "none" },
          { name := "p1_lock", ty := .str, init := .str "none" },
          { name := "p0_has_cv", ty := .bool, init := .bool true },
          { name := "p1_has_cv", ty := .bool, init := .bool false },
          { name := "cv_next", ty := .str, init := .str "p0" },
          { name := "cv_prev", ty := .str, init := .str "p0" },
          { name := "waiter_a_waiting", ty := .bool, init := .bool true },
          { name := "waiter_b_waiting", ty := .bool, init := .bool false },
          { name := "waiter_b_done", ty := .bool, init := .bool false },
          { name := "p0_pc", ty := .str, init := .str "idle" },
          { name := "p1_pc", ty := .str, init := .str "idle" },
          { name := "p1_saw_detached", ty := .bool, init := .bool false },
          { name := "unlocked_deq_mutation", ty := .bool, init := .bool false },
          { name := "torn_link_observed", ty := .bool, init := .bool false },
          { name := "lock_order_inverted", ty := .bool, init := .bool false },
          { name := "lost_wakeup_observed", ty := .bool, init := .bool false } ] ]

/-! ## 2. `tls_want_op_and_err_buf_interleaving` (2 POO Layers + 2 Zero-`sed` Mutants) -/

def tlsWantOpCasLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_no_tls_select_race",
            expr := ((v "tls_race_bug").not).and ((v "want_op_clobber_bug").not) } ],
      QntSpec.addActions
        [ { name := "close_frees_tls",
            guards := [v "tls_alive"],
            updates := [("tls_alive", .bool false)] },
          { name := "ssl_read_sets_want_write",
            guards := [v "tls_alive"],
            updates := [("want_op_inited", .bool true), ("want_op_val", .int 1)] },
          { name := "selector_load_want_op",
            guards := [(v "select_phase").eq (.str "idle")],
            updates :=
              [ ("select_phase", .str "loaded"),
                ("select_obs_op", v "want_op_val"),
                ("tls_race_bug", (v "tls_race_bug").or ((v "want_op_inited").not)) ] },
          { name := "selector_reset_want_op",
            guards := [(v "select_phase").eq (.str "loaded")],
            updates :=
              [ ("select_phase", .str "idle"),
                ("want_op_val",
                  QntExpr.ite ((v "want_op_val").eq (v "select_obs_op")) (.int 0) (v "want_op_val")) ] } ],
      QntSpec.addVars
        [ { name := "tls_alive", ty := .bool, init := .bool true },
          { name := "want_op_inited", ty := .bool, init := .bool true },
          { name := "want_op_val", ty := .int, init := .int 0 },
          { name := "select_phase", ty := .str, init := .str "idle" },
          { name := "select_obs_op", ty := .int, init := .int 0 },
          { name := "tls_race_bug", ty := .bool, init := .bool false },
          { name := "want_op_clobber_bug", ty := .bool, init := .bool false } ] ]

def errFmtStackBufLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_no_err_buf_corruption",
            expr := (v "err_buf_corrupted").not } ],
      QntSpec.addActions
        [ { name := "t1_format_err",
            guards := [(v "t1_phase").eq (.str "idle")],
            updates := [("t1_phase", .str "formatted"), ("t1_buf", .int 11)] },
          { name := "t2_format_err",
            guards := [(v "t2_phase").eq (.str "idle")],
            updates := [("t2_phase", .str "formatted"), ("t2_buf", .int 22)] },
          { name := "t1_copy_err_to_scm",
            guards := [(v "t1_phase").eq (.str "formatted")],
            updates :=
              [ ("t1_phase", .str "done"),
                ("err_buf_corrupted", (v "err_buf_corrupted").or ((v "t1_buf").ne (.int 11))) ] },
          { name := "stutter",
            guards := [],
            updates := [] } ],
      QntSpec.addVars
        [ { name := "static_err_buf", ty := .int, init := .int 0 },
          { name := "t1_phase", ty := .str, init := .str "idle" },
          { name := "t1_buf", ty := .int, init := .int 0 },
          { name := "t2_phase", ty := .str, init := .str "idle" },
          { name := "t2_buf", ty := .int, init := .int 0 },
          { name := "err_buf_corrupted", ty := .bool, init := .bool false } ] ]

/-! ## 3. `cte_cas_trace_and_module_config_interleaving` (3 POO Layers + 3 Zero-`sed` Mutants) -/

def cteCasMacroLayer : QntSpec.Mixin :=
  let w1Next :=
    QntExpr.ite (((v "w1_snap").eq (.int 0)).or ((v "w1_snap").eq (.int 2)))
      ((v "w1_snap").add (.int 1)) (v "w1_snap")
  let w2Next :=
    QntExpr.ite (((v "w2_snap").eq (.int 0)).or ((v "w2_snap").eq (.int 1)))
      ((v "w2_snap").add (.int 2)) (v "w2_snap")
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_cte_no_lost_macro",
            expr := (((v "w1_pc").eq (.int 2)).implies
                (((v "cte_head").eq (.int 1)).or ((v "cte_head").eq (.int 3)))).and
              (((v "w2_pc").eq (.int 2)).implies
                (((v "cte_head").eq (.int 2)).or ((v "cte_head").eq (.int 3)))) } ],
      QntSpec.addActions
        [ { name := "cte_w1_load",
            guards := [(v "w1_pc").eq (.int 0)],
            updates := [("w1_snap", v "cte_head"), ("w1_pc", .int 1)] },
          { name := "cte_w1_commit",
            guards := [(v "w1_pc").eq (.int 1)],
            updates :=
              [ ("cte_head", QntExpr.ite ((v "cte_head").eq (v "w1_snap")) w1Next (v "cte_head")),
                ("w1_pc", QntExpr.ite ((v "cte_head").eq (v "w1_snap")) (.int 2) (.int 0)) ] },
          { name := "cte_w2_load",
            guards := [(v "w2_pc").eq (.int 0)],
            updates := [("w2_snap", v "cte_head"), ("w2_pc", .int 1)] },
          { name := "cte_w2_commit",
            guards := [(v "w2_pc").eq (.int 1)],
            updates :=
              [ ("cte_head", QntExpr.ite ((v "cte_head").eq (v "w2_snap")) w2Next (v "cte_head")),
                ("w2_pc", QntExpr.ite ((v "cte_head").eq (v "w2_snap")) (.int 2) (.int 0)) ] } ],
      QntSpec.addVars
        [ { name := "cte_head", ty := .int, init := .int 0 },
          { name := "w1_pc", ty := .int, init := .int 0 },
          { name := "w1_snap", ty := .int, init := .int 0 },
          { name := "w2_pc", ty := .int, init := .int 0 },
          { name := "w2_snap", ty := .int, init := .int 0 } ] ]

def traceBreakHookLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_trace_break_hook_consistency",
            expr := ((v "tb_lock").eq (.int 0)).implies
              (((v "hook_trace_bit").eq (v "in_trace_list")).and
                (((v "hook_break_bit").eq (v "in_break_list")).and
                  ((v "hook_installed").eq ((v "in_trace_list").or (v "in_break_list"))))) } ],
      QntSpec.addActions
        [ { name := "tb_t1_trace_begin",
            guards := [(v "tb_t1_pc").eq (.int 0), (v "tb_lock").eq (.int 0)],
            updates :=
              [ ("tb_lock", .int 1),
                ("tb_t1_saw_hook", v "hook_installed"),
                ("tb_t1_pc", .int 1) ] },
          { name := "tb_t1_trace_commit",
            guards := [(v "tb_t1_pc").eq (.int 1), (v "tb_lock").eq (.int 1)],
            updates :=
              [ ("hook_installed", .bool true),
                ("hook_trace_bit", .bool true),
                ("hook_break_bit", QntExpr.ite (v "tb_t1_saw_hook") (v "hook_break_bit") (.bool false)),
                ("in_trace_list", .bool true),
                ("tb_lock", .int 0),
                ("tb_t1_pc", .int 2) ] },
          { name := "tb_t2_break_begin",
            guards := [(v "tb_t2_pc").eq (.int 0), (v "tb_lock").eq (.int 0)],
            updates :=
              [ ("tb_lock", .int 2),
                ("tb_t2_saw_hook", v "hook_installed"),
                ("tb_t2_pc", .int 1) ] },
          { name := "tb_t2_break_commit",
            guards := [(v "tb_t2_pc").eq (.int 1), (v "tb_lock").eq (.int 2)],
            updates :=
              [ ("hook_installed", .bool true),
                ("hook_break_bit", .bool true),
                ("hook_trace_bit", QntExpr.ite (v "tb_t2_saw_hook") (v "hook_trace_bit") (.bool false)),
                ("in_break_list", .bool true),
                ("tb_lock", .int 0),
                ("tb_t2_pc", .int 2) ] } ],
      QntSpec.addVars
        [ { name := "tb_lock", ty := .int, init := .int 0 },
          { name := "hook_installed", ty := .bool, init := .bool false },
          { name := "hook_trace_bit", ty := .bool, init := .bool false },
          { name := "hook_break_bit", ty := .bool, init := .bool false },
          { name := "in_trace_list", ty := .bool, init := .bool false },
          { name := "in_break_list", ty := .bool, init := .bool false },
          { name := "tb_t1_pc", ty := .int, init := .int 0 },
          { name := "tb_t1_saw_hook", ty := .bool, init := .bool false },
          { name := "tb_t2_pc", ty := .int, init := .int 0 },
          { name := "tb_t2_saw_hook", ty := .bool, init := .bool false } ] ]

def moduleConfigRmwLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_module_config_no_lost_entry",
            expr := (((v "mc_t1_pc").eq (.int 2)).implies
                (((v "mc_list").eq (.int 1)).or ((v "mc_list").eq (.int 3)))).and
              (((v "mc_t2_pc").eq (.int 2)).implies
                (((v "mc_list").eq (.int 2)).or ((v "mc_list").eq (.int 3)))) } ],
      QntSpec.addActions
        [ { name := "mc_t1_begin",
            guards := [(v "mc_t1_pc").eq (.int 0), (v "mc_lock").eq (.int 0)],
            updates :=
              [ ("mc_lock", .int 1),
                ("mc_t1_snap", v "mc_list"),
                ("mc_t1_pc", .int 1) ] },
          { name := "mc_t1_commit",
            guards := [(v "mc_t1_pc").eq (.int 1), (v "mc_lock").eq (.int 1)],
            updates :=
              [ ("mc_list",
                  QntExpr.ite (((v "mc_t1_snap").eq (.int 0)).or ((v "mc_t1_snap").eq (.int 2)))
                    ((v "mc_t1_snap").add (.int 1)) (v "mc_t1_snap")),
                ("mc_lock", .int 0),
                ("mc_t1_pc", .int 2) ] },
          { name := "mc_t2_begin",
            guards := [(v "mc_t2_pc").eq (.int 0), (v "mc_lock").eq (.int 0)],
            updates :=
              [ ("mc_lock", .int 2),
                ("mc_t2_snap", v "mc_list"),
                ("mc_t2_pc", .int 1) ] },
          { name := "mc_t2_commit",
            guards := [(v "mc_t2_pc").eq (.int 1), (v "mc_lock").eq (.int 2)],
            updates :=
              [ ("mc_list",
                  QntExpr.ite (((v "mc_t2_snap").eq (.int 0)).or ((v "mc_t2_snap").eq (.int 1)))
                    ((v "mc_t2_snap").add (.int 2)) (v "mc_t2_snap")),
                ("mc_lock", .int 0),
                ("mc_t2_pc", .int 2) ] },
          { name := "stutter",
            guards := [],
            updates := [] } ],
      QntSpec.addVars
        [ { name := "mc_lock", ty := .int, init := .int 0 },
          { name := "mc_list", ty := .int, init := .int 0 },
          { name := "mc_t1_pc", ty := .int, init := .int 0 },
          { name := "mc_t1_snap", ty := .int, init := .int 0 },
          { name := "mc_t2_pc", ty := .int, init := .int 0 },
          { name := "mc_t2_snap", ty := .int, init := .int 0 } ] ]

/-! ## 4. C4-MOP Suite Composition, Mutants & Dual Projections -/

inductive OfficialIoAndCteSuite where
  | deviceCondvar
  | tlsErrBuf
  | cteTraceModule
  deriving DecidableEq, Repr

instance : C4Dispatch OfficialIoAndCteSuite where
  precedence
    | .deviceCondvar => ["DeviceCondvarBtqDeqLayer"]
    | .tlsErrBuf => ["ErrFmtStackBufLayer", "TlsWantOpCasLayer"]
    | .cteTraceModule => ["ModuleConfigRmwLayer", "TraceBreakHookLayer", "CteCasMacroLayer"]

def officialIoAndCteLayers : List (String × QntSpec.Mixin) :=
  [ ("DeviceCondvarBtqDeqLayer", deviceCondvarBtqDeqLayer),
    ("TlsWantOpCasLayer", tlsWantOpCasLayer),
    ("ErrFmtStackBufLayer", errFmtStackBufLayer),
    ("CteCasMacroLayer", cteCasMacroLayer),
    ("TraceBreakHookLayer", traceBreakHookLayer),
    ("ModuleConfigRmwLayer", moduleConfigRmwLayer) ]

def deviceCondvarBtqDeqSpec : QntSpec :=
  composeSpecByC4 officialIoAndCteLayers OfficialIoAndCteSuite.deviceCondvar
    (QntSpec.empty "device_condvar_btq_deq_interleaving")

def tlsWantOpAndErrBufSpec : QntSpec :=
  composeSpecByC4 officialIoAndCteLayers OfficialIoAndCteSuite.tlsErrBuf
    (QntSpec.empty "tls_want_op_and_err_buf_interleaving")

def cteCasTraceModuleConfigSpec : QntSpec :=
  composeSpecByC4 officialIoAndCteLayers OfficialIoAndCteSuite.cteTraceModule
    (QntSpec.empty "cte_cas_trace_and_module_config_interleaving")

def negDevcvUnlockedCondvar : QntSpec :=
  QntSpec.deriveMutant deviceCondvarBtqDeqSpec "neg_devcv_unlocked_condvar"
    [ QntSpec.dropActionGuard "p0_enter_broadcast" 1,
      QntSpec.replaceActionUpdate "p0_enter_broadcast" "cv_lock" (v "cv_lock"),
      QntSpec.replaceActionUpdate "p0_detach_step1" "unlocked_deq_mutation" (.bool true),
      QntSpec.dropActionGuard "p0_signal_all" 1 ]

def negDevcvUnlockedProc : QntSpec :=
  QntSpec.deriveMutant deviceCondvarBtqDeqSpec "neg_devcv_unlocked_proc"
    [ QntSpec.dropActionGuard "p0_detach_step1" 1,
      QntSpec.replaceActionUpdate "p0_detach_step1" "p0_lock" (v "p0_lock"),
      QntSpec.replaceActionUpdate "p0_detach_step1" "unlocked_deq_mutation" (.bool true) ]

def negDevcvGapBeforeSignal : QntSpec :=
  QntSpec.deriveMutant deviceCondvarBtqDeqSpec "neg_devcv_gap_before_signal"
    [ QntSpec.replaceActionUpdate "p0_detach_step2" "cv_lock" (.str "none"),
      QntSpec.dropActionGuard "p0_signal_all" 1,
      QntSpec.extendActionGuards "p0_signal_all" [(v "cv_lock").eq (.str "none")] ]

def negTlsNonatomicWantOp : QntSpec :=
  QntSpec.deriveMutant tlsWantOpAndErrBufSpec "neg_tls_nonatomic_want_op"
    [ QntSpec.replaceActionUpdate "selector_load_want_op" "tls_race_bug"
        ((v "tls_race_bug").or (((v "want_op_inited").not).or ((v "tls_alive").not))),
      QntSpec.replaceActionUpdate "selector_reset_want_op" "want_op_clobber_bug"
        ((v "want_op_clobber_bug").or ((v "want_op_val").ne (v "select_obs_op"))),
      QntSpec.replaceActionUpdate "selector_reset_want_op" "want_op_val" (.int 0) ]

def negStaticErrBufClobber : QntSpec :=
  QntSpec.deriveMutant tlsWantOpAndErrBufSpec "neg_static_err_buf_clobber"
    [ QntSpec.replaceActionUpdate "t1_format_err" "static_err_buf" (.int 11),
      QntSpec.replaceActionUpdate "t2_format_err" "static_err_buf" (.int 22),
      QntSpec.replaceActionUpdate "t1_copy_err_to_scm" "err_buf_corrupted"
        ((v "err_buf_corrupted").or ((v "static_err_buf").ne (.int 11))) ]

def negCteUnlockedRmw : QntSpec :=
  let w1Next :=
    QntExpr.ite (((v "w1_snap").eq (.int 0)).or ((v "w1_snap").eq (.int 2)))
      ((v "w1_snap").add (.int 1)) (v "w1_snap")
  let w2Next :=
    QntExpr.ite (((v "w2_snap").eq (.int 0)).or ((v "w2_snap").eq (.int 1)))
      ((v "w2_snap").add (.int 2)) (v "w2_snap")
  QntSpec.deriveMutant cteCasTraceModuleConfigSpec "neg_cte_unlocked_rmw"
    [ QntSpec.replaceActionUpdate "cte_w1_commit" "cte_head" w1Next,
      QntSpec.replaceActionUpdate "cte_w1_commit" "w1_pc" (.int 2),
      QntSpec.replaceActionUpdate "cte_w2_commit" "cte_head" w2Next,
      QntSpec.replaceActionUpdate "cte_w2_commit" "w2_pc" (.int 2) ]

def negTraceBreakUnlocked : QntSpec :=
  QntSpec.deriveMutant cteCasTraceModuleConfigSpec "neg_trace_break_unlocked"
    [ QntSpec.dropActionGuard "tb_t1_trace_begin" 1,
      QntSpec.replaceActionUpdate "tb_t1_trace_begin" "tb_lock" (v "tb_lock"),
      QntSpec.dropActionGuard "tb_t1_trace_commit" 1,
      QntSpec.replaceActionUpdate "tb_t1_trace_commit" "tb_lock" (v "tb_lock"),
      QntSpec.dropActionGuard "tb_t2_break_begin" 1,
      QntSpec.replaceActionUpdate "tb_t2_break_begin" "tb_lock" (v "tb_lock"),
      QntSpec.dropActionGuard "tb_t2_break_commit" 1,
      QntSpec.replaceActionUpdate "tb_t2_break_commit" "tb_lock" (v "tb_lock") ]

def negModuleConfigUnlocked : QntSpec :=
  QntSpec.deriveMutant cteCasTraceModuleConfigSpec "neg_module_config_unlocked"
    [ QntSpec.dropActionGuard "mc_t1_begin" 1,
      QntSpec.replaceActionUpdate "mc_t1_begin" "mc_lock" (v "mc_lock"),
      QntSpec.dropActionGuard "mc_t1_commit" 1,
      QntSpec.replaceActionUpdate "mc_t1_commit" "mc_lock" (v "mc_lock"),
      QntSpec.dropActionGuard "mc_t2_begin" 1,
      QntSpec.replaceActionUpdate "mc_t2_begin" "mc_lock" (v "mc_lock"),
      QntSpec.dropActionGuard "mc_t2_commit" 1,
      QntSpec.replaceActionUpdate "mc_t2_commit" "mc_lock" (v "mc_lock") ]

def deviceCondvarBtqDeqProjection :
    BoundedQuintProjection OwnershipTransferState OwnershipTransferEffect where
  protocol := ownershipTransferProtocol
  positiveSpec := deviceCondvarBtqDeqSpec
  mutants := [negDevcvUnlockedCondvar, negDevcvUnlockedProc, negDevcvGapBeforeSignal]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintOfficialIoAndCte.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Models device condvar btq-deq detach and broadcast locking via LeanPoo C4-MOP."

def tlsWantOpAndErrBufProjection :
    BoundedQuintProjection
      (OwnerPartitionedState Nat Nat)
      (OwnerWriteEffect Nat Nat) where
  protocol := ownerPartitionedProtocol Nat Nat
  positiveSpec := tlsWantOpAndErrBufSpec
  mutants := [negTlsNonatomicWantOp, negStaticErrBufClobber]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintOfficialIoAndCte.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Composes TlsWantOpCas + ErrFmtStackBuf via LeanPoo C4-MOP."

def cteCasTraceModuleConfigProjection :
    BoundedQuintProjection PublicationState PublicationEffect where
  protocol := monotonicPublicationProtocol
  positiveSpec := cteCasTraceModuleConfigSpec
  mutants := [negCteUnlockedRmw, negTraceBreakUnlocked, negModuleConfigUnlocked]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintOfficialIoAndCte.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Composes CteCasMacro + TraceBreakHook + ModuleConfigRmw via LeanPoo C4-MOP."

/-! ## 5. Kernel-Checked Frame & Oracle-Preservation Proofs -/

theorem official_io_cte_frame_disjoint_and_total :
    ((∀ act ∈ deviceCondvarBtqDeqSpec.actions, ∀ s ∈ deviceCondvarBtqDeqSpec.frameVars act, s ∉ act.updatedVars) ∧
     (∀ act ∈ deviceCondvarBtqDeqSpec.actions, ∀ s ∈ deviceCondvarBtqDeqSpec.vars,
       s.name ∈ act.updatedVars ∨ s.name ∈ deviceCondvarBtqDeqSpec.frameVars act)) ∧
    ((∀ act ∈ tlsWantOpAndErrBufSpec.actions, ∀ s ∈ tlsWantOpAndErrBufSpec.frameVars act, s ∉ act.updatedVars) ∧
     (∀ act ∈ tlsWantOpAndErrBufSpec.actions, ∀ s ∈ tlsWantOpAndErrBufSpec.vars,
       s.name ∈ act.updatedVars ∨ s.name ∈ tlsWantOpAndErrBufSpec.frameVars act)) ∧
    ((∀ act ∈ cteCasTraceModuleConfigSpec.actions, ∀ s ∈ cteCasTraceModuleConfigSpec.frameVars act, s ∉ act.updatedVars) ∧
     (∀ act ∈ cteCasTraceModuleConfigSpec.actions, ∀ s ∈ cteCasTraceModuleConfigSpec.vars,
       s.name ∈ act.updatedVars ∨ s.name ∈ cteCasTraceModuleConfigSpec.frameVars act)) :=
  ⟨⟨fun act _ s hv => frameVars_disjoint_updates deviceCondvarBtqDeqSpec act s hv,
    fun act _ s hv => frameVars_cover_all_vars deviceCondvarBtqDeqSpec act s hv⟩,
   ⟨fun act _ s hv => frameVars_disjoint_updates tlsWantOpAndErrBufSpec act s hv,
    fun act _ s hv => frameVars_cover_all_vars tlsWantOpAndErrBufSpec act s hv⟩,
   ⟨fun act _ s hv => frameVars_disjoint_updates cteCasTraceModuleConfigSpec act s hv,
    fun act _ s hv => frameVars_cover_all_vars cteCasTraceModuleConfigSpec act s hv⟩⟩

theorem official_io_cte_mutants_preserve_oracle :
    (negDevcvUnlockedCondvar.vars = deviceCondvarBtqDeqSpec.vars ∧
      negDevcvUnlockedCondvar.invariants = deviceCondvarBtqDeqSpec.invariants) ∧
    (negDevcvUnlockedProc.vars = deviceCondvarBtqDeqSpec.vars ∧
      negDevcvUnlockedProc.invariants = deviceCondvarBtqDeqSpec.invariants) ∧
    (negDevcvGapBeforeSignal.vars = deviceCondvarBtqDeqSpec.vars ∧
      negDevcvGapBeforeSignal.invariants = deviceCondvarBtqDeqSpec.invariants) ∧
    (negTlsNonatomicWantOp.vars = tlsWantOpAndErrBufSpec.vars ∧
      negTlsNonatomicWantOp.invariants = tlsWantOpAndErrBufSpec.invariants) ∧
    (negStaticErrBufClobber.vars = tlsWantOpAndErrBufSpec.vars ∧
      negStaticErrBufClobber.invariants = tlsWantOpAndErrBufSpec.invariants) ∧
    (negCteUnlockedRmw.vars = cteCasTraceModuleConfigSpec.vars ∧
      negCteUnlockedRmw.invariants = cteCasTraceModuleConfigSpec.invariants) ∧
    (negTraceBreakUnlocked.vars = cteCasTraceModuleConfigSpec.vars ∧
      negTraceBreakUnlocked.invariants = cteCasTraceModuleConfigSpec.invariants) ∧
    (negModuleConfigUnlocked.vars = cteCasTraceModuleConfigSpec.vars ∧
      negModuleConfigUnlocked.invariants = cteCasTraceModuleConfigSpec.invariants) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact QntSpec.dropActionGuard_oraclePreserving _ _
    · exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
    · exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
    · exact QntSpec.dropActionGuard_oraclePreserving _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact QntSpec.dropActionGuard_oraclePreserving _ _
    · exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
    · exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
    · exact QntSpec.dropActionGuard_oraclePreserving _ _
    · exact QntSpec.overrideAction_oraclePreserving _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact QntSpec.dropActionGuard_oraclePreserving _ _
    · exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
    · exact QntSpec.dropActionGuard_oraclePreserving _ _
    · exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
    · exact QntSpec.dropActionGuard_oraclePreserving _ _
    · exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
    · exact QntSpec.dropActionGuard_oraclePreserving _ _
    · exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact QntSpec.dropActionGuard_oraclePreserving _ _
    · exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
    · exact QntSpec.dropActionGuard_oraclePreserving _ _
    · exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
    · exact QntSpec.dropActionGuard_oraclePreserving _ _
    · exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
    · exact QntSpec.dropActionGuard_oraclePreserving _ _
    · exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _

#guard deviceCondvarBtqDeqSpec.vars.length == 17
#guard deviceCondvarBtqDeqSpec.invariants.length == 5
#guard tlsWantOpAndErrBufSpec.vars.length == 13
#guard tlsWantOpAndErrBufSpec.invariants.length == 2
#guard cteCasTraceModuleConfigSpec.vars.length == 21
#guard cteCasTraceModuleConfigSpec.invariants.length == 3

end Gambit.Common.PooQuintOfficialIoAndCte
