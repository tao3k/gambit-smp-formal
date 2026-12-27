import PooQuintTraits

/-!
  POO-Managed Split PR Tracks Domain Quint Specifications (`GambitProductionQuint`):
  1. `generators_and_unwind_contracts`: Zero-closure inline-CAS algebraic
     effect continuations, 4-state atomic direct-style generators, multi-shot
     freeze CoW, and two-phase winding guard cleanup (3 POO mutants).
  2. `parallel_futures_contracts`: SATB-safe single-run parallel futures with
     eager thunk clearing + idempotent multi-caller work-stealing pool shutdown
     composed via C4-MOP (2 POO mutants).
-/

namespace Gambit.Common.PooQuintModernGeneratorsFutures

open LeanPoo.Prototype
open LeanPoo.Object
open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open LeanPoo.Quint
open Gambit.Common.OwnershipAndPublication
open Gambit.Common.PooQuintTraits

@[inline] private def v (name : String) : QntExpr := .var name

inductive GeneratorsFuturesSuite
  | generatorsAndUnwind
  | parallelFutures
  deriving DecidableEq

instance : C4Dispatch GeneratorsFuturesSuite where
  precedence
    | .generatorsAndUnwind => ["gen_lifecycle_and_unwind", "ec_oneshot_cas"]
    | .parallelFutures => ["pool_shutdown_quiescence", "parallel_future_satb"]

/-! ## 1. `generators_and_unwind_contracts` (2 POO Layers + 3 Mutants) -/

def ecOneshotCasLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_oneshot",
            expr := (((v "ec_state").eq (.int 1)).implies ((v "ec_resumed_count").eq (.int 1))).and
              (((v "ec_state").eq (.int 0)).implies ((v "ec_resumed_count").eq (.int 0))) } ],
      QntSpec.addActions
        [ { name := "ec_linear_resume",
            guards := [(v "ec_state").eq (.int 0)],
            updates :=
              [ ("ec_state", .int 1),
                ("ec_resumed_count", (v "ec_resumed_count").add (.int 1)) ] },
          { name := "ec_promote_multishot",
            guards := [((v "ec_state").eq (.int 0)).or ((v "ec_state").eq (.int 2))],
            updates :=
              [ ("ec_state", .int 2),
                ("pframe_frozen", .bool true) ] } ],
      QntSpec.addVars
        [ { name := "ec_state", ty := .int, init := .int 0 },
          { name := "ec_resumed_count", ty := .int, init := .int 0 },
          { name := "pframe_frozen", ty := .bool, init := .bool false } ] ]

def genLifecycleUnwindLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_gen_mutex",
            expr := ((v "gen_active_threads").ge (.int 0)).and
              (((v "gen_active_threads").le (.int 1)).and
                ((((v "gen_state").eq (.int 1)).implies ((v "gen_active_threads").eq (.int 1))).and
                  (((v "gen_state").ne (.int 1)).implies ((v "gen_active_threads").eq (.int 0))))) },
          { name := "inv_no_frozen_mutation_or_leak",
            expr := ((v "pframe_mutated_while_frozen").not).and
              ((v "mc_leaked_frames").eq (.int 0)) } ],
      QntSpec.addActions
        [ { name := "gen_start",
            guards := [(v "gen_state").eq (.int 0)],
            updates :=
              [ ("gen_state", .int 1),
                ("gen_active_threads", (v "gen_active_threads").add (.int 1)) ] },
          { name := "gen_yield",
            guards := [(v "gen_state").eq (.int 1)],
            updates :=
              [ ("gen_state", .int 2),
                ("gen_active_threads", (v "gen_active_threads").sub (.int 1)),
                ("pframe_frozen", .bool false) ] },
          { name := "gen_resume",
            guards := [(v "gen_state").eq (.int 2)],
            updates :=
              [ ("gen_state", .int 1),
                ("gen_active_threads", (v "gen_active_threads").add (.int 1)),
                ("pframe_frozen", .bool false) ] },
          { name := "gen_unwind_fault",
            guards := [(v "gen_state").eq (.int 1)],
            updates :=
              [ ("gen_state", .int 3),
                ("gen_active_threads", (v "gen_active_threads").sub (.int 1)) ] },
          { name := "gen_finish",
            guards := [(v "gen_state").eq (.int 1)],
            updates :=
              [ ("gen_state", .int 3),
                ("gen_active_threads", (v "gen_active_threads").sub (.int 1)) ] } ],
      QntSpec.addVars
        [ { name := "gen_state", ty := .int, init := .int 0 },
          { name := "gen_active_threads", ty := .int, init := .int 0 },
          { name := "pframe_mutated_while_frozen", ty := .bool, init := .bool false },
          { name := "mc_leaked_frames", ty := .int, init := .int 0 } ] ]

def generatorsUnwindLayers : List (String × QntSpec.Mixin) :=
  [ ("ec_oneshot_cas", ecOneshotCasLayer),
    ("gen_lifecycle_and_unwind", genLifecycleUnwindLayer) ]

def generatorsAndUnwindSpec : QntSpec :=
  composeSpecByC4 generatorsUnwindLayers GeneratorsFuturesSuite.generatorsAndUnwind
    (QntSpec.empty "generators_and_unwind_contracts")

def negEcDoubleResume : QntSpec :=
  QntSpec.deriveMutant generatorsAndUnwindSpec "neg_ec_double_resume"
    [QntSpec.overrideAction "ec_linear_resume" (fun a =>
      { a with guards := [(v "ec_state").ne (.int 2)] })]

def negGenMutateFrozenPframe : QntSpec :=
  QntSpec.deriveMutant generatorsAndUnwindSpec "neg_gen_mutate_frozen_pframe"
    [QntSpec.overrideAction "gen_yield" (fun a =>
      { a with
        updates :=
          [ ("gen_state", .int 2),
            ("gen_active_threads", (v "gen_active_threads").sub (.int 1)),
            ("pframe_mutated_while_frozen",
              (v "pframe_mutated_while_frozen").or (v "pframe_frozen")) ] })]

def negGenWindingLeak : QntSpec :=
  QntSpec.deriveMutant generatorsAndUnwindSpec "neg_gen_winding_leak"
    [QntSpec.overrideAction "gen_unwind_fault" (fun a =>
      { a with
        updates :=
          [ ("gen_state", .int 3),
            ("gen_active_threads", (v "gen_active_threads").sub (.int 1)),
            ("mc_leaked_frames", (v "mc_leaked_frames").add (.int 1)) ] })]

def generatorsAndUnwindProjection :
    BoundedQuintProjection OwnershipTransferState OwnershipTransferEffect where
  protocol := ownershipTransferProtocol
  positiveSpec := generatorsAndUnwindSpec
  mutants := [negEcDoubleResume, negGenMutateFrozenPframe, negGenWindingLeak]
  header :=
    "// AUTO-GENERATED BY `lake exe gambit-quint-emit` FROM `LeanPoo.Quint`.\n// Generators, inline-CAS effect continuations & two-phase winding guards (3 POO mutants)."

/-! ## 2. `parallel_futures_contracts` (2 POO Layers + 2 Mutants) -/

def parallelFutureSatbLayer : QntSpec.Mixin :=
  let racers := QntExpr.var "RACERS"
  let rParam : QntParam := { name := "r", ty := .int, domain := racers }
  let isErrParam : QntParam :=
    { name := "isErr", ty := .bool, domain := .setLit [.bool false, .bool true] }
  composeMixins
    [ QntSpec.addConsts
        [ { name := "F_PENDING", value := .int 0 },
          { name := "F_RUNNING", value := .int 1 },
          { name := "F_DONE_OK", value := .int 2 },
          { name := "F_DONE_ERR", value := .int 3 },
          { name := "RACERS", value := .setLit [.int 0, .int 1] } ],
      QntSpec.addInvariants
        [ { name := "inv_single_run", expr := (v "f_runs").le (.int 1) },
          { name := "inv_done_clears_thunk",
            expr := (((v "f_state").eq (v "F_DONE_OK")).or ((v "f_state").eq (v "F_DONE_ERR"))).implies
              (((v "f_thunk_alive").not).and (v "f_satb_shaded_thunk")) },
          { name := "inv_consistent_obs",
            expr := racers.forall1 "r1" (racers.forall1 "r2"
              ((((v "f_observed_val").get (v "r1")).ne (.int (-1))).and
                (((v "f_observed_val").get (v "r2")).ne (.int (-1)))
                |>.implies (((v "f_observed_val").get (v "r1")).eq ((v "f_observed_val").get (v "r2"))))) } ],
      QntSpec.addActions
        [ { name := "claim_future",
            params := [rParam],
            guards := [(v "f_state").eq (v "F_PENDING"), (v "f_winner").eq (.int (-1))],
            updates :=
              [ ("f_state", v "F_RUNNING"),
                ("f_winner", v "r"),
                ("f_runs", (v "f_runs").add (.int 1)) ] },
          { name := "clear_thunk_with_satb",
            params := [rParam],
            guards :=
              [ (v "f_state").eq (v "F_RUNNING"),
                (v "f_winner").eq (v "r"),
                v "f_thunk_alive" ],
            updates :=
              [ ("f_thunk_alive", .bool false),
                ("f_satb_shaded_thunk", .bool true),
                ("f_cleared_thunk", .bool true) ] },
          { name := "publish_future_result",
            params := [rParam, isErrParam],
            guards :=
              [ (v "f_state").eq (v "F_RUNNING"),
                (v "f_winner").eq (v "r"),
                v "f_cleared_thunk" ],
            updates :=
              [ ("f_state", QntExpr.ite (v "isErr") (v "F_DONE_ERR") (v "F_DONE_OK")) ] },
          { name := "observe_future",
            params := [rParam],
            guards :=
              [ ((v "f_state").eq (v "F_DONE_OK")).or ((v "f_state").eq (v "F_DONE_ERR")),
                ((v "f_observed_val").get (v "r")).eq (.int (-1)) ],
            updates :=
              [ ("f_observed_val",
                  (v "f_observed_val").set (v "r")
                    (QntExpr.ite ((v "f_state").eq (v "F_DONE_OK")) (.int 0) (.int 1))) ] } ],
      QntSpec.addVars
        [ { name := "f_state", ty := .int, init := v "F_PENDING" },
          { name := "f_thunk_alive", ty := .bool, init := .bool true },
          { name := "f_satb_shaded_thunk", ty := .bool, init := .bool false },
          { name := "f_runs", ty := .int, init := .int 0 },
          { name := "f_winner", ty := .int, init := .int (-1) },
          { name := "f_cleared_thunk", ty := .bool, init := .bool false },
          { name := "f_observed_val", ty := .map .int .int,
            init := racers.mapBy1 "_" (.int (-1)) } ] ]

def poolShutdownQuiescenceLayer : QntSpec.Mixin :=
  let shutters := QntExpr.var "SHUTTERS"
  let cParam : QntParam := { name := "c", ty := .int, domain := shutters }
  composeMixins
    [ QntSpec.addConsts
        [ { name := "P_RUNNING", value := .int 0 },
          { name := "P_SHUTTING_DOWN", value := .int 1 },
          { name := "P_SHUTDOWN_DONE", value := .int 2 },
          { name := "SHUTTERS", value := .setLit [.int 0, .int 1] } ],
      QntSpec.addInvariants
        [ { name := "inv_unique_joiner", expr := (v "p_join_calls").le (.int 1) },
          { name := "inv_shutdown_quiescent", expr := (v "p_caller_saw_alive_on_return").not } ],
      QntSpec.addActions
        [ { name := "shutdown_claim_and_join",
            params := [cParam],
            guards :=
              [ (v "p_shut_state").eq (v "P_RUNNING"),
                ((v "p_caller_returned").get (v "c")).not ],
            updates :=
              [ ("p_shut_state", v "P_SHUTTING_DOWN"),
                ("p_join_calls", (v "p_join_calls").add (.int 1)),
                ("p_workers_alive", .bool false) ] },
          { name := "shutdown_complete",
            params := [cParam],
            guards :=
              [ (v "p_shut_state").eq (v "P_SHUTTING_DOWN"),
                (v "p_workers_alive").not,
                ((v "p_caller_returned").get (v "c")).not ],
            updates :=
              [ ("p_shut_state", v "P_SHUTDOWN_DONE"),
                ("p_caller_returned", (v "p_caller_returned").set (v "c") (.bool true)),
                ("p_caller_saw_alive_on_return",
                  (v "p_caller_saw_alive_on_return").or (v "p_workers_alive")) ] },
          { name := "shutdown_waiter_return",
            params := [cParam],
            guards :=
              [ (v "p_shut_state").eq (v "P_SHUTDOWN_DONE"),
                ((v "p_caller_returned").get (v "c")).not ],
            updates :=
              [ ("p_caller_returned", (v "p_caller_returned").set (v "c") (.bool true)),
                ("p_caller_saw_alive_on_return",
                  (v "p_caller_saw_alive_on_return").or (v "p_workers_alive")) ] },
          { name := "stutter_quiescent",
            guards := [],
            updates := [] } ],
      QntSpec.addVars
        [ { name := "p_shut_state", ty := .int, init := v "P_RUNNING" },
          { name := "p_join_calls", ty := .int, init := .int 0 },
          { name := "p_workers_alive", ty := .bool, init := .bool true },
          { name := "p_caller_returned", ty := .map .int .bool,
            init := shutters.mapBy1 "_" (.bool false) },
          { name := "p_caller_saw_alive_on_return", ty := .bool, init := .bool false } ] ]

def parallelFuturesLayers : List (String × QntSpec.Mixin) :=
  [ ("parallel_future_satb", parallelFutureSatbLayer),
    ("pool_shutdown_quiescence", poolShutdownQuiescenceLayer) ]

def parallelFuturesSpec : QntSpec :=
  composeSpecByC4 parallelFuturesLayers GeneratorsFuturesSuite.parallelFutures
    (QntSpec.empty "parallel_futures_contracts")

def negPfutPublishWithoutClear : QntSpec :=
  QntSpec.deriveMutant parallelFuturesSpec "neg_pfut_publish_without_clear"
    [QntSpec.overrideAction "publish_future_result" (fun a =>
      { a with
        guards :=
          [ (v "f_state").eq (v "F_RUNNING"),
            (v "f_winner").eq (v "r") ] })]

def negPoolDupJoin : QntSpec :=
  QntSpec.deriveMutant parallelFuturesSpec "neg_pool_dup_join"
    [QntSpec.overrideAction "shutdown_claim_and_join" (fun a =>
      { a with
        guards :=
          [ (v "p_shut_state").ne (v "P_SHUTDOWN_DONE"),
            ((v "p_caller_returned").get (v "c")).not ] })]

def parallelFuturesProjection :
    BoundedQuintProjection OwnershipTransferState OwnershipTransferEffect where
  protocol := ownershipTransferProtocol
  positiveSpec := parallelFuturesSpec
  mutants := [negPfutPublishWithoutClear, negPoolDupJoin]
  header :=
    "// AUTO-GENERATED BY `lake exe gambit-quint-emit` FROM `LeanPoo.Quint`.\n// SATB-safe single-run parallel futures & idempotent pool shutdown (2 POO mutants)."

/-! ## 3. Kernel-Checked Frame Coverage & Mutant Oracle Theorems -/

theorem generators_futures_frames_sound :
    (∀ a ∈ generatorsAndUnwindSpec.actions, ∀ vr ∈ generatorsAndUnwindSpec.vars,
      vr.name ∈ a.updatedVars ∨ vr.name ∈ generatorsAndUnwindSpec.frameVars a) ∧
    (∀ a ∈ parallelFuturesSpec.actions, ∀ vr ∈ parallelFuturesSpec.vars,
      vr.name ∈ a.updatedVars ∨ vr.name ∈ parallelFuturesSpec.frameVars a) :=
  ⟨fun a _ vr hv => frameVars_cover_all_vars generatorsAndUnwindSpec a vr hv,
   fun a _ vr hv => frameVars_cover_all_vars parallelFuturesSpec a vr hv⟩

theorem generators_futures_mutants_preserve_oracles :
    (∀ m ∈ generatorsAndUnwindProjection.mutants,
      m.vars = generatorsAndUnwindSpec.vars ∧ m.invariants = generatorsAndUnwindSpec.invariants) ∧
    (∀ m ∈ parallelFuturesProjection.mutants,
      m.vars = parallelFuturesSpec.vars ∧ m.invariants = parallelFuturesSpec.invariants) := by
  constructor
  · intro m hm
    simp only [generatorsAndUnwindProjection, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  · intro m hm
    simp only [parallelFuturesProjection, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> exact ⟨rfl, rfl⟩

end Gambit.Common.PooQuintModernGeneratorsFutures
