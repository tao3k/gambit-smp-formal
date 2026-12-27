import PooQuintTraits

/-!
  POO-Managed Split PR Tracks Domain Quint Specification (`GambitProductionQuint`):
  Dynamic Per-Domain Internal VM Tables, Zero-Leak OOM Rollback, Exclusive
  `sync_targets` Custody, and O(live) Adaptive GC Copy Worker Sizing
  (`dynamic_vm_domains_contracts`).

  Flattens the legacy `var s: State` record into 3 C4-MOP layers with automatic
  frame synthesis, typed `pure def` helpers, and 9 exhaustive TLC POO-derived
  negative mutants.
-/

namespace Gambit.Common.PooQuintModernDynamicDomains

open LeanPoo.Prototype
open LeanPoo.Object
open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open LeanPoo.Quint
open Gambit.Common.OwnershipAndPublication
open Gambit.Common.PooQuintTraits

@[inline] private def v (name : String) : QntExpr := .var name

inductive DynamicDomainsSuite
  | dynamicVmDomains
  deriving DecidableEq

instance : C4Dispatch DynamicDomainsSuite where
  precedence
    | .dynamicVmDomains =>
        ["adaptive_copy_workers", "sync_targets_custody", "vm_table_lifecycle"]

private def max2Def : QntPureDef :=
  { name := "max2",
    params := [("a", .int), ("b", .int)],
    retTy := .int,
    body := QntExpr.ite ((v "a").ge (v "b")) (v "a") (v "b") }

private def min2Def : QntPureDef :=
  { name := "min2",
    params := [("a", .int), ("b", .int)],
    retTy := .int,
    body := QntExpr.ite ((v "a").le (v "b")) (v "a") (v "b") }

private def vmComputeCapacityDef : QntPureDef :=
  { name := "vmComputeCapacity",
    params := [("hwCpus", .int), ("reqP", .int), ("envCap", .int)],
    retTy := .int,
    body :=
      .call "min2"
        [ .int 65536,
          .call "max2"
            [ .call "max2"
                [ .call "max2" [.int 64, (QntExpr.int 2).mul (v "hwCpus")],
                  v "reqP" ],
              v "envCap" ] ] }

private def computeAdaptiveWorkersDef : QntPureDef :=
  { name := "computeAdaptiveWorkers",
    params :=
      [ ("activeN", .int), ("requested", .int), ("liveWords", .int),
        ("parallelDemand", .int), ("promoTails", .int), ("allLoansSafe", .bool) ],
    retTy := .int,
    body :=
      QntExpr.ite
        (((v "requested").gt (.int 0)).or
          (((v "activeN").le (.int 1)).or ((v "allLoansSafe").not)))
        (QntExpr.ite (((v "requested").gt (.int 0)).and ((v "requested").lt (v "activeN")))
          (v "requested") (v "activeN"))
        (.letIn "copyDemand"
          ((QntExpr.int 1).add ((v "liveWords").div (v "HALF_CAP_WORDS")))
          (.letIn "rawDemand"
            (.call "max2" [.call "max2" [v "copyDemand", v "parallelDemand"], v "promoTails"])
            (.call "min2" [v "activeN", .call "max2" [.int 1, v "rawDemand"]]))) }

private def copySectionBoundDef : QntPureDef :=
  { name := "copySectionBound",
    params := [("w", .int), ("liveWords", .int)],
    retTy := .int,
    body := (v "w").add ((v "liveWords").div ((QntExpr.int 2).mul (v "HALF_CAP_WORDS"))) }

def vmTableLifecycleLayer : QntSpec.Mixin :=
  let capParam : QntParam := { name := "cap", ty := .int, domain := .setLit [.int 4, .int 128] }
  let npParam : QntParam := { name := "np", ty := .int, domain := .setLit [.int 4, .int 128] }
  composeMixins
    [ QntSpec.addConsts
        [ { name := "INLINE_SHARD_CAP", value := .int 64 },
          { name := "HALF_CAP_WORDS", value := .int 32768 } ],
      QntSpec.addPureDefs
        [max2Def, min2Def, vmComputeCapacityDef, computeAdaptiveWorkersDef, copySectionBoundDef],
      QntSpec.addInvariants
        [ { name := "inv_vm_table_lifecycle",
            expr :=
              ((((v "vm_state").eq (.str "DISPOSED")).or ((v "vm_state").eq (.str "UNINIT"))).implies
                ((v "live_allocs").eq (.int 0))).and
              ((((v "vm_state").eq (.str "LIVE")).implies
                (((v "participants").ge (.int 1)).and ((v "participants").le (v "slot_capacity")))).and
              ((((v "snapshot_shard_cap").gt (.int 0)).implies
                ((v "participants").le (v "snapshot_shard_cap"))).and
              (((v "oom_leak_bug").not).and
                (((v "snapshot_oob_bug").not).and ((v "compile_wall_64_clamp_bug").not))))) } ],
      QntSpec.addActions
        [ { name := "vm_create_success",
            params := [capParam, npParam],
            guards :=
              [ ((v "vm_state").eq (.str "UNINIT")).or ((v "vm_state").eq (.str "DISPOSED")),
                (v "cap").ge (.int 1),
                (v "np").ge (.int 1),
                (v "np").le (v "cap") ],
            updates :=
              [ ("vm_state", .str "LIVE"),
                ("slot_capacity", v "cap"),
                ("participants", v "np"),
                ("live_allocs", .int 2),
                ("snapshot_heap_live", .bool false),
                ("snapshot_shard_cap", .int 0),
                ("sync_op_state", .str "IDLE"),
                ("sync_initiator", .int (-1)),
                ("sync_delivering", .bool false),
                ("sync_remaining", .int 0),
                ("active_n", v "np"),
                ("coord_id", .int 0),
                ("requested_workers", .int 0),
                ("live_words", .int 0),
                ("parallel_demand", .int 0),
                ("promo_tails", .int 0),
                ("all_loans_safe", .bool true),
                ("worker_count", .int 0),
                ("coord_is_worker0", .bool true),
                ("tasks_rebound", .bool true) ] },
          { name := "vm_create_fail_rollback",
            params := [capParam],
            guards :=
              [ ((v "vm_state").eq (.str "UNINIT")).or ((v "vm_state").eq (.str "DISPOSED")),
                (v "cap").ge (.int 1) ],
            updates :=
              [ ("vm_state", .str "DISPOSED"),
                ("slot_capacity", .int 0),
                ("participants", .int 0),
                ("live_allocs", .int 0),
                ("snapshot_heap_live", .bool false),
                ("snapshot_shard_cap", .int 0) ] },
          { name := "vm_dispose",
            guards :=
              [ (v "vm_state").eq (.str "LIVE"),
                (v "sync_op_state").eq (.str "IDLE"),
                (v "snapshot_heap_live").not ],
            updates :=
              [ ("vm_state", .str "DISPOSED"),
                ("slot_capacity", .int 0),
                ("participants", .int 0),
                ("live_allocs", .int 0),
                ("snapshot_shard_cap", .int 0),
                ("worker_count", .int 0) ] },
          { name := "globals_snapshot_begin",
            lets :=
              [ ("needHeap", (v "participants").gt (v "INLINE_SHARD_CAP")),
                ("cap", QntExpr.ite (v "needHeap") (v "participants") (v "INLINE_SHARD_CAP")) ],
            guards := [(v "vm_state").eq (.str "LIVE"), (v "snapshot_shard_cap").eq (.int 0)],
            updates :=
              [ ("snapshot_heap_live", v "needHeap"),
                ("snapshot_shard_cap", v "cap"),
                ("live_allocs",
                  (v "live_allocs").add (QntExpr.ite (v "needHeap") (.int 1) (.int 0))) ] },
          { name := "globals_snapshot_end",
            guards := [(v "vm_state").eq (.str "LIVE"), (v "snapshot_shard_cap").gt (.int 0)],
            updates :=
              [ ("snapshot_heap_live", .bool false),
                ("snapshot_shard_cap", .int 0),
                ("live_allocs",
                  (v "live_allocs").sub (QntExpr.ite (v "snapshot_heap_live") (.int 1) (.int 0))) ] } ],
      QntSpec.addVars
        [ { name := "vm_state", ty := .str, init := .str "UNINIT" },
          { name := "slot_capacity", ty := .int, init := .int 0 },
          { name := "participants", ty := .int, init := .int 0 },
          { name := "live_allocs", ty := .int, init := .int 0 },
          { name := "snapshot_heap_live", ty := .bool, init := .bool false },
          { name := "snapshot_shard_cap", ty := .int, init := .int 0 },
          { name := "oom_leak_bug", ty := .bool, init := .bool false },
          { name := "snapshot_oob_bug", ty := .bool, init := .bool false },
          { name := "compile_wall_64_clamp_bug", ty := .bool, init := .bool false } ] ]

def syncTargetsCustodyLayer : QntSpec.Mixin :=
  let initIdParam : QntParam :=
    { name := "initiatorId", ty := .int, domain := .setLit [.int 0, .int 1] }
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_sync_targets_custody",
            expr := ((v "sync_targets_race_bug").not).and
              ((v "sync_delivering").implies
                (((v "sync_op_state").ne (.str "IDLE")).and
                  (((v "sync_remaining").ge (.int 1)).and ((v "sync_initiator").ge (.int 0))))) } ],
      QntSpec.addActions
        [ { name := "sync_op_initiate",
            params := [initIdParam],
            guards :=
              [ (v "vm_state").eq (.str "LIVE"),
                (v "sync_op_state").eq (.str "IDLE"),
                (v "initiatorId").ge (.int 0),
                (v "initiatorId").lt (v "participants") ],
            updates :=
              [ ("sync_op_state", .str "RUNNING"),
                ("sync_initiator", v "initiatorId"),
                ("sync_delivering", .bool true),
                ("sync_remaining", v "participants") ] },
          { name := "sync_op_finish_deliver",
            guards :=
              [ (v "vm_state").eq (.str "LIVE"),
                ((v "sync_op_state").eq (.str "RUNNING")).or
                  ((v "sync_op_state").eq (.str "DRAINING")),
                v "sync_delivering" ],
            updates := [("sync_delivering", .bool false)] },
          { name := "sync_op_participant_leave",
            lets := [("nextRem", (v "sync_remaining").sub (.int 1))],
            guards :=
              [ (v "vm_state").eq (.str "LIVE"),
                ((v "sync_op_state").eq (.str "RUNNING")).or
                  ((v "sync_op_state").eq (.str "DRAINING")),
                (v "sync_remaining").gt (.int 0),
                ((v "sync_delivering").and ((v "sync_remaining").eq (.int 1))).not ],
            updates :=
              [ ("sync_remaining", v "nextRem"),
                ("sync_op_state",
                  QntExpr.ite ((v "nextRem").eq (.int 0)) (.str "IDLE") (.str "DRAINING")),
                ("sync_initiator",
                  QntExpr.ite ((v "nextRem").eq (.int 0)) (.int (-1)) (v "sync_initiator")) ] } ],
      QntSpec.addVars
        [ { name := "sync_op_state", ty := .str, init := .str "IDLE" },
          { name := "sync_initiator", ty := .int, init := .int (-1) },
          { name := "sync_delivering", ty := .bool, init := .bool false },
          { name := "sync_remaining", ty := .int, init := .int 0 },
          { name := "sync_targets_race_bug", ty := .bool, init := .bool false } ] ]

def adaptiveCopyWorkersLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_adaptive_copy_workers",
            expr :=
              ((((v "vm_state").eq (.str "LIVE")).and ((v "worker_count").gt (.int 0))).implies
                (((v "worker_count").ge (.int 1)).and
                  (((v "worker_count").le (v "active_n")).and
                    ((v "coord_is_worker0").and (v "tasks_rebound"))))).and
              (((((v "vm_state").eq (.str "LIVE")).and
                  (((v "requested_workers").gt (.int 0)).and
                    ((v "requested_workers").le (v "active_n")))).implies
                ((v "worker_count").eq (v "requested_workers"))).and
              (((((v "vm_state").eq (.str "LIVE")).and
                  (((v "all_loans_safe").not).and ((v "requested_workers").eq (.int 0)))).implies
                ((v "worker_count").eq (v "active_n"))).and
              (((((v "vm_state").eq (.str "LIVE")).and
                  (((v "active_n").ge (.int 1)).and
                    (((v "requested_workers").eq (.int 0)).and
                      (((v "live_words").lt (v "HALF_CAP_WORDS")).and
                        (((v "parallel_demand").eq (.int 0)).and
                          (((v "promo_tails").eq (.int 0)).and
                            ((v "all_loans_safe").and ((v "worker_count").gt (.int 0))))))))).implies
                ((v "worker_count").eq (.int 1))).and
              (((v "ignored_requested_bug").not).and
                (((v "coordinator_demoted_bug").not).and
                  (((v "orphan_root_task_bug").not).and
                    (((v "unsafe_loan_demotion_bug").not).and
                      (((v "idle_linear_bloat_bug").not).and
                        ((v "bound_non_monotone_bug").not))))))))) } ],
      QntSpec.addActions
        [ { name := "plan_adaptive_copy_round",
            params :=
              [ { name := "act", ty := .int, domain := .setLit [.int 4, .int 128] },
                { name := "req", ty := .int, domain := .setLit [.int 0, .int 2] },
                { name := "live", ty := .int, domain := .setLit [.int 1024, .int 5000000] },
                { name := "pDem", ty := .int, domain := .setLit [.int 0, .int 4] },
                { name := "pTails", ty := .int, domain := .setLit [.int 0, .int 2] },
                { name := "loansSafe", ty := .bool, domain := .setLit [.bool true, .bool false] } ],
            lets :=
              [ ("initialW",
                  QntExpr.ite (((v "req").gt (.int 0)).and ((v "req").lt (v "act")))
                    (v "req") (v "act")),
                ("newW",
                  .call "computeAdaptiveWorkers"
                    [v "act", v "req", v "live", v "pDem", v "pTails", v "loansSafe"]),
                ("kBefore", .call "copySectionBound" [v "initialW", v "live"]),
                ("kAfter", .call "copySectionBound" [v "newW", v "live"]) ],
            guards :=
              [ (v "vm_state").eq (.str "LIVE"),
                (v "act").ge (.int 1),
                (v "act").le (v "participants"),
                (v "req").ge (.int 0),
                (v "req").le (v "act"),
                (v "live").ge (.int 0),
                (v "pDem").ge (.int 0),
                (v "pTails").ge (.int 0),
                (v "pTails").le (v "act") ],
            updates :=
              [ ("active_n", v "act"),
                ("requested_workers", v "req"),
                ("live_words", v "live"),
                ("parallel_demand", v "pDem"),
                ("promo_tails", v "pTails"),
                ("all_loans_safe", v "loansSafe"),
                ("worker_count", v "newW"),
                ("coord_is_worker0", .bool true),
                ("tasks_rebound", .bool true),
                ("bound_non_monotone_bug",
                  (v "bound_non_monotone_bug").or ((v "kAfter").gt (v "kBefore"))) ] } ],
      QntSpec.addVars
        [ { name := "active_n", ty := .int, init := .int 0 },
          { name := "coord_id", ty := .int, init := .int 0 },
          { name := "requested_workers", ty := .int, init := .int 0 },
          { name := "live_words", ty := .int, init := .int 0 },
          { name := "parallel_demand", ty := .int, init := .int 0 },
          { name := "promo_tails", ty := .int, init := .int 0 },
          { name := "all_loans_safe", ty := .bool, init := .bool true },
          { name := "worker_count", ty := .int, init := .int 0 },
          { name := "coord_is_worker0", ty := .bool, init := .bool true },
          { name := "tasks_rebound", ty := .bool, init := .bool true },
          { name := "ignored_requested_bug", ty := .bool, init := .bool false },
          { name := "coordinator_demoted_bug", ty := .bool, init := .bool false },
          { name := "orphan_root_task_bug", ty := .bool, init := .bool false },
          { name := "unsafe_loan_demotion_bug", ty := .bool, init := .bool false },
          { name := "idle_linear_bloat_bug", ty := .bool, init := .bool false },
          { name := "bound_non_monotone_bug", ty := .bool, init := .bool false } ] ]

def dynamicDomainsLayers : List (String × QntSpec.Mixin) :=
  [ ("vm_table_lifecycle", vmTableLifecycleLayer),
    ("sync_targets_custody", syncTargetsCustodyLayer),
    ("adaptive_copy_workers", adaptiveCopyWorkersLayer) ]

def dynamicVmDomainsSpec : QntSpec :=
  composeSpecByC4 dynamicDomainsLayers DynamicDomainsSuite.dynamicVmDomains
    (QntSpec.empty "dynamic_vm_domains_contracts")

private def addBugMutant (mutName : String) (bugAction : QntAction) : QntSpec :=
  QntSpec.stack [QntSpec.renameModule mutName, QntSpec.addActions [bugAction]] dynamicVmDomainsSpec

def negDynOomLeak : QntSpec :=
  addBugMutant "neg_dyn_oom_leak"
    { name := "bug_oom_partial_leak",
      guards := [((v "vm_state").eq (.str "UNINIT")).or ((v "vm_state").eq (.str "DISPOSED"))],
      updates := [("vm_state", .str "DISPOSED"), ("live_allocs", .int 1), ("oom_leak_bug", .bool true)] }

def negDynSyncTargetsRace : QntSpec :=
  addBugMutant "neg_dyn_sync_targets_race"
    { name := "bug_sync_targets_race",
      params := [{ name := "otherId", ty := .int, domain := .setLit [.int 0, .int 1] }],
      guards :=
        [ (v "vm_state").eq (.str "LIVE"),
          v "sync_delivering",
          (v "otherId").ne (v "sync_initiator") ],
      updates := [("sync_initiator", v "otherId"), ("sync_targets_race_bug", .bool true)] }

def negDynSnapshotFixedCapOob : QntSpec :=
  addBugMutant "neg_dyn_snapshot_fixed_cap_oob"
    { name := "bug_snapshot_fixed_cap_oob",
      guards := [(v "vm_state").eq (.str "LIVE"), (v "participants").gt (v "INLINE_SHARD_CAP")],
      updates := [("snapshot_shard_cap", v "INLINE_SHARD_CAP"), ("snapshot_oob_bug", .bool true)] }

def negDynIgnoreRequestedWorkers : QntSpec :=
  addBugMutant "neg_dyn_ignore_requested_workers"
    { name := "bug_ignore_requested_workers",
      guards := [(v "vm_state").eq (.str "LIVE"), (v "participants").ge (.int 4)],
      updates :=
        [ ("active_n", v "participants"),
          ("requested_workers", .int 2),
          ("worker_count", .int 1),
          ("ignored_requested_bug", .bool true) ] }

def negDynDemoteCoordinator : QntSpec :=
  addBugMutant "neg_dyn_demote_coordinator"
    { name := "bug_demote_coordinator",
      guards := [(v "vm_state").eq (.str "LIVE"), (v "participants").ge (.int 2)],
      updates :=
        [ ("worker_count", .int 1),
          ("coord_is_worker0", .bool false),
          ("coordinator_demoted_bug", .bool true) ] }

def negDynSkipExecutorRebind : QntSpec :=
  addBugMutant "neg_dyn_skip_executor_rebind"
    { name := "bug_skip_executor_rebind",
      guards := [(v "vm_state").eq (.str "LIVE"), (v "participants").ge (.int 4)],
      updates :=
        [ ("worker_count", .int 1),
          ("tasks_rebound", .bool false),
          ("orphan_root_task_bug", .bool true) ] }

def negDynDemoteUnsafeLoan : QntSpec :=
  addBugMutant "neg_dyn_demote_unsafe_loan"
    { name := "bug_demote_unsafe_loan",
      guards := [(v "vm_state").eq (.str "LIVE"), (v "participants").ge (.int 4)],
      updates :=
        [ ("active_n", .int 4),
          ("all_loans_safe", .bool false),
          ("worker_count", .int 1),
          ("unsafe_loan_demotion_bug", .bool true) ] }

def negDynIdleLinearWorkers : QntSpec :=
  addBugMutant "neg_dyn_idle_linear_workers"
    { name := "bug_idle_linear_workers",
      guards := [(v "vm_state").eq (.str "LIVE"), (v "participants").ge (.int 4)],
      updates :=
        [ ("active_n", v "participants"),
          ("requested_workers", .int 0),
          ("live_words", .int 1024),
          ("parallel_demand", .int 0),
          ("promo_tails", .int 0),
          ("all_loans_safe", .bool true),
          ("worker_count", v "participants"),
          ("idle_linear_bloat_bug", .bool true) ] }

def negDynClampTo64 : QntSpec :=
  addBugMutant "neg_dyn_clamp_to_64"
    { name := "bug_clamp_to_64",
      guards := [((v "vm_state").eq (.str "UNINIT")).or ((v "vm_state").eq (.str "DISPOSED"))],
      updates :=
        [ ("vm_state", .str "LIVE"),
          ("slot_capacity", .int 64),
          ("participants", .int 64),
          ("live_allocs", .int 2),
          ("compile_wall_64_clamp_bug", .bool true) ] }

def dynamicVmDomainsProjection :
    BoundedQuintProjection OwnershipTransferState OwnershipTransferEffect where
  protocol := ownershipTransferProtocol
  positiveSpec := dynamicVmDomainsSpec
  mutants :=
    [ negDynOomLeak, negDynSyncTargetsRace, negDynSnapshotFixedCapOob,
      negDynIgnoreRequestedWorkers, negDynDemoteCoordinator,
      negDynSkipExecutorRebind, negDynDemoteUnsafeLoan,
      negDynIdleLinearWorkers, negDynClampTo64 ]
  header :=
    "// AUTO-GENERATED BY `lake exe gambit-quint-emit` FROM `LeanPoo.Quint`.\n// Dynamic per-domain VM tables, sync_targets custody & adaptive copy workers (9 POO mutants)."

theorem dynamic_vm_domains_frames_sound :
    ∀ a ∈ dynamicVmDomainsSpec.actions, ∀ vr ∈ dynamicVmDomainsSpec.vars,
      vr.name ∈ a.updatedVars ∨ vr.name ∈ dynamicVmDomainsSpec.frameVars a :=
  fun a _ vr hv => frameVars_cover_all_vars dynamicVmDomainsSpec a vr hv

theorem dynamic_vm_domains_mutants_preserve_oracles :
    ∀ m ∈ dynamicVmDomainsProjection.mutants,
      m.vars = dynamicVmDomainsSpec.vars ∧ m.invariants = dynamicVmDomainsSpec.invariants := by
  intro m hm
  simp only [dynamicVmDomainsProjection, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

end Gambit.Common.PooQuintModernDynamicDomains
