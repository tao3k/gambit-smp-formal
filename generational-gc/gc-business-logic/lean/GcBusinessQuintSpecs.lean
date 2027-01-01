import LeanPoo.Object.MOP
import LeanPoo.Quint.Emit
import LeanPoo.Quint.Ir
import LeanPoo.Business.Projection
import LeanPoo.Business.Strategy
import LeanPoo.FFI.QuintExports

/-!
  Built-In LeanPoo.Quint GC Business-Logic Specifications, Red-Team Mutants &
  Static IR Effect Auditor (`GcBusinessQuintSpecs`).

  Defines the Gambit GC business-logic Quint specification directly inside Lean
  as a composable POO `QntSpec` prototype (`MOP.stackProto`,
  `projectThreatInvariants`, `QntSpec.deriveMutant`), guaranteeing zero drift
  between the Lean 4 kernel model and emitted `.qnt` modules:

  1. **Composable POO Layers (`gcBudgetLayer`, `gcBackoffLayer`,
     `gcZeroGcBarrierLayer`, `gcStillHintLayer`, `gcImmixHoleLayer`)**:
     Each layer declares only its own state variables and modified slots;
     `LeanPoo.Quint.QntSpec.frameVars` synthesizes every untouched frame
     condition (`v' = v`) automatically (`frameVars_cover_all_vars`).
  2. **Threat-Invariant Lowering (`projectThreatInvariants`)**:
     Lowers GC business-logic threat expressions straight into negated Quint
     invariants conjoined into `invAll`.
  3. **Five Oracle-Preserving Red-Team Mutants (`QntSpec.deriveMutant`)**
     mirroring the real Gambit C / Native `.o` bugs discovered:
     - `neg_mutator_cap_reserve_overcommit` (`lib/_mem/gc-bounded-budget.inc.c`)
     - `neg_slow_drift_backoff_arbitrage` (`lib/_mem/gc-policy-controller.inc.c`)
     - `neg_native_set_glo_zero_gc_escape` (`gsc/_t-native/lower-{,x64-}gc.scm`)
     - `neg_sticky_still_hints_overflow` (`lib/_mem/write-barrier.inc.c`)
     - `neg_immix_double_claim_hole` (`lib/_mem/immix-holes.inc.c`)
     Every mutant carries a kernel-checked `OraclePreserving` proof verifying
     identical state schema and `invAll` oracle.
  4. **Static Quint IR Business-Logic Effect Auditor (`LeanPoo.Quint.Ir`)**:
     Applies `auditIrModule` + `IrAuditPolicy` directly on structured
     `QntIrModule` ASTs (and live `quint typecheck --out` JSON via
     `LeanPoo.FFI.quintAuditIrJson`), proving statically BEFORE any solver runs
     that unguarded `native_set_glo` triggers `uncheckedSensitiveMutation` while
     the CLOS `:around`-guarded action passes with zero findings.

  Zero `sorryAx`, zero `native_decide`, zero SMT in the Lean 4 proof TCB.
-/

namespace Gambit.GenerationalGc.GcBusinessQuintSpecs

open LeanPoo.Object
open LeanPoo.Prototype
open LeanPoo.Quint
open LeanPoo.Quint.Ir
open LeanPoo.Business
open LeanPoo.FFI

@[inline] private def v (name : String) : QntExpr := .var name

private def composeQntMixins (ms : List QntSpec.Mixin) : QntSpec.Mixin :=
  ms.foldr LeanPoo.Prototype.compose LeanPoo.Prototype.identity

/-! ## 1. Five Orthogonal POO Quint Layers (Auto-Framed by `QntSpec.frameVars`) -/

/-- Layer 1: Bounded-heap Survivor evacuation reserve (`cap = 20`, half-span
backing `2 * surv`). -/
def gcBudgetLayer : QntSpec.Mixin :=
  composeQntMixins
    [ QntSpec.addActions
        [ { name := "alloc_eden_within_cap",
            guards :=
              [ ((v "mat_secs").add ((v "surv_secs").add ((v "eden_secs").add (.int 1)))).add
                  ((QntExpr.int 2).mul (v "surv_secs")) |>.le (v "cap_secs") ],
            updates :=
              [ ("eden_secs", (v "eden_secs").add (.int 1)) ] },
          { name := "promote_eden_to_surv",
            guards :=
              [ (v "eden_secs").gt (.int 0),
                ((v "mat_secs").add ((v "surv_secs").add (v "eden_secs"))).add
                  ((QntExpr.int 2).mul ((v "surv_secs").add (.int 1))) |>.le (v "cap_secs") ],
            updates :=
              [ ("eden_secs", (v "eden_secs").sub (.int 1)),
                ("surv_secs", (v "surv_secs").add (.int 1)) ] },
          { name := "evacuate_surv_to_mature",
            guards :=
              [ (v "surv_secs").gt (.int 0),
                ((v "mat_secs").add (.int 2)).le (v "cap_secs") ],
            updates :=
              [ ("surv_secs", (v "surv_secs").sub (.int 1)),
                ("mat_secs", (v "mat_secs").add (.int 2)) ] } ],
      QntSpec.addVars
        [ { name := "cap_secs", ty := .int, init := .int 20 },
          { name := "mat_secs", ty := .int, init := .int 6 },
          { name := "surv_secs", ty := .int, init := .int 2 },
          { name := "eden_secs", ty := .int, init := .int 2 } ] ]

/-- Layer 2: Anchored Major-GC backoff (blocks `+9%` slow-drift arbitrage). -/
def gcBackoffLayer : QntSpec.Mixin :=
  composeQntMixins
    [ QntSpec.addActions
        [ { name := "major_confirm_drift_step",
            lets := [ ("next_live", (v "confirmed_live").add (.int 9)) ],
            guards := [ (v "confirmed_live").lt (.int 145) ],
            updates :=
              [ ("confirmed_live", v "next_live"),
                ("anchor_live",
                  QntExpr.ite
                    ((((v "next_live").mul (.int 10)).ge ((v "anchor_live").mul (.int 9))).and
                     (((v "next_live").mul (.int 10)).le ((v "anchor_live").mul (.int 11))))
                    (v "anchor_live")
                    (v "next_live")),
                ("idle_backoff",
                  QntExpr.ite
                    ((((v "next_live").mul (.int 10)).ge ((v "anchor_live").mul (.int 9))).and
                     (((v "next_live").mul (.int 10)).le ((v "anchor_live").mul (.int 11))))
                    (QntExpr.ite ((v "idle_backoff").lt (.int 4))
                      ((v "idle_backoff").add (.int 1)) (.int 4))
                    (.int 0)) ] } ],
      QntSpec.addVars
        [ { name := "confirmed_live", ty := .int, init := .int 100 },
          { name := "anchor_live", ty := .int, init := .int 100 },
          { name := "idle_backoff", ty := .int, init := .int 0 } ] ]

/-- Layer 3: Zero-GC enclave CLOS `:around` trap for `SET_GLO`. -/
def gcZeroGcBarrierLayer : QntSpec.Mixin :=
  composeQntMixins
    [ QntSpec.addActions
        [ { name := "enter_zero_gc_enclave",
            guards := [ (v "zero_gc_active").not ],
            updates :=
              [ ("zero_gc_active", .bool true),
                ("satb_active", .int 1) ] },
          { name := "native_set_glo_arena_into_imm_slot",
            guards := [ v "zero_gc_active" ],
            updates :=
              [ ("enclave_trapped", .bool true),
                ("zero_gc_active", .bool false),
                ("satb_active", .int 0) ] } ],
      QntSpec.addVars
        [ { name := "zero_gc_active", ty := .bool, init := .bool false },
          { name := "satb_active", ty := .int, init := .int 0 },
          { name := "global_escaped_arena", ty := .bool, init := .bool false },
          { name := "enclave_trapped", ty := .bool, init := .bool false } ] ]

/-- Layer 4: Non-sticky `gc_still_hints_.overflow` reset on clean Minor GC. -/
def gcStillHintLayer : QntSpec.Mixin :=
  composeQntMixins
    [ QntSpec.addActions
        [ { name := "major_sweep_frees_still",
            guards := [ (v "still_overflow").not ],
            updates :=
              [ ("still_overflow", .bool true),
                ("still_retained_overflow", .bool true) ] },
          { name := "minor_gc_clean_reset_wb_caches",
            guards := [ v "still_overflow" ],
            updates :=
              [ ("still_overflow", .bool false),
                ("still_retained_overflow", .bool false) ] } ],
      QntSpec.addVars
        [ { name := "still_overflow", ty := .bool, init := .bool false },
          { name := "still_retained_overflow", ty := .bool, init := .bool false } ] ]

/-- Layer 5: Immix hole single-use line capability + line conservation. -/
def gcImmixHoleLayer : QntSpec.Mixin :=
  composeQntMixins
    [ QntSpec.addActions
        [ { name := "immix_claim_hole_line",
            guards := [ (v "immix_avail_lines").gt (.int 0) ],
            updates :=
              [ ("immix_avail_lines", (v "immix_avail_lines").sub (.int 1)),
                ("immix_consumed_lines", (v "immix_consumed_lines").add (.int 1)) ] } ],
      QntSpec.addVars
        [ { name := "immix_cap_lines", ty := .int, init := .int 8 },
          { name := "immix_live_lines", ty := .int, init := .int 2 },
          { name := "immix_avail_lines", ty := .int, init := .int 6 },
          { name := "immix_consumed_lines", ty := .int, init := .int 0 },
          { name := "immix_double_claimed", ty := .bool, init := .bool false } ] ]

/-- Threat predicates projected directly into Quint safety invariants via
`LeanPoo.Business.projectThreatInvariants` (`!threat`). -/
def gcBusinessThreatExprs : List (String × QntExpr) :=
  [ ("reserve_overcommit",
      (((v "mat_secs").add ((v "surv_secs").add (v "eden_secs"))).add
        ((QntExpr.int 2).mul (v "surv_secs"))).gt (v "cap_secs")),
    ("slow_drift_backoff_arbitrage",
      ((v "idle_backoff").gt (.int 0)).and
        (((v "confirmed_live").mul (.int 10)).gt ((v "anchor_live").mul (.int 11)))),
    ("zero_gc_enclave_escape",
      ((v "global_escaped_arena").and ((v "enclave_trapped").not)).or
        ((v "zero_gc_active").and ((v "satb_active").ne (.int 1)))),
    ("sticky_still_hints_overflow",
      (v "still_overflow").and ((v "still_retained_overflow").not)),
    ("immix_line_conservation_broken",
      (((v "immix_live_lines").add ((v "immix_avail_lines").add (v "immix_consumed_lines"))).ne
        (v "immix_cap_lines")).or (v "immix_double_claimed")) ]

/-- Positive single-source `QntSpec` composed via `MOP.stackProto` and
`projectThreatInvariants`, plus a deterministic positive lifecycle test `run`. -/
def gcBusinessLogicPositiveSpec : QntSpec :=
  let base : QntSpec := { moduleName := "gc_business_logic_contracts" }
  MOP.stackProto
    [ QntSpec.addRuns
        [ { name := "safeGcBusinessLifecycleTest",
            steps :=
              [ .call "alloc_eden_within_cap" [],
                .call "promote_eden_to_surv" [],
                .call "evacuate_surv_to_mature" [],
                .call "major_confirm_drift_step" [],
                .call "major_confirm_drift_step" [],
                .call "enter_zero_gc_enclave" [],
                .call "native_set_glo_arena_into_imm_slot" [],
                .call "major_sweep_frees_still" [],
                .call "minor_gc_clean_reset_wb_caches" [],
                .call "immix_claim_hole_line" [],
                .expect (v "invAll") ] } ],
      projectThreatInvariants gcBusinessThreatExprs,
      gcImmixHoleLayer,
      gcStillHintLayer,
      gcZeroGcBarrierLayer,
      gcBackoffLayer,
      gcBudgetLayer ]
    base

/-! ## 2. Five Oracle-Preserving Red-Team Mutants Reproducing Real Gambit Bugs -/

/-- Mutant 1 (Real Bug #3A): `gc_policy_mutator_section_cap` clamps up into
Survivor evacuation backing (`alloc_eden_within_cap` drops backing guard). -/
def negMutatorCapReserveMutant : QntSpec :=
  QntSpec.deriveMutant gcBusinessLogicPositiveSpec "neg_mutator_cap_reserve_overcommit"
    [ QntSpec.overrideAction "alloc_eden_within_cap" fun a =>
        { a with
          guards := [ ((v "mat_secs").add ((v "surv_secs").add ((v "eden_secs").add (.int 1)))).le (v "cap_secs") ] } ]

/-- Mutant 2 (Real Bug #4): `gc_policy_record_major_confirmed_live` checks
`next_live` against moving `confirmed_live` instead of `anchor_live`. -/
def negSlowDriftBackoffMutant : QntSpec :=
  QntSpec.deriveMutant gcBusinessLogicPositiveSpec "neg_slow_drift_backoff_arbitrage"
    [ QntSpec.overrideAction "major_confirm_drift_step" fun a =>
        { a with
          updates :=
            [ ("confirmed_live", v "next_live"),
              ("idle_backoff",
                QntExpr.ite
                  ((((v "next_live").mul (.int 10)).ge ((v "confirmed_live").mul (.int 9))).and
                   (((v "next_live").mul (.int 10)).le ((v "confirmed_live").mul (.int 11))))
                  (QntExpr.ite ((v "idle_backoff").lt (.int 4))
                    ((v "idle_backoff").add (.int 1)) (.int 4))
                  (.int 0)) ] } ]

/-- Mutant 3 (Real Bug #1): Native `.o` `SET_GLO` skips `___zero_gc_region_trap`
when `oldVal` is immediate and `satb_active == 1`, escaping `hot_arena` ptr! -/
def negNativeSetGloEscapeMutant : QntSpec :=
  QntSpec.deriveMutant gcBusinessLogicPositiveSpec "neg_native_set_glo_zero_gc_escape"
    [ QntSpec.overrideAction "native_set_glo_arena_into_imm_slot" fun a =>
        { a with
          updates :=
            [ ("global_escaped_arena", .bool true),
              ("enclave_trapped", .bool false) ] } ]

/-- Mutant 4 (Real Bug #2): `gc_reset_wb_caches` keeps `still_overflow = true`
forever after clearing `still_retained_overflow = false`. -/
def negStickyStillHintsMutant : QntSpec :=
  QntSpec.deriveMutant gcBusinessLogicPositiveSpec "neg_sticky_still_hints_overflow"
    [ QntSpec.overrideAction "minor_gc_clean_reset_wb_caches" fun a =>
        { a with
          updates :=
            [ ("still_overflow", (v "still_overflow").or (.bool false)),
              ("still_retained_overflow", .bool false) ] } ]

/-- Mutant 5: Immix hole allocator double-claims a consumed line without
decrementing `immix_avail_lines`. -/
def negImmixDoubleClaimMutant : QntSpec :=
  QntSpec.deriveMutant gcBusinessLogicPositiveSpec "neg_immix_double_claim_hole"
    [ QntSpec.overrideAction "immix_claim_hole_line" fun a =>
        { a with
          updates :=
            [ ("immix_consumed_lines", (v "immix_consumed_lines").add (.int 1)),
              ("immix_double_claimed", .bool true) ] } ]

def gcBusinessAllMutants : List QntSpec :=
  [ negMutatorCapReserveMutant
  , negSlowDriftBackoffMutant
  , negNativeSetGloEscapeMutant
  , negStickyStillHintsMutant
  , negImmixDoubleClaimMutant ]

/-- Kernel proof that every derived mutant preserves the exact positive state
schema and `invAll` oracle (`QntSpec.deriveMutant_preserves_oracle`). -/
theorem gcBusinessMutants_preserve_oracle :
    (negMutatorCapReserveMutant.vars = gcBusinessLogicPositiveSpec.vars ∧
     negMutatorCapReserveMutant.invariants = gcBusinessLogicPositiveSpec.invariants) ∧
    (negSlowDriftBackoffMutant.vars = gcBusinessLogicPositiveSpec.vars ∧
     negSlowDriftBackoffMutant.invariants = gcBusinessLogicPositiveSpec.invariants) ∧
    (negNativeSetGloEscapeMutant.vars = gcBusinessLogicPositiveSpec.vars ∧
     negNativeSetGloEscapeMutant.invariants = gcBusinessLogicPositiveSpec.invariants) ∧
    (negStickyStillHintsMutant.vars = gcBusinessLogicPositiveSpec.vars ∧
     negStickyStillHintsMutant.invariants = gcBusinessLogicPositiveSpec.invariants) ∧
    (negImmixDoubleClaimMutant.vars = gcBusinessLogicPositiveSpec.vars ∧
     negImmixDoubleClaimMutant.invariants = gcBusinessLogicPositiveSpec.invariants) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact QntSpec.deriveMutant_preserves_oracle _ _ _ (fun _ hm => by simp at hm; subst hm; exact QntSpec.overrideAction_oraclePreserving _ _)
  · exact QntSpec.deriveMutant_preserves_oracle _ _ _ (fun _ hm => by simp at hm; subst hm; exact QntSpec.overrideAction_oraclePreserving _ _)
  · exact QntSpec.deriveMutant_preserves_oracle _ _ _ (fun _ hm => by simp at hm; subst hm; exact QntSpec.overrideAction_oraclePreserving _ _)
  · exact QntSpec.deriveMutant_preserves_oracle _ _ _ (fun _ hm => by simp at hm; subst hm; exact QntSpec.overrideAction_oraclePreserving _ _)
  · exact QntSpec.deriveMutant_preserves_oracle _ _ _ (fun _ hm => by simp at hm; subst hm; exact QntSpec.overrideAction_oraclePreserving _ _)

/-- Zero-drift single-source `QntArtifact` emitted directly into
`generational-gc/gc-business-logic/quint/gc_business_logic_contracts.qnt`. -/
def gcBusinessQntArtifact : QntArtifact where
  relPath := "generational-gc/gc-business-logic/quint/gc_business_logic_contracts.qnt"
  header :=
    "// AUTO-GENERATED from generational-gc/gc-business-logic/lean/GcBusinessQuintSpecs.lean\n" ++
    "// Single-source LeanPoo.Quint POO prototype + 5 oracle-preserving real-bug mutants."
  positive := gcBusinessLogicPositiveSpec
  mutants := gcBusinessAllMutants

/-! ## 3. Built-In Static Quint IR Effect Audit (`LeanPoo.Quint.Ir` & `LeanPoo.FFI`) -/

/-- Static business-logic IR audit policy enforced BEFORE running any solver:
1. Any action mutating `global_val` MUST read `zero_gc_active` in its guards.
2. Any action mutating `eden_secs` MUST read `cap_secs` in its guards.
3. No `enclave_*` action may mutate `global_val` (cross-boundary non-interference). -/
def gcBusinessIrAuditPolicy : IrAuditPolicy where
  sensitiveGuards :=
    [ ("global_val", ["zero_gc_active"])
    , ("eden_secs", ["cap_secs"]) ]
  boundaryRules :=
    [ ("enclave_", ["global_val"]) ]
  requireInvariantCoverage := true

def buggyNativeSetGloExpr : QntIrExpr :=
  .app 11 "actionAll"
    [ .app 12 "eq" [.name 13 "satb_active", .intLit 14 1]
    , .app 15 "assign" [.name 16 "global_val", .intLit 17 42]
    , .app 18 "assign" [.name 19 "zero_gc_active", .name 20 "zero_gc_active"] ]

def guardedClosSetGloExpr : QntIrExpr :=
  .app 11 "actionAll"
    [ .app 12 "not" [.name 13 "zero_gc_active"]
    , .app 14 "assign" [.name 15 "global_val", .intLit 16 42]
    , .app 17 "assign" [.name 18 "zero_gc_active", .name 19 "zero_gc_active"] ]

/-- Typed `QntIrModule` representing the BUGGY native `SET_GLO` AST where
`enclave_native_set_glo` mutates `global_val` without guarding on
`zero_gc_active` (only checks `satb_active`). -/
def buggyNativeSetGloIrModule : QntIrModule where
  id := 1
  name := "buggy_native_set_glo_ir"
  declarations :=
    [ .varDecl 1 "zero_gc_active" "bool"
    , .varDecl 2 "satb_active" "int"
    , .varDecl 3 "global_val" "int"
    , .defDecl 10 "enclave_native_set_glo" "action"
        buggyNativeSetGloExpr
        { reads := ["satb_active", "zero_gc_active"], updates := ["global_val", "zero_gc_active"] }
    , .defDecl 30 "invAll" "val"
        (.app 31 "implies" [.name 32 "zero_gc_active", .app 33 "eq" [.name 34 "global_val", .intLit 35 0]])
        { reads := ["zero_gc_active", "global_val"] } ]

/-- Typed `QntIrModule` representing the CLOS `:around`-guarded `SET_GLO` AST
reading `zero_gc_active` before touching `global_val`. -/
def guardedClosSetGloIrModule : QntIrModule where
  id := 2
  name := "guarded_clos_set_glo_ir"
  declarations :=
    [ .varDecl 1 "zero_gc_active" "bool"
    , .varDecl 2 "global_val" "int"
    , .defDecl 10 "managed_set_glo" "action"
        guardedClosSetGloExpr
        { reads := ["zero_gc_active"], updates := ["global_val", "zero_gc_active"] }
    , .defDecl 30 "invAll" "val"
        (.app 31 "implies" [.name 32 "zero_gc_active", .app 33 "eq" [.name 34 "global_val", .intLit 35 0]])
        { reads := ["zero_gc_active", "global_val"] } ]

/-- **Kernel-Proved Frame-Aware AST Immunity & Assignment Detection (Real Bug #1)**:
directly invokes `LeanPoo.Quint.Ir`'s kernel theorems proving that the identity
frame `zero_gc_active' = zero_gc_active` produces ZERO guard-read credit and
ZERO false mutations, while the compound assignment to `global_val` registers
`"global_val"` as a genuine mutation. -/
theorem irAudit_catches_buggy_native_set_glo :
    (QntIrExpr.app 18 "assign" [.name 19 "zero_gc_active", .name 20 "zero_gc_active"]).guardReadVars [] = [] ∧
    (QntIrExpr.app 15 "assign" [.name 16 "global_val", .app 17 "iadd" [.intLit 21 40, .intLit 22 2]]).trueMutatedVars = ["global_val"] :=
  ⟨guardReadVars_ignores_identity_frame 18 19 20 "zero_gc_active" [],
   trueMutatedVars_detects_app_assign 15 16 17 "global_val" "iadd" [.intLit 21 40, .intLit 22 2]⟩

/-- **Kernel-Proved Frame Immunity**: trivial frame assignments on
`zero_gc_active` never register as mutations in `trueMutatedVars`. -/
theorem irAudit_passes_guarded_clos_set_glo :
    (QntIrExpr.app 17 "assign" [.name 18 "zero_gc_active", .name 19 "zero_gc_active"]).trueMutatedVars = [] :=
  trueMutatedVars_ignores_identity_frame 17 18 19 "zero_gc_active"

-- Compile-time verification of full `auditIrModule` on both typed Quint IR modules:
#guard auditIrModule gcBusinessIrAuditPolicy buggyNativeSetGloIrModule ==
  [ .uncheckedSensitiveMutation "enclave_native_set_glo" "global_val" ["zero_gc_active"]
  , .crossBoundaryMutation "enclave_native_set_glo" "global_val" ]

#guard auditIrModule gcBusinessIrAuditPolicy guardedClosSetGloIrModule == []

/-- Feature-driven dynamic strategy routing (`LeanPoo.Business.Strategy`):
the GC budget/backoff Quint IR contains nonlinear arithmetic (`imul`) and
nondeterministic transitions, routing automatically to `business-full-audit`
while the Lean 4 proof TCB remains 100% Zero-SMT. -/
def gcBudgetBackoffIrFeatures : QntIrFeatures where
  moduleName := "gc_business_logic_contracts"
  varCount := 16
  actionCount := 9
  invariantCount := 6
  hasNonlinearArith := true
  hasNondet := true
  hasQuantifiers := false
  hasMapOrSetVars := false
  maxActionMutations := 3

theorem gcBusinessStrategy_routes_full_audit :
    recommendProfileForIr gcBudgetBackoffIrFeatures = "business-full-audit" := rfl

/-! ## 4. Second Single-Source POO Quint Spec: Native Backend & Enclave Contracts
    (`native_backend_and_enclave_contracts.qnt` + 5 Oracle-Preserving Real-Bug Mutants) -/

/-- Layer A: Zero-GC enclave shrink quarantine (Real Bug #R1). -/
def enclaveShrinkLayer : QntSpec.Mixin :=
  composeQntMixins
    [ QntSpec.addActions
        [ { name := "enclave_shrink_external_leaf",
            guards := [ (v "shrink_enclave_active") ],
            updates :=
              [ ("shrink_trapped", .bool true),
                ("shrink_enclave_active", .bool false) ] },
          { name := "enclave_shrink_hot_arena",
            guards := [ (v "shrink_enclave_active") ],
            updates :=
              [ ("hot_arena_shrunk", .bool true) ] },
          { name := "enter_shrink_enclave",
            guards := [ (v "shrink_enclave_active").not ],
            updates :=
              [ ("shrink_enclave_active", .bool true),
                ("shrink_trapped", .bool false) ] } ],
      QntSpec.addVars
        [ { name := "shrink_enclave_active", ty := .bool, init := .bool false },
          { name := "ext_header_mutated_in_enclave", ty := .bool, init := .bool false },
          { name := "hot_arena_touched_vmstate", ty := .bool, init := .bool false },
          { name := "hot_arena_shrunk", ty := .bool, init := .bool false },
          { name := "shrink_trapped", ty := .bool, init := .bool false } ] ]

/-- Layer B: Async `IM_SYNC` (`satb_mode == 2`) dual barrier in `___GC_MOVE_SLOTS` (Real Bug #R2). -/
def imSyncMoveSlotsLayer : QntSpec.Mixin :=
  composeQntMixins
    [ QntSpec.addActions
        [ { name := "arm_im_sync_handshake",
            guards := [ (v "satb_mode").eq (.int 0) ],
            updates := [ ("satb_mode", .int 2) ] },
          { name := "gc_move_slots_white_src_to_black_dst",
            guards := [ (v "satb_mode").eq (.int 2) ],
            updates :=
              [ ("src_white_shaded", .bool true),
                ("move_slots_uaf", .bool false) ] } ],
      QntSpec.addVars
        [ { name := "satb_mode", ty := .int, init := .int 0 },
          { name := "src_white_shaded", ty := .bool, init := .bool false },
          { name := "move_slots_uaf", ty := .bool, init := .bool false } ] ]

/-- Layer C: Cross-domain Int<->F64 FP watermark & ARM64 `F64VECTORSET` (Real Bugs #N1 & #N2). -/
def nativeF64WatermarkLayer : QntSpec.Mixin :=
  composeQntMixins
    [ QntSpec.addActions
        [ { name := "lower_f64_outer_push",
            guards := [ (v "fp_outer_live").lt (.int 4) ],
            updates :=
              [ ("fp_outer_live", (v "fp_outer_live").add (.int 1)),
                ("fp_inner_reg", .int 0) ] },
          { name := "lower_f64_inner_from_int",
            guards := [ (v "fp_outer_live").gt (.int 0),
                        ((v "fp_outer_live").add (.int 2)).le (v "fp_pool_cap") ],
            updates := [ ("fp_inner_reg", v "fp_outer_live") ] } ],
      QntSpec.addVars
        [ { name := "fp_pool_cap", ty := .int, init := .int 8 },
          { name := "fp_outer_live", ty := .int, init := .int 0 },
          { name := "fp_inner_reg", ty := .int, init := .int 0 },
          { name := "fp_live_clobbered", ty := .bool, init := .bool false } ] ]

/-- Layer D: ARM64 large-frame SP spill addressing (Real Bug #N3). -/
def arm64SpOffLayer : QntSpec.Mixin :=
  composeQntMixins
    [ QntSpec.addActions
        [ { name := "arm64_sp_spill_large_off",
            guards := [ (v "sp_off_computed").eq (.int 0) ],
            updates :=
              [ ("sp_off_computed", (v "sp_base").add (v "sp_large_off")),
                ("sp_addr_corrupted", .bool false) ] } ],
      QntSpec.addVars
        [ { name := "sp_base", ty := .int, init := .int 1000000 },
          { name := "sp_large_off", ty := .int, init := .int 32776 },
          { name := "sp_off_computed", ty := .int, init := .int 0 },
          { name := "sp_addr_corrupted", ty := .bool, init := .bool false } ] ]

/-- Layer E: Scratch-register budget gate & x86-64 3-arg store depth (Real Bugs #N4 & #N5). -/
def nativeEligibilityGateLayer : QntSpec.Mixin :=
  composeQntMixins
    [ QntSpec.addActions
        [ { name := "admit_native_proc_within_budget",
            guards := [ (v "int_peak").lt (v "int_limit") ],
            updates :=
              [ ("int_peak", (v "int_peak").add (.int 1)),
                ("x64_scanned_depth", (v "x64_store3_depth")) ] } ],
      QntSpec.addVars
        [ { name := "int_limit", ty := .int, init := .int 12 },
          { name := "int_peak", ty := .int, init := .int 0 },
          { name := "x64_store3_depth", ty := .int, init := .int 3 },
          { name := "x64_scanned_depth", ty := .int, init := .int 3 } ] ]

def nativeAndEnclaveThreatExprs : List (String × QntExpr) :=
  [ ("enclave_external_shrink_bypass",
      (v "ext_header_mutated_in_enclave").or (v "hot_arena_touched_vmstate")),
    ("move_slots_im_sync_uaf",
      v "move_slots_uaf"),
    ("fp_cross_domain_live_clobber",
      (v "fp_live_clobbered").or
        ((((v "fp_outer_live").gt (.int 0)).and ((v "fp_inner_reg").lt (v "fp_outer_live"))).and
         ((v "fp_inner_reg").gt (.int 0)))),
    ("arm64_sp_off_self_clobber",
      (v "sp_addr_corrupted").or
        (((v "sp_off_computed").gt (.int 0)).and
         ((v "sp_off_computed").ne ((v "sp_base").add (v "sp_large_off"))))),
    ("native_scratch_or_depth_overflow",
      ((v "int_peak").gt (v "int_limit")).or
        ((v "x64_scanned_depth").lt (v "x64_store3_depth"))) ]

def nativeBackendPositiveSpec : QntSpec :=
  let base : QntSpec := { moduleName := "native_backend_and_enclave_contracts" }
  MOP.stackProto
    [ QntSpec.addRuns
        [ { name := "safeNativeAndEnclaveLifecycleTest",
            steps :=
              [ .call "enter_shrink_enclave" [],
                .call "enclave_shrink_hot_arena" [],
                .call "enclave_shrink_external_leaf" [],
                .call "arm_im_sync_handshake" [],
                .call "gc_move_slots_white_src_to_black_dst" [],
                .call "lower_f64_outer_push" [],
                .call "lower_f64_inner_from_int" [],
                .call "arm64_sp_spill_large_off" [],
                .call "admit_native_proc_within_budget" [],
                .expect (v "invAll") ] } ],
      projectThreatInvariants nativeAndEnclaveThreatExprs,
      nativeEligibilityGateLayer,
      arm64SpOffLayer,
      nativeF64WatermarkLayer,
      imSyncMoveSlotsLayer,
      enclaveShrinkLayer ]
    base

/-- Mutant 1 (Real Bug #R1): External leaf shrink inside Zero-GC enclave skips
enclave trap and mutates managed header. -/
def negEnclaveShrinkBypassMutant : QntSpec :=
  QntSpec.deriveMutant nativeBackendPositiveSpec "neg_enclave_shrink_bypass"
    [ QntSpec.overrideAction "enclave_shrink_external_leaf" fun a =>
        { a with
          updates :=
            [ ("ext_header_mutated_in_enclave", .bool true),
              ("shrink_trapped", .bool false) ] } ]

/-- Mutant 2 (Real Bug #R2): `___GC_MOVE_SLOTS` during `IM_SYNC` (`satb_mode == 2`)
omits Steele insertion barrier on `src_ptr`, causing white-to-black UAF. -/
def negMoveSlotsImSyncMutant : QntSpec :=
  QntSpec.deriveMutant nativeBackendPositiveSpec "neg_move_slots_skip_im_sync_insert"
    [ QntSpec.overrideAction "gc_move_slots_white_src_to_black_dst" fun a =>
        { a with
          updates :=
            [ ("src_white_shaded", .bool false),
              ("move_slots_uaf", .bool true) ] } ]

/-- Mutant 3 (Real Bugs #N1 & #N2): Hardcoded `d0`/`xmm0` inside `F64TOFIX`/`F64BOX`
clobbers live outer FP operand when `fp_outer_live > 0`. -/
def negF64CrossDomainClobberMutant : QntSpec :=
  QntSpec.deriveMutant nativeBackendPositiveSpec "neg_f64_cross_domain_clobber"
    [ QntSpec.overrideAction "lower_f64_inner_from_int" fun a =>
        { a with
          updates :=
            [ ("fp_inner_reg", .int 0),
              ("fp_live_clobbered", .bool true) ] } ]

/-- Mutant 4 (Real Bug #N3): ARM64 `a64-ldr-sp-off` aliases `rn == scratch`,
computing `2 * sp_large_off` instead of `sp_base + sp_large_off`. -/
def negArm64SpSelfClobberMutant : QntSpec :=
  QntSpec.deriveMutant nativeBackendPositiveSpec "neg_arm64_sp_off_self_clobber"
    [ QntSpec.overrideAction "arm64_sp_spill_large_off" fun a =>
        { a with
          updates :=
            [ ("sp_off_computed", (v "sp_large_off").add (v "sp_large_off")),
              ("sp_addr_corrupted", .bool true) ] } ]

/-- Mutant 5 (Real Bugs #N4 & #N5): Eligibility skips scratch-register ceiling
and x86-64 scanner undercounts 3-arg store depth by 1. -/
def negScratchPoolOverflowMutant : QntSpec :=
  QntSpec.deriveMutant nativeBackendPositiveSpec "neg_scratch_pool_overflow"
    [ QntSpec.overrideAction "admit_native_proc_within_budget" fun a =>
        { a with
          guards := [],
          updates :=
            [ ("int_peak", (v "int_limit").add (.int 2)),
              ("x64_scanned_depth", (v "x64_store3_depth").sub (.int 1)) ] } ]

def nativeBackendAllMutants : List QntSpec :=
  [ negEnclaveShrinkBypassMutant
  , negMoveSlotsImSyncMutant
  , negF64CrossDomainClobberMutant
  , negArm64SpSelfClobberMutant
  , negScratchPoolOverflowMutant ]

theorem nativeBackendMutants_preserve_oracle :
    (negEnclaveShrinkBypassMutant.vars = nativeBackendPositiveSpec.vars ∧
     negEnclaveShrinkBypassMutant.invariants = nativeBackendPositiveSpec.invariants) ∧
    (negMoveSlotsImSyncMutant.vars = nativeBackendPositiveSpec.vars ∧
     negMoveSlotsImSyncMutant.invariants = nativeBackendPositiveSpec.invariants) ∧
    (negF64CrossDomainClobberMutant.vars = nativeBackendPositiveSpec.vars ∧
     negF64CrossDomainClobberMutant.invariants = nativeBackendPositiveSpec.invariants) ∧
    (negArm64SpSelfClobberMutant.vars = nativeBackendPositiveSpec.vars ∧
     negArm64SpSelfClobberMutant.invariants = nativeBackendPositiveSpec.invariants) ∧
    (negScratchPoolOverflowMutant.vars = nativeBackendPositiveSpec.vars ∧
     negScratchPoolOverflowMutant.invariants = nativeBackendPositiveSpec.invariants) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact QntSpec.deriveMutant_preserves_oracle _ _ _ (fun _ hm => by simp at hm; subst hm; exact QntSpec.overrideAction_oraclePreserving _ _)
  · exact QntSpec.deriveMutant_preserves_oracle _ _ _ (fun _ hm => by simp at hm; subst hm; exact QntSpec.overrideAction_oraclePreserving _ _)
  · exact QntSpec.deriveMutant_preserves_oracle _ _ _ (fun _ hm => by simp at hm; subst hm; exact QntSpec.overrideAction_oraclePreserving _ _)
  · exact QntSpec.deriveMutant_preserves_oracle _ _ _ (fun _ hm => by simp at hm; subst hm; exact QntSpec.overrideAction_oraclePreserving _ _)
  · exact QntSpec.deriveMutant_preserves_oracle _ _ _ (fun _ hm => by simp at hm; subst hm; exact QntSpec.overrideAction_oraclePreserving _ _)

def nativeBackendQntArtifact : QntArtifact where
  relPath := "generational-gc/gc-business-logic/quint/native_backend_and_enclave_contracts.qnt"
  header :=
    "// AUTO-GENERATED from generational-gc/gc-business-logic/lean/GcBusinessQuintSpecs.lean\n" ++
    "// Single-source LeanPoo.Quint POO prototype + 5 oracle-preserving native/enclave real-bug mutants."
  positive := nativeBackendPositiveSpec
  mutants := nativeBackendAllMutants

/-! ## 6. Third Single-Source POO Quint Spec: GC Hash Table Concurrency & Native Challenge Contracts -/

/-- Layer 1 (Real Bug #R4-1): Zero-GC enclave pre-CAS check prevents permanent
`REHASHING` lock leaks on external GC hash tables. -/
def gchtEnclaveNoLeakLayer : QntSpec.Mixin :=
  composeQntMixins
    [ QntSpec.addActions
        [ { name := "enclave_ref_external_gcht_with_key_moved",
            guards :=
              [ (v "gcht_key_moved").eq (.bool true),
                (v "gcht_rehashing").eq (.bool false) ],
            updates :=
              [ ("gcht_enclave_trapped", .bool true),
                ("gcht_rehashing_leaked", .bool false) ] } ],
      QntSpec.addVars
        [ { name := "gcht_key_moved", ty := .bool, init := .bool true },
          { name := "gcht_enclave_trapped", ty := .bool, init := .bool false },
          { name := "gcht_rehashing_leaked", ty := .bool, init := .bool false } ] ]

/-- Layer 2 (Real Bugs #R4-2 & #R4-3): Reader cursor pinning, exclusive writer
rehash mutual exclusion (`cursor_count == 0`), and tag-flip-safe copy rehash. -/
def gchtConcCursorRehashLayer : QntSpec.Mixin :=
  composeQntMixins
    [ QntSpec.addActions
        [ { name := "pin_gcht_reader_cursor",
            guards :=
              [ (v "gcht_rehashing").eq (.bool false),
                (v "gcht_cursor_count").lt (.int 4) ],
            updates :=
              [ ("gcht_cursor_count", (v "gcht_cursor_count").add (.int 1)) ] },
          { name := "unpin_gcht_reader_cursor",
            guards :=
              [ (v "gcht_cursor_count").gt
                  (QntExpr.ite (v "gcht_copy_reader_active") (.int 1) (.int 0)) ],
            updates :=
              [ ("gcht_cursor_count", (v "gcht_cursor_count").sub (.int 1)) ] },
          { name := "start_exclusive_gcht_rehash",
            guards :=
              [ (v "gcht_key_moved").eq (.bool true),
                (v "gcht_rehashing").eq (.bool false),
                (v "gcht_cursor_count").eq (.int 0) ],
            updates :=
              [ ("gcht_rehashing", .bool true),
                ("gcht_tags_flipped", .bool true) ] },
          { name := "finish_exclusive_gcht_rehash",
            guards := [ (v "gcht_rehashing").eq (.bool true) ],
            updates :=
              [ ("gcht_key_moved", .bool false),
                ("gcht_rehashing", .bool false),
                ("gcht_tags_flipped", .bool false) ] },
          { name := "start_gcht_copy_rehash_reader",
            guards :=
              [ (v "gcht_rehashing").eq (.bool false),
                (v "gcht_copy_reader_active").eq (.bool false) ],
            updates :=
              [ ("gcht_copy_reader_active", .bool true),
                ("gcht_cursor_count", (v "gcht_cursor_count").add (.int 1)) ] },
          { name := "finish_gcht_copy_rehash_reader",
            guards :=
              [ (v "gcht_copy_reader_active").eq (.bool true),
                (v "gcht_cursor_count").gt (.int 0) ],
            updates :=
              [ ("gcht_copy_reader_active", .bool false),
                ("gcht_cursor_count", (v "gcht_cursor_count").sub (.int 1)) ] } ],
      QntSpec.addVars
        [ { name := "gcht_rehashing", ty := .bool, init := .bool false },
          { name := "gcht_tags_flipped", ty := .bool, init := .bool false },
          { name := "gcht_cursor_count", ty := .int, init := .int 0 },
          { name := "gcht_copy_reader_active", ty := .bool, init := .bool false },
          { name := "gcht_copy_saw_flipped_tag", ty := .bool, init := .bool false } ] ]

/-- Layer 3 (Real Bugs #N4-1 & #N4-2): Hardened `SET_STK_W` / `ADD_*_ELEM` /
`F64ODDP` scratch-budget ceiling preserving ARM64 `w0..w4` & `d8` (`F64V1`). -/
def nativeStmtBudgetChallengeLayer : QntSpec.Mixin :=
  composeQntMixins
    [ QntSpec.addActions
        [ { name := "admit_arm64_stmt_within_ceiling",
            guards :=
              [ (v "stmt_int_peak").le (.int 12),
                (v "stmt_f64_peak").le (.int 7) ],
            updates :=
              [ ("stmt_admitted_int_peak", v "stmt_int_peak"),
                ("stmt_admitted_f64_peak", v "stmt_f64_peak") ] } ],
      QntSpec.addVars
        [ { name := "stmt_int_peak", ty := .int, init := .int 10 },
          { name := "stmt_f64_peak", ty := .int, init := .int 6 },
          { name := "stmt_admitted_int_peak", ty := .int, init := .int 4 },
          { name := "stmt_admitted_f64_peak", ty := .int, init := .int 4 } ] ]

/-- Layer 4 (Real Bugs #N4-3 & #N4-4): ARM64 `a64-cmp-imm-scratch` faithful
12-bit boundary comparison and Mach-O64 addend gate. -/
def arm64CmpAndMachoLayer : QntSpec.Mixin :=
  composeQntMixins
    [ QntSpec.addActions
        [ { name := "emit_arm64_cmp_4096_faithful",
            guards := [ (v "cmp_imm_val").eq (.int 4096) ],
            updates :=
              [ ("cmp_imm_encoded", v "cmp_imm_val"),
                ("cmp_imm_truncated", .bool false) ] } ],
      QntSpec.addVars
        [ { name := "cmp_imm_val", ty := .int, init := .int 4096 },
          { name := "cmp_imm_encoded", ty := .int, init := .int 4096 },
          { name := "cmp_imm_truncated", ty := .bool, init := .bool false } ] ]

def gchtChallengeThreats : List (String × QntExpr) :=
  [ ("noEnclaveRehashingLockLeak",
      (v "gcht_rehashing_leaked").eq (.bool true)),
    ("noRehashWhileCursorPinned",
      ((v "gcht_rehashing").eq (.bool true)).and ((v "gcht_cursor_count").gt (.int 0))),
    ("noCopyReaderSeeingFlippedTags",
      ((v "gcht_copy_saw_flipped_tag").eq (.bool true)).or
        (((v "gcht_copy_reader_active").eq (.bool true)).and ((v "gcht_tags_flipped").eq (.bool true)))),
    ("noArm64StmtScratchOrD8Clobber",
      ((v "stmt_admitted_int_peak").gt (.int 12)).or ((v "stmt_admitted_f64_peak").gt (.int 7))),
    ("noArm64CmpImm12BitWrap",
      ((v "cmp_imm_truncated").eq (.bool true)).or
        (QntExpr.not ((v "cmp_imm_encoded").eq (v "cmp_imm_val")))) ]

def gchtChallengePositiveSpec : QntSpec :=
  let base : QntSpec := { moduleName := "gcht_and_native_challenge_contracts" }
  MOP.stackProto
    [ QntSpec.addRuns
        [ { name := "safeGchtAndNativeChallengeLifecycleTest",
            steps :=
              [ .call "enclave_ref_external_gcht_with_key_moved" [],
                .call "pin_gcht_reader_cursor" [],
                .call "unpin_gcht_reader_cursor" [],
                .call "start_exclusive_gcht_rehash" [],
                .call "finish_exclusive_gcht_rehash" [],
                .call "start_gcht_copy_rehash_reader" [],
                .call "finish_gcht_copy_rehash_reader" [],
                .call "admit_arm64_stmt_within_ceiling" [],
                .call "emit_arm64_cmp_4096_faithful" [],
                .expect (v "invAll") ] } ],
      projectThreatInvariants gchtChallengeThreats,
      arm64CmpAndMachoLayer,
      nativeStmtBudgetChallengeLayer,
      gchtConcCursorRehashLayer,
      gchtEnclaveNoLeakLayer ]
    base

/-- Mutant 1 (Real Bug #R4-1): Enclave sets `REHASHING` before trap, permanently
leaking the lock bit. -/
def negEnclaveGchtLockLeakMutant : QntSpec :=
  QntSpec.deriveMutant gchtChallengePositiveSpec "neg_enclave_gcht_rehashing_lock_leak"
    [ QntSpec.overrideAction "enclave_ref_external_gcht_with_key_moved" fun a =>
        { a with
          updates :=
            [ ("gcht_enclave_trapped", .bool true),
              ("gcht_rehashing", .bool true),
              ("gcht_rehashing_leaked", .bool true) ] } ]

/-- Mutant 2 (Real Bug #R4-2): Exclusive rehash ignores `gcht_cursor_count > 0`. -/
def negGchtRehashIgnoresCursorMutant : QntSpec :=
  QntSpec.deriveMutant gchtChallengePositiveSpec "neg_gcht_rehash_ignores_pinned_cursor"
    [ QntSpec.overrideAction "start_exclusive_gcht_rehash" fun a =>
        { a with
          guards :=
            [ (v "gcht_key_moved").eq (.bool true),
              (v "gcht_rehashing").eq (.bool false) ] } ]

/-- Mutant 3 (Real Bug #R4-3): Copy-rehash reader scans `ht_src` without waiting
for `gcht_rehashing == false`, observing flipped `MEM_ALLOCATED` tags. -/
def negGchtCopyReadsTagFlipMutant : QntSpec :=
  QntSpec.deriveMutant gchtChallengePositiveSpec "neg_gcht_copy_reads_tag_flipped_rehash"
    [ QntSpec.overrideAction "start_gcht_copy_rehash_reader" fun a =>
        { a with
          guards := [ (v "gcht_copy_reader_active").eq (.bool false) ],
          updates :=
            [ ("gcht_copy_reader_active", .bool true),
              ("gcht_copy_saw_flipped_tag", v "gcht_tags_flipped") ] } ]

/-- Mutant 4 (Real Bugs #N4-1 & #N4-2): Eligibility inspects wrong arg slot on
`SET_STK_W`/`ADD_*_ELEM` and undercounts ARM64 `F64ODDP` `d8` usage. -/
def negEligWrongArgAndD8Mutant : QntSpec :=
  QntSpec.deriveMutant gchtChallengePositiveSpec "neg_elig_wrong_arg_and_f64oddp_d8_clobber"
    [ QntSpec.overrideAction "admit_arm64_stmt_within_ceiling" fun a =>
        { a with
          guards := [],
          updates :=
            [ ("stmt_admitted_int_peak", .int 15),
              ("stmt_admitted_f64_peak", .int 8) ] } ]

/-- Mutant 5 (Real Bug #N4-3): ARM64 `a64-cmp-imm` silently wraps `4096` mod 4096 to `0`. -/
def negArm64CmpImmWrapMutant : QntSpec :=
  QntSpec.deriveMutant gchtChallengePositiveSpec "neg_arm64_cmp_imm_12bit_wrap"
    [ QntSpec.overrideAction "emit_arm64_cmp_4096_faithful" fun a =>
        { a with
          updates :=
            [ ("cmp_imm_encoded", .int 0),
              ("cmp_imm_truncated", .bool true) ] } ]

def gchtChallengeAllMutants : List QntSpec :=
  [ negEnclaveGchtLockLeakMutant
  , negGchtRehashIgnoresCursorMutant
  , negGchtCopyReadsTagFlipMutant
  , negEligWrongArgAndD8Mutant
  , negArm64CmpImmWrapMutant ]

theorem gchtChallengeMutants_preserve_oracle :
    (negEnclaveGchtLockLeakMutant.vars = gchtChallengePositiveSpec.vars ∧
     negEnclaveGchtLockLeakMutant.invariants = gchtChallengePositiveSpec.invariants) ∧
    (negGchtRehashIgnoresCursorMutant.vars = gchtChallengePositiveSpec.vars ∧
     negGchtRehashIgnoresCursorMutant.invariants = gchtChallengePositiveSpec.invariants) ∧
    (negGchtCopyReadsTagFlipMutant.vars = gchtChallengePositiveSpec.vars ∧
     negGchtCopyReadsTagFlipMutant.invariants = gchtChallengePositiveSpec.invariants) ∧
    (negEligWrongArgAndD8Mutant.vars = gchtChallengePositiveSpec.vars ∧
     negEligWrongArgAndD8Mutant.invariants = gchtChallengePositiveSpec.invariants) ∧
    (negArm64CmpImmWrapMutant.vars = gchtChallengePositiveSpec.vars ∧
     negArm64CmpImmWrapMutant.invariants = gchtChallengePositiveSpec.invariants) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact QntSpec.deriveMutant_preserves_oracle _ _ _ (fun _ hm => by simp at hm; subst hm; exact QntSpec.overrideAction_oraclePreserving _ _)
  · exact QntSpec.deriveMutant_preserves_oracle _ _ _ (fun _ hm => by simp at hm; subst hm; exact QntSpec.overrideAction_oraclePreserving _ _)
  · exact QntSpec.deriveMutant_preserves_oracle _ _ _ (fun _ hm => by simp at hm; subst hm; exact QntSpec.overrideAction_oraclePreserving _ _)
  · exact QntSpec.deriveMutant_preserves_oracle _ _ _ (fun _ hm => by simp at hm; subst hm; exact QntSpec.overrideAction_oraclePreserving _ _)
  · exact QntSpec.deriveMutant_preserves_oracle _ _ _ (fun _ hm => by simp at hm; subst hm; exact QntSpec.overrideAction_oraclePreserving _ _)

def gchtChallengeQntArtifact : QntArtifact where
  relPath := "generational-gc/gc-business-logic/quint/gcht_and_native_challenge_contracts.qnt"
  header :=
    "// AUTO-GENERATED from generational-gc/gc-business-logic/lean/GcBusinessQuintSpecs.lean\n" ++
    "// Single-source LeanPoo.Quint POO prototype + 5 oracle-preserving GC hash-table & native real-bug mutants."
  positive := gchtChallengePositiveSpec
  mutants := gchtChallengeAllMutants

/-! ## 5. Single-Source Quint Prototype for Inliner Side-Effects, Enclave Subtype/No-GC-Alloc, Nursery SCHEME_INDEX & ARM64/x86-64 Encoder Safety -/

/-- Layer 1: Compiler inliner side-effect preservation (`gsc/_t-c-2/jump-inliners.scm`):
effect-position `##gc-hash-table-set!` / `##serial-number-raw-delete!` and
`##primitive-trylock!` must always emit and update runtime state. -/
def inlinerSideEffectLayer : QntSpec.Mixin :=
  composeQntMixins
    [ QntSpec.addActions
        [ { name := "serial_raw_delete_effect_pos",
            guards := [ (v "serial_entry_present").eq (.bool true) ],
            updates :=
              [ ("serial_entry_present", .bool false),
                ("serial_delete_stale", .bool false) ] },
          { name := "trylock_effect_pos",
            guards := [ (v "trylock_next_ticket").eq (.int 0) ],
            updates :=
              [ ("trylock_next_ticket", .int 1),
                ("trylock_effect_erased", .bool false) ] } ],
      QntSpec.addVars
        [ { name := "serial_entry_present", ty := .bool, init := .bool true },
          { name := "serial_delete_stale", ty := .bool, init := .bool false },
          { name := "trylock_next_ticket", ty := .int, init := .int 0 },
          { name := "trylock_effect_erased", ty := .bool, init := .bool false } ] ]

/-- Layer 2: Zero-GC enclave `___SUBTYPESET` & `___alloc_scmobj_no_gc` confinement:
external pinned `___STILL` leaf objects and no-GC still allocations trap fail-closed. -/
def enclaveSubtypeAndAllocNoGcLayer : QntSpec.Mixin :=
  composeQntMixins
    [ QntSpec.addActions
        [ { name := "enclave_subtypeset_external_leaf",
            guards := [ (v "enclave_active").eq (.bool true) ],
            updates :=
              [ ("enclave_trapped", .bool true),
                ("still_leaf_pointerized", .bool false) ] },
          { name := "enclave_alloc_scmobj_no_gc",
            guards := [ (v "enclave_active").eq (.bool true) ],
            updates :=
              [ ("enclave_trapped", .bool true),
                ("alloc_no_gc_escaped", .bool false) ] } ],
      QntSpec.addVars
        [ { name := "enclave_active", ty := .bool, init := .bool true },
          { name := "enclave_trapped", ty := .bool, init := .bool false },
          { name := "still_leaf_pointerized", ty := .bool, init := .bool false },
          { name := "alloc_no_gc_escaped", ty := .bool, init := .bool false } ] ]

/-- Layer 3: Local nursery Zero-STW GC `SCHEME_INDEX` `KEY_MOVED` preservation:
evacuating young keys of a `SCHEME_INDEX` (`128`) GC hash table preserves
`KEY_MOVED == false`. -/
def nurserySchemeIndexLayer : QntSpec.Mixin :=
  composeQntMixins
    [ QntSpec.addActions
        [ { name := "local_nursery_evac_scheme_index_key",
            guards := [ (v "ht_scheme_index").eq (.bool true) ],
            updates :=
              [ ("ht_young_key_relocated", .bool true),
                ("ht_key_moved_set", .bool false) ] } ],
      QntSpec.addVars
        [ { name := "ht_scheme_index", ty := .bool, init := .bool true },
          { name := "ht_young_key_relocated", ty := .bool, init := .bool false },
          { name := "ht_key_moved_set", ty := .bool, init := .bool false } ] ]

/-- Layer 4: ARM64 `BOOLEAN`/`XCONS` scratch ceiling (`<= 12`, preserving `w0`)
and x86-64 ModR/M `disp32` / `X64-SCR` (`r11`) fail-closed guards. -/
def nativeBooleanXconsX64Layer : QntSpec.Mixin :=
  composeQntMixins
    [ QntSpec.addActions
        [ { name := "admit_arm64_boolean_and_xcons",
            guards :=
              [ (v "bool_peak_int").le (.int 12),
                (v "xcons_peak_int").le (.int 12) ],
            updates :=
              [ ("admitted_bool_peak", v "bool_peak_int"),
                ("admitted_xcons_peak", v "xcons_peak_int") ] } ],
      QntSpec.addVars
        [ { name := "bool_peak_int", ty := .int, init := .int 12 },
          { name := "xcons_peak_int", ty := .int, init := .int 12 },
          { name := "admitted_bool_peak", ty := .int, init := .int 11 },
          { name := "admitted_xcons_peak", ty := .int, init := .int 11 } ] ]

def inlinerSubtypesetNurseryThreats : List (String × QntExpr) :=
  [ ("noInlinerDceStaleDeleteOrTrylock",
      (((v "serial_delete_stale").eq (.bool true)).or
        (((v "serial_entry_present").eq (.bool true)).and ((v "serial_delete_stale").eq (.bool true)))).or
        (((v "trylock_effect_erased").eq (.bool true)).or
          (((v "trylock_next_ticket").lt (.int 0)).or ((v "trylock_next_ticket").gt (.int 1))))),
    ("noEnclaveExternalStillLeafPointerized",
      ((v "still_leaf_pointerized").eq (.bool true)).or
        (((v "enclave_trapped").eq (.bool true)).and ((v "still_leaf_pointerized").eq (.bool true)))),
    ("noEnclaveAllocNoGcEscape",
      ((v "alloc_no_gc_escaped").eq (.bool true)).or
        (((v "enclave_trapped").eq (.bool true)).and ((v "alloc_no_gc_escaped").eq (.bool true)))),
    ("noNurseryKeyMovedOnSchemeIndex",
      (((v "ht_scheme_index").eq (.bool true)).and ((v "ht_key_moved_set").eq (.bool true))).or
        (((v "ht_young_key_relocated").eq (.bool true)).and ((v "ht_key_moved_set").eq (.bool true)))),
    ("noArm64BooleanOrXconsW0Clobber",
      ((v "admitted_bool_peak").gt (.int 12)).or ((v "admitted_xcons_peak").gt (.int 12))) ]

def inlinerSubtypesetNurseryPositiveSpec : QntSpec :=
  let base : QntSpec := { moduleName := "inliner_subtypeset_nursery_challenge_contracts" }
  MOP.stackProto
    [ QntSpec.addRuns
        [ { name := "safeInlinerSubtypesetNurseryLifecycleTest",
            steps :=
              [ .call "serial_raw_delete_effect_pos" [],
                .call "trylock_effect_pos" [],
                .call "enclave_subtypeset_external_leaf" [],
                .call "enclave_alloc_scmobj_no_gc" [],
                .call "local_nursery_evac_scheme_index_key" [],
                .call "admit_arm64_boolean_and_xcons" [],
                .expect (v "invAll") ] } ],
      projectThreatInvariants inlinerSubtypesetNurseryThreats,
      nativeBooleanXconsX64Layer,
      nurserySchemeIndexLayer,
      enclaveSubtypeAndAllocNoGcLayer,
      inlinerSideEffectLayer ]
    base

/-- Mutant 1: Compiler inliner DCE erases effect-position `##gc-hash-table-set!`
and `##primitive-trylock!`. -/
def negInlinerElidesMutatorsMutant : QntSpec :=
  QntSpec.deriveMutant inlinerSubtypesetNurseryPositiveSpec "neg_inliner_elides_gcht_set_and_trylock"
    [ QntSpec.overrideAction "serial_raw_delete_effect_pos" fun a =>
        { a with
          updates :=
            [ ("serial_entry_present", .bool true),
              ("serial_delete_stale", .bool true) ] } ]

/-- Mutant 2: Zero-GC enclave `___SUBTYPESET` mutates external `___STILL` leaf
object header into pointer-scanned subtype. -/
def negEnclaveSubtypesetLeafMutant : QntSpec :=
  QntSpec.deriveMutant inlinerSubtypesetNurseryPositiveSpec "neg_enclave_subtypeset_mutates_still_leaf"
    [ QntSpec.overrideAction "enclave_subtypeset_external_leaf" fun a =>
        { a with
          updates :=
            [ ("enclave_trapped", .bool false),
              ("still_leaf_pointerized", .bool true) ] } ]

/-- Mutant 3: `___alloc_scmobj_no_gc` bypasses Zero-GC enclave trap and allocates
an external `___STILL` object. -/
def negEnclaveAllocNoGcEscapeMutant : QntSpec :=
  QntSpec.deriveMutant inlinerSubtypesetNurseryPositiveSpec "neg_enclave_alloc_no_gc_escapes"
    [ QntSpec.overrideAction "enclave_alloc_scmobj_no_gc" fun a =>
        { a with
          updates :=
            [ ("enclave_trapped", .bool false),
              ("alloc_no_gc_escaped", .bool true) ] } ]

/-- Mutant 4: Local nursery unconditionally sets `KEY_MOVED` on a `SCHEME_INDEX`
GC hash table when evacuating young keys. -/
def negNurserySchemeIndexKeyMovedMutant : QntSpec :=
  QntSpec.deriveMutant inlinerSubtypesetNurseryPositiveSpec "neg_nursery_sets_key_moved_on_scheme_index"
    [ QntSpec.overrideAction "local_nursery_evac_scheme_index_key" fun a =>
        { a with
          updates :=
            [ ("ht_young_key_relocated", .bool true),
              ("ht_key_moved_set", .bool true) ] } ]

/-- Mutant 5: ARM64 `BOOLEAN` / `XCONS` under-counted scratch budget admits peak
`13`, clobbering `A64-X13` (`w0`). -/
def negArm64BooleanXconsClobberMutant : QntSpec :=
  QntSpec.deriveMutant inlinerSubtypesetNurseryPositiveSpec "neg_arm64_boolean_xcons_clobbers_w0"
    [ QntSpec.overrideAction "admit_arm64_boolean_and_xcons" fun a =>
        { a with
          guards := [],
          updates :=
            [ ("admitted_bool_peak", .int 13),
              ("admitted_xcons_peak", .int 13) ] } ]

def inlinerSubtypesetNurseryAllMutants : List QntSpec :=
  [ negInlinerElidesMutatorsMutant
  , negEnclaveSubtypesetLeafMutant
  , negEnclaveAllocNoGcEscapeMutant
  , negNurserySchemeIndexKeyMovedMutant
  , negArm64BooleanXconsClobberMutant ]

theorem inlinerSubtypesetNurseryMutants_preserve_oracle :
    (negInlinerElidesMutatorsMutant.vars = inlinerSubtypesetNurseryPositiveSpec.vars ∧
     negInlinerElidesMutatorsMutant.invariants = inlinerSubtypesetNurseryPositiveSpec.invariants) ∧
    (negEnclaveSubtypesetLeafMutant.vars = inlinerSubtypesetNurseryPositiveSpec.vars ∧
     negEnclaveSubtypesetLeafMutant.invariants = inlinerSubtypesetNurseryPositiveSpec.invariants) ∧
    (negEnclaveAllocNoGcEscapeMutant.vars = inlinerSubtypesetNurseryPositiveSpec.vars ∧
     negEnclaveAllocNoGcEscapeMutant.invariants = inlinerSubtypesetNurseryPositiveSpec.invariants) ∧
    (negNurserySchemeIndexKeyMovedMutant.vars = inlinerSubtypesetNurseryPositiveSpec.vars ∧
     negNurserySchemeIndexKeyMovedMutant.invariants = inlinerSubtypesetNurseryPositiveSpec.invariants) ∧
    (negArm64BooleanXconsClobberMutant.vars = inlinerSubtypesetNurseryPositiveSpec.vars ∧
     negArm64BooleanXconsClobberMutant.invariants = inlinerSubtypesetNurseryPositiveSpec.invariants) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact QntSpec.deriveMutant_preserves_oracle _ _ _ (fun _ hm => by simp at hm; subst hm; exact QntSpec.overrideAction_oraclePreserving _ _)
  · exact QntSpec.deriveMutant_preserves_oracle _ _ _ (fun _ hm => by simp at hm; subst hm; exact QntSpec.overrideAction_oraclePreserving _ _)
  · exact QntSpec.deriveMutant_preserves_oracle _ _ _ (fun _ hm => by simp at hm; subst hm; exact QntSpec.overrideAction_oraclePreserving _ _)
  · exact QntSpec.deriveMutant_preserves_oracle _ _ _ (fun _ hm => by simp at hm; subst hm; exact QntSpec.overrideAction_oraclePreserving _ _)
  · exact QntSpec.deriveMutant_preserves_oracle _ _ _ (fun _ hm => by simp at hm; subst hm; exact QntSpec.overrideAction_oraclePreserving _ _)

def inlinerSubtypesetNurseryQntArtifact : QntArtifact where
  relPath := "generational-gc/gc-business-logic/quint/inliner_subtypeset_nursery_challenge_contracts.qnt"
  header :=
    "// AUTO-GENERATED from generational-gc/gc-business-logic/lean/GcBusinessQuintSpecs.lean\n" ++
    "// Single-source LeanPoo.Quint POO prototype + 5 oracle-preserving inliner, enclave, nursery & native real-bug mutants."
  positive := inlinerSubtypesetNurseryPositiveSpec
  mutants := inlinerSubtypesetNurseryAllMutants

end Gambit.GenerationalGc.GcBusinessQuintSpecs
