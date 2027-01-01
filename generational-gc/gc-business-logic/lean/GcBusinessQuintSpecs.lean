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

end Gambit.GenerationalGc.GcBusinessQuintSpecs
