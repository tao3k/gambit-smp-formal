import LeanPoo.Quint.Loader
import LeanPoo.Quint.Emit

/-!
  Reusable Loaded-Quint Extension Mixins (`Gambit.Common.QuintLoadedMixins`).

  Empowers on-disk `.qnt` domain contracts directly through `LeanPoo.Quint.Loader`
  (`QntSpec.inheritFromFile`) without rewriting base state machines in Lean:
  - `addFaultAndRefutationMixin`: injects a structural fault action (auto-framed over
    all imported `baseVars`), an inline mutant `action stepNeg_<name> = any { step, <fault> }`
    for `[NEG-SIM]` exploration, and a deterministic refutation `run` test.
  - `addLifecycleRunMixin`: overlays positive multi-step lifecycle runs.
  - `addCrossSeamInvariantMixin`: overlays cross-subsystem invariants on inherited specs.
  - `LoadedExtensionEntry`: binds each `.extension` artifact to its on-disk
    `(baseRelPath, baseModuleName, baseInvName, baseVars, stepNegActions)` so
    `gambit-quint-emit --check` verifies exact `baseVars` parity against disk via
    `LeanPoo.Quint.loadQuintFile`, and `--load` executes live `[NEG-SIM]` attacks.
-/

namespace Gambit.Common.QuintLoadedMixins

open LeanPoo.Prototype
open LeanPoo.Quint

/-- Compose an ordered list of `QntSpec.Mixin`s (most-specific first) into one mixin. -/
def composeLoadedMixins (ms : List QntSpec.Mixin) : QntSpec.Mixin :=
  ms.foldr LeanPoo.Prototype.compose LeanPoo.Prototype.identity

/-- Metadata binding a zero-rewrite `.extension` artifact to its on-disk base `.qnt`
    contract for fail-closed disk-sync checks (`--check`) and `[NEG-SIM]` runs (`--load`). -/
structure LoadedExtensionEntry where
  relPath        : String
  moduleName     : String
  baseRelPath    : String
  baseModuleName : String
  baseInvName    : String
  baseVars       : List String
  stepNegActions : List String := []
  maxSteps       : Nat := 16
  artifact       : QntArtifact

/-- Append raw Quint helper declarations (e.g. `action stepNeg_<fault> = any { step, <fault> }`)
    inside an `.extension` prototype while preserving `vars` and `invariants`. -/
@[instance_reducible] def addExtensionHelpers (hs : List String) : QntSpec.Mixin :=
  fun _ inherited => { inherited with helpers := inherited.helpers ++ hs }

theorem addExtensionHelpers_oraclePreserving (hs : List String) :
    QntSpec.OraclePreserving (addExtensionHelpers hs) :=
  fun _ _ => ⟨rfl, rfl⟩

/-- Composable red-team mixin for disk-loaded `.qnt` protocols:
    1. Injects `faultAct` (`includeInStep := false`, auto-framed over all `baseVars`).
    2. Optionally emits `action <stepNegName> = any { <baseStep>, <faultAct.name> }`
       for randomized `[NEG-SIM]` attack search over the inherited on-disk state space.
    3. Adds a deterministic `run <testName>` verifying `<invName>` refutes the fault. -/
def addFaultAndRefutationMixin
    (faultAct : QntAction)
    (invName : String)
    (setupSteps : List QntRunStep)
    (testName : String)
    (stepNegName? : Option String := none)
    (baseStepName : String := "step") : QntSpec.Mixin :=
  let helperDecl : List String :=
    match stepNegName? with
    | some sn => [s!"action {sn} = any \{ {baseStepName}, {faultAct.name} }"]
    | none => []
  let faultActionClean : QntAction := { faultAct with includeInStep := false }
  let refutationRun : QntRun :=
    { name := testName
      steps := setupSteps ++
        [ .call faultActionClean.name [],
          .expect (QntExpr.not (QntExpr.var invName)) ] }
  composeLoadedMixins
    [ QntSpec.addActions [faultActionClean],
      addExtensionHelpers helperDecl,
      QntSpec.addRuns [refutationRun] ]

/-- Composable positive lifecycle test mixin asserting `<invName>` and optional
    postcondition after executing `steps`. -/
def addLifecycleRunMixin
    (testName : String)
    (steps : List QntRunStep)
    (invName : String)
    (postCond? : Option QntExpr := none) : QntSpec.Mixin :=
  let finalCond :=
    match postCond? with
    | some c => QntExpr.and (QntExpr.var invName) c
    | none => QntExpr.var invName
  QntSpec.addRuns
    [ { name := testName
        steps := steps ++ [.expect finalCond] } ]

/-- Composable cross-seam invariant overlay mixin adding a joint invariant on top
    of an inherited on-disk `.qnt` module. -/
def addCrossSeamInvariantMixin (invName : String) (expr : QntExpr) : QntSpec.Mixin :=
  QntSpec.addInvariants [{ name := invName, expr := expr }]

/-- Build a zero-rewrite `.extension` `QntSpec` by stacking composable mixins directly
    over `QntSpec.inheritFromFile`. -/
def buildLoadedExtension
    (moduleName importPath baseModule : String)
    (baseVars : List String)
    (mixins : List QntSpec.Mixin) : QntSpec :=
  QntSpec.stack mixins (QntSpec.inheritFromFile moduleName importPath baseModule baseVars)

/-- Build a `LoadedExtensionEntry` + `QntArtifact` in one declarative call. -/
def mkLoadedExtensionEntry
    (relPath moduleName baseRelPath baseModule baseInvName : String)
    (baseVars : List String)
    (stepNegActions : List String)
    (sourceTag : String)
    (spec : QntSpec)
    (maxSteps : Nat := 16) : LoadedExtensionEntry :=
  { relPath := relPath
    moduleName := moduleName
    baseRelPath := baseRelPath
    baseModuleName := baseModule
    baseInvName := baseInvName
    baseVars := baseVars
    stepNegActions := stepNegActions
    maxSteps := maxSteps
    artifact :=
      { relPath := relPath
        header := s!"// Auto-generated via LeanPoo.Quint.Loader ({sourceTag})"
        positive := spec
        mutants := [] } }

/-! ## Kernel-Checked Soundness Theorems (0 `sorryAx`, 0 `native_decide`) -/

theorem addFaultAndRefutation_oraclePreserving
    (faultAct : QntAction) (invName : String) (setupSteps : List QntRunStep)
    (testName : String) (stepNegName? : Option String) (baseStepName : String) :
    QntSpec.OraclePreserving
      (addFaultAndRefutationMixin faultAct invName setupSteps testName stepNegName? baseStepName) := by
  intro self inherited
  simp [addFaultAndRefutationMixin, composeLoadedMixins, LeanPoo.Prototype.compose,
        LeanPoo.Prototype.identity, QntSpec.addActions, addExtensionHelpers, QntSpec.addRuns]

theorem addLifecycleRun_oraclePreserving
    (testName : String) (steps : List QntRunStep) (invName : String) (postCond? : Option QntExpr) :
    QntSpec.OraclePreserving (addLifecycleRunMixin testName steps invName postCond?) :=
  QntSpec.addRuns_oraclePreserving _

/-- Stacking oracle-preserving mixins over `QntSpec.inheritFromFile` leaves `vars`
    and `invariants` empty (zero shadow state or altered oracle). -/
theorem loadedExtension_preserves_oracle
    (moduleName importPath baseModule : String) (baseVars : List String)
    (mixins : List QntSpec.Mixin)
    (hAll : ∀ m ∈ mixins, QntSpec.OraclePreserving m) :
    let spec := buildLoadedExtension moduleName importPath baseModule baseVars mixins
    spec.vars = [] ∧ spec.invariants = [] :=
  QntSpec.stack_oraclePreserving mixins
    (QntSpec.inheritFromFile moduleName importPath baseModule baseVars) hAll

/-- Automatic framing soundness over disk-loaded base variables:
    any untouched `v ∈ baseVars` of an `.extension baseVars` spec is provably emitted
    as a frame condition (`v' = v`) in `act`. -/
theorem loadedExtension_autoframes_untouched_baseVar
    (spec : QntSpec) (baseVars : List String) (act : QntAction) (v : String)
    (hKind : spec.moduleKind = .extension baseVars)
    (hv : v ∈ baseVars)
    (hDisj : v ∉ act.updatedVars) :
    v ∈ spec.emittedFrameVars act := by
  unfold QntSpec.emittedFrameVars
  rw [hKind]
  rw [List.mem_filter]
  refine ⟨List.mem_append_left _ hv, ?_⟩
  cases hC : act.updatedVars.contains v with
  | false => rfl
  | true =>
      exact False.elim (hDisj (List.contains_iff_mem.mp hC))

/-- Composition of loaded extension mixins commutes with `QntSpec.dictionaryBridge`. -/
theorem loadedExtension_mixin_dictionary_commutes (m1 m2 : QntSpec.Mixin) :
    let bridge := QntSpec.dictionaryBridge
    bridge.toPrototype bridge bridge (compose m2 m1) =
      compose (bridge.toPrototype bridge bridge m2)
              (bridge.toPrototype bridge bridge m1) :=
  QntSpec.mixin_dictionary_commutes m1 m2

end Gambit.Common.QuintLoadedMixins
