import LeanPoo.Quint.Loader
import LeanPoo.Quint.Emit

/-!
  Thin Loaded-Quint Extension Adapter (`Gambit.Common.QuintLoadedMixins`).

  Delegates directly to upstream `LeanPoo.Quint` first-class `.extension` POO
  combinators (`QntSpec.composeMixins`, `QntSpec.addHelpers`,
  `QntSpec.addFaultRefutation`, `QntSpec.addLifecycleRun`) and bidirectional
  disk parity verification (`LeanPoo.Quint.ExtensionParitySpec` /
  `LeanPoo.Quint.checkExtensionDiskParityIO`).
-/

namespace Gambit.Common.QuintLoadedMixins

open LeanPoo.Prototype
open LeanPoo.Quint

/-- Metadata binding a zero-rewrite `.extension` artifact to its on-disk base `.qnt`
    contract for fail-closed bidirectional disk parity (`LeanPoo.Quint.checkExtensionDiskParityIO`). -/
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

/-- Project a `LoadedExtensionEntry` into upstream `LeanPoo.Quint.ExtensionParitySpec`. -/
def LoadedExtensionEntry.toParitySpec (e : LoadedExtensionEntry) : ExtensionParitySpec :=
  { relPath := e.relPath
    moduleName := e.moduleName
    baseRelPath := e.baseRelPath
    baseModuleName := e.baseModuleName
    baseInvName := e.baseInvName
    baseVars := e.baseVars
    stepNegActions := e.stepNegActions }

/-- Alias for upstream `QntSpec.composeMixins`. -/
abbrev composeLoadedMixins := QntSpec.composeMixins

/-- Alias for upstream `QntSpec.addHelpers`. -/
abbrev addExtensionHelpers := QntSpec.addHelpers

/-- Delegate directly to upstream `QntSpec.addFaultRefutation`. -/
@[instance_reducible] def addFaultAndRefutationMixin
    (faultAct : QntAction) (invName : String) (setupSteps : List QntRunStep)
    (testName : String) (stepNegName? : Option String := none)
    (baseStepName : String := "step") : QntSpec.Mixin :=
  QntSpec.addFaultRefutation faultAct invName setupSteps testName stepNegName? baseStepName

/-- Delegate directly to upstream `QntSpec.addLifecycleRun`. -/
@[instance_reducible] def addLifecycleRunMixin
    (testName : String) (steps : List QntRunStep) (invName : String)
    (postCond? : Option QntExpr := none) : QntSpec.Mixin :=
  QntSpec.addLifecycleRun testName steps invName postCond?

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

/-! ## Kernel-Checked Soundness Theorems (delegating to upstream `LeanPoo.Quint`) -/

theorem addExtensionHelpers_oraclePreserving (hs : List String) :
    QntSpec.OraclePreserving (addExtensionHelpers hs) :=
  QntSpec.addHelpers_oraclePreserving hs

theorem addFaultAndRefutation_oraclePreserving
    (faultAct : QntAction) (invName : String) (setupSteps : List QntRunStep)
    (testName : String) (stepNegName? : Option String) (baseStepName : String) :
    QntSpec.OraclePreserving
      (addFaultAndRefutationMixin faultAct invName setupSteps testName stepNegName? baseStepName) :=
  QntSpec.addFaultRefutation_oraclePreserving
    faultAct invName setupSteps testName stepNegName? baseStepName

theorem addLifecycleRun_oraclePreserving
    (testName : String) (steps : List QntRunStep) (invName : String) (postCond? : Option QntExpr) :
    QntSpec.OraclePreserving (addLifecycleRunMixin testName steps invName postCond?) :=
  QntSpec.addLifecycleRun_oraclePreserving testName steps invName postCond?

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

/-- Automatic framing soundness over disk-loaded base variables via upstream theorem. -/
theorem loadedExtension_autoframes_untouched_baseVar
    (spec : QntSpec) (baseVars : List String) (act : QntAction) (v : String)
    (hKind : spec.moduleKind = .extension baseVars)
    (hv : v ∈ baseVars)
    (hDisj : v ∉ act.updatedVars) :
    v ∈ spec.emittedFrameVars act :=
  QntSpec.emittedFrameVars_extension_covers_baseVars spec baseVars act v hKind hv hDisj

/-- Composition of loaded extension mixins commutes with `QntSpec.dictionaryBridge`. -/
theorem loadedExtension_mixin_dictionary_commutes (m1 m2 : QntSpec.Mixin) :
    let bridge := QntSpec.dictionaryBridge
    bridge.toPrototype bridge bridge (compose m2 m1) =
      compose (bridge.toPrototype bridge bridge m2)
              (bridge.toPrototype bridge bridge m1) :=
  QntSpec.mixin_dictionary_commutes m1 m2

end Gambit.Common.QuintLoadedMixins
