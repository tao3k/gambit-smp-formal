import LeanPoo.Quint.Bridge
import LeanPoo.Quint.Loader
import CasCoherenceLockPrecedenceAudit
import CasGovernanceSkewSagaAudit
import CasIntegrityPhaseLeaseAudit
import CasChallengeMetaLinkerForceAudit
import CasChallengePchShadowPhaseAudit
import CasChallengeProjectionLinkerFfiGcAudit

/-!
  Zero-CLI In-Process FFI Quint Runner for Gerbil Multi-Agent CAS Audit Suites.

  Eliminates BOTH `quint` CLI spawns AND Lean/Quint duplication:
  1. **Single-Source-of-Truth In-Memory `LeanPoo.Quint.QntSpec` Execution**:
     Emits `CasCoherenceLockPrecedenceAudit.casCoherenceQntSpec` and its 6
     `QntSpec.deriveMutant` red-team mutants directly into `LeanPoo.Quint.Bridge`
     via `sess.auditAndSimulateSpec` — ZERO duplicate `.qnt` files on disk!
  2. **Direct AST/IR Loading of Existing `.qnt` Specs via `LeanPoo.Quint.Loader`
     + `LeanPoo.Quint.Bridge`**:
     Scans and loads existing legacy `gerbil/multi-agent-cas/quint/*.qnt` modules
     straight through the persistent FFI bridge (`bun` + native Rust
     `quint_evaluator`), extracting official Quint IR (`QntIrDocument`) and
     verifying both positive safety invariants and all red-team mutants with
     ZERO `quint` CLI invocations.
-/

open LeanPoo.Quint
open LeanPoo.Quint.Ir
open LeanPoo.Quint.Bridge
open GerbilCasFormal.CasCoherenceLockPrecedenceAudit
open GerbilCasFormal.CasGovernanceSkewSagaAudit
open GerbilCasFormal.CasIntegrityPhaseLeaseAudit
open GerbilCasFormal.CasChallengeMetaLinkerForceAudit
open GerbilCasFormal.CasChallengePchShadowPhaseAudit
open GerbilCasFormal.CasChallengeProjectionLinkerFfiGcAudit

private def runPositiveSpec (sess : QuintBridgeSession) (backend : BridgeSimBackend)
    (spec : QntSpec) (maxSamples maxSteps : Nat) : IO Unit := do
  match ← sess.auditAndSimulateSpec spec
      (policy := {}) (invariant := "invAll")
      (maxSamples := maxSamples) (maxSteps := maxSteps)
      (backend := backend) with
  | .error e =>
      throw (IO.userError s!"[ZERO-CLI-SPEC-FAIL] {spec.moduleName}: {e}")
  | .ok rep =>
      if rep.simStatus != "ok" then
        throw (IO.userError s!"[ZERO-CLI-SPEC-VIOLATION] {spec.moduleName}: status={rep.simStatus}")
      IO.println s!"[ZERO-CLI-SPEC-OK] {spec.moduleName} backend={backend.asString} samples={rep.samples} steps={maxSteps} vars={rep.features.varCount} actions={rep.features.actionCount} elapsedMs={rep.elapsedMs}"

private def runMutantSpec (sess : QuintBridgeSession) (backend : BridgeSimBackend)
    (spec : QntSpec) : IO Unit := do
  match ← sess.auditAndSimulateSpec spec
      (policy := {}) (invariant := "invAll")
      (maxSamples := 2000) (maxSteps := 20)
      (backend := backend) with
  | .error e =>
      throw (IO.userError s!"[ZERO-CLI-SPEC-MUTANT-ERR] {spec.moduleName}: {e}")
  | .ok rep =>
      if rep.simStatus != "violation" then
        throw (IO.userError s!"[ZERO-CLI-SPEC-MUTANT-ESCAPED] {spec.moduleName}: status={rep.simStatus}")
      IO.println s!"[ZERO-CLI-SPEC-MUTANT-CAUGHT] {spec.moduleName} samples={rep.samples} diffs={rep.stepDiffs.length} elapsedMs={rep.elapsedMs}"

private def runPositiveFile (sess : QuintBridgeSession) (backend : BridgeSimBackend)
    (path : System.FilePath) (modName invName : String)
    (maxSamples maxSteps : Nat) : IO Unit := do
  -- Parse module structure via `LeanPoo.Quint.Loader` before FFI IR extraction
  let src ← IO.FS.readFile path
  let analysis := scanQuintSource path.toString src
  unless analysis.modules.any (fun m => m.name == modName) do
    throw (IO.userError s!"[ZERO-CLI-LOADER-MISS] module '{modName}' not found in {path}")
  match ← sess.auditAndSimulateFile path modName
      (policy := {}) (init := "init") (step := "step") (invariant := invName)
      (maxSamples := maxSamples) (maxSteps := maxSteps) (seed := 42)
      (backend := backend) with
  | .error e =>
      throw (IO.userError s!"[ZERO-CLI-FAIL] {modName}: {e}")
  | .ok rep =>
      if rep.simStatus != "ok" then
        throw (IO.userError s!"[ZERO-CLI-VIOLATION] {modName}: status={rep.simStatus}")
      IO.println s!"[ZERO-CLI-OK] {modName} backend={backend.asString} samples={rep.samples} steps={maxSteps} vars={rep.features.varCount} actions={rep.features.actionCount} elapsedMs={rep.elapsedMs}"

private def runMutantFile (sess : QuintBridgeSession) (backend : BridgeSimBackend)
    (path : System.FilePath) (modName stepName invName : String) : IO Unit := do
  match ← sess.auditAndSimulateFile path modName
      (policy := {}) (init := "init") (step := stepName) (invariant := invName)
      (maxSamples := 2000) (maxSteps := 20) (seed := 42)
      (backend := backend) with
  | .error e =>
      throw (IO.userError s!"[ZERO-CLI-MUTANT-ERR] {modName}.{stepName}: {e}")
  | .ok rep =>
      if rep.simStatus != "violation" then
        throw (IO.userError s!"[ZERO-CLI-MUTANT-ESCAPED] {modName}.{stepName}: status={rep.simStatus}")
      IO.println s!"[ZERO-CLI-MUTANT-CAUGHT] {modName}.{stepName} samples={rep.samples} diffs={rep.stepDiffs.length} elapsedMs={rep.elapsedMs}"

def main (args : List String) : IO Unit := do
  let maxSamples := (args.head?.bind String.toNat?).getD 250000
  let maxSteps := ((args.drop 1).head?.bind String.toNat?).getD 40
  let r12Path := System.FilePath.mk "gerbil/multi-agent-cas/quint/cas_business_logic_audit.qnt"
  let r13Path := System.FilePath.mk "gerbil/multi-agent-cas/quint/cas_phase_quota_context_audit.qnt"
  let res ← QuintBridgeSession.withSession {} fun sess => do
    let cap ← match ← sess.probeCapabilities with
      | .ok c => pure c
      | .error e => throw (IO.userError s!"probeCapabilities failed: {e}")
    let posBackend := if cap.rustEvaluatorAvailable then BridgeSimBackend.rust else .ts
    let mutBackend := BridgeSimBackend.ts
    IO.println s!"[ZERO-CLI-BRIDGE] runtime={cap.runtime} rust={cap.rustEvaluatorAvailable} rustVer={cap.rustEvaluatorVersion}"
    -- 1. Single-source-of-truth in-memory Lean `QntSpec`s + `deriveMutant`s (ZERO `.qnt` files!)
    runPositiveSpec sess posBackend casCoherenceQntSpec maxSamples maxSteps
    for mSpec in casCoherenceQntMutants do
      runMutantSpec sess mutBackend mSpec
    runPositiveSpec sess posBackend casGovernanceQntSpec maxSamples maxSteps
    for mSpec in casGovernanceQntMutants do
      runMutantSpec sess mutBackend mSpec
    runPositiveSpec sess posBackend casIntegrityPhaseQntSpec maxSamples maxSteps
    for mSpec in casIntegrityPhaseQntMutants do
      runMutantSpec sess mutBackend mSpec
    runPositiveSpec sess posBackend casMetaLinkerForceQntSpec maxSamples maxSteps
    for mSpec in casMetaLinkerForceQntMutants do
      runMutantSpec sess mutBackend mSpec
    runPositiveSpec sess posBackend casPchShadowPhaseQntSpec maxSamples maxSteps
    for mSpec in casPchShadowPhaseQntMutants do
      runMutantSpec sess mutBackend mSpec
    runPositiveSpec sess posBackend casProjectionLinkerFfiGcQntSpec maxSamples maxSteps
    for mSpec in casProjectionLinkerFfiGcQntMutants do
      runMutantSpec sess mutBackend mSpec
    -- 2. Legacy `.qnt` specs loaded via `LeanPoo.Quint.Loader` + Zero-CLI FFI bridge (0 CLI spawns!)
    runPositiveFile sess posBackend r12Path "cas_business_logic_audit" "inv_AllSafe" maxSamples maxSteps
    runPositiveFile sess posBackend r13Path "cas_phase_quota_context_audit" "inv_AllSafe" maxSamples maxSteps
    let r12Mutants :=
      [ "stepNegNadirClockPoison",
        "stepNegUnversionedL2ClobbersActive",
        "stepNegTornPublishUnchecked",
        "stepNegUnverifiedFfiDepsRead",
        "stepNegDeadShardTmpLeaked" ]
    for m in r12Mutants do
      runMutantFile sess mutBackend r12Path "cas_business_logic_audit" m "inv_AllSafe"
    let r13Mutants :=
      [ "stepNegForSyntaxIgnoresRuntimeO1",
        "stepNegTenuredInlineUnboundedLeak",
        "stepNegLayer2ExpandTornOrNhPublish",
        "stepNegModDepsContextConfusion",
        "stepNegSymlinkExtraInputSkipped",
        "stepNegShardIgnoresEpochBump" ]
    for m in r13Mutants do
      runMutantFile sess mutBackend r13Path "cas_phase_quota_context_audit" m "inv_AllSafe"
    let totalMutants := casCoherenceQntMutants.length + casGovernanceQntMutants.length + casIntegrityPhaseQntMutants.length + casMetaLinkerForceQntMutants.length + casPchShadowPhaseQntMutants.length + casProjectionLinkerFfiGcQntMutants.length + r12Mutants.length + r13Mutants.length
    IO.println s!"[ZERO-CLI-DONE] in_memory_specs=6 legacy_files=2 total_mutants_caught={totalMutants}"
  match res with
  | .ok () => pure ()
  | .error e => throw (IO.userError s!"QuintBridgeSession failed: {e}")
