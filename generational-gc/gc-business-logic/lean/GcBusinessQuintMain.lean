import GcBusinessQuintSpecs
import LeanPoo.Quint.Bridge

/-!
  CLI Driver for GC Business-Logic Single-Source Quint Emission, Live Quint IR
  Static Effect Auditing & Zero-CLI FFI Simulation (`gambit-gc-business-quint`).

  Commands:
  - `--emit [rootDir]`: emit byte-deterministic `gc_business_logic_contracts.qnt`
    directly from `GcBusinessQuintSpecs.gcBusinessQntArtifact`.
  - `--check [rootDir]`: assert on-disk `.qnt` matches Lean POO prototype.
  - `--audit-ir <qntFile> [moduleName]`: invoke live `quint typecheck --out`
    via `LeanPoo.Quint.Ir.loadQuintIrIO`, run `extractIrFeatures` +
    `recommendProfileForIr` + `auditIrModule`, and print JSON summary.
  - `--verify-zero-cli [maxSamples] [maxSteps]`: run positive `QntSpec` and all
    5 oracle-preserving real-bug mutants directly in-memory through
    `LeanPoo.Quint.Bridge` (persistent `bun` + native Rust `quint_evaluator`
    FFI session, ZERO `quint` CLI spawns).
-/

open LeanPoo.Quint
open LeanPoo.Quint.Ir
open LeanPoo.Quint.Bridge
open LeanPoo.Business
open Gambit.GenerationalGc.GcBusinessQuintSpecs

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--audit-ir", qntFile] =>
      runAudit qntFile "gc_business_logic_contracts"
  | ["--audit-ir", qntFile, modName] =>
      runAudit qntFile modName
  | "--verify-zero-cli" :: rest =>
      let maxSamples := (rest.head?.bind String.toNat?).getD 20000
      let maxSteps := ((rest.drop 1).head?.bind String.toNat?).getD 30
      runZeroCli maxSamples maxSteps
  | _ =>
      LeanPoo.Quint.runCli [gcBusinessQntArtifact, nativeBackendQntArtifact, gchtChallengeQntArtifact] args
where
  runZeroCliSuite (sess : QuintBridgeSession) (posBackend mutBackend : BridgeSimBackend)
      (posSpec : QntSpec) (mutants : List QntSpec) (maxSamples maxSteps : Nat) : IO Unit := do
    match ← sess.auditAndSimulateSpec posSpec
        (policy := {}) (invariant := "invAll")
        (maxSamples := maxSamples) (maxSteps := maxSteps)
        (backend := posBackend) with
    | .error e =>
        throw (IO.userError s!"[ZERO-CLI-GC-FAIL] {posSpec.moduleName}: {e}")
    | .ok rep =>
        if rep.simStatus != "ok" then
          throw (IO.userError s!"[ZERO-CLI-GC-VIOLATION] {posSpec.moduleName}: status={rep.simStatus}")
        IO.println s!"[ZERO-CLI-GC-OK] {posSpec.moduleName} backend={posBackend.asString} samples={rep.samples} steps={maxSteps} vars={rep.features.varCount} actions={rep.features.actionCount} elapsedMs={rep.elapsedMs}"
    for mSpec in mutants do
      match ← sess.auditAndSimulateSpec mSpec
          (policy := {}) (invariant := "invAll")
          (maxSamples := 2000) (maxSteps := 20)
          (backend := mutBackend) with
      | .error e =>
          throw (IO.userError s!"[ZERO-CLI-GC-MUTANT-ERR] {mSpec.moduleName}: {e}")
      | .ok rep =>
          if rep.simStatus != "violation" then
            throw (IO.userError s!"[ZERO-CLI-GC-MUTANT-ESCAPED] {mSpec.moduleName}: status={rep.simStatus}")
          IO.println s!"[ZERO-CLI-GC-MUTANT-CAUGHT] {mSpec.moduleName} samples={rep.samples} diffs={rep.stepDiffs.length} elapsedMs={rep.elapsedMs}"

  runZeroCli (maxSamples maxSteps : Nat) : IO UInt32 := do
    let res ← QuintBridgeSession.withSession {} fun sess => do
      let cap ← match ← sess.probeCapabilities with
        | .ok c => pure c
        | .error e => throw (IO.userError s!"probeCapabilities failed: {e}")
      let posBackend := if cap.rustEvaluatorAvailable then BridgeSimBackend.rust else .ts
      let mutBackend := BridgeSimBackend.ts
      IO.println s!"[ZERO-CLI-GC-BRIDGE] runtime={cap.runtime} rust={cap.rustEvaluatorAvailable} rustVer={cap.rustEvaluatorVersion}"
      runZeroCliSuite sess posBackend mutBackend gcBusinessLogicPositiveSpec gcBusinessAllMutants maxSamples maxSteps
      runZeroCliSuite sess posBackend mutBackend nativeBackendPositiveSpec nativeBackendAllMutants maxSamples maxSteps
      runZeroCliSuite sess posBackend mutBackend gchtChallengePositiveSpec gchtChallengeAllMutants maxSamples maxSteps
    match res with
    | .ok () =>
        IO.println "[ZERO-CLI-GC-PASS] 3 positive specs + 15/15 real-bug mutants verified in-process via LeanPoo.Quint.Bridge."
        return 0
    | .error e =>
        IO.eprintln s!"[ZERO-CLI-GC-ERR] {e}"
        return 1

  runAudit (qntFile modName : String) : IO UInt32 := do
    match ← loadQuintIrIO ⟨qntFile⟩ with
    | .error err =>
        IO.eprintln s!"IR_LOAD_ERROR: {err}"
        return 1
    | .ok doc =>
        match doc.modules.find? (fun m => m.name == modName) with
        | none =>
            IO.eprintln s!"IR_MODULE_NOT_FOUND: {modName}"
            return 1
        | some m =>
            let feat := extractIrFeatures m
            let prof := recommendProfileForIr feat
            let pol : IrAuditPolicy :=
              { sensitiveGuards :=
                  [ ("eden_secs", ["cap_secs"])
                  , ("surv_secs", ["cap_secs"])
                  , ("global_escaped_arena", ["zero_gc_active"]) ]
                boundaryRules := []
                requireInvariantCoverage := true }
            let findings := auditIrModule pol m
            let out := Lean.Json.mkObj
              [ ("stage", .str doc.stage)
              , ("module", .str m.name)
              , ("features", Lean.toJson feat)
              , ("recommendedProfile", .str prof)
              , ("findingCount", Lean.toJson findings.length)
              , ("findings", Lean.toJson findings) ]
            IO.println out.compress
            return (if findings.isEmpty then 0 else 2)
