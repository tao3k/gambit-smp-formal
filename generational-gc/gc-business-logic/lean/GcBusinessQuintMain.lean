import GcBusinessQuintSpecs
import InlinerSubtypesetNurseryChallenge
import GcStillSizingAndEscalationChallenge
import LeanPoo.Quint.Bridge
import LeanPoo.Challenge.JsonSchedule

/-!
  CLI Driver for GC Business-Logic Single-Source Quint Emission, Live Quint IR
  Static Effect Auditing, Zero-CLI FFI Simulation & Live `LeanPoo.Challenge`
  Multi-Prototype Audit (`gambit-gc-business-quint`).

  Commands:
  - `--emit [rootDir]`: emit all 4 byte-deterministic `.qnt` files directly
    from `GcBusinessQuintSpecs`.
  - `--check [rootDir]`: assert all 4 on-disk `.qnt` files match Lean POO prototypes.
  - `--audit-ir <qntFile> [moduleName]`: invoke live `quint typecheck --out`
    via `LeanPoo.Quint.Ir.loadQuintIrIO` and print JSON summary.
  - `--verify-zero-cli [maxSamples] [maxSteps]`: run all 4 positive `QntSpec`s
    and all 20 oracle-preserving real-bug mutants in-memory through
    `LeanPoo.Quint.Bridge` (persistent `bun` + native Rust `quint_evaluator`
    FFI session, ZERO `quint` CLI spawns).
  - `--challenge-audit <gambitRoot> [maxSamples] [maxSteps]`: run the live
    `LeanPoo.Challenge` 8-stage audit pipeline (`applyJsonConfig defaultPipeline
    (gambitLiveAuditConfigJson maxSamples) gambitChallengeRegistry`) with
    `requireLiveQuintReceipt = true`, live Zero-CLI Rust FFI
    `QuintExecutionReceipt.ofBridgeAudit`, and live disk-loaded
    `HostGuardProbe.ofFileIO` bindings against `<gambitRoot>`.
-/

open Lean (Json)
open LeanPoo.Quint
open LeanPoo.Quint.Ir
open LeanPoo.Quint.Bridge
open LeanPoo.Business
open LeanPoo.Challenge
open Gambit.GenerationalGc.GcBusinessQuintSpecs
open Gambit.GenerationalGc.InlinerSubtypesetNurseryChallenge
open Gambit.GenerationalGc.GcStillSizingAndEscalationChallenge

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
  | ["--capabilities"] => do
      IO.println (capabilitiesJson defaultPipeline gambitChallengeRegistry builtinHydrators).pretty
      return 0
  | ["--schedule-json", gambitRoot, overlayPath] =>
      runScheduleJson ⟨gambitRoot⟩ ⟨overlayPath⟩
  | "--challenge-audit" :: gambitRoot :: rest =>
      let maxSamples := (rest.head?.bind String.toNat?).getD 20000
      let maxSteps := ((rest.drop 1).head?.bind String.toNat?).getD 30
      runChallengeAudit ⟨gambitRoot⟩ maxSamples maxSteps
  | _ =>
      LeanPoo.Quint.runCli
        [ gcBusinessQntArtifact
        , nativeBackendQntArtifact
        , gchtChallengeQntArtifact
        , inlinerSubtypesetNurseryQntArtifact
        , gcStillChallengeQntArtifact ]
        args
where
  runZeroCliSuite (sess : QuintBridgeSession) (posBackend mutBackend : BridgeSimBackend)
      (posSpec : QntSpec) (mutants : List QntSpec) (maxSamples maxSteps : Nat) :
      IO QuintExecutionReceipt := do
    let posRep ← match ← sess.auditAndSimulateSpec posSpec
        (policy := {}) (invariant := "invAll")
        (maxSamples := maxSamples) (maxSteps := maxSteps)
        (backend := posBackend) with
      | .error e =>
          throw (IO.userError s!"[ZERO-CLI-GC-FAIL] {posSpec.moduleName}: {e}")
      | .ok rep =>
          if rep.simStatus != "ok" then
            throw (IO.userError s!"[ZERO-CLI-GC-VIOLATION] {posSpec.moduleName}: status={rep.simStatus}")
          IO.println s!"[ZERO-CLI-GC-OK] {posSpec.moduleName} backend={posBackend.asString} samples={rep.samples} steps={maxSteps} vars={rep.features.varCount} actions={rep.features.actionCount} elapsedMs={rep.elapsedMs}"
          pure rep
    let mut killed : Nat := 0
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
          killed := killed + 1
          IO.println s!"[ZERO-CLI-GC-MUTANT-CAUGHT] {mSpec.moduleName} samples={rep.samples} diffs={rep.stepDiffs.length} elapsedMs={rep.elapsedMs}"
    pure (QuintExecutionReceipt.ofBridgeAudit posRep
            (backend := posBackend.asString)
            (stepsPerSample := maxSteps)
            (mutantsTotal := mutants.length)
            (mutantsKilled := killed))

  runZeroCli (maxSamples maxSteps : Nat) : IO UInt32 := do
    let res ← QuintBridgeSession.withSession {} fun sess => do
      let cap ← match ← sess.probeCapabilities with
        | .ok c => pure c
        | .error e => throw (IO.userError s!"probeCapabilities failed: {e}")
      let posBackend := if cap.rustEvaluatorAvailable then BridgeSimBackend.rust else .ts
      let mutBackend := BridgeSimBackend.ts
      IO.println s!"[ZERO-CLI-GC-BRIDGE] runtime={cap.runtime} rust={cap.rustEvaluatorAvailable} rustVer={cap.rustEvaluatorVersion}"
      let _ ← runZeroCliSuite sess posBackend mutBackend gcBusinessLogicPositiveSpec gcBusinessAllMutants maxSamples maxSteps
      let _ ← runZeroCliSuite sess posBackend mutBackend nativeBackendPositiveSpec nativeBackendAllMutants maxSamples maxSteps
      let _ ← runZeroCliSuite sess posBackend mutBackend gchtChallengePositiveSpec gchtChallengeAllMutants maxSamples maxSteps
      let _ ← runZeroCliSuite sess posBackend mutBackend inlinerSubtypesetNurseryPositiveSpec inlinerSubtypesetNurseryAllMutants maxSamples maxSteps
      let _ ← runZeroCliSuite sess posBackend mutBackend gcStillChallengePositiveSpec gcStillChallengeAllMutants maxSamples maxSteps
    match res with
    | .ok () =>
        IO.println "[ZERO-CLI-GC-PASS] 5 positive specs + 24/24 real-bug mutants verified in-process via LeanPoo.Quint.Bridge."
        return 0
    | .error e =>
        IO.eprintln s!"[ZERO-CLI-GC-ERR] {e}"
        return 1

  runChallengeAudit (gambitRoot : System.FilePath) (maxSamples maxSteps : Nat) : IO UInt32 := do
    -- 1. Load live Gambit host source guards from disk via `HostGuardProbe.ofFileIO`.
    let mut loadedGuards : List HostGuardProbe := []
    for (label, relPath, spec) in gambitRuntimeHostGuardSpecs do
      let fullPath := gambitRoot / relPath
      match ← HostGuardProbe.ofFileIO label spec fullPath with
      | .error e =>
          IO.eprintln s!"[CHALLENGE-HOST-GUARD-IO-ERR] {e}"
          return 1
      | .ok probe =>
          loadedGuards := loadedGuards ++ [probe]
    IO.println s!"[CHALLENGE-HOST-GUARDS] loaded={loadedGuards.length} root={gambitRoot}"

    -- 2. Execute live Zero-CLI Rust FFI Quint suite to obtain a real `QuintExecutionReceipt`.
    let receiptRes ← QuintBridgeSession.withSession {} fun sess => do
      let cap ← match ← sess.probeCapabilities with
        | .ok c => pure c
        | .error e => throw (IO.userError s!"probeCapabilities failed: {e}")
      let posBackend := if cap.rustEvaluatorAvailable then BridgeSimBackend.rust else .ts
      let mutBackend := BridgeSimBackend.ts
      IO.println s!"[CHALLENGE-QUINT-BRIDGE] runtime={cap.runtime} rust={cap.rustEvaluatorAvailable} rustVer={cap.rustEvaluatorVersion}"
      let _ ← runZeroCliSuite sess posBackend mutBackend gcBusinessLogicPositiveSpec gcBusinessAllMutants maxSamples maxSteps
      let _ ← runZeroCliSuite sess posBackend mutBackend nativeBackendPositiveSpec nativeBackendAllMutants maxSamples maxSteps
      let _ ← runZeroCliSuite sess posBackend mutBackend gchtChallengePositiveSpec gchtChallengeAllMutants maxSamples maxSteps
      runZeroCliSuite sess posBackend mutBackend inlinerSubtypesetNurseryPositiveSpec inlinerSubtypesetNurseryAllMutants maxSamples maxSteps
    let liveReceipt ← match receiptRes with
      | .ok rec => pure rec
      | .error e =>
          IO.eprintln s!"[CHALLENGE-QUINT-ERR] {e}"
          return 1

    -- 3. Verify C4 `$sealed` rejection on malicious bypass config.
    if (applyJsonConfig defaultPipeline gambitMaliciousBypassJson gambitChallengeRegistry).isOk then
      IO.eprintln "[CHALLENGE-SEALED-BYPASS-FAIL] malicious JSON unexpectedly accepted!"
      return 1

    -- 4. Verify live anti-translator refutation of the unhardened target.
    let unhardenedRep := defaultPipeline.run unhardenedGambitRuntimeTarget
    if unhardenedRep.overallPassed then
      IO.eprintln "[CHALLENGE-ANTI-TRANSLATOR-FAIL] unhardened target unexpectedly passed!"
      return 1
    IO.println s!"[CHALLENGE-UNHARDENED-REFUTED] overallPassed={unhardenedRep.overallPassed} stages={unhardenedRep.results.length}"

    -- 1B. Load live disk `SurfaceCoverageProbe`s closing omitted-sibling blindspots.
    let mut loadedSurface : List SurfaceCoverageProbe := []
    for (lbl, relPath, mustContain, excl, modeled, extPfx, keepPfx) in gambitSurfaceProbeSpecs do
      match ← SurfaceCoverageProbe.ofFileIO lbl (gambitRoot / relPath) mustContain modeled excl extPfx "(),;[]{}:=\"' " keepPfx with
      | .error e =>
          IO.eprintln s!"[CHALLENGE-SURFACE-LOAD-ERR] {e}"
          return 1
      | .ok sp =>
          loadedSurface := loadedSurface ++ [sp]

    -- 1C. Load live disk `CrossTableProbe` comparing prim-table-ext.scm vs jump-inliners.scm.
    let loadedCrossTable ← match ← CrossTableProbe.ofFilesIO
        "prim-table-vs-jump-inliners-side-effects"
        (gambitRoot / "gsc/_prims/prim-table-ext.scm")
        (gambitRoot / "gsc/_t-c-2/jump-inliners.scm")
        inlinerCrossTableKeys
        inlinerCrossTableLeftClassifiers
        inlinerCrossTableRightClassifiers
        inlinerCrossTableAllowedPairs
        0 0 true with
      | .error e =>
          IO.eprintln s!"[CHALLENGE-CROSSTABLE-LOAD-ERR] {e}"
          return 1
      | .ok ct => pure [ct]

    -- 5. Compose and run the live 10-stage `LeanPoo.Challenge` pipeline via open
    --    multi-layer JSON prototype scheduling (`runJsonPrototypeChain`) with
    --    `requireLiveQuintReceipt = true` and `minQuintSamples = maxSamples`.
    let liveTarget :=
      buildLiveGambitChallengeTarget
        inlinerSubtypesetNurseryPositiveSpec
        (some liveReceipt)
        loadedGuards
        loadedSurface
        loadedCrossTable
    let liveRep ← match runJsonPrototypeChain defaultPipeline liveTarget
        [gambitLiveAuditConfigJson maxSamples]
        gambitChallengeRegistry builtinHydrators with
      | .error e =>
          IO.eprintln s!"[CHALLENGE-CONFIG-ERR] {e}"
          return 1
      | .ok rep => pure rep
    for r in liveRep.results do
      IO.println s!"[CHALLENGE-STAGE] name={r.name} category={r.category} sealed={r.sealed} passed={r.verdict.isPassed} verdict={(Lean.toJson r.verdict).compress}"
    if !liveRep.overallPassed then
      IO.eprintln "[CHALLENGE-AUDIT-FAIL] live LeanPoo.Challenge pipeline rejected target!"
      return 1
    IO.println s!"[CHALLENGE-AUDIT-PASS] pipeline={liveRep.pipelineName} stages={liveRep.results.length} overallPassed={liveRep.overallPassed} liveQuintSamples={liveReceipt.samplesExecuted} liveQuintMutants={liveReceipt.mutantsKilled}/{liveReceipt.mutantsTotal} hostGuards={loadedGuards.length} surfaceProbes={loadedSurface.length} crossTableProbes={loadedCrossTable.length} matrixProbes={liveTarget.matrixProbes.length}"
    return 0

  runScheduleJson (gambitRoot overlayPath : System.FilePath) : IO UInt32 := do
    let text ← IO.FS.readFile overlayPath
    let ovJson ← match Json.parse text with
      | .error err =>
          IO.eprintln s!"[SCHEDULE-JSON-PARSE-ERR] {err}"
          return 1
      | .ok j => pure j
    let baseTarget :=
      buildLiveGambitChallengeTarget inlinerSubtypesetNurseryPositiveSpec none []
    match ← runJsonPrototypeChainIO defaultPipeline baseTarget [ovJson]
        (some gambitRoot) gambitChallengeRegistry builtinHydrators with
    | .error err =>
        IO.eprintln s!"[SCHEDULE-JSON-REJECTED] {err}"
        return 1
    | .ok rep =>
        IO.println (Lean.toJson rep).pretty
        return (if rep.overallPassed then 0 else 2)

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
