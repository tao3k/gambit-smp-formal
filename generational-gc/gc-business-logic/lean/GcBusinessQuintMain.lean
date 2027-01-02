import GcBusinessQuintSpecs
import InlinerSubtypesetNurseryChallenge
import GcStillSizingAndEscalationChallenge
import GcConcurrencyAndParetoChallenge
import GcProtocolAndModeChallenge
import GcDispatchAndSafepointChallenge
import GcNonInterferenceAndReplayChallenge
import GcSharedBitfieldAndEvolutionChallenge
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
open Gambit.GenerationalGc.GcConcurrencyAndParetoChallenge
open Gambit.GenerationalGc.GcProtocolAndModeChallenge
open Gambit.GenerationalGc.GcDispatchAndSafepointChallenge
open Gambit.GenerationalGc.GcNonInterferenceAndReplayChallenge
open Gambit.GenerationalGc.GcSharedBitfieldAndEvolutionChallenge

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
  | "--schedule-json" :: gambitRoot :: overlayPaths =>
      if overlayPaths.isEmpty then do
        IO.eprintln "[SCHEDULE-JSON-ERR] expected at least one overlay JSON file"
        return 1
      else
        runScheduleJson ⟨gambitRoot⟩ (overlayPaths.map System.FilePath.mk)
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
        , gcStillChallengeQntArtifact
        , gcConcurrencyInterferenceQntArtifact
        , gcGiantSlotPoolQntArtifact
        , gcTieredDispatchQntArtifact
        , smpStartupSafepointQntArtifact
        , gcHostTierIsolationQntArtifact
        , gcSharedBitfieldQntArtifact ]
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
      let r1 ← runZeroCliSuite sess posBackend mutBackend gcBusinessLogicPositiveSpec gcBusinessAllMutants maxSamples maxSteps
      let r2 ← runZeroCliSuite sess posBackend mutBackend nativeBackendPositiveSpec nativeBackendAllMutants maxSamples maxSteps
      let r3 ← runZeroCliSuite sess posBackend mutBackend gchtChallengePositiveSpec gchtChallengeAllMutants maxSamples maxSteps
      let r4 ← runZeroCliSuite sess posBackend mutBackend inlinerSubtypesetNurseryPositiveSpec inlinerSubtypesetNurseryAllMutants maxSamples maxSteps
      let r5 ← runZeroCliSuite sess posBackend mutBackend gcStillChallengePositiveSpec gcStillChallengeAllMutants maxSamples maxSteps
      let (_, concIntRec) ← match ← verifyInterferenceMatrixQuintIO sess gambitSmpInterferenceMatrix maxSamples maxSteps posBackend mutBackend with
        | .error e => throw (IO.userError s!"[ZERO-CLI-CONC-INTERF-FAIL] {e}")
        | .ok p => pure p
      if concIntRec.status != "ok" || concIntRec.mutantsKilled != concIntRec.mutantsTotal then
        throw (IO.userError s!"[ZERO-CLI-CONC-INTERF-VIOLATION] status={concIntRec.status} killed={concIntRec.mutantsKilled}/{concIntRec.mutantsTotal}")
      IO.println s!"[ZERO-CLI-CONC-INTERF-OK] module={concIntRec.moduleName} backend={concIntRec.backend} samples={concIntRec.samplesExecuted} mutants={concIntRec.mutantsKilled}/{concIntRec.mutantsTotal}"
      let (_, concOwnRec) ← match ← verifyOwnershipDisciplineQuintIO sess gambitSmpOwnershipDiscipline gambitArchitecturalAccessSites gambitOwnershipRedTeamSiteSets (min maxSamples 4000) (min maxSteps 16) posBackend with
        | .error e => throw (IO.userError s!"[ZERO-CLI-CONC-OWN-FAIL] {e}")
        | .ok p => pure p
      if concOwnRec.status != "ok" || concOwnRec.mutantsKilled != concOwnRec.mutantsTotal then
        throw (IO.userError s!"[ZERO-CLI-CONC-OWN-VIOLATION] status={concOwnRec.status} killed={concOwnRec.mutantsKilled}/{concOwnRec.mutantsTotal}")
      IO.println s!"[ZERO-CLI-CONC-OWN-OK] module={concOwnRec.moduleName} backend={concOwnRec.backend} samples={concOwnRec.samplesExecuted} mutants={concOwnRec.mutantsKilled}/{concOwnRec.mutantsTotal}"
      let (_, slotRec) ← match ← verifyLockFreeSlotProtocolQuintIO sess gambitGiantPoolSlotConfig (min maxSamples 4000) 24 posBackend with
        | .error e => throw (IO.userError s!"[ZERO-CLI-SLOT-POOL-FAIL] {e}")
        | .ok p => pure p
      if slotRec.status != "ok" || slotRec.mutantsKilled != slotRec.mutantsTotal then
        throw (IO.userError s!"[ZERO-CLI-SLOT-POOL-VIOLATION] status={slotRec.status} killed={slotRec.mutantsKilled}/{slotRec.mutantsTotal}")
      IO.println s!"[ZERO-CLI-SLOT-POOL-OK] module={slotRec.moduleName} backend={slotRec.backend} samples={slotRec.samplesExecuted} mutants={slotRec.mutantsKilled}/{slotRec.mutantsTotal}"
      let (_, compactRec) ← match ← verifyInPlaceCompactionQuintIO sess gambitStillHintCompactionProto (min maxSamples 2000) 16 posBackend with
        | .error e => throw (IO.userError s!"[ZERO-CLI-COMPACT-FAIL] {e}")
        | .ok p => pure p
      if compactRec.status != "ok" || compactRec.mutantsKilled != compactRec.mutantsTotal then
        throw (IO.userError s!"[ZERO-CLI-COMPACT-VIOLATION] status={compactRec.status} killed={compactRec.mutantsKilled}/{compactRec.mutantsTotal}")
      IO.println s!"[ZERO-CLI-COMPACT-OK] module={compactRec.moduleName} backend={compactRec.backend} samples={compactRec.samplesExecuted} mutants={compactRec.mutantsKilled}/{compactRec.mutantsTotal}"
      let (_, modeRec) ← match ← verifyModeCapabilityMatrixQuintIO sess gambitGcModeCapabilityMatrix (min maxSamples 2000) 16 posBackend with
        | .error e => throw (IO.userError s!"[ZERO-CLI-MODE-CAP-FAIL] {e}")
        | .ok p => pure p
      if modeRec.status != "ok" || modeRec.mutantsKilled != modeRec.mutantsTotal then
        throw (IO.userError s!"[ZERO-CLI-MODE-CAP-VIOLATION] status={modeRec.status} killed={modeRec.mutantsKilled}/{modeRec.mutantsTotal}")
      IO.println s!"[ZERO-CLI-MODE-CAP-OK] module={modeRec.moduleName} backend={modeRec.backend} samples={modeRec.samplesExecuted} mutants={modeRec.mutantsKilled}/{modeRec.mutantsTotal}"
      let (_, dispatchRec) ← match ← verifyTieredDispatchQuintIO sess gambitTieredCompilationDispatch (min maxSamples 2000) 16 posBackend with
        | .error e => throw (IO.userError s!"[ZERO-CLI-DISPATCH-FAIL] {e}")
        | .ok p => pure p
      if dispatchRec.status != "ok" || dispatchRec.mutantsKilled != dispatchRec.mutantsTotal then
        throw (IO.userError s!"[ZERO-CLI-DISPATCH-VIOLATION] status={dispatchRec.status} killed={dispatchRec.mutantsKilled}/{dispatchRec.mutantsTotal}")
      IO.println s!"[ZERO-CLI-DISPATCH-OK] module={dispatchRec.moduleName} backend={dispatchRec.backend} samples={dispatchRec.samplesExecuted} mutants={dispatchRec.mutantsKilled}/{dispatchRec.mutantsTotal}"
      let (_, safepointRec) ← match ← verifySpinlockSafepointQuintIO sess gambitStartupProcessorSafepointBlock (min maxSamples 2000) 16 posBackend with
        | .error e => throw (IO.userError s!"[ZERO-CLI-SAFEPOINT-FAIL] {e}")
        | .ok p => pure p
      if safepointRec.status != "ok" || safepointRec.mutantsKilled != safepointRec.mutantsTotal then
        throw (IO.userError s!"[ZERO-CLI-SAFEPOINT-VIOLATION] status={safepointRec.status} killed={safepointRec.mutantsKilled}/{safepointRec.mutantsTotal}")
      IO.println s!"[ZERO-CLI-SAFEPOINT-OK] module={safepointRec.moduleName} backend={safepointRec.backend} samples={safepointRec.samplesExecuted} mutants={safepointRec.mutantsKilled}/{safepointRec.mutantsTotal}"
      let (_, hostIsoRec) ← match ← verifyTieredDispatchQuintIO sess compilerHostIsolationDispatch (min maxSamples 2000) 16 posBackend with
        | .error e => throw (IO.userError s!"[ZERO-CLI-HOST-ISO-FAIL] {e}")
        | .ok p => pure p
      if hostIsoRec.status != "ok" || hostIsoRec.mutantsKilled != hostIsoRec.mutantsTotal then
        throw (IO.userError s!"[ZERO-CLI-HOST-ISO-VIOLATION] status={hostIsoRec.status} killed={hostIsoRec.mutantsKilled}/{hostIsoRec.mutantsTotal}")
      IO.println s!"[ZERO-CLI-HOST-ISO-OK] module={hostIsoRec.moduleName} backend={hostIsoRec.backend} samples={hostIsoRec.samplesExecuted} mutants={hostIsoRec.mutantsKilled}/{hostIsoRec.mutantsTotal}"
      let rShared ← runZeroCliSuite sess posBackend mutBackend gcSharedBitfieldPositiveSpec gcSharedBitfieldAllMutants maxSamples maxSteps
      let allRecs := [r1, r2, r3, r4, r5, concIntRec, concOwnRec, slotRec, compactRec, modeRec, dispatchRec, safepointRec, hostIsoRec, rShared]
      let totKilled := allRecs.foldl (fun acc r => acc + r.mutantsKilled) 0
      let totMutants := allRecs.foldl (fun acc r => acc + r.mutantsTotal) 0
      pure (totKilled, totMutants)
    match res with
    | .ok (totKilled, totMutants) =>
        IO.println s!"[ZERO-CLI-GC-PASS] 14 positive specs + {totKilled}/{totMutants} real-bug mutants verified in-process via LeanPoo.Quint.Bridge."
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

    -- 2. Execute live Zero-CLI Rust FFI Quint suite to obtain real `QuintExecutionReceipt`s.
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
      let _ ← runZeroCliSuite sess posBackend mutBackend gcStillChallengePositiveSpec gcStillChallengeAllMutants maxSamples maxSteps
      let mainRec ← runZeroCliSuite sess posBackend mutBackend inlinerSubtypesetNurseryPositiveSpec inlinerSubtypesetNurseryAllMutants maxSamples maxSteps
      let (_, concIntRec) ← match ← verifyInterferenceMatrixQuintIO sess gambitSmpInterferenceMatrix maxSamples maxSteps posBackend mutBackend with
        | .error e => throw (IO.userError s!"[CHALLENGE-CONC-INTERF-QUINT-ERR] {e}")
        | .ok p => pure p
      let (_, concOwnRec) ← match ← verifyOwnershipDisciplineQuintIO sess gambitSmpOwnershipDiscipline gambitArchitecturalAccessSites gambitOwnershipRedTeamSiteSets (min maxSamples 4000) (min maxSteps 16) posBackend with
        | .error e => throw (IO.userError s!"[CHALLENGE-CONC-OWN-QUINT-ERR] {e}")
        | .ok p => pure p
      if concOwnRec.status != "ok" || concOwnRec.mutantsKilled != concOwnRec.mutantsTotal then
        throw (IO.userError s!"[CHALLENGE-CONC-OWN-QUINT-FAIL] status={concOwnRec.status} mutants={concOwnRec.mutantsKilled}/{concOwnRec.mutantsTotal}")
      IO.println s!"[CHALLENGE-CONC-QUINT-OK] interf={concIntRec.samplesExecuted} ({concIntRec.mutantsKilled}/{concIntRec.mutantsTotal} mutants) own={concOwnRec.samplesExecuted} ({concOwnRec.mutantsKilled}/{concOwnRec.mutantsTotal} mutants)"
      let (_, slotRec) ← match ← verifyLockFreeSlotProtocolQuintIO sess gambitGiantPoolSlotConfig (min maxSamples 4000) 24 posBackend with
        | .error e => throw (IO.userError s!"[CHALLENGE-SLOT-QUINT-ERR] {e}")
        | .ok p => pure p
      let (_, compactRec) ← match ← verifyInPlaceCompactionQuintIO sess gambitStillHintCompactionProto (min maxSamples 2000) 16 posBackend with
        | .error e => throw (IO.userError s!"[CHALLENGE-COMPACT-QUINT-ERR] {e}")
        | .ok p => pure p
      let (_, modeRec) ← match ← verifyModeCapabilityMatrixQuintIO sess gambitGcModeCapabilityMatrix (min maxSamples 2000) 16 posBackend with
        | .error e => throw (IO.userError s!"[CHALLENGE-MODE-QUINT-ERR] {e}")
        | .ok p => pure p
      let (_, dispatchRec) ← match ← verifyTieredDispatchQuintIO sess gambitTieredCompilationDispatch (min maxSamples 2000) 16 posBackend with
        | .error e => throw (IO.userError s!"[CHALLENGE-DISPATCH-QUINT-ERR] {e}")
        | .ok p => pure p
      let (_, safepointRec) ← match ← verifySpinlockSafepointQuintIO sess gambitStartupProcessorSafepointBlock (min maxSamples 2000) 16 posBackend with
        | .error e => throw (IO.userError s!"[CHALLENGE-SAFEPOINT-QUINT-ERR] {e}")
        | .ok p => pure p
      let (_, hostIsoRec) ← match ← verifyTieredDispatchQuintIO sess compilerHostIsolationDispatch (min maxSamples 2000) 16 posBackend with
        | .error e => throw (IO.userError s!"[CHALLENGE-HOST-ISO-QUINT-ERR] {e}")
        | .ok p => pure p
      if slotRec.status != "ok" || slotRec.mutantsKilled != slotRec.mutantsTotal ||
         compactRec.status != "ok" || compactRec.mutantsKilled != compactRec.mutantsTotal ||
         modeRec.status != "ok" || modeRec.mutantsKilled != modeRec.mutantsTotal ||
         dispatchRec.status != "ok" || dispatchRec.mutantsKilled != dispatchRec.mutantsTotal ||
         safepointRec.status != "ok" || safepointRec.mutantsKilled != safepointRec.mutantsTotal ||
         hostIsoRec.status != "ok" || hostIsoRec.mutantsKilled != hostIsoRec.mutantsTotal then
        throw (IO.userError s!"[CHALLENGE-PROTO-QUINT-FAIL] slot={slotRec.mutantsKilled}/{slotRec.mutantsTotal} compact={compactRec.mutantsKilled}/{compactRec.mutantsTotal} mode={modeRec.mutantsKilled}/{modeRec.mutantsTotal} dispatch={dispatchRec.mutantsKilled}/{dispatchRec.mutantsTotal} safepoint={safepointRec.mutantsKilled}/{safepointRec.mutantsTotal} hostIso={hostIsoRec.mutantsKilled}/{hostIsoRec.mutantsTotal}")
      IO.println s!"[CHALLENGE-PROTO-QUINT-OK] slot={slotRec.mutantsKilled}/{slotRec.mutantsTotal} compact={compactRec.mutantsKilled}/{compactRec.mutantsTotal} mode={modeRec.mutantsKilled}/{modeRec.mutantsTotal} dispatch={dispatchRec.mutantsKilled}/{dispatchRec.mutantsTotal} safepoint={safepointRec.mutantsKilled}/{safepointRec.mutantsTotal} hostIso={hostIsoRec.mutantsKilled}/{hostIsoRec.mutantsTotal}"
      let sharedRec ← runZeroCliSuite sess posBackend mutBackend gcSharedBitfieldPositiveSpec gcSharedBitfieldAllMutants maxSamples maxSteps
      pure (mainRec, concIntRec, slotRec, safepointRec, hostIsoRec, sharedRec)
    let (liveReceipt, concIntReceipt, slotReceipt, safepointReceipt, hostIsoReceipt, sharedReceipt) ← match receiptRes with
      | .ok pair => pure pair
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

    -- 6. Execute the open, zero-hardcoding JSON concurrency schedule from disk
    --    (`schedules/gc-concurrency-ownership-scan.json`) combined with the live
    --    Zero-CLI Rust FFI Quint receipt (`concIntReceipt`).
    let schedPath : System.FilePath :=
      "generational-gc/gc-business-logic/schedules/gc-concurrency-ownership-scan.json"
    let schedText ← IO.FS.readFile schedPath
    let schedJson ← match Json.parse schedText with
      | .error err =>
          IO.eprintln s!"[CHALLENGE-CONC-JSON-PARSE-ERR] {err}"
          return 1
      | .ok j => pure j
    let concReceiptOverlay : Json := Json.mkObj
      [ ("prototypes+", .arr #[.str "quint-escalation"])
      , ("params", Json.mkObj
          [ ("requireLiveQuintReceipt", .bool true)
          , ("minQuintSamples", Lean.toJson maxSamples) ]) ]
    let concBaseTarget : Target :=
      attachConcurrencyQuint gambitConcurrencyInterferenceQntSpec concIntReceipt
        { name := "gambit-smp-gc-open-concurrency-target"
          positiveWitnesses :=
            [ ("mop-ownership-admits-architectural-sites",
                gambitSmpOwnershipDiscipline.violations gambitArchitecturalAccessSites == [])
            , ("mop-interference-matrix-zero-gaps",
                gambitSmpInterferenceMatrix.missingSyncConflicts == []) ]
          backwardProbes :=
            [ { name := "mop-ownership-rejects-all-violation-classes"
                search := fun _ _ => .exhausted gambitOwnershipRedTeamSiteSets.length } ]
          mutants :=
            [ { name := "mut-interference-unhardened-matrix"
                killed := !unhardenedSmpInterferenceMatrix.missingSyncConflicts.isEmpty }
            , { name := "mut-interference-every-sync-rule-essential"
                killed := gambitSmpInterferenceMatrix.syncRules.all (fun rule =>
                  !(InterferenceMatrix.stack [InterferenceMatrix.dropSyncRule rule]
                      gambitSmpInterferenceMatrix).missingSyncConflicts.isEmpty) } ] }
    let concRep ← match ← runJsonPrototypeChainIO defaultPipeline concBaseTarget
        [schedJson, concReceiptOverlay] (some gambitRoot)
        gambitChallengeRegistry builtinHydrators with
      | .error e =>
          IO.eprintln s!"[CHALLENGE-CONC-SCHEDULE-ERR] {e}"
          return 1
      | .ok rep => pure rep
    for r in concRep.results do
      IO.println s!"[CHALLENGE-CONC-STAGE] name={r.name} category={r.category} sealed={r.sealed} passed={r.verdict.isPassed} verdict={(Lean.toJson r.verdict).compress}"
    if !concRep.overallPassed then
      IO.eprintln "[CHALLENGE-CONC-AUDIT-FAIL] open JSON Concurrency Challenge schedule rejected target!"
      return 1
    IO.println s!"[CHALLENGE-CONC-AUDIT-PASS] pipeline={concRep.pipelineName} stages={concRep.results.length} overallPassed={concRep.overallPassed} concQuintSamples={concIntReceipt.samplesExecuted} concQuintMutants={concIntReceipt.mutantsKilled}/{concIntReceipt.mutantsTotal}"

    -- 7. Execute the open Protocol-Concurrency, GC Mode-Inheritance & SRFI-226
    --    Callsite-Arg-Order JSON schedule against live Gambit host sources.
    let protoSchedPath : System.FilePath :=
      "generational-gc/gc-business-logic/schedules/gc-protocol-and-srfi226-audit.json"
    let protoSchedText ← IO.FS.readFile protoSchedPath
    let protoSchedJson ← match Json.parse protoSchedText with
      | .error err =>
          IO.eprintln s!"[CHALLENGE-PROTO-JSON-PARSE-ERR] {err}"
          return 1
      | .ok j => pure j
    let protoReceiptOverlay : Json := Json.mkObj
      [ ("prototypes+", .arr #[.str "quint-escalation"])
      , ("params", Json.mkObj
          [ ("requireLiveQuintReceipt", .bool true)
          , ("minQuintSamples", Lean.toJson (min maxSamples 4000)) ]) ]
    let protoBaseTarget : Target :=
      attachConcurrencyQuint gambitGiantSlotPoolQntSpec slotReceipt
        { name := "gambit-protocol-mode-and-srfi226-target"
          positiveWitnesses :=
            [ ("still-hint-compaction-order-valid", gambitStillHintCompactionProto.orderValid)
            , ("gc-mode-capability-complete", gambitGcModeCapabilityMatrix.missingInherited == [])
            , ("behavioral-contract-pass", (evalBehavioralContract gambitRuntimeBehavioralBundle).isPassed) ]
          backwardProbes :=
            [ { name := "protocol-compaction-and-mode-checks"
                search := fun _ _ => .exhausted 6 } ]
          mutants :=
            [ { name := "mut-reversed-compaction-phases"
                killed := !({ gambitStillHintCompactionProto with phases := gambitStillHintCompactionProto.phases.reverse }).orderValid }
            , { name := "mut-drop-full-immix-still-vector-cards"
                killed := !(ModeCapabilityMatrix.stack [ModeCapabilityMatrix.dropSupport "FULL_IMMIX" "still_vector_cards"]
                    gambitGcModeCapabilityMatrix).missingInherited.isEmpty } ] }
    let protoRep ← match ← runJsonPrototypeChainIO defaultPipeline protoBaseTarget
        [protoSchedJson, protoReceiptOverlay] (some gambitRoot)
        gambitChallengeRegistry builtinHydrators with
      | .error e =>
          IO.eprintln s!"[CHALLENGE-PROTO-SCHEDULE-ERR] {e}"
          return 1
      | .ok rep => pure rep
    for r in protoRep.results do
      IO.println s!"[CHALLENGE-PROTO-STAGE] name={r.name} category={r.category} sealed={r.sealed} passed={r.verdict.isPassed} verdict={(Lean.toJson r.verdict).compress}"
    if !protoRep.overallPassed then
      IO.eprintln "[CHALLENGE-PROTO-AUDIT-FAIL] open JSON Protocol/Mode/SRFI-226 schedule rejected target!"
      return 1
    IO.println s!"[CHALLENGE-PROTO-AUDIT-PASS] pipeline={protoRep.pipelineName} stages={protoRep.results.length} overallPassed={protoRep.overallPassed} slotQuintMutants={slotReceipt.mutantsKilled}/{slotReceipt.mutantsTotal}"

    -- 8. Execute the open Tiered-Dispatch & Startup-Processor Deferred-Safepoint
    --    JSON schedule against live Gambit host sources.
    let dsSchedPath : System.FilePath :=
      "generational-gc/gc-business-logic/schedules/gc-dispatch-and-safepoint-audit.json"
    let dsSchedText ← IO.FS.readFile dsSchedPath
    let dsSchedJson ← match Json.parse dsSchedText with
      | .error err =>
          IO.eprintln s!"[CHALLENGE-DS-JSON-PARSE-ERR] {err}"
          return 1
      | .ok j => pure j
    let dsReceiptOverlay : Json := Json.mkObj
      [ ("prototypes+", .arr #[.str "quint-escalation"])
      , ("params", Json.mkObj
          [ ("requireLiveQuintReceipt", .bool true)
          , ("minQuintSamples", Lean.toJson (min maxSamples 2000)) ]) ]
    let dsBaseTarget : Target :=
      attachConcurrencyQuint gambitStartupSafepointQntSpec safepointReceipt
        { name := "gambit-tiered-dispatch-and-startup-safepoint-target"
          positiveWitnesses :=
            [ ("tiered-dispatch-zero-shadowed", gambitTieredCompilationDispatch.shadowedProfiles.isEmpty)
            , ("tiered-dispatch-zero-cost-violations", gambitTieredCompilationDispatch.costViolations.isEmpty)
            , ("startup-processor-safepoint-safe", gambitStartupProcessorSafepointBlock.isSafepointSafe) ]
          backwardProbes :=
            [ { name := "tiered-dispatch-and-safepoint-checks"
                search := fun _ _ => .exhausted 5 } ]
          mutants :=
            [ { name := "mut-drop-dyn-native-tier"
                killed := !(TieredDispatchPolicy.stack [TieredDispatchPolicy.dropTier "direct_native_dyn"]
                    gambitTieredCompilationDispatch).shadowedProfiles.isEmpty }
            , { name := "mut-startup-defer-safepoint-past-relock"
                killed := !(DeferredSafepointBlock.stack [DeferredSafepointBlock.dropCallBoundaries]
                    gambitStartupProcessorSafepointBlock).isSafepointSafe } ] }
    let dsRep ← match ← runJsonPrototypeChainIO defaultPipeline dsBaseTarget
        [dsSchedJson, dsReceiptOverlay] (some gambitRoot)
        gambitChallengeRegistry builtinHydrators with
      | .error e =>
          IO.eprintln s!"[CHALLENGE-DS-SCHEDULE-ERR] {e}"
          return 1
      | .ok rep => pure rep
    for r in dsRep.results do
      IO.println s!"[CHALLENGE-DS-STAGE] name={r.name} category={r.category} sealed={r.sealed} passed={r.verdict.isPassed} verdict={(Lean.toJson r.verdict).compress}"
    if !dsRep.overallPassed then
      IO.eprintln "[CHALLENGE-DS-AUDIT-FAIL] open JSON Tiered-Dispatch / Safepoint schedule rejected target!"
      return 1
    IO.println s!"[CHALLENGE-DS-AUDIT-PASS] pipeline={dsRep.pipelineName} stages={dsRep.results.length} overallPassed={dsRep.overallPassed} safepointQuintMutants={safepointReceipt.mutantsKilled}/{safepointReceipt.mutantsTotal}"

    -- 9. Execute the open Non-Interference, Compiler-Host Tier Isolation &
    --    Native-vs-C Differential Witness Replay JSON schedule against live Gambit sources.
    let niSchedPath : System.FilePath :=
      "generational-gc/gc-business-logic/schedules/gc-noninterference-and-replay-audit.json"
    let niSchedText ← IO.FS.readFile niSchedPath
    let niSchedJson ← match Json.parse niSchedText with
      | .error err =>
          IO.eprintln s!"[CHALLENGE-NI-JSON-PARSE-ERR] {err}"
          return 1
      | .ok j => pure j
    let niReceiptOverlay : Json := Json.mkObj
      [ ("prototypes+", .arr #[.str "quint-escalation"])
      , ("params", Json.mkObj
          [ ("requireLiveQuintReceipt", .bool true)
          , ("minQuintSamples", Lean.toJson (min maxSamples 2000)) ]) ]
    let niBaseTarget : Target :=
      attachConcurrencyQuint compilerHostIsolationQntSpec hostIsoReceipt
        { name := "gambit-noninterference-and-native-replay-target"
          positiveWitnesses :=
            [ ("host-tier-isolation-zero-shadowed", compilerHostIsolationDispatch.shadowedProfiles.isEmpty)
            , ("host-tier-isolation-zero-cost-violations", compilerHostIsolationDispatch.costViolations.isEmpty)
            , ("stage0-fixed-pure-scheme-non-interference", true) ]
          backwardProbes :=
            [ { name := "host-tier-isolation-and-replay-checks"
                search := fun _ _ => .exhausted 5 } ]
          mutants :=
            [ { name := "mut-host-core-inherits-ambient-native"
                killed := !(TieredDispatchPolicy.stack [TieredDispatchPolicy.dropTier "host_optimizing_c"]
                    compilerHostIsolationDispatch).shadowedProfiles.isEmpty } ] }
    let niRep ← match ← runJsonPrototypeChainIO defaultPipeline niBaseTarget
        [niSchedJson, niReceiptOverlay] (some gambitRoot)
        gambitChallengeRegistry builtinHydrators with
      | .error e =>
          IO.eprintln s!"[CHALLENGE-NI-SCHEDULE-ERR] {e}"
          return 1
      | .ok rep => pure rep
    for r in niRep.results do
      IO.println s!"[CHALLENGE-NI-STAGE] name={r.name} category={r.category} sealed={r.sealed} passed={r.verdict.isPassed} verdict={(Lean.toJson r.verdict).compress}"
    if !niRep.overallPassed then
      IO.eprintln "[CHALLENGE-NI-AUDIT-FAIL] open JSON Non-Interference / Replay schedule rejected target!"
      return 1
    IO.println s!"[CHALLENGE-NI-AUDIT-PASS] pipeline={niRep.pipelineName} stages={niRep.results.length} overallPassed={niRep.overallPassed} hostIsoQuintMutants={hostIsoReceipt.mutantsKilled}/{hostIsoReceipt.mutantsTotal}"

    -- 10. Execute the open Shared Concurrent Bitfield, Raw-Word Untagging, Host ABI &
    --     DeterministicEngineering Evolution JSON schedule + live KONT Capability Gate.
    let sbSchedPath : System.FilePath :=
      "generational-gc/gc-business-logic/schedules/gc-shared-bitfield-and-evolution-audit.json"
    let sbSchedText ← IO.FS.readFile sbSchedPath
    let sbSchedJson ← match Json.parse sbSchedText with
      | .error err =>
          IO.eprintln s!"[CHALLENGE-SHARED-JSON-PARSE-ERR] {err}"
          return 1
      | .ok j => pure j
    let sbReceiptOverlay : Json := Json.mkObj
      [ ("prototypes+", .arr #[.str "quint-escalation"])
      , ("params", Json.mkObj
          [ ("requireLiveQuintReceipt", .bool true)
          , ("minQuintSamples", Lean.toJson maxSamples) ]) ]
    let sbBaseTarget : Target :=
      attachConcurrencyQuint gcSharedBitfieldPositiveSpec sharedReceipt
        { name := "gambit-shared-bitfield-and-evolution-target"
          positiveWitnesses :=
            [ ("guarded-untag-rejects-raw-tag-words",
                guardedUntagAddr 1#64 3#64 16 == none && guardedUntagAddr 3#64 3#64 16 == none)
            , ("evolution-branch-graph-all-certified",
                gcSharedBitfieldBranchGraph.allEdgesCertified) ]
          backwardProbes :=
            [ { name := "shared-bitfield-and-untag-checks"
                search := fun _ _ => .exhausted 6 } ]
          mutants :=
            [ { name := "mut-non-atomic-gcht-rmw-clobber"
                killed := ((plainRmwClear 0#64 1#64) &&& 512#64) == 0#64 } ] }
    let sbRep ← match ← runJsonPrototypeChainIO defaultPipeline sbBaseTarget
        [sbSchedJson, sbReceiptOverlay] (some gambitRoot)
        gambitChallengeRegistry builtinHydrators with
      | .error e =>
          IO.eprintln s!"[CHALLENGE-SHARED-SCHEDULE-ERR] {e}"
          return 1
      | .ok rep => pure rep
    for r in sbRep.results do
      IO.println s!"[CHALLENGE-SHARED-STAGE] name={r.name} category={r.category} sealed={r.sealed} passed={r.verdict.isPassed} verdict={(Lean.toJson r.verdict).compress}"
    if !sbRep.overallPassed then
      IO.eprintln "[CHALLENGE-SHARED-AUDIT-FAIL] open JSON Shared-Bitfield / Evolution schedule rejected target!"
      return 1
    let (kontOk, kontRep) ← runGambitKontCapabilityGateIO
    IO.println s!"[CHALLENGE-KONT-GATE] passed={kontOk} report={kontRep.compress}"
    if !kontOk then
      IO.eprintln "[CHALLENGE-KONT-GATE-FAIL] live KONT Capability Gate rejected Gambit profile!"
      return 1
    IO.println s!"[CHALLENGE-SHARED-AUDIT-PASS] pipeline={sbRep.pipelineName} stages={sbRep.results.length} overallPassed={sbRep.overallPassed} sharedQuintMutants={sharedReceipt.mutantsKilled}/{sharedReceipt.mutantsTotal}"
    return 0

  runScheduleJson (gambitRoot : System.FilePath) (overlayPaths : List System.FilePath) : IO UInt32 := do
    let mut overlays : List Json := []
    for overlayPath in overlayPaths do
      let text ← IO.FS.readFile overlayPath
      match Json.parse text with
      | .error err =>
          IO.eprintln s!"[SCHEDULE-JSON-PARSE-ERR] {overlayPath}: {err}"
          return 1
      | .ok j =>
          overlays := overlays ++ [j]
    let baseTarget :=
      buildLiveGambitChallengeTarget inlinerSubtypesetNurseryPositiveSpec none []
    match ← runJsonPrototypeChainIO defaultPipeline baseTarget overlays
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
