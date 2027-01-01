import LeanPoo.Quint.Bridge

/-!
  Zero-CLI In-Process FFI Quint Runner for Gerbil Multi-Agent CAS Audit Suites.

  Uses `LeanPoo.Quint.Bridge` (`ffi/quint_worker.mjs`) directly — ZERO `quint`
  CLI spawns — to execute:
  1. Runtime & native Rust `quint_evaluator` capability probing.
  2. High-sample randomized simulation (`backend := .rust` when available, else `.ts`)
     + Lean `extractIrFeatures` / `auditIrModule` on:
       - `gerbil/multi-agent-cas/quint/cas_business_logic_audit.qnt`
       - `gerbil/multi-agent-cas/quint/cas_phase_quota_context_audit.qnt`
  3. Fail-closed red-team mutant refutation across all 11 business-logic mutants
     (5 Round 12 + 6 Round 13), verifying every mutant triggers `violation`.
-/

open LeanPoo.Quint.Ir
open LeanPoo.Quint.Bridge

private def runPositive (sess : QuintBridgeSession) (backend : BridgeSimBackend)
    (path : System.FilePath) (modName invName : String)
    (maxSamples maxSteps : Nat) : IO Unit := do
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

private def runMutant (sess : QuintBridgeSession) (backend : BridgeSimBackend)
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
    -- Positive deep exploration via native Rust evaluator over Zero-CLI FFI bridge
    runPositive sess posBackend r12Path "cas_business_logic_audit" "inv_AllSafe" maxSamples maxSteps
    runPositive sess posBackend r13Path "cas_phase_quota_context_audit" "inv_AllSafe" maxSamples maxSteps
    -- Red-team mutant refutation (in-memory TS evaluator ~5ms/mutant, 0 CLI spawns)
    let r12Mutants :=
      [ "stepNegNadirClockPoison",
        "stepNegUnversionedL2ClobbersActive",
        "stepNegTornPublishUnchecked",
        "stepNegUnverifiedFfiDepsRead",
        "stepNegDeadShardTmpLeaked" ]
    for m in r12Mutants do
      runMutant sess mutBackend r12Path "cas_business_logic_audit" m "inv_AllSafe"
    let r13Mutants :=
      [ "stepNegForSyntaxIgnoresRuntimeO1",
        "stepNegTenuredInlineUnboundedLeak",
        "stepNegLayer2ExpandTornOrNhPublish",
        "stepNegModDepsContextConfusion",
        "stepNegSymlinkExtraInputSkipped",
        "stepNegShardIgnoresEpochBump" ]
    for m in r13Mutants do
      runMutant sess mutBackend r13Path "cas_phase_quota_context_audit" m "inv_AllSafe"
    IO.println s!"[ZERO-CLI-DONE] positive=2 mutants_caught={r12Mutants.length + r13Mutants.length}"
  match res with
  | .ok () => pure ()
  | .error e => throw (IO.userError s!"QuintBridgeSession failed: {e}")
