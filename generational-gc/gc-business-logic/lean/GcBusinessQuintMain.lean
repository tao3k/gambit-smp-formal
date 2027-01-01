import GcBusinessQuintSpecs

/-!
  CLI Driver for GC Business-Logic Single-Source Quint Emission & Live Quint IR
  Static Effect Auditing (`gambit-gc-business-quint`).

  Commands:
  - `--emit [rootDir]`: emit byte-deterministic `gc_business_logic_contracts.qnt`
    directly from `GcBusinessQuintSpecs.gcBusinessQntArtifact`.
  - `--check [rootDir]`: assert on-disk `.qnt` matches Lean POO prototype.
  - `--audit-ir <qntFile> [moduleName]`: invoke live `quint typecheck --out`
    via `LeanPoo.Quint.Ir.loadQuintIrIO`, run `extractIrFeatures` +
    `recommendProfileForIr` + `auditIrModule`, and print JSON summary.
-/

open LeanPoo.Quint
open LeanPoo.Quint.Ir
open LeanPoo.Business
open Gambit.GenerationalGc.GcBusinessQuintSpecs

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--audit-ir", qntFile] =>
      runAudit qntFile "gc_business_logic_contracts"
  | ["--audit-ir", qntFile, modName] =>
      runAudit qntFile modName
  | _ =>
      LeanPoo.Quint.runCli [gcBusinessQntArtifact] args
where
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
