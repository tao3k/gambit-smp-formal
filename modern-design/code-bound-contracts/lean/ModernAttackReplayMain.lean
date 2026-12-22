import LeanPoo.Verification.AdaptiveProfile
import LeanPoo.Verification.AdversarialSearch
import LeanPoo.Verification.ManifestProto
import LeanPoo.Verification.RefinementPremises
import ModernCodeBoundGovernance
import ModernBackwardProbeRegistry

/-!
  Agent-Adaptive Modern-Design Verification & Unified Runtime Live
  `BackwardSearch` Replay Driver (`gambit-modern-replay`, powered by `LeanPoo`).

  Full 3-tier verification orchestrator:
  - Tier 1: Whole-codebase POO `RefinementPremises` + `def_live_receipt` contracts.
  - Tier 2: 80 kernel-verified `BackwardSearch` probes across 14 runtime domains
    (L0-L5) + 7 cross-layer seams (26 hardened exhaustive proofs + 54 shortest
    mutant counterexamples exported as both `.json` and Gambit Scheme `.scm`
    S-expressions, and live-replayed against compiled C ASan+UBSan binaries).
  - Tier 3: Direct FilePath `.qnt` specs loaded via `ManifestProto` with real
    `adversarialGoals` (`refute` + `reach` + custom `step`), `--target`
    fail-closed filtering, and `LEANPOO_PARTIAL_RUN_GUARD`.
-/

open LeanPoo.Verification
open Gambit.ModernDesign.CodeBoundGovernance
open Gambit.ModernDesign.BackwardProbeRegistry

private structure CliConfig where
  manifestPath : String := "verification/gambit-smp-formal/modern-design/code-bound-contracts/suite/manifest.json"
  rootDir : String := "../.."
  concBinDir : String := ""
  replayBin : String := ""
  profileName : Option String := none
  targetFilters : List String := []
  backwardOnly : Bool := false
  workers : Nat := 4
  timeoutMs : Nat := 30000
  maxRssMb : Nat := 512
  reportJsonPath : Option String := none
  exportTracesDir : Option String := none
  sourceOverrides : SourceBindingOverrides := {}

private def parseCliArgs (args : List String) : Except String CliConfig :=
  let rec go (cfg : CliConfig) : List String → Except String CliConfig
    | [] => pure { cfg with targetFilters := cfg.targetFilters.reverse }
    | "--manifest" :: p :: rest => go { cfg with manifestPath := p } rest
    | "--root" :: p :: rest => go { cfg with rootDir := p } rest
    | "--conc-bin-dir" :: p :: rest => go { cfg with concBinDir := p } rest
    | "--replay-bin" :: p :: rest => go { cfg with replayBin := p } rest
    | "--profile" :: p :: rest => go { cfg with profileName := some p } rest
    | "--target" :: t :: rest => go { cfg with targetFilters := t :: cfg.targetFilters } rest
    | "--backward-only" :: rest => go { cfg with backwardOnly := true } rest
    | "--source-root" :: p :: rest =>
        go { cfg with sourceOverrides := applySourceRootArg cfg.sourceOverrides p } rest
    | "--source-binding-file" :: p :: rest =>
        go { cfg with sourceOverrides := { cfg.sourceOverrides with bindingFile? := some p } } rest
    | "--allow-branch-mismatch" :: rest =>
        go { cfg with sourceOverrides := { cfg.sourceOverrides with allowBranchMismatch := true } } rest
    | "--workers" :: n :: rest =>
        go { cfg with workers := max 1 (n.toNat?.getD cfg.workers) } rest
    | "--timeout-ms" :: n :: rest =>
        go { cfg with timeoutMs := max 1000 (n.toNat?.getD cfg.timeoutMs) } rest
    | "--max-rss-mb" :: n :: rest =>
        go { cfg with maxRssMb := max 64 (n.toNat?.getD cfg.maxRssMb) } rest
    | "--report-json" :: p :: rest =>
        go { cfg with reportJsonPath := some p } rest
    | "--export-traces" :: p :: rest =>
        go { cfg with exportTracesDir := some p } rest
    | p :: rest =>
        if !p.startsWith "-" && cfg.concBinDir.isEmpty then
          go { cfg with concBinDir := p } rest
        else
          throw s!"Unknown flag or unexpected argument: {p}"
  go {} args

private def runManifestQuintTarget
    (policy : GuardPolicy) (rootDir : System.FilePath) (profile : RefutationProfile)
    (innerWorkers : Nat) (e : RefuteSuiteEntry) : IO TargetOutcome := do
  let t0 ← IO.monoMsNow
  let (obs, _att, findings, rss, logs) ←
    runDirectQuintSpecCheckWithProfile
      policy rootDir e.name e.specPath e.mainMod e.adversarialGoals "live:manifest-proto" profile innerWorkers
  let elapsed := (← IO.monoMsNow) - t0
  let ok := !obs.isEmpty && obs.all (fun o => o.satisfied "live:manifest-proto")
  let status := if ok then "PASS" else "FAIL"
  let line := s!"[LEANPOO-DIRECT-QUINT] {status} profile={profile.name} target={e.name} file={e.specPath} goals={e.adversarialGoals.length} checks={obs.length} sim={profile.quintSimSamples} mutSim={profile.quintMutantSamples} elapsed_ms={elapsed}"
  pure
    { name := e.name, tier := .blocking, passed := ok, isMutant := false,
      timing := { target := e.name, cached := false, elapsedMs := elapsed, peakRssMb := rss },
      findings := findings, stdoutLines := #[line], stderrLines := logs }

private def findSubstrFrom (hay needle : String) (startByte : Nat) : Option Nat :=
  if needle.isEmpty then some startByte
  else
    let hb := hay.toUTF8
    let nb := needle.toUTF8
    if nb.size == 0 || startByte + nb.size > hb.size then none
    else Id.run do
      for i in [startByte : hb.size - nb.size + 1] do
        let mut ok := true
        for j in [0 : nb.size] do
          if hb.get! (i + j) != nb.get! j then
            ok := false
            break
        if ok then return some i
      return none

private def runControlFlowOrderPremisesIO (rootDir : System.FilePath) (manifestPath : String)
    (manifest : RefuteSuiteManifest) (overrides : SourceBindingOverrides) : IO Bool := do
  let mfp := if manifestPath.startsWith "/" then System.FilePath.mk manifestPath else rootDir / manifestPath
  let codeRoot ←
    match manifest.premiseTarget? with
    | some targetName =>
        match ← resolveNamedSourceTargetIO rootDir manifest.sourceTargets targetName overrides with
        | .ok res => pure res.rootPath
        | .error err =>
            IO.eprintln s!"[ORDER-PREMISE-FAIL] source-target error: {err}"
            return false
    | none =>
        match manifest.premiseRoot? with
        | some pr => pure (if pr.startsWith "/" then System.FilePath.mk pr else rootDir / pr)
        | none => pure rootDir
  let orderFp := (mfp.parent.getD rootDir) / "premises" / "06-control-flow-ordering-contracts.json"
  if !(← orderFp.pathExists) then
    IO.eprintln s!"[ORDER-PREMISE-FAIL] missing ordering contract file: {orderFp}"
    return false
  let raw ← IO.FS.readFile orderFp
  let j ← match Lean.Json.parse raw with
    | .ok v => pure v
    | .error err => IO.eprintln s!"[ORDER-PREMISE-FAIL] json parse: {err}"; return false
  let rules ← match j.getObjVal? "orderPremiseRules" with
    | .ok (.arr arr) => pure arr
    | _ => IO.eprintln "[ORDER-PREMISE-FAIL] missing orderPremiseRules array"; return false
  let mut violations : Nat := 0
  let mut checked : Nat := 0
  for r in rules do
    checked := checked + 1
    let name := (r.getObjValAs? String "name").toOption.getD s!"rule-{checked}"
    let relFile := (r.getObjValAs? String "file").toOption.getD ""
    let startM := (r.getObjValAs? String "startMarker").toOption.getD ""
    let endM := (r.getObjValAs? String "endMarker").toOption.getD ""
    let seq : Array String := match r.getObjVal? "tokenSequence" with
      | .ok (.arr ts) => ts.filterMap (fun t => t.getStr?.toOption)
      | _ => #[]
    let srcFp := codeRoot / relFile
    if !(← srcFp.pathExists) then
      IO.eprintln s!"[ORDER-PREMISE-FAIL] {name}: missing source {srcFp}"
      violations := violations + 1
    else
      let src ← IO.FS.readFile srcFp
      match findSubstrFrom src startM 0 with
      | none =>
          IO.eprintln s!"[ORDER-PREMISE-FAIL] {name}: startMarker not found in {relFile}"
          violations := violations + 1
      | some sIdx =>
          let eIdx := match findSubstrFrom src endM (sIdx + startM.toUTF8.size) with
            | some ei => ei
            | none => src.toUTF8.size
          let mut cursor := sIdx
          let mut ok := true
          for tok in seq do
            match findSubstrFrom src tok cursor with
            | some ti =>
                if ti > eIdx then
                  IO.eprintln s!"[ORDER-PREMISE-FAIL] {name}: token '{tok}' appears AFTER endMarker in {relFile}"
                  ok := false
                  break
                cursor := ti + tok.toUTF8.size
            | none =>
                IO.eprintln s!"[ORDER-PREMISE-FAIL] {name}: token '{tok}' out-of-order or missing after byte {cursor} in {relFile}"
                ok := false
                break
          if !ok then violations := violations + 1
  IO.println s!"[ORDER-PREMISE-SUMMARY] ok={violations == 0} rules={checked - violations}/{checked} violations={violations}"
  return violations == 0

private def resolveConcBin (dir fallback fileName : String) : String :=
  if !dir.isEmpty then s!"{dir}/{fileName}" else fallback

def main (args : List String) : IO UInt32 := do
  let cfg ←
    match parseCliArgs args with
    | .ok c => pure c
    | .error err =>
        IO.eprintln s!"[GAMBIT-MODERN-REPLAY-ARGS-ERROR] {err}"
        IO.eprintln "Usage: gambit-modern-replay [--backward-only] [--manifest <path>] [--root <dir>] [--source-root [name=]<dir>] [--source-binding-file <tmp.json>] [--allow-branch-mismatch] [--conc-bin-dir <dir>] [--replay-bin <path>] [--profile <name>] [--target <name>]... [--workers N] [--export-traces <dir>] [--report-json <path>]"
        return 2

  let tStart ← IO.monoMsNow
  let policy : GuardPolicy := { timeoutMs := cfg.timeoutMs, maxRssMb := cfg.maxRssMb }

  let (profile, qArr, filtered) ←
    if cfg.backwardOnly then
      let chosen := cfg.profileName.getD "balanced"
      let p ← match resolveRefutationProfile modernAdaptiveProfiles chosen with
        | .ok prof => pure prof
        | .error err => IO.eprintln s!"[GAMBIT-MODERN-REPLAY-PROFILE-ERROR] {err}"; return 2
      pure (p, #[], false)
    else
      let rootDir ← IO.FS.realPath (System.FilePath.mk cfg.rootDir)
      let manifest ←
        match ← loadRefuteSuiteManifestProtoIO rootDir cfg.manifestPath cfg.sourceOverrides with
        | .ok m => pure m
        | .error err => IO.eprintln s!"[GAMBIT-MODERN-MANIFEST-ERROR] {err}"; return 2
      let premisesOk ← runUnifiedSuitePremisesIO rootDir manifest cfg.sourceOverrides
      if !premisesOk then
        IO.eprintln "[GAMBIT-MODERN-PREMISE-FAIL] whole-codebase refinement premises failed"
        return 1
      let orderOk ← runControlFlowOrderPremisesIO rootDir cfg.manifestPath manifest cfg.sourceOverrides
      if !orderOk then
        IO.eprintln "[GAMBIT-MODERN-ORDER-PREMISE-FAIL] control-flow ordering premises failed"
        return 1
      let chosenProfileName := cfg.profileName.getD manifest.defaultProfile
      let allProfiles := manifest.profiles ++ modernAdaptiveProfiles
      let prof ← match resolveRefutationProfile allProfiles chosenProfileName with
        | .ok p => pure p
        | .error err => IO.eprintln s!"[GAMBIT-MODERN-REPLAY-PROFILE-ERROR] {err}"; return 2
      let selectedEntries ← match selectTargetsByNames RefuteSuiteEntry.name cfg.targetFilters manifest.entries with
        | .ok xs => pure xs
        | .error err => IO.eprintln s!"[GAMBIT-MODERN-TARGET-FILTER-ERROR] {err}"; return 2
      pure (prof, selectedEntries.toArray, !cfg.targetFilters.isEmpty)

  let qResults ←
    if qArr.isEmpty then pure #[]
    else
      let rootDir ← IO.FS.realPath (System.FilePath.mk cfg.rootDir)
      let outerQWorkers := min cfg.workers (max 1 qArr.size)
      let innerQWorkers := max 1 (cfg.workers / max 1 outerQWorkers)
      runParallelQueue outerQWorkers qArr fun _ e =>
        runManifestQuintTarget policy rootDir profile innerQWorkers e

  let concBin := resolveConcBin cfg.concBinDir "" "test_conc_substrate_asan"
  let syncBin := resolveConcBin cfg.concBinDir "" "test_sync_rc_gcht_asan"
  let reactorBin := resolveConcBin cfg.concBinDir "" "test_device_borrow_io_asan"
  let registryBin := resolveConcBin cfg.concBinDir "" "test_vm_registry_resize_asan"
  let parkerBin := resolveConcBin cfg.concBinDir cfg.replayBin "test_parker_worksteal_asan"
  let zeroGcBin := resolveConcBin cfg.concBinDir "" "test_zero_gc_abi_arena_shm_asan"
  let coreGcBin := resolveConcBin cfg.concBinDir "" "test_core_gc_immix_satb_asan"
  let zeroGcRtBin := resolveConcBin cfg.concBinDir "" "test_zero_gc_runtime_asan"
  let zeroGcCompSeamBin := resolveConcBin cfg.concBinDir "" "test_zero_gc_compiler_and_seams_asan"
  let realGcHintsBin := resolveConcBin cfg.concBinDir "" "test_real_gc_hints_and_shm_ring_asan"
  let realWbIpcBin := resolveConcBin cfg.concBinDir "" "test_real_wb_sentinel_and_direct_ipc_asan"
  let realSatbBcastBin := resolveConcBin cfg.concBinDir "" "test_real_satb_stack_and_bcast_asan"
  let realStillSweepBin := resolveConcBin cfg.concBinDir "" "test_real_concurrent_still_sweep_asan"
  let realMinorOrderBin := resolveConcBin cfg.concBinDir "" "test_real_minor_order_and_evac_compact_asan"

  let runAllBackward : Array (IO TargetOutcome) :=
    if filtered then #[] else
    buildSmpCoreProbes policy cfg.exportTracesDir profile concBin syncBin reactorBin registryBin parkerBin
      ++ buildGcControlFiberProbes policy cfg.exportTracesDir profile coreGcBin zeroGcRtBin zeroGcCompSeamBin
      ++ buildCrossLayerSeamProbes policy cfg.exportTracesDir profile zeroGcBin zeroGcCompSeamBin realGcHintsBin realWbIpcBin realSatbBcastBin realStillSweepBin realMinorOrderBin

  let bResults ← runParallelQueue (min cfg.workers (max 1 runAllBackward.size)) runAllBackward fun _ act => act

  let mut allOutcomes : List TargetOutcome := []
  let mut taskFailed := false
  for i in [0:qArr.size] do
    match qResults[i]? with
    | some (.ok o) => allOutcomes := allOutcomes ++ [o]
    | some (.error err) => taskFailed := true; IO.eprintln s!"[QUINT-QUEUE-ERROR] idx={i} err={err}"
    | none => taskFailed := true
  for i in [0:runAllBackward.size] do
    match bResults[i]? with
    | some (.ok o) => allOutcomes := allOutcomes ++ [o]
    | some (.error err) => taskFailed := true; IO.eprintln s!"[BACKWARD-QUEUE-ERROR] idx={i} err={err}"
    | none => taskFailed := true

  let mut passedCount : Nat := 0
  let mut failedBlockingCount : Nat := 0
  let mut mutBlockTotal : Nat := 0
  let mut mutBlockKilled : Nat := 0
  let mut peakRss : Nat := 0
  let mut timings : List TargetTiming := []
  let mut findings : List ExploratoryFinding := []

  for o in allOutcomes do
    if !o.passed || !o.findings.isEmpty then
      for l in o.stderrLines do IO.eprintln l
      for l in o.stdoutLines do IO.println l
    if o.timing.peakRssMb > peakRss then peakRss := o.timing.peakRssMb
    timings := timings ++ [o.timing]
    findings := findings ++ o.findings
    if o.isMutant then
      mutBlockTotal := mutBlockTotal + 1
      if o.passed then mutBlockKilled := mutBlockKilled + 1
    let triage : FindingTriage := { tier := o.tier, passed := o.passed }
    if o.passed then passedCount := passedCount + 1
    else if triage.blocksGate profile.noisePolicy then failedBlockingCount := failedBlockingCount + 1

  let totalElapsed := (← IO.monoMsNow) - tStart
  let blockingOk := !taskFailed && failedBlockingCount == 0
  let report : VerificationReport :=
    { profile := profile
      blockingOk := blockingOk
      targetsTotal := allOutcomes.length
      targetsPassed := passedCount
      targetsCached := 0
      targetsFailed := failedBlockingCount
      mutantsBlockingKilled := mutBlockKilled
      mutantsBlockingTotal := mutBlockTotal
      mutantsExploratoryKilled := 0
      mutantsExploratoryTotal := 0
      exploratoryFindings := findings
      targetTimings := timings
      peakRssMb := peakRss
      elapsedMs := totalElapsed }

  if (filtered || cfg.backwardOnly) && cfg.reportJsonPath.isSome then
    IO.println s!"LEANPOO_PARTIAL_RUN_GUARD targets={allOutcomes.length} skipped=report-json"
  else if let some reportPath := cfg.reportJsonPath then
    let fp := System.FilePath.mk reportPath
    if let some parent := fp.parent then
      IO.FS.createDirAll parent
    IO.FS.writeFile fp (report.toJson.pretty ++ "\n")
    IO.println s!"[LEANPOO-ADAPTIVE-REPORT] wrote {reportPath}"

  IO.println s!"[LEANPOO-MODERN-ADAPTIVE-SUMMARY] profile={profile.name} backward_only={cfg.backwardOnly} filtered={filtered} noise_policy={profile.noisePolicy.tag} workers={cfg.workers} blocking_ok={blockingOk} targets={allOutcomes.length} passed={passedCount} failed_blocking={failedBlockingCount} mutants_blocking={mutBlockKilled}/{mutBlockTotal} exploratory_findings={findings.length} peak_rss_mb={peakRss} elapsed_ms={totalElapsed}"
  return if blockingOk then 0 else 1
