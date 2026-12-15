import LeanPoo.Verification.AdaptiveProfile
import LeanPoo.Verification.AdversarialSearch
import ModernCodeBoundGovernance
import B3BackwardRefutation

/-!
  Agent-Adaptive Modern-Design Verification & Live BackwardSearch Replay Driver
  (`gambit-modern-replay`, powered by `LeanPoo` `24a4f8d` Adaptive API).

  Capabilities:
  1. Declarative `--profile <name>` selection (`gambit-inner-loop`, `conservative`,
     `balanced`, `aggressive`, `gambit-deep-hunt`) scaling `.qnt` loader simulation
     budgets, `BackwardSearch` exploration depth/state bounds, and `NoisePolicy`
     signal/noise triage without modifying specs or tests.
  2. Dynamic work-stealing parallel execution via `LeanPoo.Verification.runParallelQueue`
     across all direct FilePath `.qnt` specs (`runDirectQuintSpecCheckWithProfile`)
     and all live `BackwardSearch` JSON `AttackTrace` replays against compiled C
     binaries under `ProcessGuard`.
  3. Machine-readable `--report-json <path>` telemetry (`leanpoo.verification-report.v1`)
     for automated AI-agent intensity adaptation and triage.
-/

open LeanPoo.Verification
open Gambit.ModernDesign.CodeBoundGovernance
open Gambit.ModernDesign.B3BackwardRefutation

private structure CliConfig where
  replayBin : String := ""
  profileName : String := "balanced"
  workers : Nat := 4
  timeoutMs : Nat := 30000
  maxRssMb : Nat := 512
  reportJsonPath : Option String := none

private def parseCliArgs (args : List String) : Except String CliConfig :=
  let rec go (cfg : CliConfig) : List String → Except String CliConfig
    | [] => pure cfg
    | "--replay-bin" :: p :: rest => go { cfg with replayBin := p } rest
    | "--profile" :: p :: rest => go { cfg with profileName := p } rest
    | "--workers" :: n :: rest =>
        go { cfg with workers := max 1 (n.toNat?.getD cfg.workers) } rest
    | "--timeout-ms" :: n :: rest =>
        go { cfg with timeoutMs := max 1000 (n.toNat?.getD cfg.timeoutMs) } rest
    | "--max-rss-mb" :: n :: rest =>
        go { cfg with maxRssMb := max 64 (n.toNat?.getD cfg.maxRssMb) } rest
    | "--report-json" :: p :: rest =>
        go { cfg with reportJsonPath := some p } rest
    | p :: rest =>
        if !p.startsWith "-" && cfg.replayBin.isEmpty then
          go { cfg with replayBin := p } rest
        else
          throw s!"Unknown flag or unexpected argument: {p}"
  go {} args

private structure QuintSpecTarget where
  name : String
  relPath : String
  mainMod : String
  tier : VerificationTier := .blocking

private structure BackwardReplayTarget where
  label : String
  probeId : String
  sys : BackwardSystem B3State B3Act
  badStates : List B3State
  expectRefuted : Bool
  tier : VerificationTier := .blocking

private structure TargetOutcome where
  name : String
  tier : VerificationTier
  passed : Bool
  isMutant : Bool
  timing : TargetTiming
  findings : List ExploratoryFinding
  stdoutLines : Array String
  stderrLines : Array String

private def runQuintTarget
    (policy : GuardPolicy)
    (rootDir : System.FilePath)
    (profile : RefutationProfile)
    (innerWorkers : Nat)
    (t : QuintSpecTarget) : IO TargetOutcome := do
  let t0 ← IO.monoMsNow
  let (obs, _att, findings, rss, logs) ←
    runDirectQuintSpecCheckWithProfile
      policy rootDir t.name t.relPath t.mainMod [] "live:b3-c10" profile innerWorkers
  let elapsed := (← IO.monoMsNow) - t0
  let ok := !obs.isEmpty && obs.all (fun o => o.satisfied "live:b3-c10")
  let status := if ok then "PASS" else "FAIL"
  let line := s!"[LEANPOO-DIRECT-QUINT] {status} profile={profile.name} tier={t.tier.tag} target={t.name} file={t.relPath} checks={obs.length} sim={profile.quintSimSamples} mutSim={profile.quintMutantSamples} elapsed_ms={elapsed}"
  pure
    { name := t.name
      tier := t.tier
      passed := ok
      isMutant := false
      timing := { target := t.name, cached := false, elapsedMs := elapsed, peakRssMb := rss }
      findings := findings
      stdoutLines := #[line]
      stderrLines := logs }

private def runBackwardTarget
    (policy : GuardPolicy)
    (replayBin : String)
    (profile : RefutationProfile)
    (t : BackwardReplayTarget) : IO TargetOutcome := do
  let t0 ← IO.monoMsNow
  -- Preserve blocking completeness floor (>= 8 depth, >= 256 states) while
  -- scaling deeper under aggressive/deep-hunt profiles.
  let effDepth := max 8 (scaleBudget 8 profile.goalStepScalePct)
  let effStates := max 256 (scaleBudget 256 profile.goalSampleScalePct)
  let (res, obs, rss, logs) ←
    runBackwardRefutationCheck policy t.label t.probeId
      t.sys t.badStates effDepth effStates
      encodeB3State encodeB3Act
      replayBin #["--replay-attack"] "live:b3-c10"
  let elapsed := (← IO.monoMsNow) - t0
  let ok :=
    match res, t.expectRefuted with
    | .exhausted _, false => obs.observedRejected
    | .refuted _,   true  => obs.observedRejected
    | _,            _     => false
  let status := if ok then "PASS" else "FAIL"
  let kindStr := match res with
    | .exhausted n => s!"exhausted(visited={n})"
    | .refuted tr  => s!"refuted(len={tr.steps.length}, liveReplayRejected={obs.observedRejected})"
    | .budgetExceeded n => s!"budgetExceeded(visited={n})"
  let line := s!"[LEANPOO-BACKWARD-REPLAY] {status} profile={profile.name} tier={t.tier.tag} target={t.label} probe={t.probeId} depth={effDepth} states={effStates} result={kindStr} elapsed_ms={elapsed}"
  let extraFindings : List ExploratoryFinding :=
    if !ok && !(FindingTriage.blocksGate profile.noisePolicy { tier := t.tier, passed := false }) then
      [{ target := t.label, kind := "backward-replay", probeId := t.probeId, detail := kindStr }]
    else
      []
  pure
    { name := t.label
      tier := t.tier
      passed := ok
      isMutant := t.expectRefuted
      timing := { target := t.label, cached := false, elapsedMs := elapsed, peakRssMb := rss }
      findings := extraFindings
      stdoutLines := #[line]
      stderrLines := logs }

def main (args : List String) : IO UInt32 := do
  let cfg ←
    match parseCliArgs args with
    | .ok c => pure c
    | .error err =>
        IO.eprintln s!"[GAMBIT-MODERN-REPLAY-ARGS-ERROR] {err}"
        IO.eprintln "Usage: gambit-modern-replay --replay-bin <path> [--profile <name>] [--workers N] [--timeout-ms N] [--max-rss-mb N] [--report-json <path>]"
        return 2
  if cfg.replayBin.isEmpty then
    IO.eprintln "Usage: gambit-modern-replay --replay-bin <path> [--profile <name>] [--workers N] [--report-json <path>]"
    return 2
  let profile ←
    match resolveRefutationProfile modernAdaptiveProfiles cfg.profileName with
    | .ok p => pure p
    | .error err =>
        IO.eprintln s!"[GAMBIT-MODERN-REPLAY-PROFILE-ERROR] {err} (custom: gambit-inner-loop, gambit-deep-hunt)"
        return 2

  let tStart ← IO.monoMsNow
  let policy : GuardPolicy := { timeoutMs := cfg.timeoutMs, maxRssMb := cfg.maxRssMb }
  let rootDir : System.FilePath := ⟨"."⟩

  -- 1. Direct FilePath `.qnt` specs across B1 (I/O Reactor), B2 (VM Registry/Resize),
  --    and B3 (Epoch Parker + Core Work-Stealing) loaded straight from disk.
  let qSpecs : Array QuintSpecTarget :=
    #[ { name := "b3-epoch-parker-arch",
         relPath := "modern-design/heterogeneous-parker-and-affinity/quint/epoch_parker_affinity_arch.qnt",
         mainMod := "epoch_parker_affinity_arch" },
       { name := "b3-core-worksteal-arch",
         relPath := "modern-design/work-stealing/quint/core_btq_worksteal_arch.qnt",
         mainMod := "core_btq_worksteal_arch" },
       { name := "b2-vm-registry",
         relPath := "modern-design/vm-registry-and-resize-transaction/quint/vm_registry.qnt",
         mainMod := "vm_registry" },
       { name := "b2-vm-resize-tx",
         relPath := "modern-design/vm-registry-and-resize-transaction/quint/vm_resize_transaction.qnt",
         mainMod := "vm_resize_transaction" },
       { name := "b1-native-device-monitor",
         relPath := "modern-design/io-reactor/quint/native_device_monitor.qnt",
         mainMod := "native_device_monitor" },
       { name := "b1-process-reap-custody",
         relPath := "modern-design/io-reactor/quint/smp_process_reap_custody.qnt",
         mainMod := "smp_process_reap_custody" } ]

  -- 2. Kernel-verified BackwardSearch + live JSON AttackTrace replays against C binary.
  let bTargets : Array BackwardReplayTarget :=
    #[ { label := "b3-hardened",
         probeId := "backward:b3-hardened",
         sys := mkB3System none,
         badStates := allB3BadStates,
         expectRefuted := false },
       { label := "b3-skip-epoch",
         probeId := "backward:MUTANT_SKIP_EPOCH_RECHECK",
         sys := mkB3System (some .badSkipEpochCheck),
         badStates := [badLostWakeupState],
         expectRefuted := true },
       { label := "b3-shrink-drift",
         probeId := "backward:MUTANT_SHRINK_FORGOT_IDLE_DEC",
         sys := mkB3System (some .badShrinkForgotIdleDec),
         badStates := [badIdleDriftState],
         expectRefuted := true },
       { label := "b3-mask-false-neg",
         probeId := "backward:MUTANT_CLEAR_MASK_WHILE_NONEMPTY",
         sys := mkB3System (some .badClearMaskWhileNonEmpty),
         badStates := [badMaskFalseNegState],
         expectRefuted := true },
       { label := "b3-pinned-steal",
         probeId := "backward:MUTANT_STEAL_PINNED",
         sys := mkB3System (some .badStealPinned),
         badStates := [badPinnedStolenState],
         expectRefuted := true } ]

  let outerQWorkers := min cfg.workers qSpecs.size
  let innerQWorkers := max 1 (cfg.workers / max 1 outerQWorkers)
  let qResults ← runParallelQueue outerQWorkers qSpecs fun _ t =>
    runQuintTarget policy rootDir profile innerQWorkers t
  let bResults ← runParallelQueue (min cfg.workers bTargets.size) bTargets fun _ t =>
    runBackwardTarget policy cfg.replayBin profile t

  let mut allOutcomes : List TargetOutcome := []
  let mut taskFailed := false
  for i in [0:qSpecs.size] do
    match qResults[i]? with
    | some (.ok o) => allOutcomes := allOutcomes ++ [o]
    | some (.error err) =>
        taskFailed := true
        IO.eprintln s!"[QUINT-QUEUE-ERROR] idx={i} err={err}"
    | none => taskFailed := true
  for i in [0:bTargets.size] do
    match bResults[i]? with
    | some (.ok o) => allOutcomes := allOutcomes ++ [o]
    | some (.error err) =>
        taskFailed := true
        IO.eprintln s!"[BACKWARD-QUEUE-ERROR] idx={i} err={err}"
    | none => taskFailed := true

  let mut passedCount : Nat := 0
  let mut failedBlockingCount : Nat := 0
  let mut mutBlockTotal : Nat := 0
  let mut mutBlockKilled : Nat := 0
  let mut mutExpTotal : Nat := 0
  let mut mutExpKilled : Nat := 0
  let mut peakRss : Nat := 0
  let mut timings : List TargetTiming := []
  let mut findings : List ExploratoryFinding := []

  for o in allOutcomes do
    for l in o.stderrLines do IO.eprintln l
    for l in o.stdoutLines do IO.println l
    if o.timing.peakRssMb > peakRss then peakRss := o.timing.peakRssMb
    timings := timings ++ [o.timing]
    findings := findings ++ o.findings
    if o.isMutant then
      match o.tier with
      | .blocking =>
          mutBlockTotal := mutBlockTotal + 1
          if o.passed then mutBlockKilled := mutBlockKilled + 1
      | .exploratory =>
          mutExpTotal := mutExpTotal + 1
          if o.passed then mutExpKilled := mutExpKilled + 1
    let triage : FindingTriage := { tier := o.tier, passed := o.passed }
    if o.passed then
      passedCount := passedCount + 1
    else if triage.blocksGate profile.noisePolicy then
      failedBlockingCount := failedBlockingCount + 1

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
      mutantsExploratoryKilled := mutExpKilled
      mutantsExploratoryTotal := mutExpTotal
      exploratoryFindings := findings
      targetTimings := timings
      peakRssMb := peakRss
      elapsedMs := totalElapsed }

  if let some reportPath := cfg.reportJsonPath then
    let fp := System.FilePath.mk reportPath
    if let some parent := fp.parent then
      IO.FS.createDirAll parent
    IO.FS.writeFile fp (report.toJson.pretty ++ "\n")
    IO.println s!"[LEANPOO-ADAPTIVE-REPORT] wrote {reportPath}"

  IO.println s!"[LEANPOO-MODERN-ADAPTIVE-SUMMARY] profile={profile.name} noise_policy={profile.noisePolicy.tag} workers={cfg.workers} blocking_ok={blockingOk} targets={allOutcomes.length} passed={passedCount} failed_blocking={failedBlockingCount} mutants_blocking={mutBlockKilled}/{mutBlockTotal} exploratory_findings={findings.length} peak_rss_mb={peakRss} elapsed_ms={totalElapsed}"
  if blockingOk then
    return 0
  else
    return 1
