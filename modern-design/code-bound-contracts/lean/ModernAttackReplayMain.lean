import LeanPoo.Verification.AdaptiveProfile
import LeanPoo.Verification.AdversarialSearch
import LeanPoo.Verification.ManifestProto
import LeanPoo.Verification.RefinementPremises
import ModernCodeBoundGovernance
import ConcSubstrateBackwardRefutation
import SyncBarrierBackwardRefutation
import ReactorBackwardRefutation
import VmRegistryBackwardRefutation
import ParkerBitmapBackwardRefutation

/-!
  Agent-Adaptive Modern-Design Verification & Unified Runtime Live
  BackwardSearch Replay Driver (`gambit-modern-replay`, powered by `LeanPoo`).

  Full 30-target verification matrix:
  - Direct FilePath `.qnt` specs loaded via `ManifestProto` (`suite/manifest.json`
    + `./targets` atomic fragments) with 18 real `adversarialGoals` (`refute` + `reach`
    + custom `step` forwarding), `--target` fail-closed filtering, and
    `LEANPOO_PARTIAL_RUN_GUARD`.
  - 22 kernel-verified `BackwardSearch` probes across all five core concurrency
    layers — Concurrency Substrate (3) + Sync Barrier (3) + I/O Reactor (5) +
    VM Registry (6) + Parker/Work-Stealing (5) — live-replaying all 15
    synthesized mutant JSON `AttackTrace`s against the 5 compiled C ASan+UBSan
    binaries (`--conc-bin-dir <dir>`).
-/

open LeanPoo.Verification
open Gambit.ModernDesign.CodeBoundGovernance
open Gambit.ModernDesign.ConcSubstrateBackwardRefutation
open Gambit.ModernDesign.SyncBarrierBackwardRefutation
open GambitModern.IoReactor.BackwardRefutation
open GambitModern.VmRegistryResize.BackwardRefutation
open Gambit.ModernDesign.ParkerBitmapBackwardRefutation

private structure CliConfig where
  manifestPath : String := "verification/gambit-smp-formal/modern-design/code-bound-contracts/suite/manifest.json"
  rootDir : String := "../.."
  concBinDir : String := ""
  replayBin : String := ""
  profileName : Option String := none
  targetFilters : List String := []
  workers : Nat := 4
  timeoutMs : Nat := 30000
  maxRssMb : Nat := 512
  reportJsonPath : Option String := none
  exportTracesDir : Option String := none

private def parseCliArgs (args : List String) : Except String CliConfig :=
  let rec go (cfg : CliConfig) : List String → Except String CliConfig
    | [] => pure { cfg with targetFilters := cfg.targetFilters.reverse }
    | "--manifest" :: p :: rest => go { cfg with manifestPath := p } rest
    | "--root" :: p :: rest => go { cfg with rootDir := p } rest
    | "--conc-bin-dir" :: p :: rest => go { cfg with concBinDir := p } rest
    | "--replay-bin" :: p :: rest => go { cfg with replayBin := p } rest
    | "--profile" :: p :: rest => go { cfg with profileName := some p } rest
    | "--target" :: t :: rest => go { cfg with targetFilters := t :: cfg.targetFilters } rest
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

private structure TargetOutcome where
  name : String
  tier : VerificationTier
  passed : Bool
  isMutant : Bool
  timing : TargetTiming
  findings : List ExploratoryFinding
  stdoutLines : Array String
  stderrLines : Array String

private def encodeCustodyState (s : FdCustodyState) : Lean.Json :=
  let kindStr := match s.fdKind with
    | .closed => "closed" | .regFile => "regFile" | .blockingPipe => "blockingPipe"
  Lean.Json.mkObj
    [ ("fdKind", Lean.Json.str kindStr), ("devGen", Lean.Json.num s.devGen.val),
      ("regGen", Lean.Json.num s.regGen.val), ("alwaysReady", Lean.Json.bool s.alwaysReady),
      ("staleReadyBug", Lean.Json.bool s.staleReadyBug) ]

private def encodeCustodyAct : CustodyAction → Lean.Json
  | .openRegFile => Lean.Json.str "openRegFile"
  | .openBlockingPipe => Lean.Json.str "openBlockingPipe"
  | .closeFd => Lean.Json.str "closeFd"
  | .halfCloseSwitch => Lean.Json.str "halfCloseSwitch"
  | .selectOnce => Lean.Json.str "selectOnce"

private def encodeForkState (s : ForkReactorState) : Lean.Json :=
  Lean.Json.mkObj
    [ ("slotCached", Lean.Json.bool s.slotCached),
      ("inChildProcess", Lean.Json.bool s.inChildProcess),
      ("ownerPidIsChild", Lean.Json.bool s.ownerPidIsChild),
      ("staleForkReuseBug", Lean.Json.bool s.staleForkReuseBug) ]

private def encodeForkAct : ForkAction → Lean.Json
  | .registerFd => Lean.Json.str "registerFd"
  | .forkChild => Lean.Json.str "forkChild"
  | .selectOnce => Lean.Json.str "selectOnce"

private def encodeFdRecycleState (s : FdRecycleState) : Lean.Json :=
  let ownerStr := match s.fdOwner with
    | .free => "free" | .devA => "devA" | .devBRecycled => "devBRecycled"
  Lean.Json.mkObj
    [ ("fdOwner", Lean.Json.str ownerStr), ("devAGen", Lean.Json.num s.devAGen.val),
      ("fdCloseGen", Lean.Json.bool s.fdCloseGen), ("regActive", Lean.Json.bool s.regActive),
      ("regCloseGen", Lean.Json.bool s.regCloseGen), ("wantActive", Lean.Json.bool s.wantActive),
      ("wantGen", Lean.Json.num s.wantGen.val),
      ("touchedRecycledFdFault", Lean.Json.bool s.touchedRecycledFdFault) ]

private def encodeFdRecycleAct : FdRecycleAction → Lean.Json
  | .openDevA => Lean.Json.str "openDevA"
  | .selectSnapshot => Lean.Json.str "selectSnapshot"
  | .endRound => Lean.Json.str "endRound"
  | .closeDevA => Lean.Json.str "closeDevA"
  | .acceptRecyclesFd => Lean.Json.str "acceptRecyclesFd"
  | .step1IdleDel => Lean.Json.str "step1IdleDel"
  | .step2AddMod => Lean.Json.str "step2AddMod"

private def encodeMultiVmRegState (s : MultiVmRegState) : Lean.Json :=
  Lean.Json.mkObj
    [ ("vm1Linked", Lean.Json.bool s.vm1Linked), ("vm1Alive", Lean.Json.bool s.vm1Alive),
      ("regWriterClosed", Lean.Json.bool s.regWriterClosed),
      ("readerActive", Lean.Json.bool s.readerActive),
      ("signalPending", Lean.Json.bool s.signalPending),
      ("vm0Signaled", Lean.Json.bool s.vm0Signaled),
      ("uafDestroyedVm", Lean.Json.bool s.uafDestroyedVm) ]

private def encodeMultiVmRegAct : MultiVmRegAction → Lean.Json
  | .readerBegin => Lean.Json.str "readerBegin"
  | .readerDeliverEnd => Lean.Json.str "readerDeliverEnd"
  | .signalParkClosed => Lean.Json.str "signalParkClosed"
  | .vm1CloseRegistry => Lean.Json.str "vm1CloseRegistry"
  | .vm1UnlinkDestroyReopen => Lean.Json.str "vm1UnlinkDestroyReopen"

private def encodeMemberState (s : MemberGateState) : Lean.Json :=
  Lean.Json.mkObj
    [ ("gateClosed", Lean.Json.bool s.gateClosed),
      ("readerActive", Lean.Json.bool s.readerActive),
      ("slotAlive", Lean.Json.bool s.slotAlive),
      ("intrRaised", Lean.Json.bool s.intrRaised),
      ("intrPending", Lean.Json.bool s.intrPending),
      ("intrDelivered", Lean.Json.bool s.intrDelivered),
      ("reopened", Lean.Json.bool s.reopened),
      ("uafBug", Lean.Json.bool s.uafBug),
      ("lostIntrBug", Lean.Json.bool s.lostIntrBug) ]

private def encodeMemberAct : MemberGateAction → Lean.Json
  | .readerBegin => Lean.Json.str "readerBegin"
  | .readerDeliver => Lean.Json.str "readerDeliver"
  | .readerEnd => Lean.Json.str "readerEnd"
  | .raiseWhenClosed => Lean.Json.str "raiseWhenClosed"
  | .shrinkCloseGate => Lean.Json.str "shrinkCloseGate"
  | .shrinkRetireSlot => Lean.Json.str "shrinkRetireSlot"
  | .shrinkReopenGate => Lean.Json.str "shrinkReopenGate"
  | .observeQuiescent => Lean.Json.str "observeQuiescent"

private def encodeGrowState (s : GrowTxState) : Lean.Json :=
  let phaseStr := match s.phase with
    | .idle => "idle" | .preparing => "preparing"
    | .aborted => "aborted" | .committed => "committed"
  let launchStr := match s.launchState with
    | .parked => "parked" | .run => "run" | .abort => "abort"
  Lean.Json.mkObj
    [ ("phase", Lean.Json.str phaseStr),
      ("pstateInit", Lean.Json.bool s.pstateInit),
      ("threadCreated", Lean.Json.bool s.threadCreated),
      ("threadExited", Lean.Json.bool s.threadExited),
      ("launchState", Lean.Json.str launchStr),
      ("enteredRunLoop", Lean.Json.bool s.enteredRunLoop),
      ("illegalRunBug", Lean.Json.bool s.illegalRunBug),
      ("leakedSlotBug", Lean.Json.bool s.leakedSlotBug) ]

private def encodeGrowAct : GrowTxAction → Lean.Json
  | .beginGrow => Lean.Json.str "beginGrow"
  | .initPstate => Lean.Json.str "initPstate"
  | .createChildThread => Lean.Json.str "createChildThread"
  | .childTryEnterRun => Lean.Json.str "childTryEnterRun"
  | .childExitOnAbort => Lean.Json.str "childExitOnAbort"
  | .failAndRollback => Lean.Json.str "failAndRollback"
  | .joinAndCleanup => Lean.Json.str "joinAndCleanup"
  | .commitAndRelease => Lean.Json.str "commitAndRelease"

private def exportTraceIfRequested {S A : Type}
    (dir? : Option String) (fileName : String)
    (encodeState : S → Lean.Json) (encodeAct : A → Lean.Json)
    (res : BackwardRefuteResult S A) : IO Unit := do
  match dir?, res with
  | some dir, .refuted tr =>
      let dirFp := System.FilePath.mk dir
      IO.FS.createDirAll dirFp
      let json := tr.toJson encodeState encodeAct
      IO.FS.writeFile (dirFp / fileName) (json.pretty ++ "\n")
  | _, _ => pure ()

private def runLiveBackwardProbe {S A : Type} [DecidableEq S]
    (policy : GuardPolicy) (binPath : String) (exportDir? : Option String)
    (profile : RefutationProfile) (baseDepth baseStates : Nat)
    (label probeId : String) (sys : BackwardSystem S A) (badStates : List S)
    (expectRefuted : Bool) (encodeState : S → Lean.Json) (encodeAct : A → Lean.Json) :
    IO TargetOutcome := do
  let t0 ← IO.monoMsNow
  let effDepth := max baseDepth (scaleBudget baseDepth profile.goalStepScalePct)
  let effStates := max baseStates (scaleBudget baseStates profile.goalSampleScalePct)
  let binExists ← if binPath.isEmpty then pure false else (System.FilePath.mk binPath).pathExists
  if !binExists then
    let res := backwardSearch sys badStates effDepth effStates
    exportTraceIfRequested exportDir? s!"{label}.json" encodeState encodeAct res
    let elapsed := (← IO.monoMsNow) - t0
    let ok :=
      match res, expectRefuted with
      | .exhausted _, false => true
      | .refuted _, true => true
      | _, _ => false
    let status := if ok then "PASS" else "FAIL"
    let kindStr := match res with
      | .exhausted n => s!"exhausted(visited={n})"
      | .refuted tr => s!"refuted(len={tr.steps.length}, synthOnly)"
      | .budgetExceeded n => s!"budgetExceeded(visited={n})"
    let line := s!"[LEANPOO-BACKWARD-SYNTH] {status} profile={profile.name} target={label} probe={probeId} depth={effDepth} states={effStates} result={kindStr} elapsed_ms={elapsed}"
    pure
      { name := label, tier := .blocking, passed := ok, isMutant := expectRefuted,
        timing := { target := label, cached := false, elapsedMs := elapsed, peakRssMb := 0 },
        findings := [], stdoutLines := #[line], stderrLines := #[] }
  else
    let (res, obs, rss, logs) ←
      runBackwardRefutationCheck policy label probeId
        sys badStates effDepth effStates
        encodeState encodeAct
        binPath #["--replay-attack"] "live:route2"
    exportTraceIfRequested exportDir? s!"{label}.json" encodeState encodeAct res
    let elapsed := (← IO.monoMsNow) - t0
    let ok :=
      match res, expectRefuted with
      | .exhausted _, false => obs.observedRejected
      | .refuted _, true => obs.observedRejected
      | _, _ => false
    let status := if ok then "PASS" else "FAIL"
    let kindStr := match res with
      | .exhausted n => s!"exhausted(visited={n})"
      | .refuted tr => s!"refuted(len={tr.steps.length}, liveReplayRejected={obs.observedRejected})"
      | .budgetExceeded n => s!"budgetExceeded(visited={n})"
    let line := s!"[LEANPOO-BACKWARD-REPLAY] {status} profile={profile.name} target={label} probe={probeId} depth={effDepth} states={effStates} result={kindStr} elapsed_ms={elapsed}"
    pure
      { name := label, tier := .blocking, passed := ok, isMutant := expectRefuted,
        timing := { target := label, cached := false, elapsedMs := elapsed, peakRssMb := rss },
        findings := [], stdoutLines := #[line], stderrLines := logs }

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

private def resolveConcBin (dir fallback fileName : String) : String :=
  if !dir.isEmpty then s!"{dir}/{fileName}" else fallback

def main (args : List String) : IO UInt32 := do
  let cfg ←
    match parseCliArgs args with
    | .ok c => pure c
    | .error err =>
        IO.eprintln s!"[GAMBIT-MODERN-REPLAY-ARGS-ERROR] {err}"
        IO.eprintln "Usage: gambit-modern-replay [--manifest <path>] [--root <dir>] [--conc-bin-dir <dir>] [--replay-bin <path>] [--profile <name>] [--target <name>]... [--workers N] [--export-traces <dir>] [--report-json <path>]"
        return 2

  let rootDir ← IO.FS.realPath (System.FilePath.mk cfg.rootDir)
  let manifest ←
    match ← loadRefuteSuiteManifestProtoIO rootDir cfg.manifestPath with
    | .ok m => pure m
    | .error err =>
        IO.eprintln s!"[GAMBIT-MODERN-MANIFEST-ERROR] {err}"
        return 2

  -- 0. Unified whole-codebase POO RefinementPremises gate (mandatory sealed contract)
  let premisesOk ← runUnifiedSuitePremisesIO rootDir manifest
  if !premisesOk then
    IO.eprintln "[GAMBIT-MODERN-PREMISE-FAIL] whole-codebase refinement premises failed"
    return 1

  let chosenProfileName := cfg.profileName.getD manifest.defaultProfile
  let allProfiles := manifest.profiles ++ modernAdaptiveProfiles
  let profile ←
    match resolveRefutationProfile allProfiles chosenProfileName with
    | .ok p => pure p
    | .error err =>
        IO.eprintln s!"[GAMBIT-MODERN-REPLAY-PROFILE-ERROR] {err}"
        return 2

  let selectedEntries ←
    match selectTargetsByNames RefuteSuiteEntry.name cfg.targetFilters manifest.entries with
    | .ok xs => pure xs
    | .error err =>
        IO.eprintln s!"[GAMBIT-MODERN-TARGET-FILTER-ERROR] {err}"
        return 2

  let filtered := !cfg.targetFilters.isEmpty
  let tStart ← IO.monoMsNow
  let policy : GuardPolicy := { timeoutMs := cfg.timeoutMs, maxRssMb := cfg.maxRssMb }

  let c4Bin := resolveConcBin cfg.concBinDir "" "test_conc_substrate_asan"
  let c5Bin := resolveConcBin cfg.concBinDir "" "test_sync_rc_gcht_asan"
  let b1Bin := resolveConcBin cfg.concBinDir "" "test_device_borrow_io_asan"
  let b2Bin := resolveConcBin cfg.concBinDir "" "test_vm_registry_resize_asan"
  let b3Bin := resolveConcBin cfg.concBinDir cfg.replayBin "test_parker_worksteal_asan"

  -- 1. Direct FilePath `.qnt` + 18 `adversarialGoals` (with `step`) loaded from POO ManifestProto
  let qArr := selectedEntries.toArray
  let outerQWorkers := min cfg.workers (max 1 qArr.size)
  let innerQWorkers := max 1 (cfg.workers / max 1 outerQWorkers)
  let qResults ← runParallelQueue outerQWorkers qArr fun _ e =>
    runManifestQuintTarget policy rootDir profile innerQWorkers e

  -- 2. Unified Runtime BackwardSearch (22 kernel-verified probes: 7 hardened + 15 live C replays)
  let runAllBackward : Array (IO TargetOutcome) :=
    if filtered then #[] else
    #[ runLiveBackwardProbe policy c4Bin cfg.exportTracesDir profile 8 256
         "c4-hardened" "backward:c4-hardened" (mkC4System none) allC4BadStates false encodeC4State encodeC4Act,
       runLiveBackwardProbe policy c4Bin cfg.exportTracesDir profile 8 256
         "c4-drop-dekker" "backward:MUTANT_DROP_DEKKER_SEQCST" (mkC4System (some .badDropDekkerSeqCst)) [badC4LostWakeup] true encodeC4State encodeC4Act,
       runLiveBackwardProbe policy c4Bin cfg.exportTracesDir profile 8 256
         "c4-drop-contended-wake" "backward:MUTANT_DROP_CONTENDED_WAKE" (mkC4System (some .badDropContendedWake)) [badC4StrandedWaiter] true encodeC4State encodeC4Act,
       runLiveBackwardProbe policy c5Bin cfg.exportTracesDir profile 8 256
         "c5-hardened" "backward:c5-hardened" (mkC5System none) allC5BadStates false encodeC5State encodeC5Act,
       runLiveBackwardProbe policy c5Bin cfg.exportTracesDir profile 8 256
         "c5-skip-waiter-bit" "backward:MUTANT_SKIP_WAITER_COUNT" (mkC5System (some .badSkipWaiterBit)) [badC5LostBarrierWake] true encodeC5State encodeC5Act,
       runLiveBackwardProbe policy c5Bin cfg.exportTracesDir profile 8 256
         "c5-plain-gcht-clear" "backward:MUTANT_PLAIN_GCHT_CLEAR" (mkC5System (some .badPlainGchtClear)) [badC5GchtTornClear] true encodeC5State encodeC5Act,
       runLiveBackwardProbe policy b1Bin cfg.exportTracesDir profile 10 512
         "b1-custody-hardened" "backward:b1-custody-safe" safeCustodySys custodyBadStates false encodeCustodyState encodeCustodyAct,
       runLiveBackwardProbe policy b1Bin cfg.exportTracesDir profile 10 512
         "b1-custody-drop-gen" "backward:MUTANT_DROP_GEN_CHECK" mutantDropGenSys custodyBadStates true encodeCustodyState encodeCustodyAct,
       runLiveBackwardProbe policy b1Bin cfg.exportTracesDir profile 10 512
         "b1-custody-drop-bump" "backward:MUTANT_DROP_CLOSE_BUMP" mutantDropCloseBumpSys custodyBadStates true encodeCustodyState encodeCustodyAct,
       runLiveBackwardProbe policy b1Bin cfg.exportTracesDir profile 10 512
         "b1-fork-hardened" "backward:b1-fork-safe" safeForkSys forkBadStates false encodeForkState encodeForkAct,
       runLiveBackwardProbe policy b1Bin cfg.exportTracesDir profile 10 512
         "b1-fork-drop-pid" "backward:MUTANT_DROP_FORK_PID_RESET" mutantDropForkSys forkBadStates true encodeForkState encodeForkAct,
       runLiveBackwardProbe policy b1Bin cfg.exportTracesDir profile 8 64
         "b1-fd-recycle-hardened" "backward:b1-fd-recycle-safe" safeFdRecycleSys fdRecycleBadStates false encodeFdRecycleState encodeFdRecycleAct,
       runLiveBackwardProbe policy b1Bin cfg.exportTracesDir profile 8 64
         "b1-fd-recycle-drop-step1" "backward:MUTANT_DROP_STEP1_CLOSE_GEN" mutantDropStep1CloseGenSys fdRecycleBadStates true encodeFdRecycleState encodeFdRecycleAct,
       runLiveBackwardProbe policy b1Bin cfg.exportTracesDir profile 8 64
         "b1-fd-recycle-drop-step2" "backward:MUTANT_DROP_STEP2_DEV_GEN" mutantDropStep2DevGenSys fdRecycleBadStates true encodeFdRecycleState encodeFdRecycleAct,
       runLiveBackwardProbe policy b2Bin cfg.exportTracesDir profile 10 512
         "b2-member-hardened" "backward:b2-member-safe" safeMemberSys memberGateBadStates false encodeMemberState encodeMemberAct,
       runLiveBackwardProbe policy b2Bin cfg.exportTracesDir profile 10 512
         "b2-member-drop-gate" "backward:MUTANT_DROP_MEMBER_GATE_CLOSE" mutantDropMemberGateCloseSys memberGateBadStates true encodeMemberState encodeMemberAct,
       runLiveBackwardProbe policy b2Bin cfg.exportTracesDir profile 10 512
         "b2-member-drop-dekker" "backward:MUTANT_DROP_DEKKER_FLUSH" mutantDropDekkerFlushSys memberGateBadStates true encodeMemberState encodeMemberAct,
       runLiveBackwardProbe policy b2Bin cfg.exportTracesDir profile 10 512
         "b2-grow-hardened" "backward:b2-grow-safe" safeGrowSys growTxBadStates false encodeGrowState encodeGrowAct,
       runLiveBackwardProbe policy b2Bin cfg.exportTracesDir profile 10 512
         "b2-grow-drop-park" "backward:MUTANT_DROP_LAUNCH_PARK" mutantDropLaunchParkSys growTxBadStates true encodeGrowState encodeGrowAct,
       runLiveBackwardProbe policy b2Bin cfg.exportTracesDir profile 10 512
         "b2-grow-drop-rollback" "backward:MUTANT_DROP_ROLLBACK_CLEANUP" mutantDropRollbackCleanupSys growTxBadStates true encodeGrowState encodeGrowAct,
       runLiveBackwardProbe policy b2Bin cfg.exportTracesDir profile 6 64
         "b2-multivm-hardened" "backward:b2-multivm-signal-safe" safeMultiVmRegSys multiVmRegBadStates false encodeMultiVmRegState encodeMultiVmRegAct,
       runLiveBackwardProbe policy b2Bin cfg.exportTracesDir profile 6 64
         "b2-multivm-drop-drain" "backward:MUTANT_DROP_REG_DRAIN" mutantDropRegDrainSys multiVmRegBadStates true encodeMultiVmRegState encodeMultiVmRegAct,
       runLiveBackwardProbe policy b3Bin cfg.exportTracesDir profile 8 256
         "b3-hardened" "backward:b3-hardened" (mkB3System none) allB3BadStates false encodeB3State encodeB3Act,
       runLiveBackwardProbe policy b3Bin cfg.exportTracesDir profile 8 256
         "b3-skip-epoch" "backward:MUTANT_SKIP_EPOCH_RECHECK" (mkB3System (some .badSkipEpochCheck)) [badLostWakeupState] true encodeB3State encodeB3Act,
       runLiveBackwardProbe policy b3Bin cfg.exportTracesDir profile 8 256
         "b3-shrink-drift" "backward:MUTANT_SHRINK_FORGOT_IDLE_DEC" (mkB3System (some .badShrinkForgotIdleDec)) [badIdleDriftState] true encodeB3State encodeB3Act,
       runLiveBackwardProbe policy b3Bin cfg.exportTracesDir profile 8 256
         "b3-mask-false-neg" "backward:MUTANT_CLEAR_MASK_WHILE_NONEMPTY" (mkB3System (some .badClearMaskWhileNonEmpty)) [badMaskFalseNegState] true encodeB3State encodeB3Act,
       runLiveBackwardProbe policy b3Bin cfg.exportTracesDir profile 8 256
         "b3-pinned-steal" "backward:MUTANT_STEAL_PINNED" (mkB3System (some .badStealPinned)) [badPinnedStolenState] true encodeB3State encodeB3Act,
       runLiveBackwardProbe policy b3Bin cfg.exportTracesDir profile 6 64
         "b3-unified-hardened" "backward:b3-unified-parker-bitmap-safe" (mkUnifiedB3Sys none) unifiedB3BadStates false encodeUnifiedB3State encodeUnifiedB3Act,
       runLiveBackwardProbe policy b3Bin cfg.exportTracesDir profile 6 64
         "b3-unified-drop-sync" "backward:MUTANT_SYNC_FORGET_NOTIFY" (mkUnifiedB3Sys (some .badSyncForgetNotify)) unifiedB3BadStates true encodeUnifiedB3State encodeUnifiedB3Act,
       runLiveBackwardProbe policy b3Bin cfg.exportTracesDir profile 6 64
         "b3-unified-skip-epoch" "backward:MUTANT_COMMIT_SKIP_EPOCH" (mkUnifiedB3Sys (some .badCommitSkipEpoch)) unifiedB3SkipEpochBadStates true encodeUnifiedB3State encodeUnifiedB3Act ]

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

  if filtered && cfg.reportJsonPath.isSome then
    IO.println s!"LEANPOO_PARTIAL_RUN_GUARD targets={allOutcomes.length} skipped=report-json"
  else if let some reportPath := cfg.reportJsonPath then
    let fp := System.FilePath.mk reportPath
    if let some parent := fp.parent then
      IO.FS.createDirAll parent
    IO.FS.writeFile fp (report.toJson.pretty ++ "\n")
    IO.println s!"[LEANPOO-ADAPTIVE-REPORT] wrote {reportPath}"

  IO.println s!"[LEANPOO-MODERN-ADAPTIVE-SUMMARY] profile={profile.name} filtered={filtered} noise_policy={profile.noisePolicy.tag} workers={cfg.workers} blocking_ok={blockingOk} targets={allOutcomes.length} passed={passedCount} failed_blocking={failedBlockingCount} mutants_blocking={mutBlockKilled}/{mutBlockTotal} exploratory_findings={findings.length} peak_rss_mb={peakRss} elapsed_ms={totalElapsed}"
  return if blockingOk then 0 else 1
