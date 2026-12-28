import LeanPoo.Verification.AdaptiveProfile
import LeanPoo.Verification.AdversarialSearch
import CrossLayerSeamRefutation
import RuntimeLayerSeamRefutation
import ConcSubstrateBackwardRefutation
import SyncBarrierBackwardRefutation
import ReactorBackwardRefutation
import VmRegistryBackwardRefutation
import ParkerBitmapBackwardRefutation
import NurseryBarrierBackwardRefutation
import EagerEscapePromotionRefinement
import ConcurrentMajorBackwardRefutation
import DlgAsyncHandshakeRefinement
import ImSync1BloomAndHotCardRefinement
import ConcurrentSweepTeardownRefinement
import GcPolicyAndCompactionRefinement
import IdleEnlistCrossoverAndBarrierRefinement
import TwoTierAdaptiveGcRefinement
import IncrementalRemarkAsyncSweepRefinement
import ZeroGcHotpathIsolationRefinement
import ZeroGcSpscRingRefinement
import ZeroGcMpscRingRefinement
import ZeroGcBatchAndFutexRefinement
import ZeroGcSpmcBroadcastRefinement
import ZeroGcSlabPoolRefinement
import ZeroGcSlabShardedRefinement
import ZeroGcSlabFdIoRefinement
import ZeroGcSlabFdIovRefinement
import ZeroGcStaticAllocSoundness
import ZeroGcPollerReactorSoundness
import ZeroGcCrossModuleSoundness
import ZeroGcUnboxedAbiSoundness
import ZeroGcEscapeAndScratchSoundness
import ZeroGcBareMetalProfileSoundness
import ZeroGcCrossLayerSeamRefutation
import ZeroGcShmAttachSoundness
import GcLeafSkipPlabSweepSoundness
import ZeroGcShmBroadcastSlabAndReentrantArenaSoundness
import GcDirtySecHintsAndMaxHeapSoundness
import ZeroGcStructValuesSroaAndShmTypedSoundness
import GcCleanupBarrierRemarkHintsAndLocalLifoSoundness
import ZeroGcShmSpanBorrowAndCrossModuleArenaSoundness
import GcSweepMarkBitPreclearAndShmRingSpanSoundness
import GcHoleHintsO1FinalizeAndTypedShmBcastSoundness
import GcEvacHintsYoungWatermarkAndMvSubsliceSoundness
import GcSentinelWbEvacRemsetAndDirectIpcSoundness
import UnifiedGcHeapRefinement
import ImmixEvacBackwardRefutation
import EffectHandlerBackwardRefutation
import GeneratorUnwindBackwardRefutation
import Srfi226BackwardRefutation
import WorkStealingBackwardRefutation
import ShardedTgroupSatbLifoRefinement
import HeapSizingTailHoleAndCrossoverRefinement
import FiberChannelBackwardRefutation
import WaiterKernelBackwardRefutation
import SymkeyLockfreeSeqlockRefutation
import Srfi226DualModeAndBiWeakRefutation
import ConcurrentStillSweepAndSurvRoleRefutation
import LazySymkeyCasAndRangeBarrierRefutation
import StillVectorCardBitmapAndOverflowRefutation
import StickyHotCardsAndGchtBitmapRefutation
import CanonicalLineImmixRefutation
import MatureRhsEnlistAndHandoffRefutation
import PerWindowNurserySoloLeaseAndStickyEvacRefutation
import OrthogonalStillLedgerAndSweepRefutation
import DirtyGloRemsetAndLockfreeDrainRefutation

/-!
  Unified 80-Probe `BackwardSearch` Registry & Dual JSON / Scheme S-Expression
  `AttackTrace` Exporter (`Gambit.PrTracks.BackwardProbeRegistry`).

  Implements Tier 2 of the LeanPoo 3-tier verification integration architecture:
  every synthesized counterexample exports both:
  - `<probe>.json`: universal JSON action trace for C/ASan+UBSan or external
    `--replay-attack` binaries.
  - `<probe>.scm`: Scheme S-expression `(attack-trace (probe ...) (length ...) (actions (...)))`
    readable directly by Gambit Scheme `(read)` in a lightweight ~10-line test
    dispatcher with zero JSON parser and zero standalone conformance harness.
-/

namespace Gambit.PrTracks.BackwardProbeRegistry

open LeanPoo.Verification
open Gambit.Common.CrossLayerSeamRefutation
open Gambit.Common.RuntimeLayerSeamRefutation
open Gambit.PrTracks.ConcSubstrateBackwardRefutation
open Gambit.PrTracks.SyncBarrierBackwardRefutation
open GambitProduction.IoReactor.BackwardRefutation
open GambitProduction.VmRegistryResize.BackwardRefutation
open Gambit.PrTracks.ParkerBitmapBackwardRefutation
open Gambit.PrTracks.NurseryBarrierBackwardRefutation
open Gambit.PrTracks.EagerEscapePromotionRefinement
open Gambit.PrTracks.ConcurrentMajorBackwardRefutation
open Gambit.PrTracks.DlgAsyncHandshakeRefinement
open Gambit.PrTracks.ImSync1BloomAndHotCardRefinement
open Gambit.PrTracks.ConcurrentSweepTeardownRefinement
open Gambit.PrTracks.GcPolicyAndCompactionRefinement
open Gambit.PrTracks.IdleEnlistCrossoverAndBarrierRefinement
open Gambit.PrTracks.TwoTierAdaptiveGcRefinement
open Gambit.PrTracks.ShardedTgroupSatbLifoRefinement
open Gambit.PrTracks.HeapSizingTailHoleAndCrossoverRefinement
open Gambit.PrTracks.IncrementalRemarkAsyncSweepRefinement
open Gambit.PrTracks.ZeroGcHotpathIsolationRefinement
open Gambit.PrTracks.ZeroGcSpscRingRefinement
open Gambit.PrTracks.ZeroGcMpscRingRefinement
open Gambit.PrTracks.SymkeyLockfreeSeqlockRefutation
open Gambit.PrTracks.Srfi226DualModeAndBiWeakRefutation
open Gambit.PrTracks.ConcurrentStillSweepAndSurvRoleRefutation
open Gambit.PrTracks.LazySymkeyCasAndRangeBarrierRefutation
open Gambit.PrTracks.StillVectorCardBitmapAndOverflowRefutation
open Gambit.PrTracks.StickyHotCardsAndGchtBitmapRefutation
open Gambit.PrTracks.CanonicalLineImmixRefutation
open Gambit.PrTracks.MatureRhsEnlistAndHandoffRefutation
open Gambit.PrTracks.PerWindowNurserySoloLeaseAndStickyEvacRefutation
open Gambit.PrTracks.OrthogonalStillLedgerAndSweepRefutation
open Gambit.PrTracks.DirtyGloRemsetAndLockfreeDrainRefutation
open Gambit.PrTracks.ZeroGcBatchAndFutexRefinement
open Gambit.PrTracks.ZeroGcSpmcBroadcastRefinement
open Gambit.PrTracks.ZeroGcSlabPoolRefinement
open Gambit.PrTracks.ZeroGcSlabShardedRefinement
open Gambit.PrTracks.ZeroGcSlabFdIoRefinement
open Gambit.PrTracks.ZeroGcSlabFdIovRefinement
open Gambit.PrTracks.ZeroGcStaticAllocSoundness
open Gambit.PrTracks.ZeroGcPollerReactorSoundness
open Gambit.PrTracks.ZeroGcCrossModuleSoundness
open Gambit.PrTracks.ZeroGcUnboxedAbiSoundness
open Gambit.PrTracks.ZeroGcEscapeAndScratchSoundness
open Gambit.PrTracks.ZeroGcBareMetalProfileSoundness
open Gambit.PrTracks.ZeroGcCrossLayerSeamRefutation
open Gambit.PrTracks.ZeroGcShmAttachSoundness
open GambitProductionDesign.GcLeafSkipPlabSweep
open GambitProductionDesign.ZeroGcShmBroadcastSlabAndReentrantArena
open GambitProductionDesign.GcDirtySecHintsAndMaxHeap
open GambitProductionDesign.ZeroGcStructValuesShmTyped
open GambitProductionDesign.GcCleanupBarrierRemarkHintsAndLocalLifo
open GambitProductionDesign.ZeroGcShmSpanBorrowAndCrossModuleArena
open GambitProductionDesign.GcSweepPreclearAndShmRingSpan
open GambitProductionDesign.GcHoleHintsO1FinalizeAndTypedShmBcast
open GambitProductionDesign.GcEvacHintsYoungWatermarkAndMvSubslice
open GambitProductionDesign.GcSentinelWbEvacRemsetAndDirectIpc
open GambitProductionDesign.UnifiedGcHeapRefinement
open Gambit.PrTracks.ImmixEvacBackwardRefutation
open Gambit.PrTracks.EffectHandlerBackwardRefutation
open Gambit.PrTracks.GeneratorUnwindBackwardRefutation
open Gambit.PrTracks.Srfi226BackwardRefutation
open Gambit.PrTracks.WorkStealingBackwardRefutation
open Gambit.PrTracks.FiberChannelBackwardRefutation
open Gambit.PrTracks.WaiterKernelBackwardRefutation

structure TargetOutcome where
  name : String
  tier : VerificationTier
  passed : Bool
  isMutant : Bool
  timing : TargetTiming
  findings : List ExploratoryFinding
  stdoutLines : Array String
  stderrLines : Array String

private def jsonStrOrCompact (j : Lean.Json) : String :=
  match j with
  | .str s => s
  | other => other.compress

/-- Render a synthesized `AttackTrace` as a Scheme S-expression so Gambit Scheme
    tests can `(read)` and dispatch explicit action symbols directly. -/
def attackTraceToSexpr {S A : Type} (label : String)
    (encodeAct : A → Lean.Json) (tr : AttackTrace S A) : String :=
  let acts := tr.steps.map (fun st => jsonStrOrCompact (encodeAct st.1))
  let actList := String.intercalate " " acts
  s!";; Synthesized by LeanPoo BackwardSearch (0 sorryAx, 0 native_decide)\n(attack-trace\n  (probe \"{label}\")\n  (length {tr.steps.length})\n  (actions ({actList})))\n"

private def exportTraceIfRequested {S A : Type}
    (dir? : Option String) (label : String)
    (encodeState : S → Lean.Json) (encodeAct : A → Lean.Json)
    (res : BackwardRefuteResult S A) : IO Unit := do
  match dir?, res with
  | some dir, .refuted tr =>
      let dirFp := System.FilePath.mk dir
      IO.FS.createDirAll dirFp
      let json := tr.toJson encodeState encodeAct
      IO.FS.writeFile (dirFp / s!"{label}.json") (json.pretty ++ "\n")
      IO.FS.writeFile (dirFp / s!"{label}.scm") (attackTraceToSexpr label encodeAct tr)
  | _, _ => pure ()

def runLiveBackwardProbe {S A : Type} [DecidableEq S]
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
    exportTraceIfRequested exportDir? label encodeState encodeAct res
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
        binPath #["--replay-attack"] "live:pr-tracks"
    exportTraceIfRequested exportDir? label encodeState encodeAct res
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

/-! ## JSON Encoders for SMP Core & Cross-Layer Seam Models -/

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
    [ ("gateClosed", Lean.Json.bool s.gateClosed), ("readerActive", Lean.Json.bool s.readerActive),
      ("slotAlive", Lean.Json.bool s.slotAlive), ("intrRaised", Lean.Json.bool s.intrRaised),
      ("intrPending", Lean.Json.bool s.intrPending), ("intrDelivered", Lean.Json.bool s.intrDelivered),
      ("reopened", Lean.Json.bool s.reopened), ("uafBug", Lean.Json.bool s.uafBug),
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
    | .idle => "idle" | .preparing => "preparing" | .aborted => "aborted" | .committed => "committed"
  let launchStr := match s.launchState with
    | .parked => "parked" | .run => "run" | .abort => "abort"
  Lean.Json.mkObj
    [ ("phase", Lean.Json.str phaseStr), ("pstateInit", Lean.Json.bool s.pstateInit),
      ("threadCreated", Lean.Json.bool s.threadCreated), ("threadExited", Lean.Json.bool s.threadExited),
      ("launchState", Lean.Json.str launchStr), ("enteredRunLoop", Lean.Json.bool s.enteredRunLoop),
      ("illegalRunBug", Lean.Json.bool s.illegalRunBug), ("leakedSlotBug", Lean.Json.bool s.leakedSlotBug) ]

private def encodeGrowAct : GrowTxAction → Lean.Json
  | .beginGrow => Lean.Json.str "beginGrow"
  | .initPstate => Lean.Json.str "initPstate"
  | .createChildThread => Lean.Json.str "createChildThread"
  | .childTryEnterRun => Lean.Json.str "childTryEnterRun"
  | .childExitOnAbort => Lean.Json.str "childExitOnAbort"
  | .failAndRollback => Lean.Json.str "failAndRollback"
  | .joinAndCleanup => Lean.Json.str "joinAndCleanup"
  | .commitAndRelease => Lean.Json.str "commitAndRelease"

private def encodeGcIoSeamState (s : GcIoSeamState) : Lean.Json :=
  Lean.Json.mkObj
    [ ("fdOpen", Lean.Json.bool s.fdOpen), ("fdBorrows", Lean.Json.num s.fdBorrows.val),
      ("reactorParked", Lean.Json.bool s.reactorParked), ("gcSafepoint", Lean.Json.bool s.gcSafepoint) ]

private def encodeGcIoSeamAct : GcIoSeamAct → Lean.Json
  | .reactorPark => Lean.Json.str "reactorPark" | .reactorUnpark => Lean.Json.str "reactorUnpark"
  | .gcBeginSafepoint => Lean.Json.str "gcBeginSafepoint" | .gcEndSafepoint => Lean.Json.str "gcEndSafepoint"
  | .peerCloseFd => Lean.Json.str "peerCloseFd"

private def encodeSatbWeakState (s : SatbWeakSeamState) : Lean.Json :=
  let ph := match s.phase with | .idle => "idle" | .marking => "marking" | .remarkDone => "remarkDone"
  Lean.Json.mkObj
    [ ("phase", Lean.Json.str ph), ("weakExposed", Lean.Json.bool s.weakExposed),
      ("entryShaded", Lean.Json.bool s.entryShaded), ("willCutDone", Lean.Json.bool s.willCutDone),
      ("willDrained", Lean.Json.bool s.willDrained) ]

private def encodeSatbWeakAct : SatbWeakSeamAct → Lean.Json
  | .startSatb => Lean.Json.str "startSatb" | .exposeWeakEntry => Lean.Json.str "exposeWeakEntry"
  | .runWillCut => Lean.Json.str "runWillCut" | .finishRemark => Lean.Json.str "finishRemark"
  | .drainWill => Lean.Json.str "drainWill"

private def encodeEffectBarrierState (s : EffectBarrierSeamState) : Lean.Json :=
  Lean.Json.mkObj
    [ ("barrierDepth", Lean.Json.num s.barrierDepth.val), ("dynwindDepth", Lean.Json.num s.dynwindDepth.val),
      ("paramRebound", Lean.Json.bool s.paramRebound), ("directTailResumed", Lean.Json.bool s.directTailResumed) ]

private def encodeEffectBarrierAct : EffectBarrierSeamAct → Lean.Json
  | .enterBarrier => Lean.Json.str "enterBarrier" | .exitBarrier => Lean.Json.str "exitBarrier"
  | .enterDynwind => Lean.Json.str "enterDynwind" | .exitDynwind => Lean.Json.str "exitDynwind"
  | .rebindParam => Lean.Json.str "rebindParam" | .restoreParam => Lean.Json.str "restoreParam"
  | .directTailResume => Lean.Json.str "directTailResume"

private def encodeWsParkerState (s : WsParkerNurseryState) : Lean.Json :=
  Lean.Json.mkObj
    [ ("dequeNonEmpty", Lean.Json.bool s.dequeNonEmpty), ("snapStale", Lean.Json.bool s.snapStale),
      ("workerParked", Lean.Json.bool s.workerParked), ("wakePending", Lean.Json.bool s.wakePending),
      ("nurseryStopped", Lean.Json.bool s.nurseryStopped) ]

private def encodeWsParkerAct : WsParkerNurseryAct → Lean.Json
  | .snapBeforePark => Lean.Json.str "snapBeforePark" | .pushWork => Lean.Json.str "pushWork"
  | .parkCommit => Lean.Json.str "parkCommit" | .wakeAndSteal => Lean.Json.str "wakeAndSteal"
  | .finishStop => Lean.Json.str "finishStop"

private def encodeResizeHandshakeState (s : ResizeHandshakeSeamState) : Lean.Json :=
  Lean.Json.mkObj
    [ ("memberGateClosed", Lean.Json.bool s.memberGateClosed),
      ("gcHandshakeActive", Lean.Json.bool s.gcHandshakeActive),
      ("resizeCommitting", Lean.Json.bool s.resizeCommitting),
      ("signalInFlight", Lean.Json.bool s.signalInFlight) ]

private def encodeResizeHandshakeAct : ResizeHandshakeSeamAct → Lean.Json
  | .closeMemberGate => Lean.Json.str "closeMemberGate" | .openMemberGate => Lean.Json.str "openMemberGate"
  | .beginHandshake => Lean.Json.str "beginHandshake" | .endHandshake => Lean.Json.str "endHandshake"
  | .beginSignal => Lean.Json.str "beginSignal" | .endSignal => Lean.Json.str "endSignal"
  | .commitResize => Lean.Json.str "commitResize" | .finishResize => Lean.Json.str "finishResize"

private def encodeGcOptState (s : GcOptState) : Lean.Json :=
  Lean.Json.mkObj
    [ ("hasPtrsFlag", Lean.Json.bool s.hasPtrsFlag),
      ("actualPtrs", Lean.Json.bool s.actualPtrs),
      ("plabCount", Lean.Json.num s.plabCount),
      ("weakCleared", Lean.Json.bool s.weakCleared),
      ("sweepStarted", Lean.Json.bool s.sweepStarted) ]

private def encodeGcOptAct : GcOptAct → Lean.Json
  | .sweepToLeafSafe => Lean.Json.str "sweepToLeafSafe"
  | .claimHoleSafe => Lean.Json.str "claimHoleSafe"
  | .acquirePlabDuringSweepSafe => Lean.Json.str "acquirePlabDuringSweepSafe"
  | .recycleDeadSecSafe => Lean.Json.str "recycleDeadSecSafe"
  | .parallelWeakClearSafe => Lean.Json.str "parallelWeakClearSafe"
  | .startSweepSafe => Lean.Json.str "startSweepSafe"
  | .mutLeafClearWithPtr => Lean.Json.str "mutLeafClearWithPtr"
  | .mutHoleClaimSkipSetPtrs => Lean.Json.str "mutHoleClaimSkipSetPtrs"
  | .mutPlabOverlapSweepSnap => Lean.Json.str "mutPlabOverlapSweepSnap"
  | .mutDeadRecycleWithLive => Lean.Json.str "mutDeadRecycleWithLive"
  | .mutWeakClearAfterSweep => Lean.Json.str "mutWeakClearAfterSweep"

private def encodeRouteCState (s : RouteCState) : Lean.Json :=
  Lean.Json.mkObj
    [ ("magicReady", Lean.Json.bool s.magicReady), ("attached", Lean.Json.bool s.attached),
      ("pinned", Lean.Json.bool s.pinned), ("detached", Lean.Json.bool s.detached),
      ("slotOdd", Lean.Json.bool s.slotOdd), ("fault", Lean.Json.num s.fault) ]

private def encodeRouteCAct : RouteCAct → Lean.Json
  | .initPublishMagic => Lean.Json.str "initPublishMagic"
  | .attachSafe => Lean.Json.str "attachSafe"
  | .pinSafe => Lean.Json.str "pinSafe"
  | .unpinSafe => Lean.Json.str "unpinSafe"
  | .markDetachSafe => Lean.Json.str "markDetachSafe"
  | .unmapSafe => Lean.Json.str "unmapSafe"
  | .bcastWriteOddSafe => Lean.Json.str "bcastWriteOddSafe"
  | .bcastCommitEvenSafe => Lean.Json.str "bcastCommitEvenSafe"
  | .mutBcastSkipOddMark => Lean.Json.str "mutBcastSkipOddMark"
  | .mutBcastSkipV2Verify => Lean.Json.str "mutBcastSkipV2Verify"
  | .mutSlabDropAbaTag => Lean.Json.str "mutSlabDropAbaTag"
  | .mutSlabPushBeforeGenBump => Lean.Json.str "mutSlabPushBeforeGenBump"
  | .mutShmUnmapWhilePinned => Lean.Json.str "mutShmUnmapWhilePinned"
  | .mutReentrantSharedStaticRace => Lean.Json.str "mutReentrantSharedStaticRace"

private def encodeDirtyHintState (s : DirtyHintMState) : Lean.Json :=
  Lean.Json.mkObj
    [ ("cardDirty", Lean.Json.bool s.cardDirty), ("inHint", Lean.Json.bool s.inHint),
      ("overflow", Lean.Json.bool s.overflow), ("dupScan", Lean.Json.bool s.dupScan),
      ("faultKind", Lean.Json.num s.faultKind) ]

private def encodeDirtyHintAct : DirtyHintAct → Lean.Json
  | .dirtyViaCasSafe => Lean.Json.str "dirtyViaCasSafe"
  | .snapshotDedupSafe => Lean.Json.str "snapshotDedupSafe"
  | .contractSafe => Lean.Json.str "contractSafe"
  | .checkStillSkipSafe => Lean.Json.str "checkStillSkipSafe"
  | .parallelOverflowDrainSafe => Lean.Json.str "parallelOverflowDrainSafe"
  | .mutBypassHintOnDirty => Lean.Json.str "mutBypassHintOnDirty"
  | .mutSkipDedupGuard => Lean.Json.str "mutSkipDedupGuard"
  | .mutContractNoOverflow => Lean.Json.str "mutContractNoOverflow"
  | .mutStillSkipNonzero => Lean.Json.str "mutStillSkipNonzero"
  | .mutOverflowClearWithoutDrain => Lean.Json.str "mutOverflowClearWithoutDrain"

private def encodeCleanupLifoState (s : CleanupLifoMState) : Lean.Json :=
  Lean.Json.mkObj
    [ ("weakPending", Lean.Json.num s.weakPending), ("barrierDone", Lean.Json.bool s.barrierDone),
      ("stillFreeing", Lean.Json.bool s.stillFreeing), ("quiescenceOk", Lean.Json.bool s.quiescenceOk),
      ("faultKind", Lean.Json.num s.faultKind) ]

private def encodeCleanupLifoAct : CleanupLifoAct → Lean.Json
  | .finishWeakAndBarrierSafe => Lean.Json.str "finishWeakAndBarrierSafe"
  | .startStillFreeSafe => Lean.Json.str "startStillFreeSafe"
  | .lifoHalfSpillSafe => Lean.Json.str "lifoHalfSpillSafe"
  | .recordPostSnapSafe => Lean.Json.str "recordPostSnapSafe"
  | .recordWeakHintSafe => Lean.Json.str "recordWeakHintSafe"
  | .tightMaxHeapFallbackSafe => Lean.Json.str "tightMaxHeapFallbackSafe"
  | .mutSkipCleanupBarrier => Lean.Json.str "mutSkipCleanupBarrier"
  | .mutSpillWithoutQuiescenceBump => Lean.Json.str "mutSpillWithoutQuiescenceBump"
  | .mutDropPostSnapOverflow => Lean.Json.str "mutDropPostSnapOverflow"
  | .mutAllowDuplicateWeakHint => Lean.Json.str "mutAllowDuplicateWeakHint"
  | .mutSurvFallbackUnderReserve => Lean.Json.str "mutSurvFallbackUnderReserve"

private def encodeShmSpanArenaState (s : ShmSpanArenaMState) : Lean.Json :=
  Lean.Json.mkObj
    [ ("pins", Lean.Json.num s.pins), ("detached", Lean.Json.bool s.detached),
      ("nullDerefed", Lean.Json.bool s.nullDerefed), ("faultKind", Lean.Json.num s.faultKind) ]

private def encodeShmSpanArenaAct : ShmSpanArenaAct → Lean.Json
  | .borrowTwoSpansAndUnborrowSafe => Lean.Json.str "borrowTwoSpansAndUnborrowSafe"
  | .partialFailRollbackSafe => Lean.Json.str "partialFailRollbackSafe"
  | .arenaNullEarlyReturnSafe => Lean.Json.str "arenaNullEarlyReturnSafe"
  | .nestedSroaFoldSafe => Lean.Json.str "nestedSroaFoldSafe"
  | .mutSpanLeakPinOnPartialFail => Lean.Json.str "mutSpanLeakPinOnPartialFail"
  | .mutSpanSkipGenCheck => Lean.Json.str "mutSpanSkipGenCheck"
  | .mutSpanOobOverflow => Lean.Json.str "mutSpanOobOverflow"
  | .mutArenaDerefAfterNull => Lean.Json.str "mutArenaDerefAfterNull"
  | .mutNestedSroaEscapeReturn => Lean.Json.str "mutNestedSroaEscapeReturn"

private def encodeR2State (s : R2State) : Lean.Json :=
  Lean.Json.mkObj
    [ ("structEscaped", Lean.Json.bool s.structEscaped), ("structOob", Lean.Json.bool s.structOob),
      ("valuesMismatch", Lean.Json.bool s.valuesMismatch), ("shmTypedOob", Lean.Json.bool s.shmTypedOob),
      ("shmTypedStale", Lean.Json.bool s.shmTypedStale), ("faultKind", Lean.Json.num s.faultKind) ]

private def encodeR2Act : R2Act → Lean.Json
  | .structSroaSafe => Lean.Json.str "structSroaSafe"
  | .valuesSroaSafe => Lean.Json.str "valuesSroaSafe"
  | .shmTypedRwSafe => Lean.Json.str "shmTypedRwSafe"
  | .mutStructEscapeReturn => Lean.Json.str "mutStructEscapeReturn"
  | .mutStructOobIndex => Lean.Json.str "mutStructOobIndex"
  | .mutValuesArityMismatch => Lean.Json.str "mutValuesArityMismatch"
  | .mutShmTypedOobWrite => Lean.Json.str "mutShmTypedOobWrite"
  | .mutShmTypedStaleGen => Lean.Json.str "mutShmTypedStaleGen"

private def encodeEvacWatermarkMvState (s : EvacWatermarkMvState) : Lean.Json :=
  Lean.Json.mkObj
    [ ("evacQueued", Lean.Json.bool s.evacQueued),
      ("virginClean", Lean.Json.bool s.virginClean),
      ("subsliceValid", Lean.Json.bool s.subsliceValid),
      ("fault", Lean.Json.num s.fault) ]

private def encodeEvacWatermarkMvAct : EvacWatermarkMvAction → Lean.Json
  | .sweepQueueEvacSafe => Lean.Json.str "sweepQueueEvacSafe"
  | .compactAndContractSafe => Lean.Json.str "compactAndContractSafe"
  | .rotateAndSweepVirginSafe => Lean.Json.str "rotateAndSweepVirginSafe"
  | .subsliceBoundsCheckSafe => Lean.Json.str "subsliceBoundsCheckSafe"
  | .mvBridgeRejectSafe => Lean.Json.str "mvBridgeRejectSafe"
  | .arenaElideSafe => Lean.Json.str "arenaElideSafe"
  | .mutEvacHintDanglingAfterContract => Lean.Json.str "mutEvacHintDanglingAfterContract"
  | .mutEvacIdleSkipWithPending => Lean.Json.str "mutEvacIdleSkipWithPending"
  | .mutRotateSkipVirginSweepFlag => Lean.Json.str "mutRotateSkipVirginSweepFlag"
  | .mutSubsliceOobNoClamp => Lean.Json.str "mutSubsliceOobNoClamp"
  | .mutMvBridgeAllowBoxedEscape => Lean.Json.str "mutMvBridgeAllowBoxedEscape"
  | .mutArenaElideWithScratchCallee => Lean.Json.str "mutArenaElideWithScratchCallee"

/-! ## All 80 Kernel-Verified BackwardSearch Probes -/

def buildSmpCoreProbes (policy : GuardPolicy) (exportDir? : Option String) (profile : RefutationProfile)
    (concBin syncBin reactorBin registryBin parkerBin : String) : Array (IO TargetOutcome) :=
  #[ runLiveBackwardProbe policy concBin exportDir? profile 8 256 "conc-substrate-hardened" "backward:conc-substrate-safe" (mkC4System none) allC4BadStates false encodeC4State encodeC4Act,
     runLiveBackwardProbe policy concBin exportDir? profile 8 256 "conc-substrate-drop-dekker" "backward:MUTANT_DROP_DEKKER_SEQCST" (mkC4System (some .badDropDekkerSeqCst)) [badC4LostWakeup] true encodeC4State encodeC4Act,
     runLiveBackwardProbe policy concBin exportDir? profile 8 256 "conc-substrate-drop-contended-wake" "backward:MUTANT_DROP_CONTENDED_WAKE" (mkC4System (some .badDropContendedWake)) [badC4StrandedWaiter] true encodeC4State encodeC4Act,
     runLiveBackwardProbe policy syncBin exportDir? profile 8 256 "sync-barrier-hardened" "backward:sync-barrier-safe" (mkC5System none) allC5BadStates false encodeC5State encodeC5Act,
     runLiveBackwardProbe policy syncBin exportDir? profile 8 256 "sync-barrier-skip-waiter-bit" "backward:MUTANT_SKIP_WAITER_COUNT" (mkC5System (some .badSkipWaiterBit)) [badC5LostBarrierWake] true encodeC5State encodeC5Act,
     runLiveBackwardProbe policy syncBin exportDir? profile 8 256 "sync-barrier-plain-gcht-clear" "backward:MUTANT_PLAIN_GCHT_CLEAR" (mkC5System (some .badPlainGchtClear)) [badC5GchtTornClear] true encodeC5State encodeC5Act,
     runLiveBackwardProbe policy reactorBin exportDir? profile 10 512 "io-custody-hardened" "backward:io-custody-safe" safeCustodySys custodyBadStates false encodeCustodyState encodeCustodyAct,
     runLiveBackwardProbe policy reactorBin exportDir? profile 10 512 "io-custody-drop-gen" "backward:MUTANT_DROP_GEN_CHECK" mutantDropGenSys custodyBadStates true encodeCustodyState encodeCustodyAct,
     runLiveBackwardProbe policy reactorBin exportDir? profile 10 512 "io-custody-drop-bump" "backward:MUTANT_DROP_CLOSE_BUMP" mutantDropCloseBumpSys custodyBadStates true encodeCustodyState encodeCustodyAct,
     runLiveBackwardProbe policy reactorBin exportDir? profile 10 512 "io-fork-hardened" "backward:io-fork-safe" safeForkSys forkBadStates false encodeForkState encodeForkAct,
     runLiveBackwardProbe policy reactorBin exportDir? profile 10 512 "io-fork-drop-pid" "backward:MUTANT_DROP_FORK_PID_RESET" mutantDropForkSys forkBadStates true encodeForkState encodeForkAct,
     runLiveBackwardProbe policy reactorBin exportDir? profile 8 64 "io-fd-recycle-hardened" "backward:io-fd-recycle-safe" safeFdRecycleSys fdRecycleBadStates false encodeFdRecycleState encodeFdRecycleAct,
     runLiveBackwardProbe policy reactorBin exportDir? profile 8 64 "io-fd-recycle-drop-step1" "backward:MUTANT_DROP_STEP1_CLOSE_GEN" mutantDropStep1CloseGenSys fdRecycleBadStates true encodeFdRecycleState encodeFdRecycleAct,
     runLiveBackwardProbe policy reactorBin exportDir? profile 8 64 "io-fd-recycle-drop-step2" "backward:MUTANT_DROP_STEP2_DEV_GEN" mutantDropStep2DevGenSys fdRecycleBadStates true encodeFdRecycleState encodeFdRecycleAct,
     runLiveBackwardProbe policy registryBin exportDir? profile 10 512 "vm-member-hardened" "backward:vm-member-safe" safeMemberSys memberGateBadStates false encodeMemberState encodeMemberAct,
     runLiveBackwardProbe policy registryBin exportDir? profile 10 512 "vm-member-drop-gate" "backward:MUTANT_DROP_MEMBER_GATE_CLOSE" mutantDropMemberGateCloseSys memberGateBadStates true encodeMemberState encodeMemberAct,
     runLiveBackwardProbe policy registryBin exportDir? profile 10 512 "vm-member-drop-dekker" "backward:MUTANT_DROP_DEKKER_FLUSH" mutantDropDekkerFlushSys memberGateBadStates true encodeMemberState encodeMemberAct,
     runLiveBackwardProbe policy registryBin exportDir? profile 10 512 "vm-grow-hardened" "backward:vm-grow-safe" safeGrowSys growTxBadStates false encodeGrowState encodeGrowAct,
     runLiveBackwardProbe policy registryBin exportDir? profile 10 512 "vm-grow-drop-park" "backward:MUTANT_DROP_LAUNCH_PARK" mutantDropLaunchParkSys growTxBadStates true encodeGrowState encodeGrowAct,
     runLiveBackwardProbe policy registryBin exportDir? profile 10 512 "vm-grow-drop-rollback" "backward:MUTANT_DROP_ROLLBACK_CLEANUP" mutantDropRollbackCleanupSys growTxBadStates true encodeGrowState encodeGrowAct,
     runLiveBackwardProbe policy registryBin exportDir? profile 6 64 "vm-multivm-hardened" "backward:vm-multivm-signal-safe" safeMultiVmRegSys multiVmRegBadStates false encodeMultiVmRegState encodeMultiVmRegAct,
     runLiveBackwardProbe policy registryBin exportDir? profile 6 64 "vm-multivm-drop-drain" "backward:MUTANT_DROP_REG_DRAIN" mutantDropRegDrainSys multiVmRegBadStates true encodeMultiVmRegState encodeMultiVmRegAct,
     runLiveBackwardProbe policy parkerBin exportDir? profile 8 256 "parker-hardened" "backward:parker-safe" (mkB3System none) allB3BadStates false encodeB3State encodeB3Act,
     runLiveBackwardProbe policy parkerBin exportDir? profile 8 256 "parker-skip-epoch" "backward:MUTANT_SKIP_EPOCH_RECHECK" (mkB3System (some .badSkipEpochCheck)) [badLostWakeupState] true encodeB3State encodeB3Act,
     runLiveBackwardProbe policy parkerBin exportDir? profile 8 256 "parker-shrink-drift" "backward:MUTANT_SHRINK_FORGOT_IDLE_DEC" (mkB3System (some .badShrinkForgotIdleDec)) [badIdleDriftState] true encodeB3State encodeB3Act,
     runLiveBackwardProbe policy parkerBin exportDir? profile 8 256 "parker-mask-false-neg" "backward:MUTANT_CLEAR_MASK_WHILE_NONEMPTY" (mkB3System (some .badClearMaskWhileNonEmpty)) [badMaskFalseNegState] true encodeB3State encodeB3Act,
     runLiveBackwardProbe policy parkerBin exportDir? profile 8 256 "parker-pinned-steal" "backward:MUTANT_STEAL_PINNED" (mkB3System (some .badStealPinned)) [badPinnedStolenState] true encodeB3State encodeB3Act,
     runLiveBackwardProbe policy parkerBin exportDir? profile 6 64 "parker-unified-hardened" "backward:parker-unified-safe" (mkUnifiedB3Sys none) unifiedB3BadStates false encodeUnifiedB3State encodeUnifiedB3Act,
     runLiveBackwardProbe policy parkerBin exportDir? profile 6 64 "parker-unified-drop-sync" "backward:MUTANT_SYNC_FORGET_NOTIFY" (mkUnifiedB3Sys (some .badSyncForgetNotify)) unifiedB3BadStates true encodeUnifiedB3State encodeUnifiedB3Act,
     runLiveBackwardProbe policy parkerBin exportDir? profile 6 64 "parker-unified-skip-epoch" "backward:MUTANT_COMMIT_SKIP_EPOCH" (mkUnifiedB3Sys (some .badCommitSkipEpoch)) unifiedB3SkipEpochBadStates true encodeUnifiedB3State encodeUnifiedB3Act ]

def buildGcControlFiberProbes (policy : GuardPolicy) (exportDir? : Option String) (profile : RefutationProfile)
    (coreGcBin zeroGcRtBin zeroGcCompSeamBin : String := "") :
    Array (IO TargetOutcome) :=
  #[ -- Core GC & Memory (Nursery, Eager Escape, SATB, DLG, Inc Remark/Sweep, Immix)
     runLiveBackwardProbe policy coreGcBin exportDir? profile 6 64 "nursery-hardened" "backward:nursery-safe" (mkNurserySys none) nurseryAllBadStates false encodeNurseryState encodeNurseryAct,
     runLiveBackwardProbe policy coreGcBin exportDir? profile 6 64 "nursery-skip-barrier" "backward:MUTANT_NURSERY_SKIP_BARRIER" (mkNurserySys (some .badStoreSkipBarrier)) nurseryBadDanglingMature true encodeNurseryState encodeNurseryAct,
     runLiveBackwardProbe policy coreGcBin exportDir? profile 6 64 "nursery-ignore-ffi-pin" "backward:MUTANT_NURSERY_IGNORE_FFI_PIN" (mkNurserySys (some .badMinorGcIgnoreFfiPin)) nurseryBadDanglingFfi true encodeNurseryState encodeNurseryAct,
     runLiveBackwardProbe policy coreGcBin exportDir? profile 6 64 "nursery-unpromoted-share" "backward:MUTANT_NURSERY_UNPROMOTED_SHARE" (mkNurserySys (some .badShareWithoutPromote)) nurseryBadCrossCoreLeak true encodeNurseryState encodeNurseryAct,
     runLiveBackwardProbe policy coreGcBin exportDir? profile 6 64 "eager-escape-hardened" "backward:eager-escape-safe" (mkEscapeSys none) escapeAllBadStates false encodeEscapeState encodeEscapeAct,
     runLiveBackwardProbe policy coreGcBin exportDir? profile 6 64 "eager-escape-split-brain" "backward:MUTANT_EAGER_ESCAPE_SPLIT_BRAIN" (mkEscapeSys (some .badPartialCopySplitBrain)) escapeBadSplitBrain true encodeEscapeState encodeEscapeAct,
     runLiveBackwardProbe policy coreGcBin exportDir? profile 6 64 "eager-escape-satb-b2w" "backward:MUTANT_EAGER_ESCAPE_SATB_B2W" (mkEscapeSys (some .badBlackToWhiteSatb)) escapeBadSatbBlackToWhite true encodeEscapeState encodeEscapeAct,
     runLiveBackwardProbe policy coreGcBin exportDir? profile 6 64 "eager-escape-local-gc-fallback" "backward:MUTANT_EAGER_ESCAPE_LOCAL_GC_FALLBACK" (mkEscapeSys (some .badLocalGcAfterFallback)) escapeBadLocalGcAfterFallback true encodeEscapeState encodeEscapeAct,
     runLiveBackwardProbe policy coreGcBin exportDir? profile 6 64 "major-satb-hardened" "backward:major-satb-safe" (mkMajorSys none) majorAllBadStates false encodeMajorState encodeMajorAct,
     runLiveBackwardProbe policy coreGcBin exportDir? profile 6 64 "major-skip-satb" "backward:MUTANT_MAJOR_SKIP_SATB" (mkMajorSys (some .badOverwriteSkipSatb)) majorBadAfterRemark true encodeMajorState encodeMajorAct,
     runLiveBackwardProbe policy coreGcBin exportDir? profile 6 64 "major-sweep-before-remark" "backward:MUTANT_MAJOR_SWEEP_BEFORE_REMARK" (mkMajorSys (some .badSweepBeforeRemark)) majorBadBeforeRemark true encodeMajorState encodeMajorAct,
     runLiveBackwardProbe policy coreGcBin exportDir? profile 6 64 "major-remark-skip-drain" "backward:MUTANT_MAJOR_REMARK_SKIP_DRAIN" (mkMajorSys (some .badRemarkSkipSatbDrain)) majorBadAfterRemark true encodeMajorState encodeMajorAct,
     runLiveBackwardProbe policy coreGcBin exportDir? profile 9 128 "dlg-async-hs-hardened" "backward:dlg-async-hs-safe" (mkDlgSys none) dlgAllBadStates false encodeDlgState encodeDlgAct,
     runLiveBackwardProbe policy coreGcBin exportDir? profile 9 64 "dlg-single-hs-im" "backward:MUTANT_DLG_SINGLE_HANDSHAKE_IM" (mkDlgSys (some .badSingleHandshakeIm)) dlgBadSingleHandshake true encodeDlgState encodeDlgAct,
     runLiveBackwardProbe policy coreGcBin exportDir? profile 9 64 "dlg-return-unscanned-cold" "backward:MUTANT_DLG_RETURN_UNSCANNED_COLD" (mkDlgSys (some .badReturnUnscannedColdFrame)) dlgBadReturnWatermark true encodeDlgState encodeDlgAct,
     runLiveBackwardProbe policy coreGcBin exportDir? profile 10 64 "dlg-proxy-stale-park" "backward:MUTANT_DLG_PROXY_STALE_PARK" (mkDlgSys (some .badProxyStaleParkExit)) dlgBadProxyStalePark true encodeDlgState encodeDlgAct,
     runLiveBackwardProbe policy coreGcBin exportDir? profile 8 64 "dlg-sweep-before-rm" "backward:MUTANT_DLG_SWEEP_BEFORE_RM" (mkDlgSys (some .badSweepBeforeRmFlush)) dlgBadSweepBeforeRm true encodeDlgState encodeDlgAct,
     runLiveBackwardProbe policy coreGcBin exportDir? profile 8 128 "inc-remark-sweep-hardened" "backward:inc-remark-sweep-safe" (mkIncSys none) incAllBadStates false encodeIncState encodeIncAct,
     runLiveBackwardProbe policy coreGcBin exportDir? profile 6 64 "inc-bounce-disarm-satb" "backward:MUTANT_INC_BOUNCE_DISARM_SATB" (mkIncSys (some .badBounceDisarmsSatb)) incBadBounceDisarm true encodeIncState encodeIncAct,
     runLiveBackwardProbe policy coreGcBin exportDir? profile 6 64 "inc-bounce-weak-early" "backward:MUTANT_INC_BOUNCE_WEAK_EARLY" (mkIncSys (some .badBounceClearsWeakEarly)) incBadBounceWeak true encodeIncState encodeIncAct,
     runLiveBackwardProbe policy coreGcBin exportDir? profile 8 64 "inc-async-fin-dead" "backward:MUTANT_INC_ASYNC_FIN_DEAD" (mkIncSys (some .badAsyncFinalizeWithDeadSecs)) incBadAsyncDead true encodeIncState encodeIncAct,
     runLiveBackwardProbe policy coreGcBin exportDir? profile 6 64 "inc-skip-prev-young" "backward:MUTANT_INC_SKIP_PREV_YOUNG" (mkIncSys (some .badSkipPrevYoungPostSnapSeed)) incBadSkipPrevYoung true encodeIncState encodeIncAct,
     runLiveBackwardProbe policy zeroGcRtBin exportDir? profile 8 128 "zero-gc-hotpath-hardened" "backward:zero-gc-hotpath-safe" (mkZeroGcSys none) zeroGcAllBadStates false encodeZeroGcState encodeZeroGcAct,
     runLiveBackwardProbe policy zeroGcRtBin exportDir? profile 8 64 "zero-gc-unpark-before-tls" "backward:MUTANT_ZERO_GC_UNPARK_BEFORE_TLS" (mkZeroGcSys (some .badUnparkBeforeTlsRestore)) zeroGcBadUnparkTls true encodeZeroGcState encodeZeroGcAct,
     runLiveBackwardProbe policy zeroGcRtBin exportDir? profile 6 64 "zero-gc-unpin-before-unpark" "backward:MUTANT_ZERO_GC_UNPIN_BEFORE_UNPARK" (mkZeroGcSys (some .badUnpinBeforeUnpark)) zeroGcBadUnpinEarly true encodeZeroGcState encodeZeroGcAct,
     runLiveBackwardProbe policy zeroGcRtBin exportDir? profile 6 64 "zero-gc-ext-store-skip-wb" "backward:MUTANT_ZERO_GC_EXT_STORE_SKIP_WB" (mkZeroGcSys (some .badExternalStoreSkipWbTrap)) zeroGcBadExtStore true encodeZeroGcState encodeZeroGcAct,
     runLiveBackwardProbe policy zeroGcRtBin exportDir? profile 6 64 "zero-gc-return-escape" "backward:MUTANT_ZERO_GC_RETURN_ESCAPE" (mkZeroGcSys (some .badReturnScratchEscape)) zeroGcBadRetEscape true encodeZeroGcState encodeZeroGcAct,
     runLiveBackwardProbe policy zeroGcRtBin exportDir? profile 6 128 "zero-gc-spsc-ring-hardened" "backward:zero-gc-spsc-ring-safe" (mkSpscSys none) spscAllBadStates false encodeSpscState encodeSpscAct,
     runLiveBackwardProbe policy zeroGcRtBin exportDir? profile 6 64 "zero-gc-spsc-tail-before-write" "backward:MUTANT_ZERO_GC_SPSC_TAIL_BEFORE_WRITE" (mkSpscSys (some .badPublishTailBeforeWrite)) badTailBeforeWriteTargets true encodeSpscState encodeSpscAct,
     runLiveBackwardProbe policy zeroGcRtBin exportDir? profile 6 64 "zero-gc-spsc-head-before-read" "backward:MUTANT_ZERO_GC_SPSC_HEAD_BEFORE_READ" (mkSpscSys (some .badReleaseHeadBeforeRead)) badHeadBeforeReadTargets true encodeSpscState encodeSpscAct,
     runLiveBackwardProbe policy zeroGcRtBin exportDir? profile 6 64 "zero-gc-spsc-cached-overrun" "backward:MUTANT_ZERO_GC_SPSC_CACHED_OVERRUN" (mkSpscSys (some .badCachedHeadOverrun)) badCachedOverrunTargets true encodeSpscState encodeSpscAct,
     runLiveBackwardProbe policy zeroGcRtBin exportDir? profile 6 64 "zero-gc-spsc-unpinned-gc" "backward:MUTANT_ZERO_GC_SPSC_UNPINNED_GC" (mkSpscSys (some .badUnpinnedRingGcMove)) badUnpinnedGcTargets true encodeSpscState encodeSpscAct,
     runLiveBackwardProbe policy zeroGcRtBin exportDir? profile 6 128 "zero-gc-mpsc-ring-hardened" "backward:zero-gc-mpsc-ring-safe" (mkMpscSys none) mpscAllBadStates false encodeMpscState encodeMpscAct,
     runLiveBackwardProbe policy zeroGcRtBin exportDir? profile 6 64 "zero-gc-mpsc-non-atomic-claim" "backward:MUTANT_ZERO_GC_MPSC_NON_ATOMIC_CLAIM" (mkMpscSys (some .badNonAtomicClaim)) badMpscNonAtomicTargets true encodeMpscState encodeMpscAct,
     runLiveBackwardProbe policy zeroGcRtBin exportDir? profile 6 64 "zero-gc-mpsc-publish-before-write" "backward:MUTANT_ZERO_GC_MPSC_PUBLISH_BEFORE_WRITE" (mkMpscSys (some .badPublishSeqBeforeWrite)) badMpscPublishBeforeWriteTargets true encodeMpscState encodeMpscAct,
     runLiveBackwardProbe policy zeroGcRtBin exportDir? profile 6 64 "zero-gc-mpsc-recycle-before-read" "backward:MUTANT_ZERO_GC_MPSC_RECYCLE_BEFORE_READ" (mkMpscSys (some .badRecycleSeqBeforeRead)) badMpscRecycleBeforeReadTargets true encodeMpscState encodeMpscAct,
     runLiveBackwardProbe policy zeroGcRtBin exportDir? profile 6 64 "zero-gc-mpsc-unpinned-gc" "backward:MUTANT_ZERO_GC_MPSC_UNPINNED_GC" (mkMpscSys (some .badUnpinnedMpscGcMove)) badMpscUnpinnedGcTargets true encodeMpscState encodeMpscAct,
     runLiveBackwardProbe policy zeroGcRtBin exportDir? profile 6 128 "zero-gc-batch-futex-hardened" "backward:zero-gc-batch-futex-safe" (mkBatchFutexSys none) batchFutexAllBadStates false encodeBatchFutexState encodeBatchFutexAct,
     runLiveBackwardProbe policy zeroGcRtBin exportDir? profile 6 64 "zero-gc-batch-exceeds-cap" "backward:MUTANT_ZERO_GC_BATCH_EXCEEDS_CAP" (mkBatchFutexSys (some .badBatchExceedsCap)) badBatchExceedsCapTargets true encodeBatchFutexState encodeBatchFutexAct,
     runLiveBackwardProbe policy zeroGcRtBin exportDir? profile 6 64 "zero-gc-batch-reverse-recycle" "backward:MUTANT_ZERO_GC_BATCH_REVERSE_RECYCLE" (mkBatchFutexSys (some .badReverseRecycleOrder)) badReverseRecycleTargets true encodeBatchFutexState encodeBatchFutexAct,
     runLiveBackwardProbe policy zeroGcRtBin exportDir? profile 6 64 "zero-gc-dekker-lost-wake" "backward:MUTANT_ZERO_GC_DEKKER_LOST_WAKE" (mkBatchFutexSys (some .badDekkerDropFenceLostWake)) badDekkerLostWakeTargets true encodeBatchFutexState encodeBatchFutexAct,
     runLiveBackwardProbe policy zeroGcRtBin exportDir? profile 6 64 "zero-gc-unpinned-futex-uaf" "backward:MUTANT_ZERO_GC_UNPINNED_FUTEX_UAF" (mkBatchFutexSys (some .badUnpinnedFutexSleepUaf)) badUnpinnedFutexUafTargets true encodeBatchFutexState encodeBatchFutexAct,
     runLiveBackwardProbe policy zeroGcRtBin exportDir? profile 6 128 "zero-gc-spmc-broadcast-hardened" "backward:zero-gc-spmc-broadcast-safe" (mkBroadcastSys none) broadcastAllBadStates false encodeBroadcastState encodeBroadcastAct,
     runLiveBackwardProbe policy zeroGcRtBin exportDir? profile 6 64 "zero-gc-spmc-skip-v2" "backward:MUTANT_ZERO_GC_SPMC_SKIP_V2" (mkBroadcastSys (some .badSeqlockSkipV2Check)) badBroadcastSkipV2Targets true encodeBroadcastState encodeBroadcastAct,
     runLiveBackwardProbe policy zeroGcRtBin exportDir? profile 6 64 "zero-gc-spmc-skip-odd" "backward:MUTANT_ZERO_GC_SPMC_SKIP_ODD" (mkBroadcastSys (some .badProducerSkipOddMark)) badBroadcastSkipOddTargets true encodeBroadcastState encodeBroadcastAct,
     runLiveBackwardProbe policy zeroGcRtBin exportDir? profile 6 64 "zero-gc-spmc-wake-one" "backward:MUTANT_ZERO_GC_SPMC_WAKE_ONE" (mkBroadcastSys (some .badWakeOneInsteadOfAll)) badBroadcastWakeOneTargets true encodeBroadcastState encodeBroadcastAct,
     runLiveBackwardProbe policy zeroGcRtBin exportDir? profile 6 64 "zero-gc-spmc-unpinned-uaf" "backward:MUTANT_ZERO_GC_SPMC_UNPINNED_UAF" (mkBroadcastSys (some .badUnpinnedBroadcastGcUaf)) badBroadcastUnpinnedUafTargets true encodeBroadcastState encodeBroadcastAct,
     runLiveBackwardProbe policy zeroGcRtBin exportDir? profile 6 128 "zero-gc-slab-pool-hardened" "backward:zero-gc-slab-pool-safe" (mkSlabSys none) slabAllBadStates false encodeSlabProbeState encodeSlabProbeAction,
     runLiveBackwardProbe policy zeroGcRtBin exportDir? profile 6 64 "zero-gc-slab-drop-aba-tag" "backward:MUTANT_ZERO_GC_SLAB_DROP_ABA_TAG" (mkSlabSys (some .mutDropAbaTag)) badSlabDropAbaTargets true encodeSlabProbeState encodeSlabProbeAction,
     runLiveBackwardProbe policy zeroGcRtBin exportDir? profile 6 64 "zero-gc-slab-push-before-gen" "backward:MUTANT_ZERO_GC_SLAB_PUSH_BEFORE_GEN" (mkSlabSys (some .mutPushBeforeGenBump)) badSlabPushBeforeGenTargets true encodeSlabProbeState encodeSlabProbeAction,
     runLiveBackwardProbe policy zeroGcRtBin exportDir? profile 6 64 "zero-gc-slab-skip-gen-release" "backward:MUTANT_ZERO_GC_SLAB_SKIP_GEN_RELEASE" (mkSlabSys (some .mutSkipGenCheckOnRelease)) badSlabSkipGenReleaseTargets true encodeSlabProbeState encodeSlabProbeAction,
     runLiveBackwardProbe policy zeroGcRtBin exportDir? profile 6 64 "zero-gc-slab-unpinned-uaf" "backward:MUTANT_ZERO_GC_SLAB_UNPINNED_UAF" (mkSlabSys (some .mutUnpinnedSlabGcUaf)) badSlabUnpinnedGcTargets true encodeSlabProbeState encodeSlabProbeAction,
     runLiveBackwardProbe policy zeroGcRtBin exportDir? profile 6 128 "zero-gc-slab-sharded-hardened" "backward:zero-gc-slab-sharded-safe" (mkShardedSlabSys none) shardedAllBadStates false encodeShardedProbeState encodeShardedProbeAction,
     runLiveBackwardProbe policy zeroGcRtBin exportDir? profile 6 64 "zero-gc-slab-sharded-drop-aba" "backward:MUTANT_ZERO_GC_SLAB_SHARDED_DROP_ABA" (mkShardedSlabSys (some .mutShardedDropAbaTag)) badShardedDropAbaTargets true encodeShardedProbeState encodeShardedProbeAction,
     runLiveBackwardProbe policy zeroGcRtBin exportDir? profile 6 64 "zero-gc-slab-sharded-clamp-delta" "backward:MUTANT_ZERO_GC_SLAB_SHARDED_CLAMP_DELTA" (mkShardedSlabSys (some .mutShardedClampLocalDeltaZero)) badShardedClampDeltaTargets true encodeShardedProbeState encodeShardedProbeAction,
     runLiveBackwardProbe policy zeroGcRtBin exportDir? profile 6 64 "zero-gc-slab-sharded-dup-push" "backward:MUTANT_ZERO_GC_SLAB_SHARDED_DUP_PUSH" (mkShardedSlabSys (some .mutShardedDuplicateShardPush)) badShardedDupPushTargets true encodeShardedProbeState encodeShardedProbeAction,
     runLiveBackwardProbe policy zeroGcRtBin exportDir? profile 6 64 "zero-gc-slab-sharded-push-before-gen" "backward:MUTANT_ZERO_GC_SLAB_SHARDED_PUSH_BEFORE_GEN" (mkShardedSlabSys (some .mutShardedPushBeforeGenBump)) badShardedPushBeforeGenTargets true encodeShardedProbeState encodeShardedProbeAction,
     runLiveBackwardProbe policy zeroGcRtBin exportDir? profile 6 128 "zero-gc-slab-fd-io-hardened" "backward:zero-gc-slab-fd-io-safe" (mkFdIoSys none) fdIoAllBadStates false encodeFdIoProbeState encodeFdIoProbeAction,
     runLiveBackwardProbe policy zeroGcRtBin exportDir? profile 6 64 "zero-gc-slab-fd-io-skip-slot-retain" "backward:MUTANT_ZERO_GC_SLAB_FD_IO_SKIP_SLOT_RETAIN" (mkFdIoSys (some .mutFdIoSkipSlotRetain)) badFdIoSkipSlotRetainTargets true encodeFdIoProbeState encodeFdIoProbeAction,
     runLiveBackwardProbe policy zeroGcRtBin exportDir? profile 6 64 "zero-gc-slab-fd-io-skip-still-pin" "backward:MUTANT_ZERO_GC_SLAB_FD_IO_SKIP_STILL_PIN" (mkFdIoSys (some .mutFdIoSkipStillPin)) badFdIoSkipStillPinTargets true encodeFdIoProbeState encodeFdIoProbeAction,
     runLiveBackwardProbe policy zeroGcRtBin exportDir? profile 6 64 "zero-gc-slab-fd-io-unpin-still-early" "backward:MUTANT_ZERO_GC_SLAB_FD_IO_UNPIN_STILL_EARLY" (mkFdIoSys (some .mutFdIoUnpinStillBeforeRelease)) badFdIoUnpinStillBeforeReleaseTargets true encodeFdIoProbeState encodeFdIoProbeAction,
     runLiveBackwardProbe policy zeroGcRtBin exportDir? profile 6 64 "zero-gc-slab-fd-io-enclave-block" "backward:MUTANT_ZERO_GC_SLAB_FD_IO_ENCLAVE_BLOCK" (mkFdIoSys (some .mutFdIoAllowBlockingInEnclave)) badFdIoAllowBlockingInEnclaveTargets true encodeFdIoProbeState encodeFdIoProbeAction,
     runLiveBackwardProbe policy zeroGcRtBin exportDir? profile 8 128 "zero-gc-slab-fd-iov-hardened" "backward:zero-gc-slab-fd-iov-safe" (mkFdIovSys none) fdIovAllBadStates false encodeFdIovProbeState encodeFdIovProbeAction,
     runLiveBackwardProbe policy zeroGcRtBin exportDir? profile 6 64 "zero-gc-slab-fd-iov-skip-rollback" "backward:MUTANT_ZERO_GC_SLAB_FD_IOV_SKIP_ROLLBACK" (mkFdIovSys (some .mutFdIovSkipRollback)) badFdIovSkipRollbackTargets true encodeFdIovProbeState encodeFdIovProbeAction,
     runLiveBackwardProbe policy zeroGcRtBin exportDir? profile 8 64 "zero-gc-slab-fd-iov-dedup-alias" "backward:MUTANT_ZERO_GC_SLAB_FD_IOV_DEDUP_ALIAS" (mkFdIovSys (some .mutFdIovDedupAliasUnpin)) badFdIovDedupAliasTargets true encodeFdIovProbeState encodeFdIovProbeAction,
     runLiveBackwardProbe policy zeroGcRtBin exportDir? profile 6 64 "zero-gc-slab-fd-iov-skip-still-pin" "backward:MUTANT_ZERO_GC_SLAB_FD_IOV_SKIP_STILL_PIN" (mkFdIovSys (some .mutFdIovSkipStillPin)) badFdIovSkipStillPinTargets true encodeFdIovProbeState encodeFdIovProbeAction,
     runLiveBackwardProbe policy zeroGcRtBin exportDir? profile 6 64 "zero-gc-slab-fd-iov-enclave-block" "backward:MUTANT_ZERO_GC_SLAB_FD_IOV_ENCLAVE_BLOCK" (mkFdIovSys (some .mutFdIovAllowBlockingInEnclave)) badFdIovAllowBlockingInEnclaveTargets true encodeFdIovProbeState encodeFdIovProbeAction,
     runLiveBackwardProbe policy zeroGcCompSeamBin exportDir? profile 6 128 "zero-gc-static-alloc-hardened" "backward:zero-gc-static-alloc-safe" (mkStaticCheckSys none) staticAllBadStates false encodeStaticProbeState encodeStaticProbeAction,
     runLiveBackwardProbe policy zeroGcCompSeamBin exportDir? profile 6 64 "zero-gc-static-skip-cold-branch" "backward:MUTANT_ZERO_GC_STATIC_SKIP_COLD_BRANCH" (mkStaticCheckSys (some .mutStaticSkipColdBranch)) badStaticColdBranchTargets true encodeStaticProbeState encodeStaticProbeAction,
     runLiveBackwardProbe policy zeroGcCompSeamBin exportDir? profile 6 64 "zero-gc-static-allow-escaping-flo" "backward:MUTANT_ZERO_GC_STATIC_ALLOW_ESCAPING_FLO" (mkStaticCheckSys (some .mutStaticAllowEscapingFlonum)) badStaticEscapingFloTargets true encodeStaticProbeState encodeStaticProbeAction,
     runLiveBackwardProbe policy zeroGcCompSeamBin exportDir? profile 6 64 "zero-gc-static-allow-unverified-callee" "backward:MUTANT_ZERO_GC_STATIC_ALLOW_UNVERIFIED_CALLEE" (mkStaticCheckSys (some .mutStaticAllowUnverifiedCallee)) badStaticUnverifiedCalleeTargets true encodeStaticProbeState encodeStaticProbeAction,
     runLiveBackwardProbe policy zeroGcCompSeamBin exportDir? profile 6 64 "zero-gc-static-allow-blocking-fd-io" "backward:MUTANT_ZERO_GC_STATIC_ALLOW_BLOCKING_FD_IO" (mkStaticCheckSys (some .mutStaticAllowBlockingFdIo)) badStaticBlockingFdIoTargets true encodeStaticProbeState encodeStaticProbeAction,
     runLiveBackwardProbe policy zeroGcRtBin exportDir? profile 6 256 "zero-gc-poller-reactor-hardened" "backward:zero-gc-poller-reactor-safe" (mkPollerSys none) pollerAllBadStates false encodePollerProbeState encodePollerProbeAction,
     runLiveBackwardProbe policy zeroGcRtBin exportDir? profile 6 128 "zero-gc-poller-close-inflight" "backward:MUTANT_ZERO_GC_POLLER_CLOSE_INFLIGHT" (mkPollerSys (some .mutPollerCloseWhileInflight)) badPollerCloseWhileInflightTargets true encodePollerProbeState encodePollerProbeAction,
     runLiveBackwardProbe policy zeroGcRtBin exportDir? profile 6 128 "zero-gc-poller-double-close" "backward:MUTANT_ZERO_GC_POLLER_DOUBLE_CLOSE" (mkPollerSys (some .mutPollerDoubleClose)) badPollerDoubleCloseTargets true encodePollerProbeState encodePollerProbeAction,
     runLiveBackwardProbe policy zeroGcRtBin exportDir? profile 6 128 "zero-gc-poller-skip-still-pin" "backward:MUTANT_ZERO_GC_POLLER_SKIP_STILL_PIN" (mkPollerSys (some .mutPollerSkipStillPinOuter)) badPollerSkipStillPinTargets true encodePollerProbeState encodePollerProbeAction,
     runLiveBackwardProbe policy zeroGcRtBin exportDir? profile 6 128 "zero-gc-poller-unpinned-poll" "backward:MUTANT_ZERO_GC_POLLER_UNPINNED_POLL" (mkPollerSys (some .mutPollerAllowUnpinnedPoll)) badPollerUnpinnedPollTargets true encodePollerProbeState encodePollerProbeAction,
     runLiveBackwardProbe policy zeroGcCompSeamBin exportDir? profile 6 256 "zero-gc-cross-module-hardened" "backward:zero-gc-cross-module-safe" (mkCrossModSys none) crossAllBadStates false encodeCrossModState encodeCrossModAction,
     runLiveBackwardProbe policy zeroGcCompSeamBin exportDir? profile 6 128 "zero-gc-cross-skip-link" "backward:MUTANT_ZERO_GC_CROSS_SKIP_LINK" (mkCrossModSys (some .mutCrossSkipLinkerWitness)) badCrossSkipLinkTargets true encodeCrossModState encodeCrossModAction,
     runLiveBackwardProbe policy zeroGcCompSeamBin exportDir? profile 6 128 "zero-gc-cross-early-witness" "backward:MUTANT_ZERO_GC_CROSS_EARLY_WITNESS" (mkCrossModSys (some .mutCrossEmitWitnessBeforeStageB)) badCrossEarlyWitTargets true encodeCrossModState encodeCrossModAction,
     runLiveBackwardProbe policy zeroGcCompSeamBin exportDir? profile 6 128 "zero-gc-cross-forged-extern" "backward:MUTANT_ZERO_GC_CROSS_FORGED_EXTERN" (mkCrossModSys (some .mutCrossForgedExternAccepted)) badCrossForgedExtTargets true encodeCrossModState encodeCrossModAction,
     runLiveBackwardProbe policy zeroGcCompSeamBin exportDir? profile 6 128 "zero-gc-cross-transitive-bad" "backward:MUTANT_ZERO_GC_CROSS_TRANSITIVE_BAD" (mkCrossModSys (some .mutCrossTransitiveUnverifiedCallee)) badCrossTransitiveTargets true encodeCrossModState encodeCrossModAction,
     runLiveBackwardProbe policy zeroGcCompSeamBin exportDir? profile 6 256 "zero-gc-unboxed-abi-hardened" "backward:zero-gc-unboxed-abi-safe" (mkUnboxedAbiSys none) abiAllBadStates false encodeUnboxedAbiState encodeUnboxedAbiAction,
     runLiveBackwardProbe policy zeroGcCompSeamBin exportDir? profile 6 128 "zero-gc-unboxed-drop-sig-mangle" "backward:MUTANT_ZERO_GC_UNBOXED_DROP_SIG_MANGLE" (mkUnboxedAbiSys (some .mutAbiDropSigMangle)) badAbiDriftTargets true encodeUnboxedAbiState encodeUnboxedAbiAction,
     runLiveBackwardProbe policy zeroGcCompSeamBin exportDir? profile 6 128 "zero-gc-unboxed-loop-f64box" "backward:MUTANT_ZERO_GC_UNBOXED_LOOP_F64BOX" (mkUnboxedAbiSys (some .mutAbiFlushF64BoxAtLoopEdge)) badAbiLoopBoxTargets true encodeUnboxedAbiState encodeUnboxedAbiAction,
     runLiveBackwardProbe policy zeroGcCompSeamBin exportDir? profile 6 128 "zero-gc-unboxed-safepoint" "backward:MUTANT_ZERO_GC_UNBOXED_SAFEPOINT" (mkUnboxedAbiSys (some .mutAbiAllowSafepointWithUnboxedReg)) badAbiSafepointTargets true encodeUnboxedAbiState encodeUnboxedAbiAction,
     runLiveBackwardProbe policy zeroGcCompSeamBin exportDir? profile 6 128 "zero-gc-unboxed-signed-ub" "backward:MUTANT_ZERO_GC_UNBOXED_SIGNED_UB" (mkUnboxedAbiSys (some .mutAbiSignedOverflowUb)) badAbiSignedUbTargets true encodeUnboxedAbiState encodeUnboxedAbiAction,
     runLiveBackwardProbe policy zeroGcCompSeamBin exportDir? profile 6 256 "zero-gc-escape-scratch-hardened" "backward:zero-gc-escape-scratch-safe" (mkEscapeScratchSys none) escapeAllBadStates false encodeEscapeProbeState encodeEscapeProbeAction,
     runLiveBackwardProbe policy zeroGcCompSeamBin exportDir? profile 6 128 "zero-gc-escape-return-scratch" "backward:MUTANT_ZERO_GC_ESCAPE_RETURN_SCRATCH" (mkEscapeScratchSys (some .mutEscapeReturnScratchPtr)) badEscapeReturnTargets true encodeEscapeProbeState encodeEscapeProbeAction,
     runLiveBackwardProbe policy zeroGcCompSeamBin exportDir? profile 6 128 "zero-gc-escape-upward-store" "backward:MUTANT_ZERO_GC_ESCAPE_UPWARD_STORE" (mkEscapeScratchSys (some .mutEscapeUpwardStoreToGlobal)) badEscapeStoreTargets true encodeEscapeProbeState encodeEscapeProbeAction,
     runLiveBackwardProbe policy zeroGcCompSeamBin exportDir? profile 6 128 "zero-gc-scratch-skip-reset" "backward:MUTANT_ZERO_GC_SCRATCH_SKIP_RESET" (mkEscapeScratchSys (some .mutScratchSkipLoopReset)) badScratchLeakTargets true encodeEscapeProbeState encodeEscapeProbeAction,
     runLiveBackwardProbe policy zeroGcCompSeamBin exportDir? profile 6 128 "zero-gc-scratch-exceed-cap" "backward:MUTANT_ZERO_GC_SCRATCH_EXCEED_CAP" (mkEscapeScratchSys (some .mutScratchExceedStaticCap)) badScratchCapTargets true encodeEscapeProbeState encodeEscapeProbeAction,
     runLiveBackwardProbe policy zeroGcCompSeamBin exportDir? profile 6 256 "zero-gc-bare-metal-hardened" "backward:zero-gc-bare-metal-safe" (mkBareMetalSys none) bareAllBadStates false encodeBareProbeState encodeBareProbeAction,
     runLiveBackwardProbe policy zeroGcCompSeamBin exportDir? profile 6 128 "zero-gc-bare-emit-heap-sym" "backward:MUTANT_ZERO_GC_BARE_EMIT_HEAP_SYM" (mkBareMetalSys (some .mutBareEmitHeapSymbol)) badBareHeapTargets true encodeBareProbeState encodeBareProbeAction,
     runLiveBackwardProbe policy zeroGcCompSeamBin exportDir? profile 6 128 "zero-gc-bare-unbounded-rec" "backward:MUTANT_ZERO_GC_BARE_UNBOUNDED_REC" (mkBareMetalSys (some .mutBareAllowUnboundedRecursion)) badBareRecTargets true encodeBareProbeState encodeBareProbeAction,
     runLiveBackwardProbe policy zeroGcCompSeamBin exportDir? profile 6 128 "zero-gc-bare-arena-overflow" "backward:MUTANT_ZERO_GC_BARE_ARENA_OVERFLOW" (mkBareMetalSys (some .mutBareStaticArenaOverflow)) badBareArenaTargets true encodeBareProbeState encodeBareProbeAction,
     runLiveBackwardProbe policy zeroGcCompSeamBin exportDir? profile 6 128 "zero-gc-bare-soft-double-m4f" "backward:MUTANT_ZERO_GC_BARE_SOFT_DOUBLE_M4F" (mkBareMetalSys (some .mutBareSoftDoubleOnM4F)) badBareSoftF64Targets true encodeBareProbeState encodeBareProbeAction,
     runLiveBackwardProbe policy coreGcBin exportDir? profile 6 64 "immix-hardened" "backward:immix-safe" (mkImmixSys none) immixAllBad false encodeImmixState encodeImmixAct,
     runLiveBackwardProbe policy coreGcBin exportDir? profile 6 64 "immix-evac-pinned" "backward:MUTANT_IMMIX_EVAC_PINNED" (mkImmixSys (some .badEvacPinnedObj)) immixBadPinned true encodeImmixState encodeImmixAct,
     runLiveBackwardProbe policy coreGcBin exportDir? profile 6 64 "immix-double-forward" "backward:MUTANT_IMMIX_DOUBLE_FORWARD" (mkImmixSys (some .badDoubleForward)) immixBadDoubleFwd true encodeImmixState encodeImmixAct,
     runLiveBackwardProbe policy coreGcBin exportDir? profile 6 64 "immix-munmap-live-slab" "backward:MUTANT_IMMIX_MUNMAP_LIVE_SLAB" (mkImmixSys (some .badMunmapLiveSlab)) immixBadMunmap true encodeImmixState encodeImmixAct,
     runLiveBackwardProbe policy coreGcBin exportDir? profile 6 512 "gc-opt-hardened" "backward:gc-opt-safe" (mkGcOptSys none) gcOptBadStates false encodeGcOptState encodeGcOptAct,
     runLiveBackwardProbe policy coreGcBin exportDir? profile 6 512 "gc-opt-leaf-clear-with-ptr" "backward:MUTANT_GC_OPT_LEAF_CLEAR_WITH_PTR" (mkGcOptSys (some .mutLeafClearWithPtr)) gcOptBadStates true encodeGcOptState encodeGcOptAct,
     runLiveBackwardProbe policy coreGcBin exportDir? profile 6 512 "gc-opt-hole-claim-skip-set-ptrs" "backward:MUTANT_GC_OPT_HOLE_CLAIM_SKIP_SET_PTRS" (mkGcOptSys (some .mutHoleClaimSkipSetPtrs)) gcOptBadStates true encodeGcOptState encodeGcOptAct,
     runLiveBackwardProbe policy coreGcBin exportDir? profile 6 512 "gc-opt-plab-overlap-snap" "backward:MUTANT_GC_OPT_PLAB_OVERLAP_SNAP" (mkGcOptSys (some .mutPlabOverlapSweepSnap)) gcOptBadStates true encodeGcOptState encodeGcOptAct,
     runLiveBackwardProbe policy coreGcBin exportDir? profile 6 512 "gc-opt-dead-recycle-with-live" "backward:MUTANT_GC_OPT_DEAD_RECYCLE_WITH_LIVE" (mkGcOptSys (some .mutDeadRecycleWithLive)) gcOptBadStates true encodeGcOptState encodeGcOptAct,
     runLiveBackwardProbe policy coreGcBin exportDir? profile 6 512 "gc-opt-weak-clear-after-sweep" "backward:MUTANT_GC_OPT_WEAK_CLEAR_AFTER_SWEEP" (mkGcOptSys (some .mutWeakClearAfterSweep)) gcOptBadStates true encodeGcOptState encodeGcOptAct,
     runLiveBackwardProbe policy coreGcBin exportDir? profile 6 128 "gc-dirty-hint-hardened" "backward:gc-dirty-hint-safe" (mkDirtyHintSys none) dirtyHintBadStates false encodeDirtyHintState encodeDirtyHintAct,
     runLiveBackwardProbe policy coreGcBin exportDir? profile 6 128 "gc-dirty-hint-bypass" "backward:MUTANT_GC_DIRTY_HINT_BYPASS" (mkDirtyHintSys (some .mutBypassHintOnDirty)) dirtyHintBadStates true encodeDirtyHintState encodeDirtyHintAct,
     runLiveBackwardProbe policy coreGcBin exportDir? profile 6 128 "gc-dirty-hint-dup-scan" "backward:MUTANT_GC_DIRTY_HINT_DUP_SCAN" (mkDirtyHintSys (some .mutSkipDedupGuard)) dirtyHintBadStates true encodeDirtyHintState encodeDirtyHintAct,
     runLiveBackwardProbe policy coreGcBin exportDir? profile 6 128 "gc-dirty-hint-contract-stale" "backward:MUTANT_GC_DIRTY_HINT_CONTRACT_STALE" (mkDirtyHintSys (some .mutContractNoOverflow)) dirtyHintBadStates true encodeDirtyHintState encodeDirtyHintAct,
     runLiveBackwardProbe policy coreGcBin exportDir? profile 6 128 "gc-dirty-hint-still-skip" "backward:MUTANT_GC_DIRTY_HINT_STILL_SKIP" (mkDirtyHintSys (some .mutStillSkipNonzero)) dirtyHintBadStates true encodeDirtyHintState encodeDirtyHintAct,
     runLiveBackwardProbe policy coreGcBin exportDir? profile 6 128 "gc-dirty-hint-satb-undrained" "backward:MUTANT_GC_DIRTY_HINT_SATB_UNDRAINED" (mkDirtyHintSys (some .mutOverflowClearWithoutDrain)) dirtyHintBadStates true encodeDirtyHintState encodeDirtyHintAct,
     runLiveBackwardProbe policy coreGcBin exportDir? profile 6 128 "gc-cleanup-lifo-hardened" "backward:gc-cleanup-lifo-safe" (mkCleanupLifoSys none) cleanupLifoBadStates false encodeCleanupLifoState encodeCleanupLifoAct,
     runLiveBackwardProbe policy coreGcBin exportDir? profile 6 128 "gc-cleanup-skip-barrier" "backward:MUTANT_GC_CLEANUP_SKIP_BARRIER" (mkCleanupLifoSys (some .mutSkipCleanupBarrier)) cleanupLifoBadStates true encodeCleanupLifoState encodeCleanupLifoAct,
     runLiveBackwardProbe policy coreGcBin exportDir? profile 6 128 "gc-lifo-spill-no-quiescence" "backward:MUTANT_GC_LIFO_SPILL_NO_QUIESCENCE" (mkCleanupLifoSys (some .mutSpillWithoutQuiescenceBump)) cleanupLifoBadStates true encodeCleanupLifoState encodeCleanupLifoAct,
     runLiveBackwardProbe policy coreGcBin exportDir? profile 6 128 "gc-post-snap-drop-overflow" "backward:MUTANT_GC_POST_SNAP_DROP_OVF" (mkCleanupLifoSys (some .mutDropPostSnapOverflow)) cleanupLifoBadStates true encodeCleanupLifoState encodeCleanupLifoAct,
     runLiveBackwardProbe policy coreGcBin exportDir? profile 6 128 "gc-weak-hint-duplicate" "backward:MUTANT_GC_WEAK_HINT_DUP" (mkCleanupLifoSys (some .mutAllowDuplicateWeakHint)) cleanupLifoBadStates true encodeCleanupLifoState encodeCleanupLifoAct,
     runLiveBackwardProbe policy coreGcBin exportDir? profile 6 128 "gc-surv-fallback-under-reserve" "backward:MUTANT_GC_SURV_FALLBACK_UNDER_RESERVE" (mkCleanupLifoSys (some .mutSurvFallbackUnderReserve)) cleanupLifoBadStates true encodeCleanupLifoState encodeCleanupLifoAct,
     -- L4 Continuations, Effects & Generators (12 probes)
     runLiveBackwardProbe policy "" exportDir? profile 6 64 "effect-hardened" "backward:effect-safe" (mkEffSys none) effAllBad false encodeEffState encodeEffAct,
     runLiveBackwardProbe policy "" exportDir? profile 6 64 "effect-zombie-cap" "backward:MUTANT_EFFECT_ZOMBIE_CAP" (mkEffSys (some .badInvokeZombieCap)) effBadZombie true encodeEffState encodeEffAct,
     runLiveBackwardProbe policy "" exportDir? profile 6 64 "effect-handler-leak" "backward:MUTANT_EFFECT_HANDLER_LEAK" (mkEffSys (some .badExitWithoutPopHandler)) effBadLeak true encodeEffState encodeEffAct,
     runLiveBackwardProbe policy "" exportDir? profile 6 64 "effect-barrier-bypass" "backward:MUTANT_EFFECT_BARRIER_BYPASS" (mkEffSys (some .badResumeAcrossBarrier)) effBadBarrier true encodeEffState encodeEffAct,
     runLiveBackwardProbe policy "" exportDir? profile 6 64 "generator-hardened" "backward:generator-safe" (mkGenSys none) genAllBad false encodeGenState encodeGenAct,
     runLiveBackwardProbe policy "" exportDir? profile 6 64 "generator-reentrant-resume" "backward:MUTANT_GEN_REENTRANT_RESUME" (mkGenSys (some .badReentrantResumeRunning)) genBadReentrant true encodeGenState encodeGenAct,
     runLiveBackwardProbe policy "" exportDir? profile 6 64 "generator-reverse-lifo" "backward:MUTANT_GEN_REVERSE_LIFO" (mkGenSys (some .badReverseLifoUnwind)) genBadLifo true encodeGenState encodeGenAct,
     runLiveBackwardProbe policy "" exportDir? profile 6 64 "generator-guard-leak" "backward:MUTANT_GEN_GUARD_LEAK" (mkGenSys (some .badFinishSkipGuardCleanup)) genBadLeak true encodeGenState encodeGenAct,
     runLiveBackwardProbe policy "" exportDir? profile 6 64 "srfi226-hardened" "backward:srfi226-safe" (mkSrfi226Sys none) srfi226AllBadStates false encodeSrfi226State encodeSrfi226Act,
     runLiveBackwardProbe policy "" exportDir? profile 6 64 "srfi226-double-resume" "backward:MUTANT_SRFI226_DOUBLE_RESUME" (mkSrfi226Sys (some .badResumeNonAtomic)) srfi226BadDoubleResume true encodeSrfi226State encodeSrfi226Act,
     runLiveBackwardProbe policy "" exportDir? profile 6 64 "srfi226-cas-before-barrier" "backward:MUTANT_SRFI226_CAS_BEFORE_BARRIER" (mkSrfi226Sys (some .badCasBeforeBarrierCheck)) srfi226BadBarrier true encodeSrfi226State encodeSrfi226Act,
     runLiveBackwardProbe policy "" exportDir? profile 6 64 "srfi226-reclaim-during-satb" "backward:MUTANT_SRFI226_SATB_RECLAIM" (mkSrfi226Sys (some .badReclaimDuringSatb)) srfi226BadSatbReclaim true encodeSrfi226State encodeSrfi226Act,
     -- L5 Work-Stealing, Fiber Channels & Waiter Kernel (12 probes)
     runLiveBackwardProbe policy "" exportDir? profile 6 64 "ws-deque-hardened" "backward:ws-deque-safe" (mkWsSys none) wsAllBadStates false encodeWsState encodeWsAct,
     runLiveBackwardProbe policy "" exportDir? profile 6 64 "ws-deque-owner-pop-no-cas" "backward:MUTANT_WS_OWNER_POP_NO_CAS" (mkWsSys (some .badOwnerPopNoCas)) wsBadDoubleConsume true encodeWsState encodeWsAct,
     runLiveBackwardProbe policy "" exportDir? profile 6 64 "ws-deque-overwrite-slot" "backward:MUTANT_WS_OVERWRITE_SLOT" (mkWsSys (some .badOverwriteLiveSlot)) wsBadOverwrite true encodeWsState encodeWsAct,
     runLiveBackwardProbe policy "" exportDir? profile 6 64 "ws-deque-leak-permit" "backward:MUTANT_WS_LEAK_PERMIT" (mkWsSys (some .badLeakSearchPermit)) wsBadPermitLeak true encodeWsState encodeWsAct,
     runLiveBackwardProbe policy "" exportDir? profile 6 64 "fiber-chan-hardened" "backward:fiber-chan-safe" (mkChanSys none) chanAllBad false encodeChanState encodeChanAct,
     runLiveBackwardProbe policy "" exportDir? profile 6 64 "fiber-chan-fifo-bypass" "backward:MUTANT_CHAN_FIFO_BYPASS" (mkChanSys (some .badSlowRecvBypassRing)) chanBadFifo true encodeChanState encodeChanAct,
     runLiveBackwardProbe policy "" exportDir? profile 6 64 "fiber-chan-cancel-aba" "backward:MUTANT_CHAN_CANCEL_ABA" (mkChanSys (some .badCancelCasAbaRecycle)) chanBadAba true encodeChanState encodeChanAct,
     runLiveBackwardProbe policy "" exportDir? profile 6 64 "fiber-chan-select-dual-claim" "backward:MUTANT_CHAN_SELECT_DUAL_CLAIM" (mkChanSys (some .badSelectDualClaim)) chanBadDualClaim true encodeChanState encodeChanAct,
     runLiveBackwardProbe policy "" exportDir? profile 6 64 "waiter-kernel-hardened" "backward:waiter-kernel-safe" (mkWaiterSys none) waiterAllBadStates false encodeWaiterState encodeWaiterAct,
     runLiveBackwardProbe policy "" exportDir? profile 6 64 "waiter-timeout-clobber" "backward:MUTANT_WAITER_TIMEOUT_CLOBBER" (mkWaiterSys (some .badTimeoutClobbersWoken)) waiterBadLostWake true encodeWaiterState encodeWaiterAct,
     runLiveBackwardProbe policy "" exportDir? profile 6 64 "waiter-double-wake" "backward:MUTANT_WAITER_DOUBLE_WAKE" (mkWaiterSys (some .badDoubleClaimWake)) waiterBadDoubleWake true encodeWaiterState encodeWaiterAct,
     runLiveBackwardProbe policy "" exportDir? profile 6 64 "waiter-wake-before-publish" "backward:MUTANT_WAITER_WAKE_BEFORE_PUBLISH" (mkWaiterSys (some .badWakeBeforePublish)) waiterBadStaleValue true encodeWaiterState encodeWaiterAct,
     -- L3/L5 Seqlock Lock-Free Symkey Reader (6 probes)
     runLiveBackwardProbe policy "" exportDir? profile 8 256 "symkey-lockfree-seqlock-hardened" "backward:symkey-lockfree-seqlock-safe" (mkSymkeySys none) symkeyAllBadStates false (fun s => Lean.Json.str (reprStr s)) (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 8 256 "symkey-drop-node-publish-release" "backward:MUTANT_SYMKEY_DROP_NODE_RELEASE" (mkSymkeySys (some .badDropNodePublishRelease)) badUninitStates true (fun s => Lean.Json.str (reprStr s)) (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 8 256 "symkey-relink-before-odd-seq" "backward:MUTANT_SYMKEY_RELINK_BEFORE_ODD" (mkSymkeySys (some .badRelinkBeforeOddSeq)) badCycleIdleStates true (fun s => Lean.Json.str (reprStr s)) (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 8 256 "symkey-skip-midwalk-seq-check" "backward:MUTANT_SYMKEY_SKIP_MIDWALK_SEQ" (mkSymkeySys (some .badSkipMidWalkSeqCheck)) badCycleRelinkedStates true (fun s => Lean.Json.str (reprStr s)) (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 8 256 "symkey-skip-final-seq-check" "backward:MUTANT_SYMKEY_SKIP_FINAL_SEQ" (mkSymkeySys (some .badSkipFinalSeqCheckOnMiss)) badFalseMissStates true (fun s => Lean.Json.str (reprStr s)) (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 8 256 "symkey-plain-interned-pred-race" "backward:MUTANT_SYMKEY_PLAIN_INTERNED_PRED" (mkSymkeySys (some .badPlainInternedPredRead)) badInternedPredRaceStates true (fun s => Lean.Json.str (reprStr s)) (fun a => Lean.Json.str (reprStr a)),
     -- L4 SRFI 226 Dual-Mode One-Shot & Bi-Weak Thread Reclamation (8 probes)
     runLiveBackwardProbe policy "" exportDir? profile 5 96 "srfi226-dual-oneshot-hardened" "backward:srfi226-dual-oneshot-safe" (mkDualOneshotSys none) allOneshotBadStates false encodeOneshotState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 96 "srfi226-interp-nonatomic-cas" "backward:MUTANT_SRFI226_INTERP_NONATOMIC_CAS" (mkDualOneshotSys (some .badInterpNonAtomicCas)) badOneshotDoubleStates true encodeOneshotState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 96 "srfi226-disjoint-mutex-vs-hw-cas" "backward:MUTANT_SRFI226_DISJOINT_MUTEX_VS_HW_CAS" (mkDualOneshotSys (some .badDisjointMutexVsHwCas)) badOneshotDoubleStates true encodeOneshotState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 96 "srfi226-clear-drop-satb" "backward:MUTANT_SRFI226_CLEAR_DROP_SATB" (mkDualOneshotSys (some .badClearDropSatb)) badOneshotSatbStates true encodeOneshotState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 96 "srfi226-biweak-thread-hardened" "backward:srfi226-biweak-thread-safe" (mkBiWeakThreadSys none) allBiWeakBadStates false (fun s => Lean.Json.str (reprStr s)) (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 96 "srfi226-weak-keys-only-cycle-leak" "backward:MUTANT_SRFI226_WEAK_KEYS_ONLY_CYCLE" (mkBiWeakThreadSys (some .badWeakKeysOnlyTable)) badWeakKeysCycleStates true (fun s => Lean.Json.str (reprStr s)) (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 96 "srfi226-skip-exit-sever-leak" "backward:MUTANT_SRFI226_SKIP_EXIT_SEVER" (mkBiWeakThreadSys (some .badSkipExitSever)) badSkipExitSeverStates true (fun s => Lean.Json.str (reprStr s)) (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 96 "srfi226-biweak-without-tc-anchor" "backward:MUTANT_SRFI226_BIWEAK_NO_TC_ANCHOR" (mkBiWeakThreadSys (some .badBiWeakWithoutTcAnchor)) badPrematureCollectStates true (fun s => Lean.Json.str (reprStr s)) (fun a => Lean.Json.str (reprStr a)) ]

private def encodeSentinelEvacIpcState (s : SentinelEvacIpcState) : Lean.Json :=
  Lean.Json.mkObj
    [ ("satbActive", Lean.toJson s.satbActive)
    , ("evacTracked", Lean.toJson s.evacTracked)
    , ("warmPublished", Lean.toJson s.warmPublished)
    , ("fault", Lean.toJson s.fault) ]

private def encodeSentinelEvacIpcAct (a : SentinelEvacIpcAction) : Lean.Json :=
  Lean.Json.str (reprStr a)

private def encodeUnifiedProbeState (s : UnifiedProbeState) : Lean.Json :=
  Lean.Json.mkObj
    [ ("markActive", Lean.toJson s.markActive)
    , ("cardDirty", Lean.toJson s.cardDirty)
    , ("enclaveActive", Lean.toJson s.enclaveActive)
    , ("fault", Lean.toJson s.fault) ]

private def encodeUnifiedProbeAct (a : UnifiedProbeAction) : Lean.Json :=
  Lean.Json.str (reprStr a)

private def unifiedBadFor (f : Nat) : List UnifiedProbeState :=
  unifiedBadStates.filter (fun s => s.fault == f)

def buildCrossLayerSeamProbes (policy : GuardPolicy) (exportDir? : Option String) (profile : RefutationProfile)
    (zeroGcBin zeroGcCompSeamBin realGcHintsBin realWbIpcBin realSatbBcastBin realStillSweepBin realMinorOrderBin : String := "") :
    Array (IO TargetOutcome) :=
  #[ runLiveBackwardProbe policy zeroGcCompSeamBin exportDir? profile 6 64 "seam1-gc-io-hardened" "backward:seam1-safe" safeGcIoSys gcIoBadStates false encodeGcIoSeamState encodeGcIoSeamAct,
     runLiveBackwardProbe policy zeroGcCompSeamBin exportDir? profile 6 64 "seam1-gc-io-drop-borrow" "backward:MUTANT_SEAM1_DROP_BORROW" mutantGcIoDropBorrowGuardSys gcIoBadStates true encodeGcIoSeamState encodeGcIoSeamAct,
     runLiveBackwardProbe policy zeroGcCompSeamBin exportDir? profile 6 64 "seam2-satb-weak-hardened" "backward:seam2-safe" safeSatbWeakSys satbWeakBadStates false encodeSatbWeakState encodeSatbWeakAct,
     runLiveBackwardProbe policy zeroGcCompSeamBin exportDir? profile 6 64 "seam2-satb-weak-drop-barrier" "backward:MUTANT_SEAM2_DROP_WEAK_BARRIER" mutantSatbDropWeakBarrierSys satbWeakBadStates true encodeSatbWeakState encodeSatbWeakAct,
     runLiveBackwardProbe policy "" exportDir? profile 6 64 "seam3-effect-barrier-hardened" "backward:seam3-safe" safeEffectBarrierSys effectBarrierBadStates false encodeEffectBarrierState encodeEffectBarrierAct,
     runLiveBackwardProbe policy "" exportDir? profile 6 64 "seam3-effect-barrier-bypass" "backward:MUTANT_SEAM3_BYPASS_BARRIER" mutantEffectBypassBarrierSys effectBarrierBadStates true encodeEffectBarrierState encodeEffectBarrierAct,
     runLiveBackwardProbe policy "" exportDir? profile 5 64 "seam4-ws-parker-hardened" "backward:seam4-safe" safeWsParkerSys wsParkerBadStates false encodeWsParkerState encodeWsParkerAct,
     runLiveBackwardProbe policy "" exportDir? profile 5 64 "seam4-ws-parker-drop-recheck" "backward:MUTANT_SEAM4_DROP_RECHECK" mutantWsParkerDropRecheckSys wsParkerBadStates true encodeWsParkerState encodeWsParkerAct,
     runLiveBackwardProbe policy zeroGcCompSeamBin exportDir? profile 6 64 "seam5-resize-handshake-hardened" "backward:seam5-safe" safeResizeHandshakeSys resizeHandshakeBadStates false encodeResizeHandshakeState encodeResizeHandshakeAct,
     runLiveBackwardProbe policy zeroGcCompSeamBin exportDir? profile 6 64 "seam5-resize-handshake-overlap" "backward:MUTANT_SEAM5_RESIZE_OVERLAP" mutantResizeDuringHandshakeSys resizeHandshakeBadStates true encodeResizeHandshakeState encodeResizeHandshakeAct,
     runLiveBackwardProbe policy zeroGcCompSeamBin exportDir? profile 8 64 "seam6-satb-shadow-hardened" "backward:seam6-safe" safeSatbShadowStackSys satbShadowStackBadStates false encodeSatbShadowStackState encodeSatbShadowStackAct,
     runLiveBackwardProbe policy zeroGcCompSeamBin exportDir? profile 8 64 "seam6-satb-shadow-drop-pin" "backward:MUTANT_SEAM6_DROP_SHADOW_PIN" mutantSatbDropShadowPinSys satbShadowStackBadStates true encodeSatbShadowStackState encodeSatbShadowStackAct,
     runLiveBackwardProbe policy "" exportDir? profile 6 64 "seam7-srfi226-waiter-hardened" "backward:seam7-safe" safeSrfi226WaiterSys srfi226WaiterBadStates false encodeSrfi226WaiterState encodeSrfi226WaiterAct,
     runLiveBackwardProbe policy "" exportDir? profile 6 64 "seam7-srfi226-waiter-drop-cas" "backward:MUTANT_SEAM7_DROP_ONESHOT_CAS" mutantSrfi226DropOneShotCasSys srfi226WaiterBadStates true encodeSrfi226WaiterState encodeSrfi226WaiterAct,
     runLiveBackwardProbe policy zeroGcBin exportDir? profile 6 128 "seam8-enclave-unboxed-abi-hardened" "backward:seam8-safe" (mkSeam8Sys none) seam8BadStates false encodeSeam8State encodeSeam8Act,
     runLiveBackwardProbe policy zeroGcBin exportDir? profile 6 128 "seam8-enclave-fallback-boxed" "backward:MUTANT_SEAM8_FALLBACK_BOXED" (mkSeam8Sys (some .mutFallbackBoxedGvm)) seam8BadStates true encodeSeam8State encodeSeam8Act,
     runLiveBackwardProbe policy zeroGcBin exportDir? profile 6 128 "seam8-enclave-skip-still-vec" "backward:MUTANT_SEAM8_SKIP_STILL_VEC" (mkSeam8Sys (some .mutSkipStillVecCheck)) seam8BadStates true encodeSeam8State encodeSeam8Act,
     runLiveBackwardProbe policy zeroGcBin exportDir? profile 6 128 "seam9-scratch-arena-hardened" "backward:seam9-safe" (mkSeam9Sys none) seam9BadStates false encodeSeam9State encodeSeam9Act,
     runLiveBackwardProbe policy zeroGcBin exportDir? profile 6 128 "seam9-scratch-tier2-raw-stack" "backward:MUTANT_SEAM9_TIER2_RAW_STACK" (mkSeam9Sys (some .mutTier2ToRawStack)) seam9BadStates true encodeSeam9State encodeSeam9Act,
     runLiveBackwardProbe policy zeroGcBin exportDir? profile 6 128 "seam9-scratch-skip-hp-restore" "backward:MUTANT_SEAM9_SKIP_HP_RESTORE" (mkSeam9Sys (some .mutExitSkipHpRestore)) seam9BadStates true encodeSeam9State encodeSeam9Act,
     runLiveBackwardProbe policy zeroGcBin exportDir? profile 6 256 "seam10-shm-attach-hardened" "backward:seam10-safe" (mkSeam10Sys none) seam10BadStates false encodeSeam10State encodeSeam10Act,
     runLiveBackwardProbe policy zeroGcBin exportDir? profile 6 256 "seam10-shm-skip-bounds-align" "backward:MUTANT_SEAM10_SKIP_BOUNDS_ALIGN" (mkSeam10Sys (some .mutAttachSkipBoundsAlign)) seam10BadStates true encodeSeam10State encodeSeam10Act,
     runLiveBackwardProbe policy zeroGcBin exportDir? profile 6 256 "seam10-shm-detach-while-pinned" "backward:MUTANT_SEAM10_DETACH_WHILE_PINNED" (mkSeam10Sys (some .mutDetachWhilePinned)) seam10BadStates true encodeSeam10State encodeSeam10Act,
     runLiveBackwardProbe policy zeroGcBin exportDir? profile 6 256 "seam10-shm-before-magic" "backward:MUTANT_SEAM10_BEFORE_MAGIC" (mkSeam10Sys (some .mutAttachBeforeMagicRelease)) seam10BadStates true encodeSeam10State encodeSeam10Act,
     runLiveBackwardProbe policy zeroGcBin exportDir? profile 7 256 "zero-gc-shm-attach-hardened" "backward:zero-gc-shm-attach-safe" (mkShmAttachSys none) shmAttachBadStates false encodeShmProtoState encodeShmProtoAct,
     runLiveBackwardProbe policy zeroGcBin exportDir? profile 7 256 "zero-gc-shm-skip-magic-acq" "backward:MUTANT_SHM_SKIP_MAGIC_ACQ" (mkShmAttachSys (some .mutAttachSkipMagicAcq)) shmAttachBadStates true encodeShmProtoState encodeShmProtoAct,
     runLiveBackwardProbe policy zeroGcBin exportDir? profile 7 256 "zero-gc-shm-unmap-ignore-pins" "backward:MUTANT_SHM_UNMAP_IGNORE_PINS" (mkShmAttachSys (some .mutUnmapIgnorePins)) shmAttachBadStates true encodeShmProtoState encodeShmProtoAct,
     runLiveBackwardProbe policy zeroGcBin exportDir? profile 7 256 "zero-gc-shm-pin-after-detach" "backward:MUTANT_SHM_PIN_AFTER_DETACH" (mkShmAttachSys (some .mutPinIgnoreDetached)) shmAttachBadStates true encodeShmProtoState encodeShmProtoAct,
     runLiveBackwardProbe policy zeroGcBin exportDir? profile 7 256 "zero-gc-shm-skip-bounds" "backward:MUTANT_SHM_SKIP_BOUNDS" (mkShmAttachSys (some .mutAttachSkipBounds)) shmAttachBadStates true encodeShmProtoState encodeShmProtoAct,
     runLiveBackwardProbe policy zeroGcBin exportDir? profile 7 256 "zero-gc-shm-bcast-slab-arena-hardened" "backward:zero-gc-route-c-safe" (mkRouteCSys none) routeCBadStates false encodeRouteCState encodeRouteCAct,
     runLiveBackwardProbe policy zeroGcBin exportDir? profile 7 256 "zero-gc-shm-bcast-skip-odd" "backward:MUTANT_SHM_BCAST_SKIP_ODD" (mkRouteCSys (some .mutBcastSkipOddMark)) routeCBadStates true encodeRouteCState encodeRouteCAct,
     runLiveBackwardProbe policy zeroGcBin exportDir? profile 7 256 "zero-gc-shm-bcast-skip-v2" "backward:MUTANT_SHM_BCAST_SKIP_V2" (mkRouteCSys (some .mutBcastSkipV2Verify)) routeCBadStates true encodeRouteCState encodeRouteCAct,
     runLiveBackwardProbe policy zeroGcBin exportDir? profile 7 256 "zero-gc-shm-slab-drop-aba" "backward:MUTANT_SHM_SLAB_DROP_ABA" (mkRouteCSys (some .mutSlabDropAbaTag)) routeCBadStates true encodeRouteCState encodeRouteCAct,
     runLiveBackwardProbe policy zeroGcBin exportDir? profile 7 256 "zero-gc-shm-slab-push-before-gen" "backward:MUTANT_SHM_SLAB_PUSH_BEFORE_GEN" (mkRouteCSys (some .mutSlabPushBeforeGenBump)) routeCBadStates true encodeRouteCState encodeRouteCAct,
     runLiveBackwardProbe policy zeroGcBin exportDir? profile 7 256 "zero-gc-shm-bcast-slab-unmap-pinned" "backward:MUTANT_SHM_BCAST_SLAB_UNMAP_PINNED" (mkRouteCSys (some .mutShmUnmapWhilePinned)) routeCBadStates true encodeRouteCState encodeRouteCAct,
     runLiveBackwardProbe policy zeroGcBin exportDir? profile 7 256 "zero-gc-bare-reentrant-static-race" "backward:MUTANT_BARE_REENTRANT_STATIC_RACE" (mkRouteCSys (some .mutReentrantSharedStaticRace)) routeCBadStates true encodeRouteCState encodeRouteCAct,
     runLiveBackwardProbe policy zeroGcBin exportDir? profile 6 128 "zero-gc-struct-values-shm-typed-hardened" "backward:zero-gc-r2-safe" (mkR2Sys none) r2BadStates false encodeR2State encodeR2Act,
     runLiveBackwardProbe policy zeroGcBin exportDir? profile 6 128 "zero-gc-struct-escape-return" "backward:MUTANT_ZGC_STRUCT_ESCAPE" (mkR2Sys (some .mutStructEscapeReturn)) r2BadStates true encodeR2State encodeR2Act,
     runLiveBackwardProbe policy zeroGcBin exportDir? profile 6 128 "zero-gc-struct-oob-index" "backward:MUTANT_ZGC_STRUCT_OOB" (mkR2Sys (some .mutStructOobIndex)) r2BadStates true encodeR2State encodeR2Act,
     runLiveBackwardProbe policy zeroGcBin exportDir? profile 6 128 "zero-gc-values-arity-mismatch" "backward:MUTANT_ZGC_VALUES_ARITY" (mkR2Sys (some .mutValuesArityMismatch)) r2BadStates true encodeR2State encodeR2Act,
     runLiveBackwardProbe policy zeroGcBin exportDir? profile 6 128 "zero-gc-shm-typed-oob-write" "backward:MUTANT_ZGC_SHM_TYPED_OOB" (mkR2Sys (some .mutShmTypedOobWrite)) r2BadStates true encodeR2State encodeR2Act,
     runLiveBackwardProbe policy zeroGcBin exportDir? profile 6 128 "zero-gc-shm-typed-stale-gen" "backward:MUTANT_ZGC_SHM_TYPED_STALE_GEN" (mkR2Sys (some .mutShmTypedStaleGen)) r2BadStates true encodeR2State encodeR2Act,
     runLiveBackwardProbe policy zeroGcBin exportDir? profile 6 128 "zero-gc-shm-span-arena-hardened" "backward:zero-gc-span-arena-safe" (mkShmSpanArenaSys none) shmSpanArenaBadStates false encodeShmSpanArenaState encodeShmSpanArenaAct,
     runLiveBackwardProbe policy zeroGcBin exportDir? profile 6 128 "zero-gc-shm-span-leak-pin" "backward:MUTANT_ZGC_SPAN_LEAK_PIN" (mkShmSpanArenaSys (some .mutSpanLeakPinOnPartialFail)) shmSpanArenaBadStates true encodeShmSpanArenaState encodeShmSpanArenaAct,
     runLiveBackwardProbe policy zeroGcBin exportDir? profile 6 128 "zero-gc-shm-span-skip-gen" "backward:MUTANT_ZGC_SPAN_SKIP_GEN" (mkShmSpanArenaSys (some .mutSpanSkipGenCheck)) shmSpanArenaBadStates true encodeShmSpanArenaState encodeShmSpanArenaAct,
     runLiveBackwardProbe policy zeroGcBin exportDir? profile 6 128 "zero-gc-shm-span-oob" "backward:MUTANT_ZGC_SPAN_OOB" (mkShmSpanArenaSys (some .mutSpanOobOverflow)) shmSpanArenaBadStates true encodeShmSpanArenaState encodeShmSpanArenaAct,
     runLiveBackwardProbe policy zeroGcBin exportDir? profile 6 128 "zero-gc-bare-arena-null-deref" "backward:MUTANT_ZGC_ARENA_NULL_DEREF" (mkShmSpanArenaSys (some .mutArenaDerefAfterNull)) shmSpanArenaBadStates true encodeShmSpanArenaState encodeShmSpanArenaAct,
     runLiveBackwardProbe policy zeroGcBin exportDir? profile 6 128 "zero-gc-nested-sroa-escape" "backward:MUTANT_ZGC_NESTED_SROA_ESCAPE" (mkShmSpanArenaSys (some .mutNestedSroaEscapeReturn)) shmSpanArenaBadStates true encodeShmSpanArenaState encodeShmSpanArenaAct,
     runLiveBackwardProbe policy zeroGcBin exportDir? profile 6 128 "gc-sweep-preclear-shm-ring-hardened" "backward:gc-sweep-preclear-ring-safe" (mkSweepPreclearRingSys none) sweepPreclearRingBadStates false encodeSweepPreclearRingState encodeSweepPreclearRingAct,
     runLiveBackwardProbe policy zeroGcBin exportDir? profile 6 128 "gc-sweep-skip-clean-reset" "backward:MUTANT_SWEEP_SKIP_CLEAN_RESET" (mkSweepPreclearRingSys (some .mutSkipCleanResetAtSnapshot)) sweepPreclearRingBadStates true encodeSweepPreclearRingState encodeSweepPreclearRingAct,
     runLiveBackwardProbe policy zeroGcBin exportDir? profile 6 128 "gc-finalize-ignore-dead-secs" "backward:MUTANT_FINALIZE_IGNORE_DEAD_SECS" (mkSweepPreclearRingSys (some .mutFinalizeIgnoreDeadSecs)) sweepPreclearRingBadStates true encodeSweepPreclearRingState encodeSweepPreclearRingAct,
     runLiveBackwardProbe policy zeroGcBin exportDir? profile 6 128 "zgc-restrict-same-type-alias" "backward:MUTANT_RESTRICT_SAME_TYPE_ALIAS" (mkSweepPreclearRingSys (some .mutRestrictOnSameTypeAlias)) sweepPreclearRingBadStates true encodeSweepPreclearRingState encodeSweepPreclearRingAct,
     runLiveBackwardProbe policy zeroGcBin exportDir? profile 6 128 "shm-ring-double-reserve-leak" "backward:MUTANT_RING_DOUBLE_RESERVE_LEAK" (mkSweepPreclearRingSys (some .mutRingDoubleReserveLeakPin)) sweepPreclearRingBadStates true encodeSweepPreclearRingState encodeSweepPreclearRingAct,
     runLiveBackwardProbe policy zeroGcBin exportDir? profile 6 128 "shm-ring-commit-skip-unpin" "backward:MUTANT_RING_COMMIT_SKIP_UNPIN" (mkSweepPreclearRingSys (some .mutRingCommitSkipUnpin)) sweepPreclearRingBadStates true encodeSweepPreclearRingState encodeSweepPreclearRingAct,
     runLiveBackwardProbe policy zeroGcBin exportDir? profile 6 128 "shm-ring-unmap-while-reserved" "backward:MUTANT_RING_UNMAP_WHILE_RESERVED" (mkSweepPreclearRingSys (some .mutRingUnmapWhileReserved)) sweepPreclearRingBadStates true encodeSweepPreclearRingState encodeSweepPreclearRingAct,
     runLiveBackwardProbe policy zeroGcBin exportDir? profile 6 128 "gc-hole-hints-o1-finalize-bcast-hardened" "backward:gc-hole-o1-bcast-safe" (mkHoleO1BcastSys none) holeO1BcastBadStates false encodeHoleO1BcastState encodeHoleO1BcastAct,
     runLiveBackwardProbe policy zeroGcBin exportDir? profile 6 128 "gc-hole-hint-skip-publish" "backward:MUTANT_HOLE_HINT_SKIP_PUBLISH" (mkHoleO1BcastSys (some .mutHoleHintSkipPublish)) holeO1BcastBadStates true encodeHoleO1BcastState encodeHoleO1BcastAct,
     runLiveBackwardProbe policy zeroGcBin exportDir? profile 6 128 "gc-hole-hint-dangling-contract" "backward:MUTANT_HOLE_HINT_DANGLING_CONTRACT" (mkHoleO1BcastSys (some .mutHoleHintDanglingAfterContract)) holeO1BcastBadStates true encodeHoleO1BcastState encodeHoleO1BcastAct,
     runLiveBackwardProbe policy zeroGcBin exportDir? profile 6 128 "gc-o1-finalize-drop-promo" "backward:MUTANT_O1_FINALIZE_DROP_PROMO" (mkHoleO1BcastSys (some .mutO1FinalizeDropSweepPromo)) holeO1BcastBadStates true encodeHoleO1BcastState encodeHoleO1BcastAct,
     runLiveBackwardProbe policy zeroGcBin exportDir? profile 6 128 "gc-remark-skip-ptr-stills" "backward:MUTANT_REMARK_SKIP_PTR_STILLS" (mkHoleO1BcastSys (some .mutRemarkSkipWithPtrStills)) holeO1BcastBadStates true encodeHoleO1BcastState encodeHoleO1BcastAct,
     runLiveBackwardProbe policy zeroGcBin exportDir? profile 6 128 "shm-bcast-typed-skip-recheck" "backward:MUTANT_BCAST_TYPED_SKIP_RECHECK" (mkHoleO1BcastSys (some .mutBcastTypedSkipSeqlockRecheck)) holeO1BcastBadStates true encodeHoleO1BcastState encodeHoleO1BcastAct,
     runLiveBackwardProbe policy zeroGcBin exportDir? profile 6 128 "zero-gc-bridge-allow-boxed-ret" "backward:MUTANT_BRIDGE_ALLOW_BOXED_RET" (mkHoleO1BcastSys (some .mutBridgeAllowBoxedReturn)) holeO1BcastBadStates true encodeHoleO1BcastState encodeHoleO1BcastAct,
     runLiveBackwardProbe policy realGcHintsBin exportDir? profile 6 256 "gc-evac-watermark-mv-subslice-hardened" "backward:gc-evac-watermark-mv-safe" evacWatermarkMvSafeSys allBadStates false encodeEvacWatermarkMvState encodeEvacWatermarkMvAct,
     runLiveBackwardProbe policy realGcHintsBin exportDir? profile 6 256 "gc-evac-hint-dangling-contract" "backward:MUTANT_EVAC_HINT_DANGLING" evacWatermarkMvMut1Sys (badStatesForFault 1) true encodeEvacWatermarkMvState encodeEvacWatermarkMvAct,
     runLiveBackwardProbe policy realGcHintsBin exportDir? profile 6 256 "gc-evac-idle-skip-pending" "backward:MUTANT_EVAC_IDLE_SKIP_PENDING" evacWatermarkMvMut2Sys (badStatesForFault 2) true encodeEvacWatermarkMvState encodeEvacWatermarkMvAct,
     runLiveBackwardProbe policy realGcHintsBin exportDir? profile 6 256 "gc-young-rotate-skip-virgin-flag" "backward:MUTANT_YOUNG_ROTATE_SKIP_VIRGIN" evacWatermarkMvMut3Sys (badStatesForFault 3) true encodeEvacWatermarkMvState encodeEvacWatermarkMvAct,
     runLiveBackwardProbe policy realGcHintsBin exportDir? profile 6 256 "zero-gc-subslice-oob-no-clamp" "backward:MUTANT_SUBSLICE_OOB_NO_CLAMP" evacWatermarkMvMut4Sys (badStatesForFault 4) true encodeEvacWatermarkMvState encodeEvacWatermarkMvAct,
     runLiveBackwardProbe policy realGcHintsBin exportDir? profile 6 256 "zero-gc-mv-bridge-boxed-escape" "backward:MUTANT_MV_BRIDGE_BOXED_ESCAPE" evacWatermarkMvMut5Sys (badStatesForFault 5) true encodeEvacWatermarkMvState encodeEvacWatermarkMvAct,
     runLiveBackwardProbe policy realGcHintsBin exportDir? profile 6 256 "zero-gc-arena-elide-with-scratch" "backward:MUTANT_ARENA_ELIDE_WITH_SCRATCH" evacWatermarkMvMut6Sys (badStatesForFault 6) true encodeEvacWatermarkMvState encodeEvacWatermarkMvAct,
     runLiveBackwardProbe policy realWbIpcBin exportDir? profile 6 256 "gc-sentinel-wb-evac-remset-direct-ipc-hardened" "backward:gc-sentinel-wb-evac-remset-safe" sentinelEvacIpcSafeSys allSentinelBadStates false encodeSentinelEvacIpcState encodeSentinelEvacIpcAct,
     runLiveBackwardProbe policy realWbIpcBin exportDir? profile 6 256 "gc-wb-forget-zero-fast-base" "backward:MUTANT_WB_FORGET_ZERO_FAST_BASE" sentinelEvacIpcMut1Sys (sentinelBadStatesForFault 1) true encodeSentinelEvacIpcState encodeSentinelEvacIpcAct,
     runLiveBackwardProbe policy realWbIpcBin exportDir? profile 6 256 "gc-evac-skip-wb-inbound" "backward:MUTANT_EVAC_SKIP_WB_INBOUND" sentinelEvacIpcMut2Sys (sentinelBadStatesForFault 2) true encodeSentinelEvacIpcState encodeSentinelEvacIpcAct,
     runLiveBackwardProbe policy realWbIpcBin exportDir? profile 6 256 "gc-evac-skip-dirty-clear-inbound" "backward:MUTANT_EVAC_SKIP_DIRTY_CLEAR_INBOUND" sentinelEvacIpcMut3Sys (sentinelBadStatesForFault 3) true encodeSentinelEvacIpcState encodeSentinelEvacIpcAct,
     runLiveBackwardProbe policy realWbIpcBin exportDir? profile 6 256 "gc-warm-decommit-after-push" "backward:MUTANT_WARM_DECOMMIT_AFTER_PUSH" sentinelEvacIpcMut4Sys (sentinelBadStatesForFault 4) true encodeSentinelEvacIpcState encodeSentinelEvacIpcAct,
     runLiveBackwardProbe policy realWbIpcBin exportDir? profile 6 256 "zero-gc-ipc-bcast-skip-release-fence" "backward:MUTANT_IPC_BCAST_SKIP_RELEASE_FENCE" sentinelEvacIpcMut5Sys (sentinelBadStatesForFault 5) true encodeSentinelEvacIpcState encodeSentinelEvacIpcAct,
     runLiveBackwardProbe policy realWbIpcBin exportDir? profile 6 256 "zero-gc-struct-ref-allow-return" "backward:MUTANT_STRUCT_REF_ALLOW_RETURN" sentinelEvacIpcMut6Sys (sentinelBadStatesForFault 6) true encodeSentinelEvacIpcState encodeSentinelEvacIpcAct,
     runLiveBackwardProbe policy realSatbBcastBin exportDir? profile 8 256 "unified-gc-heap-hardened" "backward:unified-gc-heap-safe" (mkUnifiedProbeSys 0) unifiedBadStates false encodeUnifiedProbeState encodeUnifiedProbeAct,
     runLiveBackwardProbe policy realSatbBcastBin exportDir? profile 8 256 "unified-seg-push-before-quiescence" "backward:MUTANT_SEG_PUSH_BEFORE_QUIESCENCE" (mkUnifiedProbeSys 1) (unifiedBadFor 1) true encodeUnifiedProbeState encodeUnifiedProbeAct,
     runLiveBackwardProbe policy realSatbBcastBin exportDir? profile 8 256 "unified-seg-pop-skip-tag-aba" "backward:MUTANT_SEG_POP_SKIP_TAG_ABA" (mkUnifiedProbeSys 2) (unifiedBadFor 2) true encodeUnifiedProbeState encodeUnifiedProbeAct,
     runLiveBackwardProbe policy realWbIpcBin exportDir? profile 8 256 "unified-lazy-card-reset-ignore-dirty" "backward:MUTANT_LAZY_CARD_RESET_IGNORE_DIRTY" (mkUnifiedProbeSys 3) (unifiedBadFor 3) true encodeUnifiedProbeState encodeUnifiedProbeAct,
     runLiveBackwardProbe policy realWbIpcBin exportDir? profile 8 256 "unified-bounds-elide-mutated-counter" "backward:MUTANT_BOUNDS_ELIDE_MUTATED_COUNTER" (mkUnifiedProbeSys 4) (unifiedBadFor 4) true encodeUnifiedProbeState encodeUnifiedProbeAct,
     runLiveBackwardProbe policy realWbIpcBin exportDir? profile 8 256 "unified-reentrant-emit-static-scratch" "backward:MUTANT_REENTRANT_EMIT_STATIC_SCRATCH" (mkUnifiedProbeSys 5) (unifiedBadFor 5) true encodeUnifiedProbeState encodeUnifiedProbeAct,
     runLiveBackwardProbe policy realWbIpcBin exportDir? profile 8 256 "unified-struct-ipc-skip-release-seq" "backward:MUTANT_STRUCT_IPC_SKIP_RELEASE_SEQ" (mkUnifiedProbeSys 6) (unifiedBadFor 6) true encodeUnifiedProbeState encodeUnifiedProbeAct,
     runLiveBackwardProbe policy realSatbBcastBin exportDir? profile 8 256 "unified-imsync2-skip-refcnt-still" "backward:MUTANT_IMSYNC2_SKIP_REFCNT_STILL" (mkUnifiedProbeSys 7) (unifiedBadFor 7) true encodeUnifiedProbeState encodeUnifiedProbeAct,
     runLiveBackwardProbe policy realSatbBcastBin exportDir? profile 8 256 "unified-arm64-relaxed-mark-pop" "backward:MUTANT_ARM64_RELAXED_MARK_POP" (mkUnifiedProbeSys 8) (unifiedBadFor 8) true encodeUnifiedProbeState encodeUnifiedProbeAct,
     runLiveBackwardProbe policy realStillSweepBin exportDir? profile 8 256 "unified-double-sweep-still-uaf" "backward:MUTANT_DOUBLE_SWEEP_STILL_UAF" (mkUnifiedProbeSys 9) (unifiedBadFor 9) true encodeUnifiedProbeState encodeUnifiedProbeAct,
     runLiveBackwardProbe policy realMinorOrderBin exportDir? profile 8 256 "unified-full-eden-stack-clobber" "backward:MUTANT_FULL_EDEN_STACK_CLOBBER" (mkUnifiedProbeSys 10) (unifiedBadFor 10) true encodeUnifiedProbeState encodeUnifiedProbeAct,
     runLiveBackwardProbe policy realStillSweepBin exportDir? profile 8 256 "unified-leaf-still-wrong-escape" "backward:MUTANT_LEAF_STILL_WRONG_ESCAPE" (mkUnifiedProbeSys 11) (unifiedBadFor 11) true encodeUnifiedProbeState encodeUnifiedProbeAct,
     runLiveBackwardProbe policy realStillSweepBin exportDir? profile 8 256 "unified-const-rodata-mutation" "backward:MUTANT_CONST_RODATA_MUTATION" (mkUnifiedProbeSys 12) (unifiedBadFor 12) true encodeUnifiedProbeState encodeUnifiedProbeAct,
     runLiveBackwardProbe policy realStillSweepBin exportDir? profile 8 256 "unified-static-stack-budget-overflow" "backward:MUTANT_STATIC_STACK_BUDGET_OVERFLOW" (mkUnifiedProbeSys 13) (unifiedBadFor 13) true encodeUnifiedProbeState encodeUnifiedProbeAct,
     runLiveBackwardProbe policy realStillSweepBin exportDir? profile 8 256 "unified-wire-codec-oob-unchecked" "backward:MUTANT_WIRE_CODEC_OOB_UNCHECKED" (mkUnifiedProbeSys 14) (unifiedBadFor 14) true encodeUnifiedProbeState encodeUnifiedProbeAct,
     runLiveBackwardProbe policy realStillSweepBin exportDir? profile 8 2048 "gc-im-sync1-bloom-and-hot-card-hardened" "backward:gc-im-sync1-bloom-hot-card-safe" (mkBloomWbSys none) bloomWbBadStates false encodeBloomWbState encodeBloomWbAct,
     runLiveBackwardProbe policy realStillSweepBin exportDir? profile 8 2048 "gc-im-sync1-skip-parked-ack-stamp" "backward:MUTANT_IM_SYNC1_SKIP_PARKED_ACK" (mkBloomWbSys (some .mutSkipParkedAckStamp)) (bloomWbBadFor 1) true encodeBloomWbState encodeBloomWbAct,
     runLiveBackwardProbe policy realStillSweepBin exportDir? profile 8 2048 "gc-im-sync1-memset-before-ready-clear" "backward:MUTANT_IM_SYNC1_MEMSET_BEFORE_CLEAR" (mkBloomWbSys (some .mutMemsetBeforeReadyClear)) (bloomWbBadFor 2) true encodeBloomWbState encodeBloomWbAct,
     runLiveBackwardProbe policy realStillSweepBin exportDir? profile 8 2048 "gc-im-sync1-ignore-torn-target-tag" "backward:MUTANT_IM_SYNC1_IGNORE_TORN_TAG" (mkBloomWbSys (some .mutIgnoreTornTargetTag)) (bloomWbBadFor 3) true encodeBloomWbState encodeBloomWbAct,
     runLiveBackwardProbe policy realStillSweepBin exportDir? profile 8 2048 "gc-wb-stale-hot-card-under-satb" "backward:MUTANT_WB_STALE_HOT_CARD_SATB" (mkBloomWbSys (some .mutStaleHotCardUnderSatb)) (bloomWbBadFor 4) true encodeBloomWbState encodeBloomWbAct,
     runLiveBackwardProbe policy realStillSweepBin exportDir? profile 8 256 "gc-concurrent-sweep-teardown-hardened" "backward:gc-concurrent-sweep-teardown-safe" (mkSweepTeardownSys none) sweepTeardownBadStates false encodeSweepTeardownState encodeSweepTeardownAct,
     runLiveBackwardProbe policy realStillSweepBin exportDir? profile 8 256 "gc-sweep-skip-limit-zero-before-drain" "backward:MUTANT_SWEEP_SKIP_LIMIT_ZERO_DRAIN" (mkSweepTeardownSys (some .mutSkipLimitZeroBeforeDrain)) (sweepTeardownBadFor 1) true encodeSweepTeardownState encodeSweepTeardownAct,
     runLiveBackwardProbe policy realStillSweepBin exportDir? profile 8 256 "gc-sweep-reset-cursor-while-active" "backward:MUTANT_SWEEP_RESET_CURSOR_ACTIVE" (mkSweepTeardownSys (some .mutResetCursorWhileActive)) (sweepTeardownBadFor 2) true encodeSweepTeardownState encodeSweepTeardownAct,
     runLiveBackwardProbe policy realStillSweepBin exportDir? profile 8 2048 "gc-policy-and-compaction-hardened" "backward:gc-policy-and-compaction-safe" (mkPolicyCompactionSys none) policyCompactionBadStates false encodePolicyCompactionState encodePolicyCompactionAct,
     runLiveBackwardProbe policy realStillSweepBin exportDir? profile 8 256 "gc-policy-arm-satb-on-single-core" "backward:MUTANT_POLICY_P1_SATB" (mkPolicyCompactionSys (some .mutArmSatbOnSingleCore)) (policyBadFor 1) true encodePolicyCompactionState encodePolicyCompactionAct,
     runLiveBackwardProbe policy realStillSweepBin exportDir? profile 8 256 "gc-compact-skip-full-span-quarantine" "backward:MUTANT_COMPACT_SKIP_FULL_SPAN_QUAR" (mkPolicyCompactionSys (some .mutCompactSkipFullSpanQuar)) (policyBadFor 2) true encodePolicyCompactionState encodePolicyCompactionAct,
     runLiveBackwardProbe policy realStillSweepBin exportDir? profile 8 256 "gc-full-fromspace-misclassify-tospace" "backward:MUTANT_FULL_FROMSPACE_MISCLASSIFY_TOSPACE" (mkPolicyCompactionSys (some .mutFullFromspaceMisclassifyTospace)) (policyBadFor 3) true encodePolicyCompactionState encodePolicyCompactionAct,
     runLiveBackwardProbe policy realStillSweepBin exportDir? profile 8 256 "gc-beltway-skip-surv-card-scan" "backward:MUTANT_BELTWAY_SKIP_SURV_CARD_SCAN" (mkPolicyCompactionSys (some .mutBeltwaySkipSurvCardScan)) (policyBadFor 4) true encodePolicyCompactionState encodePolicyCompactionAct,
     runLiveBackwardProbe policy realStillSweepBin exportDir? profile 8 256 "gc-policy-local-nursery-starve-cooldown" "backward:MUTANT_LOCAL_NURSERY_STARVE_COOLDOWN" (mkPolicyCompactionSys (some .mutLocalNurseryStarveCooldown)) (policyBadFor 5) true encodePolicyCompactionState encodePolicyCompactionAct,
     runLiveBackwardProbe policy realStillSweepBin exportDir? profile 8 256 "gc-policy-history-masks-low-water" "backward:MUTANT_HISTORY_MASKS_LOW_WATER" (mkPolicyCompactionSys (some .mutHistoryMasksLowWaterStreak)) (policyBadFor 6) true encodePolicyCompactionState encodePolicyCompactionAct,
     runLiveBackwardProbe policy realStillSweepBin exportDir? profile 8 256 "gc-idle-enlist-crossover-barrier-hardened" "backward:gc-idle-enlist-crossover-barrier-safe" (mkEnlistBarrierSys none) enlistAllBadStates false encodeEnlistBarrierState encodeEnlistBarrierAct,
     runLiveBackwardProbe policy realStillSweepBin exportDir? profile 8 256 "gc-satb-arm-one-active-mutator" "backward:MUTANT_SATB_ONE_ACTIVE_MUTATOR" (mkEnlistBarrierSys (some .mutArmSatbOneActive)) (enlistBadFor 1) true encodeEnlistBarrierState encodeEnlistBarrierAct,
     runLiveBackwardProbe policy realStillSweepBin exportDir? profile 8 256 "gc-enlist-protected-ffi-or-enclave" "backward:MUTANT_ENLIST_PROTECTED_CORE" (mkEnlistBarrierSys (some .mutEnlistProtectedCore)) (enlistBadFor 2) true encodeEnlistBarrierState encodeEnlistBarrierAct,
     runLiveBackwardProbe policy realStillSweepBin exportDir? profile 8 256 "gc-enlist-concurrent-stw-race" "backward:MUTANT_ENLIST_CONCURRENT_STW_RACE" (mkEnlistBarrierSys (some .mutConcurrentStwDuringEnlist)) (enlistBadFor 3) true encodeEnlistBarrierState encodeEnlistBarrierAct,
     runLiveBackwardProbe policy realStillSweepBin exportDir? profile 8 256 "gc-crossover-skip-double-copy" "backward:MUTANT_CROSSOVER_SKIP_DOUBLE_COPY" (mkEnlistBarrierSys (some .mutSkipCrossoverDoubleCopy)) (enlistBadFor 4) true encodeEnlistBarrierState encodeEnlistBarrierAct,
     runLiveBackwardProbe policy realStillSweepBin exportDir? profile 8 256 "gc-hysteresis-premature-unmap" "backward:MUTANT_HYSTERESIS_PREMATURE_UNMAP" (mkEnlistBarrierSys (some .mutPrematureUnmapTrough)) (enlistBadFor 5) true encodeEnlistBarrierState encodeEnlistBarrierAct,
     runLiveBackwardProbe policy realStillSweepBin exportDir? profile 8 256 "gc-hot-card-cache-during-satb-or-evac" "backward:MUTANT_HOT_CARD_DURING_SATB_OR_EVAC" (mkEnlistBarrierSys (some .mutHotCardDuringSatbOrEvac)) (enlistBadFor 6) true encodeEnlistBarrierState encodeEnlistBarrierAct,
     runLiveBackwardProbe policy realStillSweepBin exportDir? profile 8 256 "gc-two-tier-adaptive-hardened" "backward:gc-two-tier-adaptive-safe" (mkTwoTierSys none) twoTierAllBadStates false encodeTwoTierState encodeTwoTierAct,
     runLiveBackwardProbe policy realStillSweepBin exportDir? profile 8 256 "gc-two-tier-escalate-forget-wb-mask" "backward:MUTANT_ESCALATE_FORGET_WB_MASK" (mkTwoTierSys (some .mutEscalateForgetWbMask)) (twoTierBadFor 1) true encodeTwoTierState encodeTwoTierAct,
     runLiveBackwardProbe policy realStillSweepBin exportDir? profile 8 256 "gc-two-tier-escalate-skip-card-starts" "backward:MUTANT_ESCALATE_SKIP_CARD_STARTS" (mkTwoTierSys (some .mutEscalateSkipCardStarts)) (twoTierBadFor 2) true encodeTwoTierState encodeTwoTierAct,
     runLiveBackwardProbe policy realStillSweepBin exportDir? profile 8 256 "gc-two-tier-deescalate-during-major" "backward:MUTANT_DEESCALATE_DURING_MAJOR" (mkTwoTierSys (some .mutDeescalateDuringMajor)) (twoTierBadFor 3) true encodeTwoTierState encodeTwoTierAct,
     runLiveBackwardProbe policy realStillSweepBin exportDir? profile 8 256 "gc-two-tier-mixed-section-in-mature" "backward:MUTANT_MIXED_SECTION_IN_MATURE" (mkTwoTierSys (some .mutMixedSectionInMature)) (twoTierBadFor 4) true encodeTwoTierState encodeTwoTierAct,
     runLiveBackwardProbe policy realStillSweepBin exportDir? profile 8 256 "gc-two-tier-pause-sla-full-compact" "backward:MUTANT_PAUSE_SLA_FULL_COMPACT" (mkTwoTierSys (some .mutPauseSlaFullCompact)) (twoTierBadFor 5) true encodeTwoTierState encodeTwoTierAct,
     runLiveBackwardProbe policy realStillSweepBin exportDir? profile 8 256 "gc-two-tier-arena-export-while-parked" "backward:MUTANT_ARENA_EXPORT_WHILE_PARKED" (mkTwoTierSys (some .mutArenaExportWhileParked)) (twoTierBadFor 6) true encodeTwoTierState encodeTwoTierAct,
     runLiveBackwardProbe policy realStillSweepBin exportDir? profile 8 256 "gc-two-tier-shared-move-cont-overflow" "backward:MUTANT_SHARED_MOVE_CONT_OVERFLOW" (mkTwoTierSys (some .mutSharedMoveContOverflow)) (twoTierBadFor 7) true encodeTwoTierState encodeTwoTierAct,
     runLiveBackwardProbe policy realStillSweepBin exportDir? profile 8 256 "gc-two-tier-undo-into-shared-section" "backward:MUTANT_UNDO_INTO_SHARED_SECTION" (mkTwoTierSys (some .mutUndoIntoSharedSection)) (twoTierBadFor 8) true encodeTwoTierState encodeTwoTierAct,
     runLiveBackwardProbe policy realStillSweepBin exportDir? profile 8 256 "gc-two-tier-deescalate-skip-collapse" "backward:MUTANT_DEESCALATE_SKIP_COLLAPSE" (mkTwoTierSys (some .mutDeescalateSkipCollapse)) (twoTierBadFor 9) true encodeTwoTierState encodeTwoTierAct,
     runLiveBackwardProbe policy realStillSweepBin exportDir? profile 8 256 "gc-two-tier-spinlock-alloc-deadlock" "backward:MUTANT_SPINLOCK_ALLOC_DEADLOCK" (mkTwoTierSys (some .mutSpinlockAllocDeadlock)) (twoTierBadFor 10) true encodeTwoTierState encodeTwoTierAct,
     runLiveBackwardProbe policy realStillSweepBin exportDir? profile 8 256 "gc-two-tier-full-span-pacing-undercount" "backward:MUTANT_FULL_SPAN_PACING_UNDERCOUNT" (mkTwoTierSys (some .mutFullSpanPacingUndercount)) (twoTierBadFor 11) true encodeTwoTierState encodeTwoTierAct,
     runLiveBackwardProbe policy realStillSweepBin exportDir? profile 6 256 "smp-sharded-tgroup-satb-lifo-hardened" "backward:smp-sharded-tgroup-satb-lifo-safe" (mkTgroupSatbLifoSys none) tslAllBadStates false (fun s => Lean.Json.str (encodeTslState s)) (fun a => Lean.Json.str (encodeTslAct a)),
     runLiveBackwardProbe policy realStillSweepBin exportDir? profile 6 256 "smp-tgroup-remove-current-shard" "backward:MUTANT_TGROUP_REMOVE_CURRENT_SHARD" (mkTgroupSatbLifoSys (some .mutTgroupRemoveCurrentShard)) (tslBadFor 1) true (fun s => Lean.Json.str (encodeTslState s)) (fun a => Lean.Json.str (encodeTslAct a)),
     runLiveBackwardProbe policy realStillSweepBin exportDir? profile 6 256 "smp-tgroup-enum-skip-legacy" "backward:MUTANT_TGROUP_ENUM_SKIP_LEGACY" (mkTgroupSatbLifoSys (some .mutTgroupEnumSkipLegacy)) (tslBadFor 2) true (fun s => Lean.Json.str (encodeTslState s)) (fun a => Lean.Json.str (encodeTslAct a)),
     runLiveBackwardProbe policy realStillSweepBin exportDir? profile 6 256 "smp-satb-skip-mature-old" "backward:MUTANT_SATB_SKIP_MATURE_OLD" (mkTgroupSatbLifoSys (some .mutSatbSkipMatureOld)) (tslBadFor 3) true (fun s => Lean.Json.str (encodeTslState s)) (fun a => Lean.Json.str (encodeTslAct a)),
     runLiveBackwardProbe policy realStillSweepBin exportDir? profile 6 256 "smp-satb-skip-same-val-reloc" "backward:MUTANT_SATB_SKIP_SAME_VAL_RELOC" (mkTgroupSatbLifoSys (some .mutSatbSkipSameValReloc)) (tslBadFor 4) true (fun s => Lean.Json.str (encodeTslState s)) (fun a => Lean.Json.str (encodeTslAct a)),
     runLiveBackwardProbe policy realStillSweepBin exportDir? profile 6 256 "smp-parker-skip-recheck-runq" "backward:MUTANT_PARKER_SKIP_RECHECK_RUNQ" (mkTgroupSatbLifoSys (some .mutParkerSkipRecheckRunq)) (tslBadFor 5) true (fun s => Lean.Json.str (encodeTslState s)) (fun a => Lean.Json.str (encodeTslAct a)),
     runLiveBackwardProbe policy realStillSweepBin exportDir? profile 6 256 "smp-lifo-steal-lower-prio" "backward:MUTANT_LIFO_STEAL_LOWER_PRIO" (mkTgroupSatbLifoSys (some .mutLifoStealLowerPrio)) (tslBadFor 6) true (fun s => Lean.Json.str (encodeTslState s)) (fun a => Lean.Json.str (encodeTslAct a)),
     runLiveBackwardProbe policy realStillSweepBin exportDir? profile 4 64 "gc-heap-sizing-tail-hole-crossover-hardened" "backward:gc-heap-sizing-tail-hole-crossover-safe" (mkHeapPackingSys none) hpAllBadStates false (fun s => Lean.Json.str (encodeHpState s)) (fun a => Lean.Json.str (encodeHpAct a)),
     runLiveBackwardProbe policy realStillSweepBin exportDir? profile 4 64 "gc-section-budget-double-stack" "backward:MUTANT_SECTION_BUDGET_DOUBLE_STACK" (mkHeapPackingSys (some .mutBudgetDoubleStack)) (hpBadFor 1) true (fun s => Lean.Json.str (encodeHpState s)) (fun a => Lean.Json.str (encodeHpAct a)),
     runLiveBackwardProbe policy realStillSweepBin exportDir? profile 4 64 "gc-smp-bypass-lazy-headroom" "backward:MUTANT_SMP_BYPASS_LAZY_HEADROOM" (mkHeapPackingSys (some .mutBypassLazyHeadroom)) (hpBadFor 2) true (fun s => Lean.Json.str (encodeHpState s)) (fun a => Lean.Json.str (encodeHpAct a)),
     runLiveBackwardProbe policy realStillSweepBin exportDir? profile 4 64 "gc-tail-hole-unaligned-overlap" "backward:MUTANT_TAIL_HOLE_UNALIGNED_OVERLAP" (mkHeapPackingSys (some .mutTailHoleUnalignedOverlap)) (hpBadFor 3) true (fun s => Lean.Json.str (encodeHpState s)) (fun a => Lean.Json.str (encodeHpAct a)),
     runLiveBackwardProbe policy realStillSweepBin exportDir? profile 4 64 "gc-tail-hole-seal-scan-all-cards" "backward:MUTANT_TAIL_HOLE_SEAL_SCAN_ALL_CARDS" (mkHeapPackingSys (some .mutTailHoleSealScanAllCards)) (hpBadFor 4) true (fun s => Lean.Json.str (encodeHpState s)) (fun a => Lean.Json.str (encodeHpAct a)),
     runLiveBackwardProbe policy realStillSweepBin exportDir? profile 4 64 "gc-crossover-skip-dominant-eden" "backward:MUTANT_CROSSOVER_SKIP_DOMINANT_EDEN" (mkHeapPackingSys (some .mutCrossoverSkipDominantEden)) (hpBadFor 5) true (fun s => Lean.Json.str (encodeHpState s)) (fun a => Lean.Json.str (encodeHpAct a)),
     runLiveBackwardProbe policy realStillSweepBin exportDir? profile 4 64 "gc-cooldown-ratchet-tospace" "backward:MUTANT_COOLDOWN_RATCHET_TOSPACE" (mkHeapPackingSys (some .mutCooldownRatchetTospace)) (hpBadFor 6) true (fun s => Lean.Json.str (encodeHpState s)) (fun a => Lean.Json.str (encodeHpAct a)),
     runLiveBackwardProbe policy realStillSweepBin exportDir? profile 4 64 "gc-cap-raw-retained-overflow" "backward:MUTANT_CAP_RAW_RETAINED_OVERFLOW" (mkHeapPackingSys (some .mutCapRawRetainedOverflow)) (hpBadFor 7) true (fun s => Lean.Json.str (encodeHpState s)) (fun a => Lean.Json.str (encodeHpAct a)),
     runLiveBackwardProbe policy realStillSweepBin exportDir? profile 4 64 "gc-force-contract-adds-smp-headroom" "backward:MUTANT_FORCE_CONTRACT_ADDS_SMP_HEADROOM" (mkHeapPackingSys (some .mutForceContractAddsSmpHeadroom)) (hpBadFor 8) true (fun s => Lean.Json.str (encodeHpState s)) (fun a => Lean.Json.str (encodeHpAct a)),
     -- Parallel Survivor Chunk Role Publication & Zero-STW Mature-Still Sweep Hint Safety (8 probes)
     runLiveBackwardProbe policy "" exportDir? profile 5 96 "gc-surv-chunk-role-release-hardened" "backward:gc-surv-chunk-role-release-safe" (mkSurvRoleSys none) allSurvRoleBadStates false encodeSurvRoleState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 96 "gc-surv-nonatomic-role-seal" "backward:MUTANT_SURV_NONATOMIC_ROLE_SEAL" (mkSurvRoleSys (some .badNonAtomicSurvRoleSeal)) badSurvRoleRaceStates true encodeSurvRoleState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 96 "gc-surv-publish-chunk-before-role" "backward:MUTANT_SURV_PUBLISH_BEFORE_ROLE" (mkSurvRoleSys (some .badPublishSurvChunkBeforeRole)) badSurvMissedCardStates true encodeSurvRoleState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 6 96 "gc-zero-stw-still-sweep-hints-hardened" "backward:gc-zero-stw-still-sweep-hints-safe" (mkStillSweepSys none) allStillSweepBadStates false encodeStillSweepState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 6 96 "gc-still-sweep-skip-hints-overflow" "backward:MUTANT_STILL_SWEEP_SKIP_HINTS_OVERFLOW" (mkStillSweepSys (some .badSweepFreeSkipStillHintsOverflow)) badStillUafStates true encodeStillSweepState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 6 96 "gc-still-sweep-free-before-unlink" "backward:MUTANT_STILL_SWEEP_FREE_BEFORE_UNLINK" (mkStillSweepSys (some .badSweepFreeBeforeUnlink)) badStillUafStates true encodeStillSweepState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 6 96 "gc-still-keep-wb-hot-across-rm-sync2" "backward:MUTANT_STILL_KEEP_WB_HOT_RM_SYNC2" (mkStillSweepSys (some .badKeepWbHotStillAcrossRmSync2)) badStillWbMissStates true encodeStillSweepState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 6 96 "gc-still-flush-satb-idle-teardown" "backward:MUTANT_STILL_FLUSH_SATB_IDLE_TEARDOWN" (mkStillSweepSys (some .badFlushSatbDuringIdleTeardown)) badStillUafStates true encodeStillSweepState (fun a => Lean.Json.str (reprStr a)),
     -- Lazy Uninterned Symkey CAS Materialization & Subvector/Subvalues Range Write-Barrier Safety (8 probes)
     runLiveBackwardProbe policy "" exportDir? profile 6 96 "gc-lazy-symkey-cas-barrier-hardened" "backward:gc-lazy-symkey-cas-barrier-safe" (mkSymkeyCasSys none) allSymkeyCasBadStates false encodeSymkeyCasState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 6 96 "gc-lazy-symkey-raw-cas-no-barrier" "backward:MUTANT_RAW_SYMKEY_CAS_NO_BARRIER" (mkSymkeyCasSys (some .badRawSymkeyCasNoBarrier)) badSymkeyUafStates true encodeSymkeyCasState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 6 96 "gc-lazy-symkey-card-dirty-no-escape" "backward:MUTANT_SYMKEY_CARD_DIRTY_NO_LOCAL_ESCAPE" (mkSymkeyCasSys (some .badSymkeyCardDirtyNoLocalEscape)) badSymkeyUafStates true encodeSymkeyCasState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 6 96 "gc-lazy-symkey-overwrite-no-satb" "backward:MUTANT_SYMKEY_OVERWRITE_NO_SATB" (mkSymkeyCasSys (some .badSymkeyOverwriteNoSatb)) badSymkeySatbStates true encodeSymkeyCasState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 6 128 "gc-subvect-range-wb-hardened" "backward:gc-subvect-range-wb-safe" (mkRangeWbSys none) allRangeWbBadStates false encodeRangeWbState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 6 128 "gc-subvect-move-skip-range-wb" "backward:MUTANT_SUBVECT_MOVE_SKIP_RANGE_WB" (mkRangeWbSys (some .badSubvectMoveSkipRangeBarrier)) badRangeUafStates true encodeRangeWbState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 6 128 "gc-range-wb-skip-satb-preshade" "backward:MUTANT_RANGE_WB_SKIP_SATB_PRESHADE" (mkRangeWbSys (some .badRangeBarrierSkipSatbPreShade)) badRangeSatbStates true encodeRangeWbState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 6 128 "gc-range-wb-allow-off-arena-enclave" "backward:MUTANT_RANGE_WB_ALLOW_OFF_ARENA_ENCLAVE" (mkRangeWbSys (some .badRangeBarrierAllowOffArenaEnclave)) badRangeEnclaveStates true encodeRangeWbState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 6 128 "gc-range-move-nonatomic-under-satb" "backward:MUTANT_RANGE_MOVE_NONATOMIC_NO_RELEASE" (mkRangeWbSys (some .badRangeMoveNonAtomicUnderSatb)) badRangeNonAtomicScanStates true encodeRangeWbState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 48 "gc-surv-budget-role-acquire-hardened" "backward:gc-surv-budget-role-acquire-safe" (mkSurvBudgetRoleSys none) allSurvBudgetRoleBadStates false encodeSurvBudgetRoleState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 48 "gc-surv-budget-plain-role-read" "backward:MUTANT_SURV_BUDGET_PLAIN_ROLE_READ" (mkSurvBudgetRoleSys (some .badPeerBudgetPlainRoleRead)) allSurvBudgetRoleBadStates true encodeSurvBudgetRoleState (fun a => Lean.Json.str (reprStr a)),
     -- Tail-Embedded Still-Vector Dirty-Card Bitmaps, C/FFI Post-Allocation Barriers & Bounded-Heap Overflow Recovery (13 probes)
     runLiveBackwardProbe policy "" exportDir? profile 5 48 "gc-still-card-bitmap-hardened" "backward:gc-still-card-bitmap-safe" (mkStillBitmapSys none) allStillBitmapBadStates false encodeStillBitmapState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 48 "gc-still-hot-cache-dirty-cards" "backward:MUTANT_CACHE_HOT_STILL_WITH_DIRTY_CARDS" (mkStillBitmapSys (some .badCacheHotStillWithDirtyCards)) (stillBitmapBadFor 1) true encodeStillBitmapState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 48 "gc-still-mutator-memset-race" "backward:MUTANT_MUTATOR_MEMSET_RACE_CLOBBER_CARD" (mkStillBitmapSys (some .badMutatorMemsetRaceClobberCard)) (stillBitmapBadFor 2) true encodeStillBitmapState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 48 "gc-still-shrink-forward-drop" "backward:MUTANT_SHRINK_FORWARD_SHIFT_DROP_CARD" (mkStillBitmapSys (some .badShrinkForwardShiftDropCard)) (stillBitmapBadFor 3) true encodeStillBitmapState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 48 "gc-still-surv-force-overflow" "backward:MUTANT_SURV_RETAIN_FORCE_OVERFLOW" (mkStillBitmapSys (some .badSurvRetainForceGlobalOverflow)) (stillBitmapBadFor 4) true encodeStillBitmapState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 48 "gc-still-skip-full-gc-clear" "backward:MUTANT_SKIP_FULL_GC_CLEAR_TAIL_BITMAP" (mkStillBitmapSys (some .badSkipFullGcClearTailBitmap)) (stillBitmapBadFor 5) true encodeStillBitmapState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 64 "gc-cffi-still-words-hardened" "backward:gc-cffi-still-words-safe" (mkCffiStillSys none) allCffiStillBadStates false encodeCffiStillState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 64 "gc-cffi-raw-post-alloc-store" "backward:MUTANT_RAW_CFFI_POST_ALLOC_STORE" (mkCffiStillSys (some .badRawCffiPostAllocStore)) (cffiStillBadFor 1) true encodeCffiStillState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 64 "gc-cffi-null-ps-hash-table" "backward:MUTANT_NULL_PS_HASH_TABLE_BARRIER" (mkCffiStillSys (some .badLegacyHashTableNullPs)) (cffiStillBadFor 2) true encodeCffiStillState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 64 "gc-cffi-large-still-skip-words" "backward:MUTANT_LARGE_STILL_SKIP_WORDS_STILL_OBJS" (mkCffiStillSys (some .badLargeStillSkipWordsStillObjs)) (cffiStillBadFor 3) true encodeCffiStillState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 48 "gc-bounded-overflow-hardened" "backward:gc-bounded-overflow-safe" (mkBoundedOverflowSys none) allBoundedOverflowBadStates false encodeBoundedOverflowState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 48 "gc-bounded-credit-unsealed-payload" "backward:MUTANT_BOUNDED_CREDIT_UNSEALED_PAYLOAD" (mkBoundedOverflowSys (some .badCreditUnsealedPayloadSpaceThrash)) (boundedOverflowBadFor 1) true encodeBoundedOverflowState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 48 "gc-bounded-unsigned-underflow-wrap" "backward:MUTANT_BOUNDED_FREE_SPACE_UNDERFLOW" (mkBoundedOverflowSys (some .badUnsignedUnderflowFreeSpace)) (boundedOverflowBadFor 2) true encodeBoundedOverflowState (fun a => Lean.Json.str (reprStr a)),
     -- Sticky Hot Cards, Large ___sWEAK GC Hash-Table Dirty-Card Bitmaps & Dense-Immix / Post-Spike Probe (15 probes)
     runLiveBackwardProbe policy "" exportDir? profile 6 64 "gc-sticky-hot-cards-hardened" "backward:gc-sticky-hot-cards-safe" (mkStickyHotCardSys none) allStickyHotCardBadStates false encodeStickyHotCardState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 64 "gc-sticky-skip-redirty-on-minor" "backward:MUTANT_STICKY_SKIP_REDIRTY_ON_MINOR" (mkStickyHotCardSys (some .badPinSkipRedirtyOnMinor)) (stickyHotCardBadFor 1) true encodeStickyHotCardState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 64 "gc-sticky-cache-without-local-escape" "backward:MUTANT_STICKY_CACHE_WITHOUT_LOCAL_ESCAPE" (mkStickyHotCardSys (some .badCacheStickyWithoutLocalEscape)) (stickyHotCardBadFor 2) true encodeStickyHotCardState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 64 "gc-sticky-keep-cache-under-evac" "backward:MUTANT_STICKY_KEEP_CACHE_UNDER_EVAC_TRACKED" (mkStickyHotCardSys (some .badKeepCachedCardUnderEvacTracked)) (stickyHotCardBadFor 3) true encodeStickyHotCardState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 64 "gc-sticky-keep-across-full-compact" "backward:MUTANT_STICKY_KEEP_ACROSS_FULL_COMPACT" (mkStickyHotCardSys (some .badKeepStickyAcrossFullCompact)) (stickyHotCardBadFor 4) true encodeStickyHotCardState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 64 "gc-sticky-infinite-lease-no-unpin" "backward:MUTANT_STICKY_INFINITE_LEASE_NO_UNPIN" (mkStickyHotCardSys (some .badInfiniteStickyLeaseNoUnpin)) (stickyHotCardBadFor 5) true encodeStickyHotCardState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 6 48 "gc-still-gcht-bitmap-hardened" "backward:gc-still-gcht-bitmap-safe" (mkStillGchtBitmapSys none) allStillGchtBitmapBadStates false encodeStillGchtBitmapState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 48 "gc-strong-gcht-skip-key-moved" "backward:MUTANT_STRONG_GCHT_SKIP_KEY_MOVED" (mkStillGchtBitmapSys (some .badStrongGchtSkipKeyMovedOnCard)) (stillGchtBitmapBadFor 1) true encodeStillGchtBitmapState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 48 "gc-weak-gcht-clear-bitmap-phase1" "backward:MUTANT_WEAK_GCHT_CLEAR_BITMAP_PHASE1" (mkStillGchtBitmapSys (some .badWeakGchtPhase1ClearBitmapBeforePhase2)) (stillGchtBitmapBadFor 2) true encodeStillGchtBitmapState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 48 "gc-weak-gcht-drop-straddling-pair" "backward:MUTANT_WEAK_GCHT_DROP_STRADDLING_PAIR" (mkStillGchtBitmapSys (some .badWeakGchtClipDropStraddlingPair)) (stillGchtBitmapBadFor 3) true encodeStillGchtBitmapState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 48 "gc-retained-cards-ignore-dense" "backward:MUTANT_RETAINED_CARDS_SKIP_DENSE_CROSSOVER" (mkStillGchtBitmapSys (some .badRetainedCardsIgnoreDenseThreshold)) (stillGchtBitmapBadFor 4) true encodeStillGchtBitmapState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 6 64 "gc-immix-dense-and-spike-probe-hardened" "backward:gc-immix-dense-and-spike-probe-safe" (mkImmixSpikePolicySys none) allImmixSpikePolicyBadStates false encodeImmixSpikePolicyState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 64 "gc-copy-dense-large-mature" "backward:MUTANT_COPY_DENSE_LARGE_MATURE" (mkImmixSpikePolicySys (some .badCopyDenseLargeMatureGraph)) (immixSpikePolicyBadFor 1) true encodeImmixSpikePolicyState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 64 "gc-never-probe-post-spike" "backward:MUTANT_NEVER_PROBE_POST_SPIKE" (mkImmixSpikePolicySys (some .badNeverProbePostSpikeQuiet)) (immixSpikePolicyBadFor 2) true encodeImmixSpikePolicyState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 64 "gc-repeat-probe-confirmed-immortal" "backward:MUTANT_REPEAT_PROBE_CONFIRMED_IMMORTAL" (mkImmixSpikePolicySys (some .badRepeatProbeConfirmedImmortalGraph)) (immixSpikePolicyBadFor 3) true encodeImmixSpikePolicyState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 6 32 "gc-same3-straddling-ring-hardened" "backward:gc-same3-straddling-ring-safe" (mkSame3StraddleSys none) same3StraddleBadStates false encodeSame3StraddleState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 32 "gc-same3-skip-straddling-end-card" "backward:MUTANT_SAME3_SKIP_STRADDLING_END_CARD" (mkSame3StraddleSys (some .badSame3SingleEndpointSkipCard3)) same3StraddleBadStates true encodeSame3StraddleState (fun a => Lean.Json.str (reprStr a)),
     -- Canonical Line-Bitmap Immix: Line-Span Mark, Line-Split Fillers, 3-Bit Epoch-Parity Interior Holes, Bidirectional Full-Span Upgrade & Stranded-Waste Defrag (16 probes)
     runLiveBackwardProbe policy "" exportDir? profile 6 64 "gc-immix-line-sweep-hardened" "backward:gc-immix-line-sweep-safe" (mkLineSweepSys none) allLineSweepBadStates false encodeLineSweepState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 64 "gc-immix-header-only-mark-skip-span" "backward:MUTANT_HEADER_ONLY_LINE_MARK" (mkLineSweepSys (some .badHeaderOnlyMarkSkipSpanLines)) (lineSweepBadFor 1) true encodeLineSweepState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 64 "gc-immix-zero-touch-ignore-shrink" "backward:MUTANT_ZERO_TOUCH_IGNORE_SHRINK" (mkLineSweepSys (some .badZeroTouchIgnoreInplaceShrink)) (lineSweepBadFor 2) true encodeLineSweepState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 64 "gc-immix-reset-starts-before-jump" "backward:MUTANT_RESET_STARTS_BEFORE_JUMP_READ" (mkLineSweepSys (some .badResetCardStartsBeforeJumpRead)) (lineSweepBadFor 3) true encodeLineSweepState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 64 "gc-immix-straddling-filler-zero-touch" "backward:MUTANT_STRADDLING_FILLER_ZERO_TOUCH" (mkLineSweepSys (some .badStraddlingFillerAcrossZeroTouchLine)) (lineSweepBadFor 4) true encodeLineSweepState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 6 48 "gc-immix-epoch-hole-card-hardened" "backward:gc-immix-epoch-hole-card-safe" (mkEpochHoleCardSys none) allEpochHoleCardBadStates false encodeEpochHoleCardState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 48 "gc-immix-lockout-interior-hole-on-dirty" "backward:MUTANT_LOCKOUT_INTERIOR_HOLE_ON_DIRTY" (mkEpochHoleCardSys (some .badLockoutInteriorHoleOnDirtySec)) (epochHoleCardBadFor 1) true encodeEpochHoleCardState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 48 "gc-immix-promo-same-bit-as-prescan" "backward:MUTANT_PROMO_SAME_BIT_AS_PRESCAN" (mkEpochHoleCardSys (some .badPromoDirtyUsesSameBitAsPreScan)) (epochHoleCardBadFor 2) true encodeEpochHoleCardState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 48 "gc-immix-sticky-redirty-dead-hole" "backward:MUTANT_STICKY_REDIRTY_DEAD_HOLE_LINE" (mkEpochHoleCardSys (some .badStickyLeaseRedirtyDeadHoleLine)) (epochHoleCardBadFor 3) true encodeEpochHoleCardState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 48 "gc-immix-sweep-leave-stale-dirty-on-hole" "backward:MUTANT_SWEEP_LEAVE_STALE_DIRTY_ON_HOLE" (mkEpochHoleCardSys (some .badSweepLeaveStaleDirtyByteOnHole)) (epochHoleCardBadFor 4) true encodeEpochHoleCardState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 6 128 "gc-immix-stranded-evac-plab-hardened" "backward:gc-immix-stranded-evac-plab-safe" (mkStrandedEvacPlabSys none) allStrandedEvacPlabBadStates false encodeStrandedEvacPlabState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 128 "gc-immix-evac-clean-hole-low-live" "backward:MUTANT_EVAC_CLEAN_HOLE_LOW_LIVE" (mkStrandedEvacPlabSys (some .badEvacCleanHoleLowLiveSection)) (strandedEvacPlabBadFor 1) true encodeStrandedEvacPlabState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 128 "gc-immix-ignore-subline-stranded-oom" "backward:MUTANT_IGNORE_SUBLINE_STRANDED_WASTE" (mkStrandedEvacPlabSys (some .badIgnoreSubLineStrandedBoundedOom)) (strandedEvacPlabBadFor 2) true encodeStrandedEvacPlabState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 128 "gc-immix-plab-skip-virgin-tail" "backward:MUTANT_PLAB_SKIP_VIRGIN_TAIL" (mkStrandedEvacPlabSys (some .badPlabSkipVirginTailAndDropTailHole)) (strandedEvacPlabBadFor 3) true encodeStrandedEvacPlabState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 128 "gc-immix-plab-stay-in-mature-prefix" "backward:MUTANT_PLAB_STAY_IN_MATURE_PREFIX" (mkStrandedEvacPlabSys (some .badPlabStayInMaturePrefixClobberByImSync)) (strandedEvacPlabBadFor 4) true encodeStrandedEvacPlabState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 128 "gc-immix-drop-upper-half-promo-capacity" "backward:MUTANT_DROP_UPPER_HALF_PROMO_CAPACITY" (mkStrandedEvacPlabSys (some .badDropUpperHalfPromoCapacity)) (strandedEvacPlabBadFor 5) true encodeStrandedEvacPlabState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 6 48 "gc-wb-mature-rhs-and-pso-nursery-hardened" "backward:gc-wb-mature-rhs-and-pso-nursery-safe" (mkWbFastBaseRhsSys none) allWbFastBaseRhsBadStates false encodeWbFastBaseRhsState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 48 "gc-wb-elide-mature-rhs-when-satb" "backward:MUTANT_ELIDE_MATURE_RHS_WHEN_SATB" (mkWbFastBaseRhsSys (some .badElideMatureRhsWhenSatbActive)) (wbFastBaseRhsBadFor 1) true encodeWbFastBaseRhsState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 48 "gc-wb-elide-mature-rhs-when-evac" "backward:MUTANT_ELIDE_MATURE_RHS_WHEN_EVAC_TRACKED" (mkWbFastBaseRhsSys (some .badElideMatureRhsWhenEvacTracked)) (wbFastBaseRhsBadFor 2) true encodeWbFastBaseRhsState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 48 "gc-wb-zero-alloc-base-no-sentinel" "backward:MUTANT_ZERO_ALLOC_BASE_NO_TOP_SENTINEL" (mkWbFastBaseRhsSys (some .badZeroAllocBaseFalseTrap)) (wbFastBaseRhsBadFor 3) true encodeWbFastBaseRhsState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 48 "gc-wb-relaxed-store-after-escape" "backward:MUTANT_RELAXED_STORE_AFTER_NURSERY_ESCAPE" (mkWbFastBaseRhsSys (some .badRelaxedStoreAfterNurseryEscape)) (wbFastBaseRhsBadFor 4) true encodeWbFastBaseRhsState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 6 48 "gc-enlist-and-decoupled-runway-hardened" "backward:gc-enlist-and-decoupled-runway-safe" (mkEnlistAndRunwaySys none) allEnlistAndRunwayBadStates false encodeEnlistAndRunwayState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 48 "gc-enlist-on-dormant-total-heap" "backward:MUTANT_ENLIST_ON_TOTAL_DORMANT_HEAP" (mkEnlistAndRunwaySys (some .badEnlistOnTotalDormantMatureHeap)) (enlistAndRunwayBadFor 1) true encodeEnlistAndRunwayState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 48 "gc-enlist-ffi-or-zerogc-core" "backward:MUTANT_ENLIST_FFI_OR_ZEROGC_CORE" (mkEnlistAndRunwaySys (some .badEnlistFfiOrZeroGcCore)) (enlistAndRunwayBadFor 2) true encodeEnlistAndRunwayState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 48 "gc-min-heap-zeroes-nursery-runway" "backward:MUTANT_MIN_HEAP_EXPLICIT_ZEROES_NURSERY" (mkEnlistAndRunwaySys (some .badMinHeapExplicitZeroesNurseryRunway)) (enlistAndRunwayBadFor 3) true encodeEnlistAndRunwayState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 6 128 "sched-local-handoff-wake-hardened" "backward:sched-local-handoff-wake-safe" (mkLocalHandoffWakeSys none) allLocalHandoffWakeBadStates false encodeLocalHandoffWakeState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 48 "sched-eager-wake-zero-to-one" "backward:MUTANT_EAGER_WAKE_ZERO_TO_ONE_HANDOFF" (mkLocalHandoffWakeSys (some .badEagerWakeOnZeroToOneHandoff)) (localHandoffWakeBadFor 1) true encodeLocalHandoffWakeState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 48 "sched-drop-safepoint-flush-starves" "backward:MUTANT_DROP_SAFEPOINT_UNNOTIFIED_FLUSH" (mkLocalHandoffWakeSys (some .badDropSafepointFlushStarvesSingleWaiter)) (localHandoffWakeBadFor 2) true encodeLocalHandoffWakeState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 48 "sched-double-wake-futex-and-pipe" "backward:MUTANT_DOUBLE_WAKE_FUTEX_AND_PIPE" (mkLocalHandoffWakeSys (some .badDoubleWakeFutexAndPipe)) (localHandoffWakeBadFor 3) true encodeLocalHandoffWakeState (fun a => Lean.Json.str (reprStr a)),
     -- Per-Window Self-Healing Zero-STW Local Nursery, Dekker Solo-Mutator Lease & UP Generational GC Production Seam Fixes (14 probes)
     runLiveBackwardProbe policy "" exportDir? profile 6 64 "gc-per-window-self-heal-nursery-hardened" "backward:gc-per-window-self-heal-nursery-safe" (mkPerWindowNurserySys none) allPerWindowNurseryBadStates false encodePerWindowNurseryState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 64 "gc-window-heal-skip-wb-cache-clear" "backward:MUTANT_WINDOW_HEAL_KEEP_YOUNG_SEC_CACHE" (mkPerWindowNurserySys (some .badSkipWbYoungSecCacheClearOnHeal)) (perWindowNurseryBadFor 1) true encodePerWindowNurseryState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 64 "gc-window-heal-with-ptr-young-still" "backward:MUTANT_WINDOW_HEAL_WITH_PTR_YOUNG_STILL" (mkPerWindowNurserySys (some .badSelfHealWithPtrYoungStill)) (perWindowNurseryBadFor 2) true encodePerWindowNurseryState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 64 "gc-set-glo-mature-taints-window" "backward:MUTANT_SET_GLO_MATURE_TAINTS_LOCAL_WINDOW" (mkPerWindowNurserySys (some .badSetGloMatureTaintsWindow)) (perWindowNurseryBadFor 3) true encodePerWindowNurseryState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 64 "gc-sticky-prewarm-without-escape" "backward:MUTANT_STICKY_POST_GC_PREWARM_WITHOUT_ESCAPE" (mkPerWindowNurserySys (some .badStickyPrewarmWithoutEscape)) (perWindowNurseryBadFor 4) true encodePerWindowNurseryState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 6 64 "smp-dekker-solo-mutator-lease-hardened" "backward:smp-dekker-solo-mutator-lease-safe" (mkSoloLeaseSys none) allSoloLeaseBadStates false encodeSoloLeaseState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 64 "smp-solo-lease-allow-ffi-or-timed" "backward:MUTANT_SOLO_LEASE_ALLOW_FFI_OR_TIMED_PEER" (mkSoloLeaseSys (some .badGrantLeaseWithFfiOrTimedPeer)) (soloLeaseBadFor 1) true encodeSoloLeaseState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 64 "smp-solo-peer-unpark-bypass-gate" "backward:MUTANT_PEER_UNPARK_SKIP_SOLO_OWNER_GATE" (mkSoloLeaseSys (some .badPeerUnparkBypassOwnerGate)) (soloLeaseBadFor 2) true encodeSoloLeaseState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 64 "smp-solo-revoke-without-full-fence" "backward:MUTANT_SOLO_REVOKE_DROP_FULL_BARRIER" (mkSoloLeaseSys (some .badRevokeLeaseWithoutFullFence)) (soloLeaseBadFor 3) true encodeSoloLeaseState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 64 "smp-solo-reuse-smp-active-strands" "backward:MUTANT_SOLO_REUSE_SMP_ACTIVE_STRANDS_SPAWN" (mkSoloLeaseSys (some .badReuseSmpActiveStrandsSpawn)) (soloLeaseBadFor 4) true encodeSoloLeaseState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 6 64 "gc-prod-sticky-evac-recycle-seams-hardened" "backward:gc-prod-sticky-evac-recycle-seams-safe" (mkProdGcSeamSys none) allProdGcSeamBadStates false encodeProdGcSeamState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 64 "gc-post-gc-reset-wipes-sticky" "backward:MUTANT_POST_GC_RESET_WIPES_STICKY_PREWARM" (mkProdGcSeamSys (some .badPostGcResetWipesStickyPrewarm)) (prodGcSeamBadFor 1) true encodeProdGcSeamState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 64 "gc-always-barrier-skip-evac-tracked" "backward:MUTANT_ALWAYS_BARRIER_CACHE_BYPASS_EVAC_TRACKED" (mkProdGcSeamSys (some .badAlwaysBarrierSkipEvacTracked)) (prodGcSeamBadFor 2) true encodeProdGcSeamState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 64 "gc-recycle-dead-inplace-dirty-or-tracked" "backward:MUTANT_RECYCLE_DEAD_INPLACE_WITH_EVAC_OR_DIRTY" (mkProdGcSeamSys (some .badRecycleDeadInplaceWhileDirtyOrTracked)) (prodGcSeamBadFor 3) true encodeProdGcSeamState (fun a => Lean.Json.str (reprStr a)),
     -- Orthogonal ___STILL Ledger Partition, Decoupled Physical Msection Pool, Universal Post-Sweep Confirmation Synchrony & Monotonic Core-Local ___bytes_allocated (12 probes)
     runLiveBackwardProbe policy "" exportDir? profile 6 64 "gc-orthogonal-still-partition-hardened" "backward:gc-orthogonal-still-partition-safe" (mkOrthStillPartitionSys none) allOrthStillPartitionBadStates false encodeOrthStillPartitionState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 64 "gc-conc-sweep-clobbers-young-still" "backward:MUTANT_CONC_SWEEP_CLOBBERS_YOUNG_STILL" (mkOrthStillPartitionSys (some .badConcSweepOverwriteClobbersYoung)) (orthStillPartitionBadFor 1) true encodeOrthStillPartitionState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 64 "gc-conc-sweep-nonatomic-words-race" "backward:MUTANT_CONC_SWEEP_NONATOMIC_WORDS_RACE" (mkOrthStillPartitionSys (some .badConcSweepNonAtomicWordsRace)) (orthStillPartitionBadFor 2) true encodeOrthStillPartitionState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 64 "gc-failed-still-malloc-ledger-skew" "backward:MUTANT_FAILED_STILL_MALLOC_LEDGER_SKEW" (mkOrthStillPartitionSys (some .badFailedMallocRollbackVmOnlySkew)) (orthStillPartitionBadFor 3) true encodeOrthStillPartitionState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 6 64 "gc-decoupled-msection-pool-budget-hardened" "backward:gc-decoupled-msection-pool-budget-safe" (mkDecoupledPoolBudgetSys none) allDecoupledPoolBudgetBadStates false encodeDecoupledPoolBudgetState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 64 "gc-conc-sweep-phantom-heap-size-crash" "backward:MUTANT_CONC_SWEEP_PHANTOM_HEAP_SIZE_CRASH" (mkDecoupledPoolBudgetSys (some .badConcSweepLeaveStaleCoupledHeapSize)) (decoupledPoolBudgetBadFor 1) true encodeDecoupledPoolBudgetState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 64 "gc-failed-still-alloc-phantom-heap-size" "backward:MUTANT_FAILED_STILL_ALLOC_PHANTOM_HEAP_SIZE" (mkDecoupledPoolBudgetSys (some .badFailedPostGcStillMallocLeaveInflatedHeapSize)) (decoupledPoolBudgetBadFor 2) true encodeDecoupledPoolBudgetState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 64 "gc-phantom-free-max-heap-overshoot" "backward:MUTANT_PHANTOM_FREE_MAX_HEAP_OVERSHOOT" (mkDecoupledPoolBudgetSys (some .badStaleHeapSizeAdmitPastMaxHeap)) (decoupledPoolBudgetBadFor 3) true encodeDecoupledPoolBudgetState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 6 64 "gc-post-sweep-sync-and-bytes-mono-hardened" "backward:gc-post-sweep-sync-and-bytes-mono-safe" (mkPostSweepSyncSys none) allPostSweepSyncBadStates false encodePostSweepSyncState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 64 "gc-post-sweep-stale-confirmed-still" "backward:MUTANT_POST_SWEEP_STALE_CONFIRMED_STILL" (mkPostSweepSyncSys (some .badSweepSkipOccupiedRefreshInImmixOrRemark)) (postSweepSyncBadFor 1) true encodePostSweepSyncState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 64 "gc-resize-bake-unallocated-request" "backward:MUTANT_RESIZE_BAKE_UNALLOCATED_REQUEST_INTO_LIVE" (mkPostSweepSyncSys (some .badResizeBakeUnallocatedRequestIntoLiveStill)) (postSweepSyncBadFor 2) true encodePostSweepSyncState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 64 "gc-bytes-allocated-still-non-monotonic" "backward:MUTANT_BYTES_ALLOCATED_STILL_NON_MONOTONIC" (mkPostSweepSyncSys (some .badDoubleChargeStillInBytesAllocated)) (postSweepSyncBadFor 3) true encodePostSweepSyncState (fun a => Lean.Json.str (reprStr a)),
     -- Hash-Disjoint O(dirty_glos) Global RemSet, Off-Window gc_gen == 0 Escape & Lock-Free (count << 1) | has_waiter Work-Stealing Drain (12 probes)
     runLiveBackwardProbe policy "" exportDir? profile 6 64 "gc-dirty-glo-remset-carryover-hardened" "backward:gc-dirty-glo-remset-carryover-safe" (mkDirtyGloRemsetSys none) allDirtyGloRemsetBadStates false encodeDirtyGloRemsetState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 64 "gc-glo-drop-survivor-carryover" "backward:MUTANT_GLO_DROP_SURVIVOR_CARRYOVER" (mkDirtyGloRemsetSys (some .badMinorGcDropSurvivorCarryover)) (dirtyGloRemsetBadFor 1) true encodeDirtyGloRemsetState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 64 "gc-glo-stale-last-slot-across-gc" "backward:MUTANT_GLO_STALE_LAST_SLOT_ACROSS_GC" (mkDirtyGloRemsetSys (some .badMinorGcKeepStaleLastSlotCache)) (dirtyGloRemsetBadFor 2) true encodeDirtyGloRemsetState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 64 "gc-glo-shrink-drop-hints" "backward:MUTANT_GLO_SHRINK_DROP_HINTS" (mkDirtyGloRemsetSys (some .badVmShrinkDropOutgoingGloHints)) (dirtyGloRemsetBadFor 3) true encodeDirtyGloRemsetState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 6 64 "gc-off-window-escape-and-still-pacing-hardened" "backward:gc-off-window-escape-and-still-pacing-safe" (mkWindowEscapeSys none) allWindowEscapeBadStates false encodeWindowEscapeState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 64 "gc-off-window-gen0-skip-escape" "backward:MUTANT_OFF_WINDOW_GEN0_SKIP_ESCAPE" (mkWindowEscapeSys (some .badOffWindowGen0SkipEscapeFlag)) (windowEscapeBadFor 1) true encodeWindowEscapeState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 64 "gc-still-blind-minor-skip-dead-mature" "backward:MUTANT_STILL_BLIND_MINOR_SKIP_DEAD_MATURE" (mkWindowEscapeSys (some .badBlindMinorStillSkipDeadMatureSweep)) (windowEscapeBadFor 2) true encodeWindowEscapeState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 64 "gc-major-mark-slice-no-sync-poll" "backward:MUTANT_MAJOR_MARK_SLICE_NO_SYNC_POLL" (mkWindowEscapeSys (some .badUnpolled64kMarkSliceBlocksStwRendezvous)) (windowEscapeBadFor 3) true encodeWindowEscapeState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 6 64 "smp-lockfree-chunk-drain-and-barriers-hardened" "backward:smp-lockfree-chunk-drain-and-barriers-safe" (mkLockfreeChunkDrainSys none) allLockfreeChunkDrainBadStates false encodeLockfreeChunkDrainState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 64 "smp-drain-wait-without-waiter-bit" "backward:MUTANT_DRAIN_WAIT_WITHOUT_WAITER_BIT" (mkLockfreeChunkDrainSys (some .badWorkerSleepWithoutWaiterBit)) (lockfreeChunkDrainBadFor 1) true encodeLockfreeChunkDrainState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 64 "smp-barrier-asymmetric-coord-only-skip" "backward:MUTANT_BARRIER_ASYMMETRIC_COORD_ONLY_SKIP" (mkLockfreeChunkDrainSys (some .badAsymmetricLocalPredicateBarrierDiverge)) (lockfreeChunkDrainBadFor 2) true encodeLockfreeChunkDrainState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 64 "smp-elide-wills-skip-move-continuation" "backward:MUTANT_ELIDE_WILLS_SKIP_MOVE_CONTINUATION" (mkLockfreeChunkDrainSys (some .badElideWillsSkipMoveContinuation)) (lockfreeChunkDrainBadFor 3) true encodeLockfreeChunkDrainState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 6 64 "gc-tracked-evac-snap-still-and-slice-hardened" "backward:gc-tracked-evac-snap-still-and-slice-safe" (mkTrackedEvacAndSnapStillSys none) allTrackedEvacAndSnapStillBadStates false encodeTrackedEvacAndSnapStillState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 64 "gc-tracked-evac-force-dirty-overflow" "backward:MUTANT_TRACKED_EVAC_FORCE_DIRTY_OVERFLOW" (mkTrackedEvacAndSnapStillSys (some .badTrackedEvacForceDirtyOverflowOrSkipPromote)) (trackedEvacAndSnapStillBadFor 1) true encodeTrackedEvacAndSnapStillState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 64 "gc-snap-still-skip-shrink-reset" "backward:MUTANT_SNAP_STILL_SKIP_SHRINK_RESET" (mkTrackedEvacAndSnapStillSys (some .badSnapStillSkipPostSnapOrShrinkReset)) (trackedEvacAndSnapStillBadFor 2) true encodeTrackedEvacAndSnapStillState (fun a => Lean.Json.str (reprStr a)),
     runLiveBackwardProbe policy "" exportDir? profile 5 64 "smp-nursery-budget-starve-conc-slice" "backward:MUTANT_NURSERY_BUDGET_STARVE_CONC_SLICE" (mkTrackedEvacAndSnapStillSys (some .badNurseryBudgetGcStarveConcMark)) (trackedEvacAndSnapStillBadFor 3) true encodeTrackedEvacAndSnapStillState (fun a => Lean.Json.str (reprStr a)) ]

end Gambit.PrTracks.BackwardProbeRegistry
