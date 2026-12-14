import Lean.Data.Json
import PooContracts

/-!
  Generic External Empirical Receipt JSON Protocol (`LeanPoo`-ready).

  Eliminates self-certified receipts by separating execution from judgment:
  external runners (CBMC, AST invariant scanners, Quint ITF differential replay,
  TSan/ASan/stress harnesses) emit an `ExternalReceiptBundle` JSON file keyed
  by live source digests and tool provenance. LeanPoo's kernel contracts ingest
  ONLY externally executed observations and never fabricate `observedPass`.
-/

namespace Gambit.Official.EmpiricalReceiptJson

open Lean (Json FromJson ToJson fromJson? toJson)
open LeanPoo.Functional.EmpiricalRefutation

/-! ## 1. Standard JSON Codecs for `AdversarialProbeKind` & External Records -/

def parseProbeKind (s : String) : Except String AdversarialProbeKind :=
  match s with
  | "differentialTrace"     => .ok .differentialTrace
  | "boundaryOverflow"      => .ok .boundaryOverflow
  | "permutationInvariance" => .ok .permutationInvariance
  | "concurrentInterleaving" => .ok .concurrentInterleaving
  | "faultInjection"        => .ok .faultInjection
  | other                   => .error s!"unknown AdversarialProbeKind: {other}"

instance : FromJson AdversarialProbeKind where
  fromJson? j := do
    let s ← j.getStr?
    parseProbeKind s

/-- One concrete probe executed by an external tool against real production code. -/
structure ExternalProbeRecord where
  probeId : String
  kind : AdversarialProbeKind
  expectedRejection : Bool
  executed : Bool
  observedRejected : Bool
  targetDigestObserved : String
  toolName : String
  commandSummary : String
  exitCode : Int
  elapsedMs : Nat := 0
  timedOut : Bool := false
  oomKilled : Bool := false
  deriving DecidableEq, Repr

instance : FromJson ExternalProbeRecord where
  fromJson? j := do
    let probeId ← j.getObjValAs? String "probeId"
    let kind ← j.getObjValAs? AdversarialProbeKind "kind"
    let expectedRejection ← j.getObjValAs? Bool "expectedRejection"
    let executed ← j.getObjValAs? Bool "executed"
    let observedRejected ← j.getObjValAs? Bool "observedRejected"
    let targetDigestObserved ← j.getObjValAs? String "targetDigestObserved"
    let toolName ← j.getObjValAs? String "toolName"
    let commandSummary ← j.getObjValAs? String "commandSummary"
    let exitCode ← j.getObjValAs? Int "exitCode"
    let elapsedMs := (j.getObjValAs? Nat "elapsedMs").toOption.getD 0
    let timedOut := (j.getObjValAs? Bool "timedOut").toOption.getD false
    let oomKilled := (j.getObjValAs? Bool "oomKilled").toOption.getD false
    pure {
      probeId, kind, expectedRejection, executed, observedRejected,
      targetDigestObserved, toolName, commandSummary, exitCode,
      elapsedMs, timedOut, oomKilled
    }

/-- True iff the record carries genuine external tool provenance (not fabricated). -/
def ExternalProbeRecord.hasExternalProvenance (r : ExternalProbeRecord) : Bool :=
  r.executed && !r.toolName.isEmpty && !r.commandSummary.isEmpty && !r.targetDigestObserved.isEmpty

/-- Project an `ExternalProbeRecord` into LeanPoo's `AdversarialProbe`. -/
def ExternalProbeRecord.toProbe (r : ExternalProbeRecord) : AdversarialProbe where
  probeId := r.probeId
  kind := r.kind
  expectedRejection := r.expectedRejection

/-- Project an `ExternalProbeRecord` into LeanPoo's `ProbeObservation`. -/
def ExternalProbeRecord.toObservation (r : ExternalProbeRecord) : ProbeObservation where
  probe := r.toProbe
  executed := r.hasExternalProvenance
  targetDigestObserved := r.targetDigestObserved
  observedRejected := r.observedRejected
  timedOut := r.timedOut
  oomKilled := r.oomKilled

/-- External empirical receipt emitted for one manifest domain. -/
structure ExternalDomainReceipt where
  domain : String
  targetDigest : String
  probes : List ExternalProbeRecord
  deriving DecidableEq, Repr

instance : FromJson ExternalDomainReceipt where
  fromJson? j := do
    let domain ← j.getObjValAs? String "domain"
    let targetDigest ← j.getObjValAs? String "targetDigest"
    let probes ← j.getObjValAs? (List ExternalProbeRecord) "probes"
    pure { domain, targetDigest, probes }

/-- Build a LeanPoo `RefutationReceipt` strictly from external probe records. -/
def ExternalDomainReceipt.toRefutationReceipt (r : ExternalDomainReceipt)
    (subj : CodeSubject) : RefutationReceipt where
  subject := subj
  targetDigest := r.targetDigest
  observations := r.probes.map ExternalProbeRecord.toObservation

/-- Summary of one live Quint ITF ↔ Runtime differential replay run. -/
structure ItfReplayArtifactRef where
  domain : String
  itfPath : String
  observedPath : String
  checkedVars : List String
  implFaultKillPath : String
  lyingModelItfPath : String
  deriving DecidableEq, Repr

instance : FromJson ItfReplayArtifactRef where
  fromJson? j := do
    let domain ← j.getObjValAs? String "domain"
    let itfPath ← j.getObjValAs? String "itfPath"
    let observedPath ← j.getObjValAs? String "observedPath"
    let checkedVars ← j.getObjValAs? (List String) "checkedVars"
    let implFaultKillPath ← j.getObjValAs? String "implFaultKillPath"
    let lyingModelItfPath ← j.getObjValAs? String "lyingModelItfPath"
    pure { domain, itfPath, observedPath, checkedVars, implFaultKillPath, lyingModelItfPath }

/-- Telemetry emitted by real external verification suites (CBMC, AST, Sanitizers). -/
structure ExternalSuiteMetrics where
  cbmcChecksPassed : Nat
  cbmcMutantsKilled : Nat
  cbmcMutantsTotal : Nat
  astGatesPassed : Nat
  astMutantsKilled : Nat
  astMutantsTotal : Nat
  astLawsCount : Nat
  tsanSuitesPassed : Nat
  tsanStrictHalt : Bool
  asanStrictHalt : Bool
  runtimeAdversaryPassed : Bool
  realBugsCaughtCount : Nat
  zeroSorryZeroNativeDecide : Bool
  deriving DecidableEq, Repr

instance : FromJson ExternalSuiteMetrics where
  fromJson? j := do
    let cbmcChecksPassed ← j.getObjValAs? Nat "cbmcChecksPassed"
    let cbmcMutantsKilled ← j.getObjValAs? Nat "cbmcMutantsKilled"
    let cbmcMutantsTotal ← j.getObjValAs? Nat "cbmcMutantsTotal"
    let astGatesPassed ← j.getObjValAs? Nat "astGatesPassed"
    let astMutantsKilled ← j.getObjValAs? Nat "astMutantsKilled"
    let astMutantsTotal ← j.getObjValAs? Nat "astMutantsTotal"
    let astLawsCount ← j.getObjValAs? Nat "astLawsCount"
    let tsanSuitesPassed ← j.getObjValAs? Nat "tsanSuitesPassed"
    let tsanStrictHalt ← j.getObjValAs? Bool "tsanStrictHalt"
    let asanStrictHalt ← j.getObjValAs? Bool "asanStrictHalt"
    let runtimeAdversaryPassed ← j.getObjValAs? Bool "runtimeAdversaryPassed"
    let realBugsCaughtCount ← j.getObjValAs? Nat "realBugsCaughtCount"
    let zeroSorryZeroNativeDecide ← j.getObjValAs? Bool "zeroSorryZeroNativeDecide"
    pure {
      cbmcChecksPassed, cbmcMutantsKilled, cbmcMutantsTotal,
      astGatesPassed, astMutantsKilled, astMutantsTotal, astLawsCount,
      tsanSuitesPassed, tsanStrictHalt, asanStrictHalt,
      runtimeAdversaryPassed, realBugsCaughtCount, zeroSorryZeroNativeDecide
    }

/-- Top-level external empirical receipt bundle emitted by `run_empirical_hunter.py`. -/
structure ExternalReceiptBundle where
  schemaVersion : Nat
  selfCertified : Bool
  runnerName : String
  domains : List ExternalDomainReceipt
  itfReplays : List ItfReplayArtifactRef
  metrics : ExternalSuiteMetrics
  attestedProbeStdout : String := ""
  deriving DecidableEq, Repr

instance : FromJson ExternalReceiptBundle where
  fromJson? j := do
    let schemaVersion ← j.getObjValAs? Nat "schemaVersion"
    let selfCertified ← j.getObjValAs? Bool "selfCertified"
    let runnerName ← j.getObjValAs? String "runnerName"
    let domains ← j.getObjValAs? (List ExternalDomainReceipt) "domains"
    let itfReplays ← j.getObjValAs? (List ItfReplayArtifactRef) "itfReplays"
    let metrics ← j.getObjValAs? ExternalSuiteMetrics "metrics"
    let attestedProbeStdout := (j.getObjValAs? String "attestedProbeStdout").toOption.getD ""
    pure { schemaVersion, selfCertified, runnerName, domains, itfReplays, metrics, attestedProbeStdout }

/-! ## 2. Kernel Provenance Soundness Theorems -/

/-- A probe record lacking tool provenance can NEVER produce a satisfied
    `ProbeObservation`, blocking unbacked/fabricated observations. -/
theorem missing_provenance_cannot_satisfy (r : ExternalProbeRecord) (d : String)
    (hNoTool : r.toolName = "") :
    r.toObservation.satisfied d = false := by
  simp [ExternalProbeRecord.toObservation, ExternalProbeRecord.hasExternalProvenance,
        ProbeObservation.satisfied, hNoTool]

end Gambit.Official.EmpiricalReceiptJson
