import Lean.Data.Json
import LeanPoo.Verification.JsonProtoIO
import ManifestCodeSubject
import CodeBoundGovernance
import EmpiricalReceiptJson
import ItfDifferential
import ReverseBugHunterScore

/-!
  Native Lean 4 Executable: Anti-Self-Certification Real-Code Contract Gate &
  Reverse Bug Hunter Scorecard (`gambit-manifest-verify`).

  Built directly on upstream `LeanPoo.Object.CodeBoundEntry` +
  `LeanPoo.Verification.parseAttestedProbes`, NEVER fabricating `RefutationReceipt`
  observations in memory:
  - In full empirical mode (`--receipt <empirical_receipt.json>`), parses the
    externally executed receipt JSON, re-hashes EVERY real file listed in all
    31 `official-gambit/manifests/*.json`, rejects placeholder digests via
    `LeanPoo.Verification.isPlaceholderDigest`, enforces exact digest consistency,
    verifies all 31 manifests through `CodeBoundEntry.standardContract` and
    `CodeBoundEntry.buildFamily` (C4 CLOS-MOP `contract-and` + `policy-append`),
    validates live `[REFUTE-PROBE]` stdout attestations via `parseAttestedProbes`,
    verifies Quint `.itf.json` <-> live `gsi` differential traces + bidirectional
    kills via `ItfDifferential`, and emits the kernel-checked 100-point
    `REVERSE_BUG_HUNTER_SCORECARD`!
  - In `--schema-only` mode (standalone formal CI without Gambit build tree),
    verifies JSON manifest schemas, formal artifact presence, and upstream
    `CodeBoundEntry.standardCodeSlotObligation` patch invalidation.
-/

open Lean (Json fromJson?)
open LeanPoo.Functional.ObjectContract
open LeanPoo.Functional.EmpiricalRefutation
open LeanPoo.Object
open LeanPoo.Object.CodeBoundEntry
open LeanPoo.Object.CodeContractSyntax
open LeanPoo.Proof
open LeanPoo.Verification
open Gambit.Official.ManifestCodeSubject
open Gambit.Official.CodeBoundGovernance
open Gambit.Official.EmpiricalReceiptJson
open Gambit.Official.ItfDifferential
open Gambit.Official.ReverseBugHunterScore

private def fnv1a64Hex (bytes : ByteArray) : String :=
  let offset : UInt64 := 14695981039346656037
  let prime  : UInt64 := 1099511628211
  let h := bytes.foldl (init := offset) fun acc b =>
    (acc ^^^ b.toUInt64) * prime
  let hexDigit (n : UInt64) : Char :=
    let k := (n &&& 0xf).toNat
    if k < 10 then Char.ofNat ('0'.toNat + k) else Char.ofNat ('a'.toNat + (k - 10))
  let chars := (List.range 16).map fun i =>
    let shift := UInt64.ofNat ((15 - i) * 4)
    hexDigit (h >>> shift)
  "fnv64:" ++ String.ofList chars

private def fnv64HashFileIfExists (p : System.FilePath) : IO (Option String) := do
  if ← p.pathExists then
    let bytes ← IO.FS.readBinFile p
    pure (some (fnv1a64Hex bytes))
  else
    pure none

private def resolveTargetPath (formalRoot : System.FilePath) (gambitSrc : Option System.FilePath)
    (rel : String) : Option System.FilePath :=
  if rel.startsWith "official-gambit/" || rel.startsWith "common/" || rel.startsWith "generational-gc/" || rel.startsWith "zero-gc/" || rel.startsWith "smp-runtime/" || rel.startsWith "srfi-226/" || rel.startsWith "production/" then
    some (formalRoot / rel)
  else
    gambitSrc.map (· / rel)

private structure CliOpts where
  formalRoot : System.FilePath := ⟨"."⟩
  manifestsDirRel : String := "official-gambit/manifests"
  minDomains : Nat := 31
  gambitSrc : Option System.FilePath := none
  receiptPath : Option System.FilePath := none
  schemaOnly : Bool := false

private def parseCliArgs (args : List String) : CliOpts :=
  let rec go (xs : List String) (acc : CliOpts) : CliOpts :=
    match xs with
    | "--formal-root"   :: p :: rest => go rest { acc with formalRoot := ⟨p⟩ }
    | "--manifests-dir" :: p :: rest => go rest { acc with manifestsDirRel := p }
    | "--min-domains"   :: n :: rest => go rest { acc with minDomains := n.toNat?.getD acc.minDomains }
    | "--gambit-src"    :: p :: rest => go rest { acc with gambitSrc := some ⟨p⟩ }
    | "--receipt"       :: p :: rest => go rest { acc with receiptPath := some ⟨p⟩ }
    | "--schema-only"        :: rest => go rest { acc with schemaOnly := true }
    | _ :: rest                      => go rest acc
    | []                             => acc
  go args {}

/-- Discover both flat `*.json` manifests (e.g. `official-gambit/manifests/*.json`)
    and modular per-folder `<subdir>/manifest.json` (e.g. `pr-tracks/*/manifest.json`). -/
private def discoverManifestFiles (formalRoot : System.FilePath) (relDir : String) :
    IO (List (String × System.FilePath)) := do
  let baseDir := formalRoot / relDir
  if !(← baseDir.pathExists) then
    return []
  let entries ← baseDir.readDir
  let mut found : List (String × System.FilePath) := []
  for e in entries do
    if e.fileName.startsWith "." || e.fileName.startsWith "_" then
      continue
    if e.fileName.endsWith ".json" then
      found := (s!"{relDir}/{e.fileName}", e.path) :: found
    else
      let subManifest := e.path / "manifest.json"
      if ← subManifest.pathExists then
        found := (s!"{relDir}/{e.fileName}/manifest.json", subManifest) :: found
  pure (found.mergeSort (fun a b => a.1 < b.1))

private def parseJsonFile {α : Type} [Lean.FromJson α] (p : System.FilePath) : IO (Except String α) := do
  if !(← p.pathExists) then
    return .error s!"file not found: {p}"
  let raw ← IO.FS.readFile p
  match Json.parse raw with
  | .error e => return .error s!"JSON parse error in {p}: {e}"
  | .ok j    => return (fromJson? j)

private def parseManifestFile (formalRoot : System.FilePath) (relPath : String) :
    IO (Except String (List DomainManifest)) := do
  match ← LeanPoo.Verification.loadProtoJsonFileIO formalRoot relPath with
  | .error err => return .error err
  | .ok j =>
      match j.getObjValAs? (List DomainManifest) "domains" with
      | .ok ms => return .ok ms
      | .error _ =>
          match fromJson? (α := DomainManifest) j with
          | .ok m    => return .ok [m]
          | .error e => return .error e

def main (args : List String) : IO UInt32 := do
  let opts := parseCliArgs args
  let gambitSrc ← match opts.gambitSrc with
    | some p => if ← p.pathExists then pure (some p) else pure none
    | none   => pure none

  let jsonFiles ← discoverManifestFiles opts.formalRoot opts.manifestsDirRel
  if jsonFiles.isEmpty then
    IO.eprintln s!"FAIL: no manifests found under {opts.formalRoot / opts.manifestsDirRel}"
    return 1

  -- Schema-only standalone mode (formal CI without external execution receipt)
  if opts.schemaOnly || opts.receiptPath.isNone then
    let mut count : Nat := 0
    for (relPath, _fullPath) in jsonFiles do
      match ← parseManifestFile opts.formalRoot relPath with
      | .error err =>
        IO.eprintln s!"FAIL [{relPath}]: {err}"
        return 1
      | .ok ms =>
        for m in ms do
          if m.scan_files.isEmpty || m.primarySpec.isEmpty then
            IO.eprintln s!"FAIL [{m.domain}]: empty scan_files or missing primary formal spec"
            return 1
          let specPath := opts.formalRoot / m.primarySpec
          if !(← specPath.pathExists) then
            IO.eprintln s!"FAIL [{m.domain}]: missing formal artifact {specPath}"
            return 1
          if let some gSrc := gambitSrc then
            for sf in m.scan_files do
              match resolveTargetPath opts.formalRoot (some gSrc) sf with
              | some fp =>
                if !(← fp.pathExists) then
                  IO.eprintln s!"FAIL [{m.domain}]: missing real source file {fp}"
                  return 1
              | none => pure ()
          count := count + 1
    let digestDeps := changedDependencies standardCodeSlotObligation (patchCodeDigest "fnv64:mutated")
    let tagDeps := changedDependencies standardCodeSlotObligation patchLayerTagOnly
    if digestDeps.isEmpty || !tagDeps.isEmpty then
      IO.eprintln "FAIL: upstream CodeBoundEntry.standardCodeSlotObligation check failed"
      return 1
    IO.println s!"[LEANPOO-MANIFEST-SCHEMA-PASS] Validated {count} JSON manifest domains ({jsonFiles.length} files) under {opts.manifestsDirRel} via LeanPoo.Object.CodeBoundEntry (schema + formal artifacts + slot invalidation). Supply --receipt <empirical_receipt.json> for full empirical scoring."
    return 0

  -- Full Anti-Self-Certification Empirical Mode
  let receiptFile := opts.receiptPath.getD ⟨""⟩
  let bundle ← match ← parseJsonFile (α := ExternalReceiptBundle) receiptFile with
    | .ok b    => pure b
    | .error e =>
      IO.eprintln s!"FAIL [V2:missing-external-receipt]: {e}"
      return 1

  let attestedLiveProbes := parseAttestedProbes bundle.attestedProbeStdout

  let mut allBound : Bool := true
  let mut allDigestsFresh : Bool := true
  let mut tamperKilled : Bool := true
  let mut c4NoBypass : Bool := true
  let mut hasActiveKill : Bool := false
  let mut zeroRuntimeFailures : Bool := !bundle.selfCertified && bundle.metrics.runtimeAdversaryPassed
  let mut verifiedDomains : Nat := 0
  let mut totalBoundFiles : Nat := 0
  let mut totalProbes : Nat := 0
  let mut codeEntries : List CodeBoundEntry := []

  for (oracleRel, fullPath) in jsonFiles do
    let raw ← IO.FS.readFile fullPath
    let manifest ← match ← LeanPoo.Verification.loadProtoJsonFileIO opts.formalRoot oracleRel with
      | .error e =>
        IO.eprintln s!"FAIL [{oracleRel}]: {e}"
        return 1
      | .ok j =>
        match fromJson? (α := DomainManifest) j with
        | .ok m    => pure m
        | .error e =>
          IO.eprintln s!"FAIL [{oracleRel}]: {e}"
          return 1

    let mut digestPairs : List (String × String) := []
    for sf in manifest.scan_files do
      match resolveTargetPath opts.formalRoot gambitSrc sf with
      | some fp =>
        match ← fnv64HashFileIfExists fp with
        | some d => digestPairs := (sf, d) :: digestPairs
        | none   =>
          allBound := false
          IO.eprintln s!"FAIL [{manifest.domain}]: missing bound file {fp}"
      | none =>
        allBound := false
        IO.eprintln s!"FAIL [{manifest.domain}]: --gambit-src required to hash {sf}"

    let specRel := manifest.primarySpec
    match resolveTargetPath opts.formalRoot gambitSrc specRel with
    | some fp =>
      match ← fnv64HashFileIfExists fp with
      | some d => digestPairs := (specRel, d) :: digestPairs
      | none   =>
        allBound := false
        IO.eprintln s!"FAIL [{manifest.domain}]: missing formal spec {fp}"
    | none => allBound := false

    digestPairs := (oracleRel, fnv1a64Hex raw.toUTF8) :: digestPairs
    let sortedPairs := digestPairs.mergeSort (fun a b => a.1 < b.1)
    let lookup : String → String := fun k =>
      match sortedPairs.find? (fun p => p.1 == k) with
      | some (_, d) => d
      | none        => ""
    let bundleInput := String.intercalate "|" (sortedPairs.map (fun p => p.1 ++ "=" ++ p.2))
    let liveBundleDigest := fnv1a64Hex bundleInput.toUTF8

    let obl := manifest.toObligation lookup oracleRel
    if !obl.subject.boundToRealCode then
      allBound := false

    -- Look up EXTERNALLY executed receipt (NEVER fabricate observedPass!)
    let extRec ← match bundle.domains.find? (fun d => d.domain == manifest.domain) with
      | some r => pure r
      | none   =>
        allDigestsFresh := false
        zeroRuntimeFailures := false
        IO.eprintln s!"FAIL [{manifest.domain}]: missing external receipt entry in {receiptFile}"
        pure { domain := manifest.domain, targetDigest := "", probes := [] }

    if isPlaceholderDigest extRec.targetDigest || extRec.targetDigest != liveBundleDigest then
      allDigestsFresh := false
      IO.eprintln s!"FAIL [V3:digest-drift] [{manifest.domain}]: live={liveBundleDigest} != receipt={extRec.targetDigest}"

    let realReceipt := extRec.toRefutationReceipt obl.subject
    if realReceipt.observations.any (ProbeObservation.isActiveRefutationKill liveBundleDigest) then
      hasActiveKill := true

    -- Build canonical upstream `LeanPoo.Object.CodeBoundEntry`
    let cbEntry := mkLiveCodeBoundEntry manifest lookup oracleRel liveBundleDigest realReceipt

    -- Layer 1: Upstream `CodeBoundEntry.standardContract` (`<&>`) over EXTERNAL receipt
    if !cbEntry.admitted then
      zeroRuntimeFailures := false
      let posIssues := diagnose standardContract cbEntry []
      IO.eprintln s!"FAIL [{manifest.domain}]: CodeBoundEntry.standardContract rejected external receipt: {repr posIssues}"
    let driftedEntry := { cbEntry with digest := liveBundleDigest ++ "-tampered" }
    if driftedEntry.admitted then
      tamperKilled := false
    -- Verify `CodeBoundEntry.requireProbes` deterministically rejects unattested probe
    if (cbEntry.requireProbes [faultKillProbe "__synthetic_unattested_probe__"]).admitted then
      tamperKilled := false

    codeEntries := cbEntry :: codeEntries
    verifiedDomains := verifiedDomains + 1
    totalBoundFiles := totalBoundFiles + obl.subject.sourceFiles.length
    totalProbes := totalProbes + realReceipt.observations.length

  -- Layer 2: Upstream C4 CLOS-MOP `CodeBoundEntry.buildFamily` across ALL 31 manifests
  let allEntries := codeEntries.reverse
  match CodeBoundEntry.buildFamily allEntries "GambitManifestRoot" with
  | .error e =>
    zeroRuntimeFailures := false
    c4NoBypass := false
    IO.eprintln s!"FAIL: CodeBoundEntry.buildFamily failed on 31 manifests: {repr e}"
  | .ok fam =>
    if !CodeBoundEntry.familyAdmitsAll allEntries "GambitManifestRoot" then
      zeroRuntimeFailures := false
      IO.eprintln "FAIL: CodeBoundEntry.familyAdmitsAll rejected one or more live manifest entries"
    -- Tamper non-bypass: mutating digest on ANY entry MUST be rejected by C4 `contract-and`
    for e in allEntries do
      match fam.checkAdmissible { e with digest := e.digest ++ "-tampered" } with
      | .ok false => pure ()
      | _ => c4NoBypass := false

  -- Layer 3: Upstream `CodeBoundEntry.standardCodeSlotObligation` patch invalidation
  let slotProved :=
    !(changedDependencies standardCodeSlotObligation (patchCodeDigest "fnv64:mutated")).isEmpty &&
    (changedDependencies standardCodeSlotObligation patchLayerTagOnly).isEmpty

  -- Layer 4: Quint .itf.json <-> Live Compiled Binary Differential Conformance + Bidirectional Kills
  let mut itfPassed : Nat := 0
  let mut itfBiKills : Nat := 0
  let mut itfDomains : List String := []
  for itfRef in bundle.itfReplays do
    let traceRes ← parseJsonFile (α := ItfTrace) ⟨itfRef.itfPath⟩
    let obsRes   ← parseJsonFile (α := RuntimeReplayLog) ⟨itfRef.observedPath⟩
    let faultRes ← parseJsonFile (α := RuntimeReplayLog) ⟨itfRef.implFaultKillPath⟩
    let lyingRes ← parseJsonFile (α := ItfTrace) ⟨itfRef.lyingModelItfPath⟩
    match traceRes, obsRes, faultRes, lyingRes with
    | .ok tr, .ok obs, .ok flt, .ok lying =>
      let posDiv := compareItfAgainstRuntime tr obs itfRef.checkedVars
      if posDiv.isEmpty then
        itfPassed := itfPassed + 1
        itfDomains := itfRef.domain :: itfDomains
      else
        zeroRuntimeFailures := false
        IO.eprintln s!"FAIL [ITF-DIFF] [{itfRef.domain}]: live gsi diverged from Quint ITF: {posDiv}"
      -- Bidirectional Kill 1: injected implementation bug MUST diverge
      let implDiv := compareItfAgainstRuntime tr flt itfRef.checkedVars
      if !implDiv.isEmpty then
        itfBiKills := itfBiKills + 1
      else
        zeroRuntimeFailures := false
        IO.eprintln s!"FAIL [ITF-KILL-IMPL] [{itfRef.domain}]: differential oracle failed to catch injected impl bug!"
      -- Bidirectional Kill 2: lying Quint model MUST diverge
      let modelDiv := compareItfAgainstRuntime lying obs itfRef.checkedVars
      if !modelDiv.isEmpty then
        itfBiKills := itfBiKills + 1
      else
        zeroRuntimeFailures := false
        IO.eprintln s!"FAIL [ITF-KILL-MODEL] [{itfRef.domain}]: differential oracle failed to catch lying Quint model!"
    | _, _, _, _ =>
      zeroRuntimeFailures := false
      IO.eprintln s!"FAIL [ITF-PARSE] [{itfRef.domain}]: failed to load ITF/replay JSON artifacts"

  let m := bundle.metrics
  let zeroMutantsEscaped :=
    m.cbmcMutantsTotal > 0 && m.cbmcMutantsKilled == m.cbmcMutantsTotal &&
    m.astMutantsTotal > 0 && m.astMutantsKilled == m.astMutantsTotal &&
    itfBiKills == bundle.itfReplays.length * 2

  let summary : HunterEvidenceSummary :=
    { allBoundToRealCode := allBound && verifiedDomains > 0
      externalReceiptOnly := !bundle.selfCertified && !bundle.runnerName.isEmpty
      allDigestsFresh := allDigestsFresh
      zeroMutantsEscaped := zeroMutantsEscaped
      hasActiveRefutationKill := hasActiveKill && itfBiKills > 0
      zeroRuntimeFailures := zeroRuntimeFailures
      d1SingleSourceManifest := verifiedDomains ≥ opts.minDomains
      d1LiveDigestVerified := allDigestsFresh && totalBoundFiles > 0
      d1TamperRefutationKilled := tamperKilled
      d1CertifiedObjectSlotProved := slotProved
      d2CbmcMutantsKilled := m.cbmcMutantsKilled
      d2CbmcMutantsTotal := m.cbmcMutantsTotal
      d2AstMutantsKilled := m.astMutantsKilled
      d2AstMutantsTotal := m.astMutantsTotal
      d2RuntimeAdversaryPassed := m.runtimeAdversaryPassed
      d3ItfTracesPassed := itfPassed
      d3ItfBidirectionalKills := itfBiKills
      d3ItfDomainsCovered := itfDomains.eraseDups.length
      d4AstLawsCount := m.astLawsCount
      d4TsanStrictPassed := m.tsanStrictHalt && m.tsanSuitesPassed ≥ 6
      d4AsanStrictPassed := m.asanStrictHalt
      d4RealBugsCaught := m.realBugsCaughtCount
      d5C4NoBypassVerified := c4NoBypass
      d5ZeroSorryZeroNativeDecide := m.zeroSorryZeroNativeDecide }

  let card := evaluateHunterScore summary
  IO.println "======================================================================"
  IO.println "  REVERSE BUG HUNTER SCORECARD (LeanPoo CodeBoundEntry Gate)"
  IO.println "======================================================================"
  IO.println s!"  Runner Provenance : {bundle.runnerName} (selfCertified={bundle.selfCertified})"
  IO.println s!"  Manifests Audited : {verifiedDomains} JSON manifests ({totalBoundFiles} live files, {totalProbes} external probes, {attestedLiveProbes.length} [REFUTE-PROBE] attestations)"
  IO.println s!"  ITF Diff Replays  : {itfPassed} live gsi traces passed, {itfBiKills} bidirectional kills (impl + lying-model)"
  IO.println s!"  CBMC / AST Kills  : CBMC {m.cbmcMutantsKilled}/{m.cbmcMutantsTotal}, AST {m.astMutantsKilled}/{m.astMutantsTotal} ({m.astLawsCount} whole-codebase laws)"
  IO.println s!"  Sanitizers        : TSan strict={m.tsanStrictHalt} ({m.tsanSuitesPassed} suites), ASan+UBSan strict={m.asanStrictHalt}"
  IO.println "----------------------------------------------------------------------"
  IO.println s!"  D1 Real-Code Binding & Drift Sensitivity : {card.d1Score} / 20"
  IO.println s!"  D2 Real-Source / C / Runtime Mutant Kill : {card.d2Score} / 25"
  IO.println s!"  D3 Quint ITF <-> Live Binary Conformance : {card.d3Score} / 25"
  IO.println s!"  D4 Zero-Whitelist X-Ray & Dynamic Hunts  : {card.d4Score} / 20"
  IO.println s!"  D5 C4 Non-Bypass & Axiom/CI Integrity    : {card.d5Score} / 10"
  IO.println "----------------------------------------------------------------------"
  IO.println s!"  Hard Vetoes (V1-V5) : {if card.vetoes.isEmpty then "NONE" else String.intercalate ", " card.vetoes}"
  IO.println s!"  TOTAL SCORE         : {card.totalScore} / 100   [GRADE: {card.grade}]"
  IO.println "======================================================================"

  if !card.vetoes.isEmpty || card.totalScore < 90 then
    IO.eprintln s!"FAIL: Reverse Bug Hunter gate did not reach S grade (score={card.totalScore}, vetoes={card.vetoes})"
    return 1
  return 0
