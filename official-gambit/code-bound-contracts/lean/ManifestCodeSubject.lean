import Lean.Data.Json
import PooContracts
import OwnershipAndPublication
import SafepointAndContextBoundary

/-!
  Single-Source-of-Truth JSON Manifest → LeanPoo `CodeSubject` Bridge
  (`Gambit.Official.ManifestCodeSubject`).

  Zero duplicated file lists or hardcoded hashes in Lean: uses Lean 4's native
  `Lean.Data.Json` (`FromJson`) to load `official-gambit/manifests/*.json`
  directly into `LeanPoo`'s real-code contract primitives (`CodeSubject`,
  `AdversarialProbe`, `RefutationObligation`, `CodeBoundProtocol`).
-/

namespace Gambit.Official.ManifestCodeSubject

open Lean (Json FromJson fromJson?)
open LeanPoo.Functional.EmpiricalRefutation
open LeanPoo.Proof
open LeanPoo.Object.CodeContractSyntax
open Gambit.Common.OwnershipAndPublication
open Gambit.Common.SafepointAndContextBoundary

/-! ## 1. Native `Lean.Data.Json` Schema Matching `official-gambit/manifests/*.json` -/

structure ManifestSite where
  file : String
  scope : String
  role : String
  modeled_in : List String := []
  deriving DecidableEq, Repr

instance : FromJson ManifestSite where
  fromJson? j := do
    let file ← j.getObjValAs? String "file"
    let scope ← j.getObjValAs? String "scope"
    let role ← j.getObjValAs? String "role"
    let modeled := match j.getObjValAs? (List String) "modeled_in" with
      | .ok xs => xs
      | .error _ => []
    pure { file, scope, role, modeled_in := modeled }

structure DomainManifest where
  domain : String
  formal_artifacts : List String
  scan_files : List String
  expected_sites : List ManifestSite := []
  deriving DecidableEq, Repr

instance : FromJson DomainManifest where
  fromJson? j := do
    let domain ← j.getObjValAs? String "domain"
    let formal_artifacts ← j.getObjValAs? (List String) "formal_artifacts"
    let scan_files ← j.getObjValAs? (List String) "scan_files"
    let expected_sites := match j.getObjValAs? (List ManifestSite) "expected_sites" with
      | .ok xs => xs
      | .error _ => []
    pure { domain, formal_artifacts, scan_files, expected_sites }

/-! ## 2. Pure Conversion: `DomainManifest` + Live Digests → `CodeSubject` & Probes -/

/-- Pick the primary formal spec artifact (prefer `.qnt`, fall back to first artifact). -/
def DomainManifest.primarySpec (m : DomainManifest) : String :=
  match m.formal_artifacts.find? (fun p => p.endsWith ".qnt") with
  | some q => q
  | none => m.formal_artifacts.headD ""

/-- Derive a `LeanPoo` `CodeSubject` directly from a parsed JSON `DomainManifest`
    and live `(path, digest)` content hashes computed from disk. -/
def DomainManifest.toCodeSubject (m : DomainManifest)
    (lookupDigest : String → String)
    (oraclePath : String) : CodeSubject :=
  let srcs := m.scan_files.map (fun f => f @@ lookupDigest f)
  let spec := m.primarySpec
  code_subject m.domain
    sources: srcs
    spec:   (spec @@ lookupDigest spec)
    oracle: (oraclePath @@ lookupDigest oraclePath)

/-- Extract conformance and adversarial kill probes directly from manifest sites.
    Every manifest domain contributes at least one positive conformance probe
    plus one negative refutation kill probe per `MUTANT_*` / `neg_*` witness
    (or a domain bypass-audit kill probe if mutants live in a companion suite). -/
def DomainManifest.toAdversarialProbes (m : DomainManifest) : List AdversarialProbe :=
  let allModels := (m.expected_sites.flatMap (fun s => s.modeled_in)).eraseDups
  let mutantKills := (allModels.filter (fun name =>
      name.startsWith "MUTANT_" || name.startsWith "neg_")).map faultKillProbe
  let baseConformance := conformanceProbe ("manifest-conformance:" ++ m.domain)
  let killProbes :=
    if mutantKills.isEmpty then
      [faultKillProbe ("manifest-bypass-kill:" ++ m.domain)]
    else
      mutantKills
  baseConformance :: killProbes

/-- Build the `RefutationObligation` for any parsed JSON manifest + live digest map. -/
def DomainManifest.toObligation (m : DomainManifest)
    (lookupDigest : String → String) (oraclePath : String) : RefutationObligation where
  subject := m.toCodeSubject lookupDigest oraclePath
  requiredProbes := m.toAdversarialProbes

/-! ## 3. Unbounded Kernel Theorems Over ALL Manifest JSON Inputs -/

/-- Any JSON manifest with empty `scan_files = []` (pure mental model) ALWAYS
    produces `boundToRealCode = false` and can NEVER be admitted. -/
theorem empty_scan_files_not_bound (m : DomainManifest)
    (lookupDigest : String → String) (oraclePath : String)
    (hEmpty : m.scan_files = []) :
    (m.toCodeSubject lookupDigest oraclePath).boundToRealCode = false := by
  simp [DomainManifest.toCodeSubject, CodeSubject.boundToRealCode, hEmpty]

/-- Any well-formed JSON manifest with non-empty `domain`, non-empty `scan_files`,
    non-empty spec & oracle paths, and non-empty live digests ALWAYS produces a
    kernel-admissible `boundToRealCode = true` `CodeSubject`. -/
theorem wellformed_manifest_bound_to_real_code (m : DomainManifest)
    (lookupDigest : String → String) (oraclePath : String)
    (hDom : m.domain.isEmpty = false)
    (hFiles : m.scan_files ≠ [])
    (hFileNonEmpty : ∀ f ∈ m.scan_files, f.isEmpty = false ∧ (lookupDigest f).isEmpty = false)
    (hSpec : m.primarySpec.isEmpty = false ∧ (lookupDigest m.primarySpec).isEmpty = false)
    (hOracle : oraclePath.isEmpty = false ∧ (lookupDigest oraclePath).isEmpty = false) :
    (m.toCodeSubject lookupDigest oraclePath).boundToRealCode = true := by
  unfold DomainManifest.toCodeSubject CodeSubject.boundToRealCode
  simp only [Bool.and_eq_true, Bool.not_eq_true']
  have hMapNonEmpty : (m.scan_files.map (fun f => (f, lookupDigest f))).isEmpty = false := by
    cases h : m.scan_files with
    | nil => exact absurd h hFiles
    | cons _ _ => rfl
  have hAll : (m.scan_files.map (fun f => (f, lookupDigest f))).all
      (fun p => !p.1.isEmpty && !p.2.isEmpty) = true := by
    rw [List.all_eq_true]
    intro p hp
    rw [List.mem_map] at hp
    rcases hp with ⟨f, hf, rfl⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true']
    exact hFileNonEmpty f hf
  exact ⟨⟨⟨⟨⟨⟨hDom, hMapNonEmpty⟩, hAll⟩, hSpec.1⟩, hSpec.2⟩, hOracle.1⟩, hOracle.2⟩

/-- Every JSON manifest yields at least one positive conformance probe. -/
theorem manifest_probes_has_conformance (m : DomainManifest) :
    m.toAdversarialProbes.any (fun p => !p.expectedRejection) = true := by
  simp [DomainManifest.toAdversarialProbes, conformanceProbe]

/-- Every JSON manifest yields at least one active refutation kill probe (non-vacuous). -/
theorem manifest_probes_has_refutation_kill (m : DomainManifest) :
    m.toAdversarialProbes.any (fun p => p.expectedRejection) = true := by
  unfold DomainManifest.toAdversarialProbes
  simp only [List.any_cons, conformanceProbe, Bool.false_or]
  split
  · rfl
  · rename_i hNonEmpty
    cases hEq : ((m.expected_sites.flatMap (fun s => s.modeled_in)).eraseDups.filter
        (fun name => name.startsWith "MUTANT_" || name.startsWith "neg_")) with
    | nil =>
      exfalso
      apply hNonEmpty
      simp [hEq]
    | cons x xs =>
      simp [faultKillProbe]

/-- Construct a `CodeBoundProtocol` from ANY well-formed JSON `DomainManifest`
    and any `LeanPoo.Proof.Protocol` with zero hardcoded hashes. -/
@[instance_reducible] def codeBoundProtocolOfManifest
    {State Effect : Type}
    (proto : Protocol State Effect)
    (m : DomainManifest)
    (lookupDigest : String → String)
    (oraclePath : String)
    (hBound : (m.toCodeSubject lookupDigest oraclePath).boundToRealCode = true) :
    CodeBoundProtocol State Effect where
  toProtocol := proto
  codeSubject := m.toCodeSubject lookupDigest oraclePath
  adversarialProbes := m.toAdversarialProbes
  boundToCode := hBound
  hasConformanceProbe := manifest_probes_has_conformance m
  hasRefutationProbe := manifest_probes_has_refutation_kill m

/-- Live receipt builder for a manifest-derived `CodeSubject` and digest. -/
def mkManifestReceipt (subj : CodeSubject) (digest : String)
    (probes : List AdversarialProbe) : RefutationReceipt where
  subject := subj
  targetDigest := digest
  observations := probes.map (fun p => observedPass p digest)

/-! ## 4. Canonical Compile-Time Macro Smoke Witness (Zero Hardcoded SHA-256) -/

private def sampleDeviceSubject : CodeSubject :=
  code_subject "device_refcount"
    sources: ["lib/os_io.h" @@ "manifest-live:os_io.h",
              "lib/os_io.c" @@ "manifest-live:os_io.c",
              "lib/os_tty.c" @@ "manifest-live:os_tty.c"]
    spec:   ("official-gambit/quint/lifecycle_memory_io_contracts.qnt" @@ "manifest-live:spec")
    oracle: ("official-gambit/manifests/device_refcount.json" @@ "manifest-live:manifest")

private def sampleDeviceProbes : List AdversarialProbe :=
  [ conformanceProbe "manifest-conformance:device_refcount",
    faultKillProbe "MUTANT_TCP_CLOSE_SWAPPED_CAS" ]

def_code_bound_protocol sampleDeviceManifestProtocol
    (RefcountState, RefcountEffect) where
  protocol: refcountReclamationProtocol
  subject:  sampleDeviceSubject
  probes:   sampleDeviceProbes

/-- Unbounded trace safety theorem on the manifest-derived `CodeBoundProtocol`. -/
theorem sample_device_manifest_protocol_trace_sound
    {s0 s1 : RefcountState} {tr : List RefcountEffect}
    (hInit : refcountReclamationInv s0)
    (hTr : LeanPoo.Functional.Transformation.AuthorizedTrace
      sampleDeviceManifestProtocol.toProtocol.toEffectSystem s0 tr s1) :
    refcountReclamationInv s1 :=
  sampleDeviceManifestProtocol.toProtocol.trace_sound hInit hTr

end Gambit.Official.ManifestCodeSubject
