import LeanPoo.Business.TieredDispatch
import LeanPoo.Challenge.Hyperproperty
import LeanPoo.Challenge.Replay
import LeanPoo.Challenge.JsonHyperReplay
import LeanPoo.Quint.Spec
import LeanPoo.Quint.Emit

/-!
  # Stage-0 CAS 2-Safety Non-Interference, Compiler-Host Tier Isolation &
  # Native-vs-C Differential Witness Replay Audit

  Adopts `LeanPoo` `Hyperproperty`, `Replay`, `JsonHyperReplay`, and
  `TieredDispatch`:
  1. **2-Safety Build Non-Interference (`Stage0KeyState`)**: models Gerbil
     Stage-0 `for-syntax-rt` action-key digestion across `(scmDigest, o1Digest,
     o1Ready, isFfi)`. Proves universally that the fixed pure-Scheme policy
     (`stage0KeyFixed`) satisfies 2-safety non-interference across ALL async
     `~0.o1` arrival timings and ALL C-vs-native backend encodings, while
     preserving fail-closed FFI sensitivity, and constructively refutes the
     pre-fix `o1Ready`-first bug (`stage0KeyPreFixBug`) inside the Lean 4 kernel
     via `Hyperproperty.verifyBreakage_disproves_nonInterference`.
  2. **Compiler-Host Tier Isolation (`compilerHostIsolationDispatch`)**: models
     Gerbil `core_compile` keeping `stage0`/`stage1`/`stage1-bach` compiler core
     on the optimizing C host tier even when ambient `GAMBIT_NATIVE_OBJ=1`
     activates single-pass native `.o1`/`.o` emission for `stdlib`, `tools`,
     and downstream packages. Emits a single-source Quint artifact + MOP
     red-team mutants verified live via Zero-CLI Rust `quint_evaluator` FFI.
  3. **3-Valued Differential Witness Replay (`NativeReplayCase`)**: instantiates
     `LeanPoo.Challenge.Replay` over Gambit native-vs-C execution results,
     proving both divergence refutation and anti-vacuity abstention below
     `minHeldOut`.

  Zero hardcoded host source snippets or frozen benchmark numbers (`0 sorryAx`,
  `0 native_decide`, `0 Lean.ofReduceBool`).
-/

namespace Gambit.GenerationalGc.GcNonInterferenceAndReplayChallenge

open Lean (Json)
open LeanPoo.Business
open LeanPoo.Challenge
open LeanPoo.Challenge.Hyperproperty
open LeanPoo.Challenge.Replay
open LeanPoo.Quint

set_option genSizeOf false
set_option genInjectivity false

/-! ## 1. Stage-0 `for-syntax-rt` 2-Safety Non-Interference -/

/-- Parametric Stage-0 `for-syntax-rt` dependency state capturing the canonical
synchronous `~0.scm` digest, asynchronous/backend-specific `~0.o1` digest,
async arrival flag `o1Ready`, and C-FFI classification `isFfi`. -/
structure Stage0KeyState where
  scmDigest : Nat
  o1Digest : Nat
  o1Ready : Bool
  isFfi : Bool
  deriving DecidableEq, Repr

/-- Low-equivalence for pure-Scheme `for-syntax` dependencies: identical
alpha-canonical `~0.scm` digest and both non-FFI (while high/secret async
`o1Ready` timing and C-vs-native `o1Digest` bytes may vary arbitrarily). -/
def pureSchemeLowEquiv (s₁ s₂ : Stage0KeyState) : Bool :=
  !s₁.isFfi && !s₂.isFfi && (s₁.scmDigest == s₂.scmDigest)

/-- Fixed Stage-0 `for-syntax-rt` key extractor (`projection.ss`): pure-Scheme
dependencies hash alpha-canonical `~0.scm` first; FFI dependencies hash `~0.o1`
when present so external C header edits fail closed. -/
def stage0KeyFixed (s : Stage0KeyState) : Nat :=
  if s.isFfi && s.o1Ready then s.o1Digest else s.scmDigest

/-- Pre-fix buggy Stage-0 `for-syntax-rt` key extractor (`projection.ss`
checking `o1-p` before `scm-p`): leaks async `~0.o1` completion timing and
backend encoding into pure-Scheme Stage-0 keys. -/
def stage0KeyPreFixBug (s : Stage0KeyState) : Nat :=
  if s.o1Ready then s.o1Digest else s.scmDigest

/-- **Universal 2-Safety Non-Interference of Fixed `projection.ss`**: for ANY
two pure-Scheme dependency states with the same canonical `~0.scm` digest,
varying async `~0.o1` arrival or C-vs-native backend bytes NEVER perturbs
`stage0KeyFixed`. -/
theorem stage0KeyFixed_nonInterference_pureScheme
    (s₁ s₂ : Stage0KeyState)
    (hLow : pureSchemeLowEquiv s₁ s₂ = true) :
    (stage0KeyFixed s₁ == stage0KeyFixed s₂) = true := by
  unfold pureSchemeLowEquiv at hLow
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hLow
  rcases hLow with ⟨⟨hF1, hF2⟩, hScm⟩
  unfold stage0KeyFixed
  simp [hF1, hF2, hScm]

/-- **Universal FFI Fail-Closed Sensitivity**: for FFI `for-syntax` dependencies
whose `~0.o1` is present, distinct compiled binary digests ALWAYS produce
distinct Stage-0 keys (external C header changes can never collide). -/
theorem stage0KeyFixed_ffi_sensitive
    (s₁ s₂ : Stage0KeyState)
    (hFfi₁ : s₁.isFfi = true) (hFfi₂ : s₂.isFfi = true)
    (hReady₁ : s₁.o1Ready = true) (hReady₂ : s₂.o1Ready = true)
    (hDiff : s₁.o1Digest ≠ s₂.o1Digest) :
    stage0KeyFixed s₁ ≠ stage0KeyFixed s₂ := by
  unfold stage0KeyFixed
  simp [hFfi₁, hFfi₂, hReady₁, hReady₂, hDiff]

/-- **Constructive 2-Safety Refutation of Pre-Fix `projection.ss`**: async
arrival of `~0.o1` (`o1Ready = false` vs `true`) with distinct `o1Digest ≠
scmDigest` disproves non-interference inside the Lean 4 kernel via
`Hyperproperty.verifyBreakage_disproves_nonInterference`. -/
theorem stage0KeyPreFixBug_violates_nonInterference
    (scmD o1D : Nat) (hNe : scmD ≠ o1D) :
    ¬ (∀ s₁ s₂, pureSchemeLowEquiv s₁ s₂ = true →
        (stage0KeyPreFixBug s₁ == stage0KeyPreFixBug s₂) = true) := by
  let w : NonInterferenceWitness Stage0KeyState Nat :=
    { leftState := { scmDigest := scmD, o1Digest := o1D, o1Ready := false, isFfi := false }
      rightState := { scmDigest := scmD, o1Digest := o1D, o1Ready := true, isFfi := false }
      leftObs := scmD
      rightObs := o1D }
  apply verifyBreakage_disproves_nonInterference
    pureSchemeLowEquiv id stage0KeyPreFixBug (fun a b => a == b) w
  unfold verifyBreakage pureSchemeLowEquiv stage0KeyPreFixBug
  simp [w, hNe]

/-! ## 2. Compiler-Host vs Target-Codegen Tier Isolation (Scheme-MOP) -/

/-- Prioritized tier dispatch enforcing compiler-host isolation (`src/build.sh`
`core_compile`): Gerbil's own long-lived compiler core (`stage0`, `stage1`,
`bach`) ALWAYS routes to the optimizing C host tier even when ambient
`GAMBIT_NATIVE_OBJ=1` is set, while `stdlib`, `tools`, and downstream packages
route to single-pass native `.o1`/`.o` emission. -/
def compilerHostIsolationDispatch : TieredDispatchPolicy :=
  { name := "gc_host_tier_isolation_contracts"
    tiers :=
      [ { name := "host_optimizing_c"
          preferred := true
          cost := 10
          requiredAttrs := [("role", "compiler_core")]
          forbiddenAttrs := [("optInCoreNative", "1")] },
        { name := "target_native_dyn"
          preferred := true
          cost := 15
          requiredAttrs := [("role", "target_module"), ("nativeObj", "1"), ("ccMatches", "true")]
          forbiddenAttrs := [("ffi", "true")] },
        { name := "target_c_pch"
          preferred := true
          cost := 45
          requiredAttrs := [("role", "target_module"), ("ccMatches", "true")]
          forbiddenAttrs := [("ffi", "true")] } ]
    fallbackTier := "unoptimized_fallback"
    fallbackCost := 100
    profiles :=
      [ { name := "stage1_core_ambient_native"
          track := "host"
          attrs := [("role", "compiler_core"), ("nativeObj", "1"), ("ccMatches", "true")]
          expectPreferred := true },
        { name := "stdlib_target_native"
          track := "target"
          attrs := [("role", "target_module"), ("nativeObj", "1"), ("ccMatches", "true")]
          expectPreferred := true },
        { name := "downstream_target_native"
          track := "target"
          attrs := [("role", "target_module"), ("nativeObj", "1"), ("ccMatches", "true")]
          expectPreferred := true },
        { name := "stdlib_target_c_pch"
          track := "target"
          attrs := [("role", "target_module"), ("nativeObj", "0"), ("ccMatches", "true")]
          expectPreferred := true },
        { name := "stdlib_ffi_target"
          track := "target"
          attrs := [("role", "target_module"), ("nativeObj", "1"), ("ccMatches", "true"), ("ffi", "true")]
          expectPreferred := false } ]
    costOrderConstraints := [("stage1_core_ambient_native", "stdlib_target_native")] }

def compilerHostIsolationQntSpec : QntSpec :=
  compilerHostIsolationDispatch.toQntSpec

def compilerHostIsolationMutants : List QntSpec :=
  compilerHostIsolationDispatch.deriveRedTeamMutants

/-- Single-source Quint artifact emitted directly from
`compilerHostIsolationDispatch` with automatically derived MOP red-team
mutants verified via Zero-CLI Rust `quint_evaluator` FFI. -/
def gcHostTierIsolationQntArtifact : QntArtifact :=
  { relPath := "generational-gc/gc-business-logic/quint/gc_host_tier_isolation_contracts.qnt"
    header := "// Auto-generated via LeanPoo.Business.TieredDispatch (Compiler-Host vs Target Tier Isolation)"
    positive := compilerHostIsolationQntSpec
    mutants := compilerHostIsolationMutants }

theorem compilerHostIsolation_mop_refinement (p : DispatchProfile) :
    compilerHostIsolationDispatch.evalMop p =
      compilerHostIsolationDispatch.tiers.find? (·.admits p) :=
  compilerHostIsolationDispatch.evalMop_eq_find? p

theorem compilerHostIsolation_zero_shadowed :
    compilerHostIsolationDispatch.shadowedProfiles = [] := rfl

theorem compilerHostIsolation_zero_cost_violations :
    compilerHostIsolationDispatch.costViolations = [] := rfl

/-- Dropping `host_optimizing_c` (pre-fix `core_compile` inheriting ambient
`GAMBIT_NATIVE_OBJ=1` into `stage1`/`bach`) constructively shadows the compiler
core onto fallback/unoptimized execution. -/
theorem compilerHostIsolation_ambient_leak_refuted :
    !(TieredDispatchPolicy.stack [TieredDispatchPolicy.dropTier "host_optimizing_c"]
        compilerHostIsolationDispatch).shadowedProfiles.isEmpty = true := rfl

/-! ## 3. Native-vs-C Differential Witness Replay Guarantees -/

/-- Any single diverging native-vs-C execution observation constructively
refutes native-backend refinement under `LeanPoo.Challenge.Replay`. -/
theorem nativeVsCReplay_refutes_any_divergence
    (label : String) (minHeldOut : Nat)
    (entries : List JsonReplayEntry) (e : JsonReplayEntry)
    (hMem : e ∈ entries) (hValid : e.valid = true) (hNe : e.hostOut ≠ e.expectedOut) :
    (replayProbeOfEntries label minHeldOut entries).verdict = .refuted :=
  replayProbeOfEntries_refutes_mismatch label minHeldOut entries e hMem hValid hNe

/-- An unexercised differential replay suite ALWAYS abstains (never passes
vacuously as `.evidenceSupported`). -/
theorem nativeVsCReplay_empty_abstains (label : String) (minHeldOut : Nat) :
    (replayProbeOfEntries label minHeldOut []).verdict = .abstain :=
  replayProbeOfEntries_empty_abstains label minHeldOut

end Gambit.GenerationalGc.GcNonInterferenceAndReplayChallenge
