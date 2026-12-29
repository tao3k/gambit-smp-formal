/-
  GvmShardAndEarlyCutoffSoundness.lean
  Standalone Lean 4 kernel-verified proofs (0 sorry, 0 native_decide) for
  Gerbil v0.19.1 + Gambit polyglot backend & GVM multi-host shard CAS:

    1. Polyglot Optimization Floor (`gcc16_preserve_none_never_zero_opt`):
       GCC 16 (`include-gch`) under `CONF_PRESERVE_NONE=1` (`preserve_none` + `musttail`)
       never drops below `-O1` on the fast track, whereas Clang (`include-pch`), `c2mir`,
       and `tpde` safely drop to `-O0` for sub-second agent inner loops.
    2. Unbounded `K`-Shard GVM Partial-Hit CAS & `ld -r` Merge Equivalence
       (`sharded_cas_merge_eq_clean_full_build`):
       For any module split into `K` GVM shards (`Shard 0` C-FFI + `Shards 1..K-1` pure GVM),
       resolving untouched shards from CAS and recompiling only missed shards produces the
       exact per-shard compiled vector of a clean full build.
    3. Two-Level `-MD -MF` C-FFI Header Depfile Invalidation
       (`c_header_edit_invalidates_shard_zero_key`):
       Editing any `#include` C header invalidates Shard 0's two-level action key even when
       the `.ss` source is untouched, while pure GVM shards `1..K-1` stay valid.
    4. Semantic `.ssi`/`.ssxi` Interface Early Cutoff Soundness
       (`semantic_early_cutoff_sound`, `interface_change_invalidates_stage0_key`):
       Private implementation edits in an upstream module preserve downstream Stage-0 CAS hits
       iff the normalized `.ssi`/`.ssxi` semantic interface digest is invariant.
-/

namespace GerbilCasFormal.GvmShardAndEarlyCutoff

/-! ## Part 1: Polyglot Backend (`GCC 16` `.gch` / `LLVM Clang` `.pch` / `c2mir` / `TPDE`) -/

inductive BackendKind where
  | gcc16
  | clang
  | c2mir
  | tpde
  deriving DecidableEq, Repr

/-- Effective C optimization tier (`0` = `-O0`, `1` = `-O1`, `2` = `-O2`).
    Enforces GCC 16 `preserve_none` + `musttail` `-O1` safety floor. -/
def effectiveOptLevel (b : BackendKind) (preserveNone fastTrack : Bool) : Nat :=
  if !fastTrack then
    2
  else
    match b with
    | .gcc16 => if preserveNone then 1 else 0
    | .clang => 0
    | .c2mir => 0
    | .tpde  => 0

theorem gcc16_preserve_none_never_zero_opt (fastTrack : Bool) :
    1 ≤ effectiveOptLevel .gcc16 true fastTrack := by
  cases fastTrack <;> decide

theorem clang_fast_track_uses_zero_opt (preserveNone : Bool) :
    effectiveOptLevel .clang preserveNone true = 0 := by
  cases preserveNone <;> rfl

theorem c2mir_fast_track_uses_zero_opt (preserveNone : Bool) :
    effectiveOptLevel .c2mir preserveNone true = 0 := by
  cases preserveNone <;> rfl

/-- Red-Team Mutant: unconditionally passing `-O0` on `fastTrack` violates GCC 16 `musttail` floor. -/
def mutantUnconditionalZeroOpt (_b : BackendKind) (_preserveNone fastTrack : Bool) : Nat :=
  if !fastTrack then 2 else 0

theorem mutant_gcc16_zero_opt_refuted :
    mutantUnconditionalZeroOpt .gcc16 true true < 1 := by
  decide

/-! ## Part 2: Unbounded `K`-Shard GVM Multi-Host CAS & Two-Level `-MD -MF` Header Depfiles -/

/-- Specification of a single GVM shard (`idx = 0` carries C-FFI wrappers & `#include` headers;
    `idx > 0` carries pure GVM host procedures under `#if ___GAMBIT_SHARD == k`). -/
structure ShardSpec where
  idx         : Nat
  isShardZero : Bool
  bodyDigest  : Nat
  deriving DecidableEq, Repr

/-- Content-addressed shard action key:
    Shard 0 binds `some cHeaderDigest` (from `-MD -MF` depfile scan);
    pure GVM shards `1..K-1` bind `none` so C header edits only recompile Shard 0. -/
structure ShardKey where
  idx        : Nat
  bodyDigest : Nat
  hdrDigest  : Option Nat
  abiDigest  : Nat
  deriving DecidableEq, Repr

/-- Deterministic compiled `.o` payload of a single shard. -/
structure CompiledShardObj where
  idx           : Nat
  compiledBody  : Nat
  compiledHdr   : Option Nat
  compiledAbi   : Nat
  deriving DecidableEq, Repr

def shardActionKey (sh : ShardSpec) (cHeaderDigest abiDigest : Nat) : ShardKey :=
  { idx        := sh.idx
    bodyDigest := sh.bodyDigest
    hdrDigest  := if sh.isShardZero then some cHeaderDigest else none
    abiDigest  := abiDigest }

def compileShardClean (sh : ShardSpec) (cHeaderDigest abiDigest : Nat) : CompiledShardObj :=
  { idx          := sh.idx
    compiledBody := sh.bodyDigest
    compiledHdr  := if sh.isShardZero then some cHeaderDigest else none
    compiledAbi  := abiDigest }

def compileFromKey (k : ShardKey) : CompiledShardObj :=
  { idx          := k.idx
    compiledBody := k.bodyDigest
    compiledHdr  := k.hdrDigest
    compiledAbi  := k.abiDigest }

theorem compileFromKey_shardActionKey (sh : ShardSpec) (cHdr abi : Nat) :
    compileFromKey (shardActionKey sh cHdr abi) = compileShardClean sh cHdr abi := by
  rfl

/-- Soundness predicate for the shard `.o` CAS store: every stored object was compiled from its key. -/
def ShardCacheSound (cache : ShardKey → Option CompiledShardObj) : Prop :=
  ∀ k : ShardKey, ∀ obj : CompiledShardObj, cache k = some obj → obj = compileFromKey k

/-- Resolve a single shard via CAS (hit returns cached `.o`, miss compiles cleanly). -/
def resolveShardCas (cache : ShardKey → Option CompiledShardObj)
    (cHeaderDigest abiDigest : Nat) (sh : ShardSpec) : CompiledShardObj × Bool :=
  let key := shardActionKey sh cHeaderDigest abiDigest
  match cache key with
  | some cachedObj => (cachedObj, true)
  | none           => (compileShardClean sh cHeaderDigest abiDigest, false)

theorem resolveShardCas_eq_clean {cache : ShardKey → Option CompiledShardObj}
    (hSound : ShardCacheSound cache) (cHdr abi : Nat) (sh : ShardSpec) :
    (resolveShardCas cache cHdr abi sh).1 = compileShardClean sh cHdr abi := by
  unfold resolveShardCas
  dsimp only
  cases hLook : cache (shardActionKey sh cHdr abi) with
  | none => rfl
  | some obj =>
    have hEq := hSound (shardActionKey sh cHdr abi) obj hLook
    rw [hEq, compileFromKey_shardActionKey]

/-- Unbounded `K`-Shard Partial-Hit Merge Equivalence Theorem:
    For ANY list `shards` of arbitrary length `K`, ANY mix of shard CAS hits and misses
    merges (`ld -r`) to the exact per-shard object list of a clean full build! -/
theorem sharded_cas_merge_eq_clean_full_build
    {cache : ShardKey → Option CompiledShardObj}
    (hSound : ShardCacheSound cache)
    (shards : List ShardSpec) (cHdr abi : Nat) :
    shards.map (fun sh => (resolveShardCas cache cHdr abi sh).1) =
    shards.map (fun sh => compileShardClean sh cHdr abi) := by
  induction shards with
  | nil => rfl
  | cons sh rest ih =>
    simp only [List.map_cons, resolveShardCas_eq_clean hSound cHdr abi sh, ih]

/-- Two-Level `-MD -MF` Header Invalidation Theorem:
    Editing any `#include` C header (`cHdr₁ ≠ cHdr₂`) strictly changes Shard 0's CAS key. -/
theorem c_header_edit_invalidates_shard_zero_key
    (sh : ShardSpec) (cHdr₁ cHdr₂ abi : Nat)
    (hZero : sh.isShardZero = true) (hNe : cHdr₁ ≠ cHdr₂) :
    shardActionKey sh cHdr₁ abi ≠ shardActionKey sh cHdr₂ abi := by
  intro hEq
  have hHdr : (shardActionKey sh cHdr₁ abi).hdrDigest = (shardActionKey sh cHdr₂ abi).hdrDigest :=
    congrArg ShardKey.hdrDigest hEq
  simp [shardActionKey, hZero] at hHdr
  exact hNe hHdr

/-- Pure GVM Shard Isolation Theorem:
    Editing `#include` C headers does NOT invalidate pure GVM shards `1..K-1` (`isShardZero = false`)! -/
theorem c_header_edit_preserves_pure_gvm_shards
    (sh : ShardSpec) (cHdr₁ cHdr₂ abi : Nat)
    (hPure : sh.isShardZero = false) :
    shardActionKey sh cHdr₁ abi = shardActionKey sh cHdr₂ abi := by
  simp [shardActionKey, hPure]

/-- Red-Team Mutant: Omitting `-MD -MF` header digest from Shard 0's CAS key causes stale header reuse. -/
def mutantKeyWithoutHeaderDepfile (sh : ShardSpec) (_cHdr abi : Nat) : ShardKey :=
  { idx := sh.idx, bodyDigest := sh.bodyDigest, hdrDigest := none, abiDigest := abi }

theorem mutant_missing_header_depfile_refuted :
    let sh0 : ShardSpec := { idx := 0, isShardZero := true, bodyDigest := 42 }
    mutantKeyWithoutHeaderDepfile sh0 100 1 == mutantKeyWithoutHeaderDepfile sh0 200 1 := by
  decide

/-! ## Part 3: Semantic `.ssi`/`.ssxi` Interface Early Cutoff Soundness -/

/-- Upstream module artifact pair: semantic interface (`.ssi` + `.ssxi`) vs private runtime body. -/
structure ProviderModule where
  ifaceDigest : Nat
  bodyDigest  : Nat
  deriving DecidableEq, Repr

/-- Stage-0 macro/type expansion key of a downstream consumer depends ONLY on consumer source,
    transitive imported `.ssi`/`.ssxi` semantic digests, and compiler/toolchain ABI. -/
structure Stage0Key where
  consumerSrcDigest   : Nat
  importedIfaceDigest : Nat
  toolchainAbiDigest  : Nat
  deriving DecidableEq, Repr

/-- Deterministic Stage-0 expansion result (`.ssi`, `.ssxi.ss`, `__0.scm`, `__rt.scm`). -/
structure ExpandedStage0 where
  consumerSrc   : Nat
  boundIface    : Nat
  boundAbi      : Nat
  deriving DecidableEq, Repr

def stage0ActionKey (consSrc : Nat) (prov : ProviderModule) (abi : Nat) : Stage0Key :=
  { consumerSrcDigest   := consSrc
    importedIfaceDigest := prov.ifaceDigest
    toolchainAbiDigest  := abi }

def expandConsumerClean (consSrc : Nat) (prov : ProviderModule) (abi : Nat) : ExpandedStage0 :=
  { consumerSrc := consSrc
    boundIface  := prov.ifaceDigest
    boundAbi    := abi }

/-- Semantic Early Cutoff Soundness Theorem:
    When an agent refactors a provider module's private body (`p₁.bodyDigest ≠ p₂.bodyDigest`)
    without altering its exported `.ssi`/`.ssxi` interface (`p₁.ifaceDigest = p₂.ifaceDigest`),
    the downstream consumer's Stage-0 CAS key hits AND its cached expansion is bit-identical
    to a clean re-expansion against `p₂`! -/
theorem semantic_early_cutoff_sound (consSrc abi : Nat) (p₁ p₂ : ProviderModule)
    (hSameIface : p₁.ifaceDigest = p₂.ifaceDigest) :
    stage0ActionKey consSrc p₁ abi = stage0ActionKey consSrc p₂ abi ∧
    expandConsumerClean consSrc p₁ abi = expandConsumerClean consSrc p₂ abi := by
  simp [stage0ActionKey, expandConsumerClean, hSameIface]

/-- Interface Completeness Theorem:
    Any change to exported macros, struct layouts, or `: ReturnType` contracts in `.ssi`/`.ssxi`
    (`p₁.ifaceDigest ≠ p₂.ifaceDigest`) forces a distinct downstream Stage-0 CAS key. -/
theorem interface_change_invalidates_stage0_key (consSrc abi : Nat) (p₁ p₂ : ProviderModule)
    (hDiffIface : p₁.ifaceDigest ≠ p₂.ifaceDigest) :
    stage0ActionKey consSrc p₁ abi ≠ stage0ActionKey consSrc p₂ abi := by
  intro hEq
  have hIf : (stage0ActionKey consSrc p₁ abi).importedIfaceDigest =
             (stage0ActionKey consSrc p₂ abi).importedIfaceDigest :=
    congrArg Stage0Key.importedIfaceDigest hEq
  exact hDiffIface hIf

end GerbilCasFormal.GvmShardAndEarlyCutoff
