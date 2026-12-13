import PooContracts

/-! # Chain Seal & Derivation Receipt Laws (Zero-Mirror Lean 4 + LeanPoo)

Unbounded parametric laws for arbitrary-length chain sealing (`n : Nat` links)
and derivation receipt environments (`ChainSeal` + `DerivationReceiptEnvironment`):
1. Deferred chunk accounting: `publishedDeferred ≤ deferredCount`, and terminal
   certification requires all deferred chunks published (`publishedDeferred = deferredCount`).
2. Prefix/suffix ordering: `publishedPrefix ≤ chainLen`, suffix certification
   requires `publishedPrefix = chainLen` and zero unresolved deferred chunks.
3. Terminal / capacity-failure exclusivity: a capacity-failed chain cannot certify
   terminal seal, and root retag / release preserves terminal certification invariants.
4. `LeanPoo.Proof.Reuse` registry-patch certificate preservation.

Finite-state interleavings live strictly in `chain_seal_derivation_interleaving.qnt`. -/

namespace Gambit.ModernDesign.ChainSealAndDerivation

open Gambit.PooContracts
open LeanPoo.Functional.Transformation
open LeanPoo.Proof

structure ChainSealState where
  chainLen          : Nat
  reserved          : Bool
  copyInit          : Bool
  deferredCount     : Nat
  publishedDeferred : Nat
  publishedPrefix   : Nat
  suffixCertified   : Bool
  terminalSealed    : Bool
  capacityFailed    : Bool
  rootRetagged      : Bool

def ChainSealInv (s : ChainSealState) : Prop :=
  (s.copyInit = true → s.reserved = true) ∧
  s.publishedDeferred ≤ s.deferredCount ∧
  s.publishedPrefix ≤ s.chainLen ∧
  (s.suffixCertified = true →
    s.copyInit = true ∧ s.publishedPrefix = s.chainLen ∧
    s.publishedDeferred = s.deferredCount ∧ s.capacityFailed = false) ∧
  (s.terminalSealed = true → s.suffixCertified = true ∧ s.capacityFailed = false) ∧
  (s.rootRetagged = true → s.terminalSealed = true)

inductive ChainSealAct where
  | reserve
  | initCopy
  | deferChunk
  | publishDeferred
  | publishPrefix
  | certifySuffix
  | sealTerminal
  | failCapacity
  | retagRoot
  deriving DecidableEq, Repr

def chainSealStep (s : ChainSealState) : ChainSealAct → ChainSealState
  | .reserve => { s with reserved := true }
  | .initCopy => if s.reserved then { s with copyInit := true } else s
  | .deferChunk =>
      if s.copyInit && !s.suffixCertified && !s.capacityFailed then
        { s with deferredCount := s.deferredCount + 1 }
      else s
  | .publishDeferred =>
      if s.publishedDeferred < s.deferredCount && !s.capacityFailed then
        { s with publishedDeferred := s.publishedDeferred + 1 }
      else s
  | .publishPrefix =>
      if s.copyInit && s.publishedPrefix < s.chainLen && !s.capacityFailed then
        { s with publishedPrefix := s.publishedPrefix + 1 }
      else s
  | .certifySuffix =>
      if s.copyInit && s.publishedPrefix = s.chainLen &&
         s.publishedDeferred = s.deferredCount && !s.capacityFailed then
        { s with suffixCertified := true }
      else s
  | .sealTerminal =>
      if s.suffixCertified && !s.capacityFailed then
        { s with terminalSealed := true }
      else s
  | .failCapacity =>
      if !s.suffixCertified && !s.terminalSealed then
        { s with capacityFailed := true }
      else s
  | .retagRoot =>
      if s.terminalSealed then { s with rootRetagged := true } else s

@[instance_reducible]
def chainSealProtocol : SmpProtocol ChainSealState ChainSealAct where
  inv := ChainSealInv
  authorized := fun s a =>
    match a with
    | .reserve => true
    | .initCopy => s.reserved = true
    | .deferChunk => s.copyInit = true ∧ s.suffixCertified = false ∧ s.capacityFailed = false
    | .publishDeferred => s.publishedDeferred < s.deferredCount ∧ s.capacityFailed = false
    | .publishPrefix => s.copyInit = true ∧ s.publishedPrefix < s.chainLen ∧ s.capacityFailed = false
    | .certifySuffix =>
        s.copyInit = true ∧ s.publishedPrefix = s.chainLen ∧
        s.publishedDeferred = s.deferredCount ∧ s.capacityFailed = false
    | .sealTerminal => s.suffixCertified = true ∧ s.capacityFailed = false
    | .failCapacity => s.suffixCertified = false ∧ s.terminalSealed = false
    | .retagRoot => s.terminalSealed = true
  transition s a s' := s' = chainSealStep s a
  step_sound := by
    intro s a s' hInv hG hEq
    subst hEq
    rcases hInv with ⟨hC, hD, hP, hS, hT, hR⟩
    cases a <;> dsimp [chainSealStep, ChainSealInv] at hG ⊢ <;>
      (try rcases hG with ⟨h1, h2⟩) <;> simp_all <;>
      (repeat' apply And.intro) <;> (try intro h) <;> (try simp_all) <;> try omega

theorem chain_seal_arbitrary_length_trace_sound
    (n : Nat) {s1 : ChainSealState} {tr : List ChainSealAct}
    (hTr : AuthorizedTrace chainSealProtocol.toEffectSystem
      { chainLen := n, reserved := false, copyInit := false,
        deferredCount := 0, publishedDeferred := 0, publishedPrefix := 0,
        suffixCertified := false, terminalSealed := false,
        capacityFailed := false, rootRetagged := false } tr s1) :
    ChainSealInv s1 := by
  have hInit : ChainSealInv
      { chainLen := n, reserved := false, copyInit := false,
        deferredCount := 0, publishedDeferred := 0, publishedPrefix := 0,
        suffixCertified := false, terminalSealed := false,
        capacityFailed := false, rootRetagged := false } := by
    simp [ChainSealInv]
  exact chainSealProtocol.trace_sound hInit hTr

theorem chain_seal_retag_implies_full_prefix_and_deferred_drained
    {s0 s1 : ChainSealState} {tr : List ChainSealAct}
    (hInit : ChainSealInv s0)
    (hTr : AuthorizedTrace chainSealProtocol.toEffectSystem s0 tr s1)
    (hRetag : s1.rootRetagged = true) :
    s1.publishedPrefix = s1.chainLen ∧
    s1.publishedDeferred = s1.deferredCount ∧
    s1.capacityFailed = false := by
  have hInv := chainSealProtocol.trace_sound hInit hTr
  rcases hInv with ⟨_, _, _, hS, hT, hR⟩
  have hTerm := hR hRetag
  have ⟨hCert, hNoFail⟩ := hT hTerm
  have ⟨_, hPref, hDef, _⟩ := hS hCert
  exact ⟨hPref, hDef, hNoFail⟩

theorem chain_seal_registry_patch_preserves
    {Key : Type} {Value : Key → Type} [DecidableEq Key]
    (keys : List Key) (invs : ∀ k, Value k → Prop)
    (obj : ProofObject Key Value)
    (hObls : obj.obligations = registryObligations keys invs)
    (hCert : Certificate obj) (kPatch : Key) (nextVal : Value kPatch)
    (hNext : invs kPatch nextVal) :
    Certificate (append obj (Patch.set kPatch nextVal)) :=
  registry_patch_preserves_certificate keys invs obj hObls hCert kPatch nextVal hNext

end Gambit.ModernDesign.ChainSealAndDerivation
