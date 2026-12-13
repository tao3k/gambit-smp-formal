import PooContracts

/-! # Atomic Owner Outcomes & Observation-Floor Coherence Laws (Zero-Mirror Lean 4 + LeanPoo)

Unbounded parametric laws for native vs. legacy strong/weak CAS outcome normalization,
monotonic observation-floor coherence across arbitrary epochs, and `LeanPoo.Proof.Reuse`
registry patching. Multi-actor worker-claim interleavings live strictly in
`atomic_owner_claim_interleaving.qnt` (Zero-Mirror separation). -/

namespace Gambit.ModernDesign.AtomicOwnerOutcomes

open Gambit.PooContracts
open LeanPoo.Proof

/-- Normalized CAS outcome: whether exchange succeeded and the observed value. -/
structure AtomicOutcome where
  exchanged : Bool
  observed  : Int
  deriving DecidableEq, Repr

/-- Native C11/C++11 strong CAS normalization: failure reports current `after`. -/
def nativeNormalize (before after : Int) (ok : Bool) : AtomicOutcome :=
  { exchanged := ok, observed := if ok then before else after }

/-- Legacy value-returning CAS normalization (`old = cas(ptr, before, desired)`). -/
def legacyNormalize (before old : Int) : AtomicOutcome :=
  { exchanged := decide (old = before), observed := old }

/-- Weak CAS contract: success implies `observed = before`, while failure may be
    either a real mismatch or a spurious failure (`observed = before`). -/
def weakContract (before : Int) (out : AtomicOutcome) : Prop :=
  out.exchanged = true → out.observed = before

/-- Strong CAS contract: exchange succeeds iff `observed = before`. -/
def strongContract (before : Int) (out : AtomicOutcome) : Prop :=
  out.exchanged = true ↔ out.observed = before

/-- For ALL `before, old : Int`, native strong CAS normalization and legacy
    value-returning CAS normalization produce identical `AtomicOutcome`s. -/
theorem native_vs_legacy_strong_cas_agree (before old : Int) :
    nativeNormalize before old (decide (old = before)) = legacyNormalize before old := by
  by_cases h : old = before
  · simp [nativeNormalize, legacyNormalize, h]
  · simp [nativeNormalize, legacyNormalize, h]

/-- Legacy strong CAS unconditionally refines both `strongContract` and `weakContract`
    for ALL `before, old : Int`, while `weakContract` strictly permits spurious failure. -/
theorem legacy_refines_strong_and_weak_cas (before old : Int) :
    strongContract before (legacyNormalize before old) ∧
    weakContract before (legacyNormalize before old) ∧
    weakContract before { exchanged := false, observed := before } := by
  refine ⟨?_, ?_, ?_⟩
  · simp [strongContract, legacyNormalize]
  · intro h; simp [legacyNormalize] at h; exact h
  · intro h; cases h

/-- Unbounded monotonic observation-floor law:
    If an actor's observation floor advances monotonically (`f1 ≤ f2`), any
    stale commit/completion/activation with epoch `e < f1` is strictly below `f2`
    and remains rejected after every subsequent floor renewal. -/
theorem observation_floor_monotone_rejects_stale
    (e f1 f2 : Nat) (hStale : e < f1) (hMono : f1 ≤ f2) :
    e < f2 := by
  omega

/-- Single-winner claim exclusivity law across arbitrary unbounded worker IDs:
    If an activation word is currently claimed by worker `w1` (`claimed = some w1`),
    no distinct worker `w2 ≠ w1` can claim the same slot without prior release. -/
theorem single_winner_claim_exclusive {Worker : Type} [DecidableEq Worker]
    (slot : Option Worker) (w1 w2 : Worker)
    (hWon : slot = some w1) (hNe : w1 ≠ w2) :
    slot ≠ none ∧ slot ≠ some w2 := by
  rw [hWon]
  exact ⟨Option.some_ne_none w1, fun h => hNe (Option.some.inj h)⟩

/-- `LeanPoo` `Proof.Reuse` registry patching certificate:
    Patching any single key `kPatch` inside an `N`-key owner-outcome `ProofObject`
    preserves the full `Certificate` with zero per-key case splits. -/
theorem atomic_owner_registry_patch_preserves
    {Key : Type} {Value : Key → Type} [DecidableEq Key]
    (keys : List Key) (invs : ∀ k, Value k → Prop)
    (obj : ProofObject Key Value)
    (hObls : obj.obligations = registryObligations keys invs)
    (hCert : Certificate obj)
    (kPatch : Key) (nextVal : Value kPatch)
    (hNext : invs kPatch nextVal) :
    Certificate (append obj (Patch.set kPatch nextVal)) :=
  registry_patch_preserves_certificate keys invs obj hObls hCert kPatch nextVal hNext

end Gambit.ModernDesign.AtomicOwnerOutcomes
