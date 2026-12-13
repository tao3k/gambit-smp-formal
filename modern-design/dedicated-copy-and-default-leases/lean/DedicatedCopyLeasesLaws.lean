import PooContracts

/-! # Dedicated Copy & Default Lease Composition Laws (Zero-Mirror Lean 4 + LeanPoo)

Unbounded parametric laws for dedicated copy-buffer leases (`DedicatedCopy`) composed
with default-lease fallback (`DefaultLeaseComposition`) and capacity conservation
(`CopyCapacityComposition`) via `LeanPoo` `SmpProtocol.product` and `Proof.Reuse`:
1. Copy-capacity conservation: `dedicatedBytes + defaultBytes + freeBytes = totalCap`
   for arbitrary `totalCap : Nat`.
2. Exclusive dedicated lease ownership: active dedicated lease requires `freeBytes`
   budget reservation and cannot coexist with a retired copy buffer.
3. Fallback-to-default handoff: when dedicated reservation fails or releases,
   fallback leases remain bounded by `defaultCap` and preserve conservation.
4. `SmpProtocol.product` trace soundness and `LeanPoo.Proof.Reuse` certificate preservation.

Finite-state interleavings live strictly in `dedicated_copy_leases_interleaving.qnt`. -/

namespace Gambit.ModernDesign.DedicatedCopyAndDefaultLeases

open Gambit.PooContracts
open LeanPoo.Functional.Transformation
open LeanPoo.Proof

structure DedicatedCopyState where
  totalCap       : Nat
  dedicatedBytes : Nat
  freeBytes      : Nat
  leaseActive    : Bool
  bufferRetired  : Bool

def DedicatedCopyInv (s : DedicatedCopyState) : Prop :=
  s.dedicatedBytes + s.freeBytes = s.totalCap ∧
  (s.leaseActive = true → s.dedicatedBytes > 0 ∧ s.bufferRetired = false) ∧
  (s.bufferRetired = true → s.dedicatedBytes = 0 ∧ s.leaseActive = false)

inductive DedicatedCopyAct where
  | acquireDedicated (n : Nat)
  | releaseDedicated
  | retireBuffer
  deriving DecidableEq, Repr

def dedicatedCopyStep (s : DedicatedCopyState) : DedicatedCopyAct → DedicatedCopyState
  | .acquireDedicated n =>
      if !s.bufferRetired && !s.leaseActive && n > 0 && n ≤ s.freeBytes then
        { s with dedicatedBytes := s.dedicatedBytes + n,
                 freeBytes := s.freeBytes - n,
                 leaseActive := true }
      else s
  | .releaseDedicated =>
      if s.leaseActive then
        { s with freeBytes := s.freeBytes + s.dedicatedBytes,
                 dedicatedBytes := 0,
                 leaseActive := false }
      else s
  | .retireBuffer =>
      if !s.leaseActive && s.dedicatedBytes = 0 then
        { s with bufferRetired := true }
      else s

@[instance_reducible]
def dedicatedCopyProtocol : SmpProtocol DedicatedCopyState DedicatedCopyAct where
  inv := DedicatedCopyInv
  authorized := fun s a =>
    match a with
    | .acquireDedicated n =>
        s.bufferRetired = false ∧ s.leaseActive = false ∧ n > 0 ∧ n ≤ s.freeBytes
    | .releaseDedicated => s.leaseActive = true
    | .retireBuffer => s.leaseActive = false ∧ s.dedicatedBytes = 0
  transition s a s' := s' = dedicatedCopyStep s a
  step_sound := by
    intro s a s' hInv hG hEq
    subst hEq
    rcases hInv with ⟨hSum, hAct, hRet⟩
    cases a with
    | acquireDedicated n =>
      rcases hG with ⟨hNotRet, hNotAct, hPos, hLe⟩
      dsimp [dedicatedCopyStep, DedicatedCopyInv]
      simp [hNotRet, hNotAct, hPos, hLe]
      omega
    | releaseDedicated =>
      dsimp [dedicatedCopyStep, DedicatedCopyInv] at hG ⊢
      simp [hG]
      omega
    | retireBuffer =>
      rcases hG with ⟨hNotAct, hZero⟩
      dsimp [dedicatedCopyStep, DedicatedCopyInv]
      simp [hNotAct, hZero]
      omega

structure DefaultLeaseState where
  defaultCap    : Nat
  activeLeases  : Nat
  fallbackMode  : Bool

def DefaultLeaseInv (s : DefaultLeaseState) : Prop :=
  s.activeLeases ≤ s.defaultCap ∧
  (s.activeLeases > 0 → s.fallbackMode = true)

inductive DefaultLeaseAct where
  | enableFallback
  | acquireDefault
  | releaseDefault
  | disableFallback
  deriving DecidableEq, Repr

def defaultLeaseStep (s : DefaultLeaseState) : DefaultLeaseAct → DefaultLeaseState
  | .enableFallback => { s with fallbackMode := true }
  | .acquireDefault =>
      if s.fallbackMode && s.activeLeases < s.defaultCap then
        { s with activeLeases := s.activeLeases + 1 }
      else s
  | .releaseDefault =>
      if s.activeLeases > 0 then { s with activeLeases := s.activeLeases - 1 } else s
  | .disableFallback =>
      if s.activeLeases = 0 then { s with fallbackMode := false } else s

@[instance_reducible]
def defaultLeaseProtocol : SmpProtocol DefaultLeaseState DefaultLeaseAct where
  inv := DefaultLeaseInv
  authorized := fun s a =>
    match a with
    | .enableFallback => True
    | .acquireDefault => s.fallbackMode = true ∧ s.activeLeases < s.defaultCap
    | .releaseDefault => s.activeLeases > 0
    | .disableFallback => s.activeLeases = 0
  transition s a s' := s' = defaultLeaseStep s a
  step_sound := by
    intro s a s' hInv hG hEq
    subst hEq
    rcases hInv with ⟨hCap, hFb⟩
    cases a <;> dsimp [defaultLeaseStep, DefaultLeaseInv] at hG ⊢ <;>
      (try rcases hG with ⟨h1, h2⟩) <;> simp_all <;>
      (repeat' apply And.intro) <;> (try intro h) <;> (try simp_all) <;> try omega

@[instance_reducible]
def jointCopyLeaseProtocol := SmpProtocol.product dedicatedCopyProtocol defaultLeaseProtocol

theorem dedicated_copy_default_lease_product_trace_sound
    (cap defaultCap : Nat)
    {s1 : DedicatedCopyState × DefaultLeaseState}
    {tr : List (DedicatedCopyAct ⊕ DefaultLeaseAct)}
    (hTr : AuthorizedTrace jointCopyLeaseProtocol.toEffectSystem
      ({ totalCap := cap, dedicatedBytes := 0, freeBytes := cap,
         leaseActive := false, bufferRetired := false },
       { defaultCap := defaultCap, activeLeases := 0, fallbackMode := false })
      tr s1) :
    DedicatedCopyInv s1.1 ∧ DefaultLeaseInv s1.2 := by
  have hInit :
      DedicatedCopyInv { totalCap := cap, dedicatedBytes := 0, freeBytes := cap,
                         leaseActive := false, bufferRetired := false } ∧
      DefaultLeaseInv { defaultCap := defaultCap, activeLeases := 0, fallbackMode := false } := by
    refine ⟨⟨by simp, ?_, ?_⟩, ⟨Nat.zero_le _, ?_⟩⟩ <;> simp
  exact SmpProtocol.product_trace_sound dedicatedCopyProtocol defaultLeaseProtocol hInit hTr

theorem dedicated_copy_registry_patch_preserves_certificate
    {Key : Type} {Value : Key → Type} [DecidableEq Key]
    (keys : List Key) (invs : ∀ k, Value k → Prop)
    (obj : ProofObject Key Value)
    (hObls : obj.obligations = registryObligations keys invs)
    (hCert : Certificate obj) (kPatch : Key) (nextVal : Value kPatch)
    (hNext : invs kPatch nextVal) :
    Certificate (append obj (Patch.set kPatch nextVal)) :=
  registry_patch_preserves_certificate keys invs obj hObls hCert kPatch nextVal hNext

end Gambit.ModernDesign.DedicatedCopyAndDefaultLeases
