import PooContracts

/-! # Dispatch Joint & Access Custody Laws (Zero-Mirror Lean 4 + LeanPoo)

Unbounded parametric laws for joint native+root borrow backing, unknown-outcome
custody retention across arbitrary live scope counts, writer-lease drain prior to
root freezing, at-most-once reclamation, and `LeanPoo.Proof.Reuse` registry patching.
Concurrent multi-actor interleavings live strictly in
`dispatch_joint_custody_interleaving.qnt` (Zero-Mirror separation). -/

namespace Gambit.ModernDesign.DispatchJointAndCustody

open Gambit.PooContracts
open LeanPoo.Proof

/-- Unbounded state of a dispatch joint with arbitrary concurrent scopes and borrows. -/
structure JointCustodyState where
  liveScopes    : Nat
  writerLeases  : Nat
  borrows       : Nat
  unknownActive : Bool
  frozen        : Bool
  storageLive   : Bool
  controlLive   : Bool
  releasedCount : Nat
  deriving DecidableEq, Repr

/-- Core custody invariant across unbounded scopes, leases, and borrows:
    1. Every active borrow requires both storage and control live.
    2. Unknown-outcome custody retains both storage and control live (`liveScopes > 0`).
    3. Root freeze requires all writer leases drained (`writerLeases = 0`).
    4. Any live scope prevents freeing storage or control.
    5. Release count is at most 1 and requires zero live scopes and zero borrows. -/
def JointCustodyInv (s : JointCustodyState) : Prop :=
  (s.borrows > 0 → s.storageLive = true ∧ s.controlLive = true) ∧
  (s.unknownActive = true → s.liveScopes > 0 ∧ s.storageLive = true ∧ s.controlLive = true) ∧
  (s.frozen = true → s.writerLeases = 0) ∧
  (s.liveScopes > 0 → s.storageLive = true ∧ s.controlLive = true) ∧
  s.releasedCount ≤ 1 ∧
  (s.releasedCount = 1 → s.liveScopes = 0 ∧ s.borrows = 0)

/-- Any live borrow or live scope unconditionally prevents storage/control free
    for ALL unbounded scope and borrow counts. -/
theorem live_scopes_and_unknown_retain_custody
    (s : JointCustodyState) (hInv : JointCustodyInv s) :
    ((s.liveScopes > 0 ∨ s.borrows > 0 ∨ s.unknownActive = true) →
      s.storageLive = true ∧ s.controlLive = true) ∧
    (s.frozen = true → s.writerLeases = 0) ∧
    s.releasedCount ≤ 1 := by
  rcases hInv with ⟨hBor, hUnk, hFrz, hScp, hRelLe, _⟩
  refine ⟨?_, hFrz, hRelLe⟩
  intro hAny
  rcases hAny with hS | hB | hU
  · exact hScp hS
  · exact hBor hB
  · exact ⟨(hUnk hU).2.1, (hUnk hU).2.2⟩

/-- At-most-once reclamation law: once all scopes and borrows drain (`liveScopes = 0`,
    `borrows = 0`, `unknownActive = false`, `releasedCount = 0`), releasing exactly
    once preserves `JointCustodyInv` and prevents any second release. -/
theorem at_most_once_joint_release
    (s : JointCustodyState) (hInv : JointCustodyInv s)
    (hNoScopes : s.liveScopes = 0) (hNoBorrows : s.borrows = 0)
    (hNoUnk : s.unknownActive = false) (_hNotRel : s.releasedCount = 0) :
    let s' := { s with storageLive := false, controlLive := false, releasedCount := 1 }
    JointCustodyInv s' ∧ s'.releasedCount = 1 := by
  rcases hInv with ⟨_, _, hFrz, _, _, _⟩
  refine ⟨⟨?_, ?_, hFrz, ?_, Nat.le_refl 1, fun _ => ⟨hNoScopes, hNoBorrows⟩⟩, rfl⟩
  · intro hB; simp only [hNoBorrows] at hB; omega
  · intro hU; rw [hNoUnk] at hU; cases hU
  · intro hS; simp only [hNoScopes] at hS; omega

/-- `LeanPoo.Proof.Reuse` registry patching certificate for dispatch-joint subsystems. -/
theorem dispatch_joint_registry_patch_preserves
    {Key : Type} {Value : Key → Type} [DecidableEq Key]
    (keys : List Key) (invs : ∀ k, Value k → Prop)
    (obj : ProofObject Key Value)
    (hObls : obj.obligations = registryObligations keys invs)
    (hCert : Certificate obj)
    (kPatch : Key) (nextVal : Value kPatch)
    (hNext : invs kPatch nextVal) :
    Certificate (append obj (Patch.set kPatch nextVal)) :=
  registry_patch_preserves_certificate keys invs obj hObls hCert kPatch nextVal hNext

end Gambit.ModernDesign.DispatchJointAndCustody
