import PooContracts

/-! # RC Storage & Reader Grace Retirement Laws (Zero-Mirror Lean 4 + LeanPoo)

Unbounded parametric laws for reference-counted storage publication, descendant
cohort draining, reader-grace lookups, GC scan windows, diagnostic borrows, and
node unlink/domain retirement (`RcReaderGrace` + `RcRootRelease` + `RcStorage`):
1. Admission closure monotonically blocks late descendant spawns and late lookup
   claims (`admissionClosed = true` prevents new entries).
2. Unlinking a storage node requires closed admission, drained descendant cohort
   (`activeDescendants = 0`), zero active lookups (`activeLookups = 0`), and zero
   active scans (`activeScans = 0`).
3. Domain retirement requires node unlinked AND zero borrowed diagnostic handles
   (`diagBorrowed = 0`), guaranteeing zero use-after-free across arbitrary cohorts.
4. `LeanPoo.Proof.Reuse` registry-patch certificate preservation.

Finite-state interleavings live strictly in `rc_storage_grace_interleaving.qnt`. -/

namespace Gambit.ModernDesign.RcStorageAndGrace

open Gambit.PooContracts
open LeanPoo.Functional.Transformation
open LeanPoo.Proof

structure RcGraceState where
  admissionClosed   : Bool
  activeDescendants : Nat
  cohortDrained     : Bool
  activeLookups     : Nat
  activeScans       : Nat
  diagBorrowed      : Nat
  nodeUnlinked      : Bool
  domainRetired     : Bool

def RcGraceInv (s : RcGraceState) : Prop :=
  (s.cohortDrained = true → s.admissionClosed = true ∧ s.activeDescendants = 0) ∧
  (s.nodeUnlinked = true →
    s.admissionClosed = true ∧ s.cohortDrained = true ∧
    s.activeDescendants = 0 ∧ s.activeLookups = 0 ∧ s.activeScans = 0) ∧
  (s.domainRetired = true → s.nodeUnlinked = true ∧ s.diagBorrowed = 0)

inductive RcGraceAct where
  | spawnDescendant
  | finishDescendant
  | closeAdmission
  | confirmCohortDrain
  | enterLookup
  | completeLookup
  | beginScan
  | endScan
  | borrowDiag
  | returnDiag
  | unlinkNode
  | retireDomain
  deriving DecidableEq, Repr

def rcGraceStep (s : RcGraceState) : RcGraceAct → RcGraceState
  | .spawnDescendant =>
      if !s.admissionClosed then { s with activeDescendants := s.activeDescendants + 1 } else s
  | .finishDescendant =>
      if s.activeDescendants > 0 then { s with activeDescendants := s.activeDescendants - 1 } else s
  | .closeAdmission => { s with admissionClosed := true }
  | .confirmCohortDrain =>
      if s.admissionClosed && s.activeDescendants = 0 then { s with cohortDrained := true } else s
  | .enterLookup =>
      if !s.admissionClosed then { s with activeLookups := s.activeLookups + 1 } else s
  | .completeLookup =>
      if s.activeLookups > 0 then { s with activeLookups := s.activeLookups - 1 } else s
  | .beginScan =>
      if !s.nodeUnlinked then { s with activeScans := s.activeScans + 1 } else s
  | .endScan =>
      if s.activeScans > 0 then { s with activeScans := s.activeScans - 1 } else s
  | .borrowDiag =>
      if !s.domainRetired then { s with diagBorrowed := s.diagBorrowed + 1 } else s
  | .returnDiag =>
      if s.diagBorrowed > 0 then { s with diagBorrowed := s.diagBorrowed - 1 } else s
  | .unlinkNode =>
      if s.admissionClosed && s.cohortDrained &&
         s.activeLookups = 0 && s.activeScans = 0 then
        { s with nodeUnlinked := true }
      else s
  | .retireDomain =>
      if s.nodeUnlinked && s.diagBorrowed = 0 then
        { s with domainRetired := true }
      else s

@[instance_reducible]
def rcGraceProtocol : SmpProtocol RcGraceState RcGraceAct where
  inv := RcGraceInv
  authorized := fun s a =>
    match a with
    | .spawnDescendant => s.admissionClosed = false
    | .finishDescendant => s.activeDescendants > 0
    | .closeAdmission => true
    | .confirmCohortDrain => s.admissionClosed = true ∧ s.activeDescendants = 0
    | .enterLookup => s.admissionClosed = false
    | .completeLookup => s.activeLookups > 0
    | .beginScan => s.nodeUnlinked = false
    | .endScan => s.activeScans > 0
    | .borrowDiag => s.domainRetired = false
    | .returnDiag => s.diagBorrowed > 0
    | .unlinkNode =>
        s.admissionClosed = true ∧ s.cohortDrained = true ∧
        s.activeLookups = 0 ∧ s.activeScans = 0
    | .retireDomain => s.nodeUnlinked = true ∧ s.diagBorrowed = 0
  transition s a s' := s' = rcGraceStep s a
  step_sound := by
    intro s a s' hInv hG hEq
    subst hEq
    rcases hInv with ⟨hDrain, hUnlink, hRetire⟩
    cases a <;> dsimp [rcGraceStep, RcGraceInv] at hG ⊢ <;>
      (try rcases hG with ⟨h1, h2⟩) <;> simp_all <;>
      (repeat' apply And.intro) <;> (try intro h) <;> (try simp_all) <;> try omega

theorem rc_storage_retire_implies_quiescent_zero_readers
    {s0 s1 : RcGraceState} {tr : List RcGraceAct}
    (hInit : RcGraceInv s0)
    (hTr : AuthorizedTrace rcGraceProtocol.toEffectSystem s0 tr s1)
    (hRet : s1.domainRetired = true) :
    s1.activeDescendants = 0 ∧ s1.activeLookups = 0 ∧
    s1.activeScans = 0 ∧ s1.diagBorrowed = 0 := by
  have hInv := rcGraceProtocol.trace_sound hInit hTr
  rcases hInv with ⟨_, hUnlink, hRetire⟩
  have ⟨hUnl, hDiag⟩ := hRetire hRet
  have ⟨_, _, hDesc, hLook, hScan⟩ := hUnlink hUnl
  exact ⟨hDesc, hLook, hScan, hDiag⟩

theorem rc_storage_registry_patch_preserves
    {Key : Type} {Value : Key → Type} [DecidableEq Key]
    (keys : List Key) (invs : ∀ k, Value k → Prop)
    (obj : ProofObject Key Value)
    (hObls : obj.obligations = registryObligations keys invs)
    (hCert : Certificate obj) (kPatch : Key) (nextVal : Value kPatch)
    (hNext : invs kPatch nextVal) :
    Certificate (append obj (Patch.set kPatch nextVal)) :=
  registry_patch_preserves_certificate keys invs obj hObls hCert kPatch nextVal hNext

end Gambit.ModernDesign.RcStorageAndGrace
