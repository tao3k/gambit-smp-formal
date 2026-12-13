import PooContracts

/-! # Emission View & Node Storage Authority Laws (Zero-Mirror Lean 4 + LeanPoo)

Unbounded parametric laws for emission-view windows (`EmissionView`, `EmissionViewComposition`)
and node-storage ownership transfer (`NodeStorageAuthority`) using `LeanPoo` `guardMixin`
composition:
1. Monotone published window: `committedCursor ≤ writtenCursor ≤ capacity` for arbitrary
   `capacity : Nat`.
2. Storage authority exclusivity: transferring node storage authority to a consumer
   requires freezing the emission view first (`authorityTransferred → viewFrozen ∧ activeReaders = 0`).
3. Reader pin safety: active readers block storage reclamation (`reclaimed → authorityTransferred ∧ activeReaders = 0`).
4. `LeanPoo` `guardMixin` prototype composition trace soundness.

Finite-state interleavings live strictly in `emission_view_storage_interleaving.qnt`. -/

namespace Gambit.ModernDesign.EmissionViewAndNodeStorage

open Gambit.PooContracts
open LeanPoo.Functional.Transformation
open LeanPoo.Prototype

structure EmissionStorageState where
  capacity             : Nat
  writtenCursor        : Nat
  committedCursor      : Nat
  viewFrozen           : Bool
  activeReaders        : Nat
  authorityTransferred : Bool
  storageReclaimed     : Bool

def EmissionStorageInv (s : EmissionStorageState) : Prop :=
  s.committedCursor ≤ s.writtenCursor ∧
  s.writtenCursor ≤ s.capacity ∧
  (s.authorityTransferred = true → s.viewFrozen = true ∧ s.committedCursor = s.writtenCursor) ∧
  (s.storageReclaimed = true → s.authorityTransferred = true ∧ s.activeReaders = 0)

inductive EmissionStorageAct where
  | emitBytes (n : Nat)
  | commitWindow
  | freezeView
  | enterReader
  | exitReader
  | transferAuthority
  | reclaimStorage
  deriving DecidableEq, Repr

def emissionStorageStep (s : EmissionStorageState) : EmissionStorageAct → EmissionStorageState
  | .emitBytes n =>
      if !s.viewFrozen && s.writtenCursor + n ≤ s.capacity then
        { s with writtenCursor := s.writtenCursor + n }
      else s
  | .commitWindow =>
      { s with committedCursor := s.writtenCursor }
  | .freezeView =>
      { s with viewFrozen := true, committedCursor := s.writtenCursor }
  | .enterReader =>
      if !s.storageReclaimed then { s with activeReaders := s.activeReaders + 1 } else s
  | .exitReader =>
      if s.activeReaders > 0 then { s with activeReaders := s.activeReaders - 1 } else s
  | .transferAuthority =>
      if s.viewFrozen && s.committedCursor = s.writtenCursor then
        { s with authorityTransferred := true }
      else s
  | .reclaimStorage =>
      if s.authorityTransferred && s.activeReaders = 0 then
        { s with storageReclaimed := true }
      else s

def emissionViewGuard (s : EmissionStorageState) : EmissionStorageAct → Prop
  | .emitBytes n => s.viewFrozen = false ∧ s.writtenCursor + n ≤ s.capacity
  | .commitWindow => True
  | .freezeView => True
  | .enterReader => s.storageReclaimed = false
  | .exitReader => s.activeReaders > 0
  | .transferAuthority => s.viewFrozen = true ∧ s.committedCursor = s.writtenCursor
  | .reclaimStorage => s.authorityTransferred = true ∧ s.activeReaders = 0

@[instance_reducible]
def emissionStorageProtocol : SmpProtocol EmissionStorageState EmissionStorageAct where
  inv := EmissionStorageInv
  authorized := emissionViewGuard
  transition s a s' := s' = emissionStorageStep s a
  step_sound := by
    intro s a s' hInv hG hEq
    subst hEq
    rcases hInv with ⟨hCW, hWC, hAuth, hRec⟩
    cases a <;> dsimp [emissionStorageStep, emissionViewGuard, EmissionStorageInv] at hG ⊢ <;>
      (try rcases hG with ⟨h1, h2⟩) <;> simp_all <;>
      (repeat' apply And.intro) <;> (try intro h) <;> (try simp_all) <;> try omega

def freezeBeforeTransferGuard : EmissionStorageState → EmissionStorageAct → Prop
  | s, .emitBytes _ => s.viewFrozen = false
  | s, .transferAuthority => s.viewFrozen = true
  | _, _ => True

def zeroReadersReclaimGuard : EmissionStorageState → EmissionStorageAct → Prop
  | s, .reclaimStorage => s.activeReaders = 0
  | _, _ => True

theorem emission_view_storage_guard_mixin_trace_sound
    (cap : Nat) {s1 : EmissionStorageState} {tr : List EmissionStorageAct}
    (hTr : AuthorizedTrace
      ((LeanPoo.Prototype.compose
          (guardMixin freezeBeforeTransferGuard)
          (guardMixin zeroReadersReclaimGuard))
        emissionStorageProtocol emissionStorageProtocol).toEffectSystem
      { capacity := cap, writtenCursor := 0, committedCursor := 0,
        viewFrozen := false, activeReaders := 0,
        authorityTransferred := false, storageReclaimed := false }
      tr s1) :
    EmissionStorageInv s1 := by
  have hInit : EmissionStorageInv
      { capacity := cap, writtenCursor := 0, committedCursor := 0,
        viewFrozen := false, activeReaders := 0,
        authorityTransferred := false, storageReclaimed := false } := by
    refine ⟨Nat.le_refl _, Nat.zero_le _, ?_, ?_⟩ <;> simp
  exact guard_mixin_compose_trace_sound emissionStorageProtocol
    zeroReadersReclaimGuard freezeBeforeTransferGuard hInit hTr

end Gambit.ModernDesign.EmissionViewAndNodeStorage
