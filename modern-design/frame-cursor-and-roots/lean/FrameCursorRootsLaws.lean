import PooContracts

/-! # Frame Cursor Native Bounds & Sealed Root Completeness Laws (Zero-Mirror Lean 4 + LeanPoo)

Unbounded parametric laws for native frame-cursor walking (`FrameCursorNativeBounds`,
`FrameCursorClosure`) and sealed frame-root GC scanning (`FrameRoots`, `FrameSealRoot`)
via `LeanPoo` `SmpProtocol` and `Proof.Reuse`:
1. Native bounds monotonicity: `scannedRoots ≤ cursorPos ≤ frameWords` for arbitrary
   `frameWords : Nat`.
2. Seal-before-scan completeness: root scan completion (`scanComplete = true`) requires
   the frame to be sealed (`frameSealed = true`) and `scannedRoots = cursorPos`, ensuring
   no unsealed mutator push can escape a completed GC root scan.
3. No post-seal mutation: once `frameSealed = true`, pushing new words is rejected.
4. `SmpProtocol` trace soundness and `LeanPoo.Proof.Reuse` certificate preservation.

Finite-state interleavings live strictly in `frame_cursor_roots_interleaving.qnt`. -/

namespace Gambit.ModernDesign.FrameCursorAndRoots

open Gambit.PooContracts
open LeanPoo.Functional.Transformation
open LeanPoo.Proof

structure FrameCursorState where
  frameWords   : Nat
  cursorPos    : Nat
  scannedRoots : Nat
  frameSealed  : Bool
  scanComplete : Bool

def FrameCursorInv (s : FrameCursorState) : Prop :=
  s.scannedRoots ≤ s.cursorPos ∧
  s.cursorPos ≤ s.frameWords ∧
  (s.scanComplete = true → s.frameSealed = true ∧ s.scannedRoots = s.cursorPos)

inductive FrameCursorAct where
  | pushWord
  | sealFrame
  | scanOneRoot
  | finishScan
  deriving DecidableEq, Repr

def frameCursorStep (s : FrameCursorState) : FrameCursorAct → FrameCursorState
  | .pushWord =>
      if !s.frameSealed && s.cursorPos < s.frameWords then
        { s with cursorPos := s.cursorPos + 1 }
      else s
  | .sealFrame =>
      { s with frameSealed := true }
  | .scanOneRoot =>
      if s.frameSealed && s.scannedRoots < s.cursorPos then
        { s with scannedRoots := s.scannedRoots + 1 }
      else s
  | .finishScan =>
      if s.frameSealed && s.scannedRoots = s.cursorPos then
        { s with scanComplete := true }
      else s

@[instance_reducible]
def frameCursorProtocol : SmpProtocol FrameCursorState FrameCursorAct where
  inv := FrameCursorInv
  authorized := fun s a =>
    match a with
    | .pushWord => s.frameSealed = false ∧ s.cursorPos < s.frameWords
    | .sealFrame => True
    | .scanOneRoot => s.frameSealed = true ∧ s.scannedRoots < s.cursorPos
    | .finishScan => s.frameSealed = true ∧ s.scannedRoots = s.cursorPos
  transition s a s' := s' = frameCursorStep s a
  step_sound := by
    intro s a s' hInv hG hEq
    subst hEq
    rcases hInv with ⟨hSR, hCW, hFin⟩
    cases a <;> dsimp [frameCursorStep, FrameCursorInv] at hG ⊢ <;>
      (try rcases hG with ⟨h1, h2⟩) <;> simp_all <;>
      (repeat' apply And.intro) <;> (try intro h) <;> (try simp_all) <;> try omega

theorem frame_cursor_roots_trace_sound
    (words : Nat) {s1 : FrameCursorState} {tr : List FrameCursorAct}
    (hTr : AuthorizedTrace frameCursorProtocol.toEffectSystem
      { frameWords := words, cursorPos := 0, scannedRoots := 0,
        frameSealed := false, scanComplete := false }
      tr s1) :
    FrameCursorInv s1 := by
  have hInit : FrameCursorInv
      { frameWords := words, cursorPos := 0, scannedRoots := 0,
        frameSealed := false, scanComplete := false } := by
    refine ⟨Nat.le_refl _, Nat.zero_le _, ?_⟩
    simp
  exact SmpProtocol.trace_sound frameCursorProtocol hInit hTr

theorem frame_cursor_registry_patch_preserves_certificate
    {Key : Type} {Value : Key → Type} [DecidableEq Key]
    (keys : List Key) (invs : ∀ k, Value k → Prop)
    (obj : ProofObject Key Value)
    (hObls : obj.obligations = registryObligations keys invs)
    (hCert : Certificate obj) (kPatch : Key) (nextVal : Value kPatch)
    (hNext : invs kPatch nextVal) :
    Certificate (append obj (Patch.set kPatch nextVal)) :=
  registry_patch_preserves_certificate keys invs obj hObls hCert kPatch nextVal hNext

end Gambit.ModernDesign.FrameCursorAndRoots
