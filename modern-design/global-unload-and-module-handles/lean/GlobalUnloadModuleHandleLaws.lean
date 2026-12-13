import PooContracts

/-! # Global Unload & Module Handle Refcount Laws (Zero-Mirror Lean 4 + LeanPoo)

Unbounded parametric laws for dynamic module handles (`ModuleHandle`, `ModuleHandleComposition`)
composed with global-unload quiescence (`GlobalUnload`, `GlobalUnloadComposition`) via
`LeanPoo` `SmpProtocol.product` and `Proof.Reuse`:
1. Unload admission barrier: once `unloadRequested = true`, no new module handles may be
   acquired, keeping `activeHandles ≤ maxHandles` for arbitrary `maxHandles : Nat`.
2. Quiescent unload completion: `unloaded = true` requires `unloadRequested = true` and
   `activeHandles = 0` (no dangling code/data handle across `dlclose`).
3. Global registry drain: `globalDrained = true` requires all `totalModules` registered
   modules drained (`drainedModules = totalModules`).
4. `SmpProtocol.product` trace soundness and `LeanPoo.Proof.Reuse` certificate preservation.

Finite-state interleavings live strictly in `global_unload_module_handle_interleaving.qnt`. -/

namespace Gambit.ModernDesign.GlobalUnloadAndModuleHandles

open Gambit.PooContracts
open LeanPoo.Functional.Transformation
open LeanPoo.Proof

structure ModuleHandleState where
  maxHandles      : Nat
  activeHandles   : Nat
  unloadRequested : Bool
  unloaded        : Bool

def ModuleHandleInv (s : ModuleHandleState) : Prop :=
  s.activeHandles ≤ s.maxHandles ∧
  (s.unloaded = true → s.unloadRequested = true ∧ s.activeHandles = 0)

inductive ModuleHandleAct where
  | acquireHandle
  | releaseHandle
  | requestUnload
  | finishUnload
  deriving DecidableEq, Repr

def moduleHandleStep (s : ModuleHandleState) : ModuleHandleAct → ModuleHandleState
  | .acquireHandle =>
      if !s.unloadRequested && !s.unloaded && s.activeHandles < s.maxHandles then
        { s with activeHandles := s.activeHandles + 1 }
      else s
  | .releaseHandle =>
      if s.activeHandles > 0 then { s with activeHandles := s.activeHandles - 1 } else s
  | .requestUnload =>
      { s with unloadRequested := true }
  | .finishUnload =>
      if s.unloadRequested && s.activeHandles = 0 then
        { s with unloaded := true }
      else s

@[instance_reducible]
def moduleHandleProtocol : SmpProtocol ModuleHandleState ModuleHandleAct where
  inv := ModuleHandleInv
  authorized := fun s a =>
    match a with
    | .acquireHandle => s.unloadRequested = false ∧ s.unloaded = false ∧ s.activeHandles < s.maxHandles
    | .releaseHandle => s.activeHandles > 0
    | .requestUnload => True
    | .finishUnload => s.unloadRequested = true ∧ s.activeHandles = 0
  transition s a s' := s' = moduleHandleStep s a
  step_sound := by
    intro s a s' hInv hG hEq
    subst hEq
    rcases hInv with ⟨hCap, hUnl⟩
    cases a <;> dsimp [moduleHandleStep, ModuleHandleInv] at hG ⊢ <;>
      (try rcases hG with ⟨h1, h2⟩) <;> (try rcases h2 with ⟨h2, h3⟩) <;> simp_all <;>
      (repeat' apply And.intro) <;> (try intro h) <;> (try simp_all) <;> try omega

structure GlobalUnloadState where
  totalModules   : Nat
  drainedModules : Nat
  globalClosing  : Bool
  globalDrained  : Bool

def GlobalUnloadInv (s : GlobalUnloadState) : Prop :=
  s.drainedModules ≤ s.totalModules ∧
  (s.drainedModules > 0 → s.globalClosing = true) ∧
  (s.globalDrained = true → s.globalClosing = true ∧ s.drainedModules = s.totalModules)

inductive GlobalUnloadAct where
  | beginGlobalUnload
  | drainOneModule
  | finishGlobalUnload
  deriving DecidableEq, Repr

def globalUnloadStep (s : GlobalUnloadState) : GlobalUnloadAct → GlobalUnloadState
  | .beginGlobalUnload => { s with globalClosing := true }
  | .drainOneModule =>
      if s.globalClosing && s.drainedModules < s.totalModules then
        { s with drainedModules := s.drainedModules + 1 }
      else s
  | .finishGlobalUnload =>
      if s.globalClosing && s.drainedModules = s.totalModules then
        { s with globalDrained := true }
      else s

@[instance_reducible]
def globalUnloadProtocol : SmpProtocol GlobalUnloadState GlobalUnloadAct where
  inv := GlobalUnloadInv
  authorized := fun s a =>
    match a with
    | .beginGlobalUnload => True
    | .drainOneModule => s.globalClosing = true ∧ s.drainedModules < s.totalModules
    | .finishGlobalUnload => s.globalClosing = true ∧ s.drainedModules = s.totalModules
  transition s a s' := s' = globalUnloadStep s a
  step_sound := by
    intro s a s' hInv hG hEq
    subst hEq
    rcases hInv with ⟨hLe, hPos, hDone⟩
    cases a <;> dsimp [globalUnloadStep, GlobalUnloadInv] at hG ⊢ <;>
      (try rcases hG with ⟨h1, h2⟩) <;> simp_all <;>
      (repeat' apply And.intro) <;> (try intro h) <;> (try simp_all) <;> try omega

@[instance_reducible]
def jointUnloadHandleProtocol := SmpProtocol.product moduleHandleProtocol globalUnloadProtocol

theorem global_unload_module_handle_product_trace_sound
    (maxH totalM : Nat)
    {s1 : ModuleHandleState × GlobalUnloadState}
    {tr : List (ModuleHandleAct ⊕ GlobalUnloadAct)}
    (hTr : AuthorizedTrace jointUnloadHandleProtocol.toEffectSystem
      ({ maxHandles := maxH, activeHandles := 0, unloadRequested := false, unloaded := false },
       { totalModules := totalM, drainedModules := 0, globalClosing := false, globalDrained := false })
      tr s1) :
    ModuleHandleInv s1.1 ∧ GlobalUnloadInv s1.2 := by
  have hInit :
      ModuleHandleInv { maxHandles := maxH, activeHandles := 0, unloadRequested := false, unloaded := false } ∧
      GlobalUnloadInv { totalModules := totalM, drainedModules := 0, globalClosing := false, globalDrained := false } := by
    refine ⟨⟨Nat.zero_le _, ?_⟩, ⟨Nat.zero_le _, ?_, ?_⟩⟩ <;> simp
  exact SmpProtocol.product_trace_sound moduleHandleProtocol globalUnloadProtocol hInit hTr

theorem global_unload_registry_patch_preserves_certificate
    {Key : Type} {Value : Key → Type} [DecidableEq Key]
    (keys : List Key) (invs : ∀ k, Value k → Prop)
    (obj : ProofObject Key Value)
    (hObls : obj.obligations = registryObligations keys invs)
    (hCert : Certificate obj) (kPatch : Key) (nextVal : Value kPatch)
    (hNext : invs kPatch nextVal) :
    Certificate (append obj (Patch.set kPatch nextVal)) :=
  registry_patch_preserves_certificate keys invs obj hObls hCert kPatch nextVal hNext

end Gambit.ModernDesign.GlobalUnloadAndModuleHandles
