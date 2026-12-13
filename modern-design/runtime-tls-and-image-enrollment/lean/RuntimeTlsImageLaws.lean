import PooContracts

/-! # Runtime TLS Readiness & Image Enrollment Laws (Zero-Mirror Lean 4 + LeanPoo)

Unbounded parametric laws for runtime TLS readiness (`RuntimeTlsReady`) and
dynamic image enrollment (`ImageEnrollment`) using `LeanPoo` `guardMixin`
composition:
1. Runtime bootstrap chain: `fastPublished → cachePublished → runtimePublished →
   keysInited → locksInited → runtimeReserved`.
2. Global close & late TSD drain: `finalizerDone → globalClosing ∧ lateTsdPending = 0 ∧
   fastPublished = false ∧ activeImages = 0`.
3. Image enrollment admission: enrolling an image requires `runtimePublished = true ∧
   globalClosing = false`, and `activeImages ≤ maxImages` for arbitrary `maxImages : Nat`.
4. `LeanPoo` `guardMixin` composition trace soundness.

Finite-state interleavings live strictly in `runtime_tls_image_interleaving.qnt`. -/

namespace Gambit.ModernDesign.RuntimeTlsAndImageEnrollment

open Gambit.PooContracts
open LeanPoo.Functional.Transformation
open LeanPoo.Prototype

structure RuntimeTlsState where
  maxImages        : Nat
  runtimeReserved  : Bool
  locksInited      : Bool
  keysInited       : Bool
  runtimePublished : Bool
  cachePublished   : Bool
  fastPublished    : Bool
  globalClosing    : Bool
  lateTsdPending   : Nat
  activeImages     : Nat
  finalizerDone    : Bool

def RuntimeTlsInv (s : RuntimeTlsState) : Prop :=
  (s.locksInited = true → s.runtimeReserved = true) ∧
  (s.keysInited = true → s.locksInited = true) ∧
  (s.runtimePublished = true → s.keysInited = true) ∧
  (s.cachePublished = true → s.runtimePublished = true) ∧
  (s.fastPublished = true → s.cachePublished = true ∧ s.globalClosing = false) ∧
  s.activeImages ≤ s.maxImages ∧
  (s.activeImages > 0 → s.runtimePublished = true) ∧
  (s.finalizerDone = true →
    s.globalClosing = true ∧ s.lateTsdPending = 0 ∧
    s.fastPublished = false ∧ s.activeImages = 0)

inductive RuntimeTlsAct where
  | reserveRuntime
  | initLocks
  | initKeys
  | publishRuntime
  | publishCache
  | publishFast
  | enrollImage
  | unloadImage
  | beginGlobalClose
  | deriveLateTsd
  | drainLateTsd
  | clearFast
  | finishFinalizer
  deriving DecidableEq, Repr

def runtimeTlsStep (s : RuntimeTlsState) : RuntimeTlsAct → RuntimeTlsState
  | .reserveRuntime => { s with runtimeReserved := true }
  | .initLocks => if s.runtimeReserved then { s with locksInited := true } else s
  | .initKeys => if s.locksInited then { s with keysInited := true } else s
  | .publishRuntime => if s.keysInited then { s with runtimePublished := true } else s
  | .publishCache => if s.runtimePublished then { s with cachePublished := true } else s
  | .publishFast =>
      if s.cachePublished && !s.globalClosing then { s with fastPublished := true } else s
  | .enrollImage =>
      if s.runtimePublished && !s.globalClosing && s.activeImages < s.maxImages then
        { s with activeImages := s.activeImages + 1 }
      else s
  | .unloadImage =>
      if s.activeImages > 0 then { s with activeImages := s.activeImages - 1 } else s
  | .beginGlobalClose =>
      if s.runtimePublished then { s with globalClosing := true, fastPublished := false } else s
  | .deriveLateTsd =>
      if s.globalClosing && !s.finalizerDone then
        { s with lateTsdPending := s.lateTsdPending + 1 }
      else s
  | .drainLateTsd =>
      if s.lateTsdPending > 0 then { s with lateTsdPending := s.lateTsdPending - 1 } else s
  | .clearFast => { s with fastPublished := false }
  | .finishFinalizer =>
      if s.globalClosing && s.lateTsdPending = 0 && !s.fastPublished && s.activeImages = 0 then
        { s with finalizerDone := true }
      else s

def runtimeTlsGuard (s : RuntimeTlsState) : RuntimeTlsAct → Prop
  | .reserveRuntime => True
  | .initLocks => s.runtimeReserved = true
  | .initKeys => s.locksInited = true
  | .publishRuntime => s.keysInited = true
  | .publishCache => s.runtimePublished = true
  | .publishFast => s.cachePublished = true ∧ s.globalClosing = false
  | .enrollImage => s.runtimePublished = true ∧ s.globalClosing = false ∧ s.activeImages < s.maxImages
  | .unloadImage => s.activeImages > 0
  | .beginGlobalClose => s.runtimePublished = true
  | .deriveLateTsd => s.globalClosing = true ∧ s.finalizerDone = false
  | .drainLateTsd => s.lateTsdPending > 0
  | .clearFast => True
  | .finishFinalizer =>
      s.globalClosing = true ∧ s.lateTsdPending = 0 ∧
      s.fastPublished = false ∧ s.activeImages = 0

@[instance_reducible]
def runtimeTlsProtocol : SmpProtocol RuntimeTlsState RuntimeTlsAct where
  inv := RuntimeTlsInv
  authorized := runtimeTlsGuard
  transition s a s' := s' = runtimeTlsStep s a
  step_sound := by
    intro s a s' hInv hG hEq
    subst hEq
    rcases hInv with ⟨hL, hK, hR, hC, hF, hCap, hImg, hFin⟩
    cases a <;> dsimp [runtimeTlsStep, runtimeTlsGuard, RuntimeTlsInv] at hG ⊢ <;>
      (try rcases hG with ⟨h1, h2⟩) <;> (try rcases h2 with ⟨h2, h3⟩) <;>
      (try rcases h3 with ⟨h3, h4⟩) <;> simp_all <;>
      (repeat' apply And.intro) <;> (try intro h) <;> (try simp_all) <;> try omega

def noFastDuringClose : RuntimeTlsState → RuntimeTlsAct → Prop
  | s, .publishFast => s.globalClosing = false
  | _, _ => True

def enrollRequiresPublished : RuntimeTlsState → RuntimeTlsAct → Prop
  | s, .enrollImage => s.runtimePublished = true ∧ s.globalClosing = false
  | _, _ => True

theorem runtime_tls_image_guard_mixin_compose_trace_sound
    (maxImg : Nat) {s1 : RuntimeTlsState} {tr : List RuntimeTlsAct}
    (hTr : AuthorizedTrace
      ((LeanPoo.Prototype.compose
          (guardMixin noFastDuringClose)
          (guardMixin enrollRequiresPublished))
        runtimeTlsProtocol runtimeTlsProtocol).toEffectSystem
      { maxImages := maxImg, runtimeReserved := false, locksInited := false,
        keysInited := false, runtimePublished := false, cachePublished := false,
        fastPublished := false, globalClosing := false, lateTsdPending := 0,
        activeImages := 0, finalizerDone := false } tr s1) :
    RuntimeTlsInv s1 := by
  have hInit : RuntimeTlsInv
      { maxImages := maxImg, runtimeReserved := false, locksInited := false,
        keysInited := false, runtimePublished := false, cachePublished := false,
        fastPublished := false, globalClosing := false, lateTsdPending := 0,
        activeImages := 0, finalizerDone := false } := by
    refine ⟨?_, ?_, ?_, ?_, ?_, Nat.zero_le maxImg, ?_, ?_⟩ <;> simp
  exact guard_mixin_compose_trace_sound runtimeTlsProtocol
    enrollRequiresPublished noFastDuringClose hInit hTr

theorem runtime_tls_finalizer_guarantees_clean_drain
    {s : RuntimeTlsState} (hInv : RuntimeTlsInv s) (hFin : s.finalizerDone = true) :
    s.fastPublished = false ∧ s.lateTsdPending = 0 ∧ s.activeImages = 0 := by
  rcases hInv with ⟨_, _, _, _, _, _, _, hF⟩
  have ⟨_, hTsd, hFast, hImg⟩ := hF hFin
  exact ⟨hFast, hTsd, hImg⟩

end Gambit.ModernDesign.RuntimeTlsAndImageEnrollment
