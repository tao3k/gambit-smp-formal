import PooContracts

/-!
  Dynamic Binding Read Activation & Global Page Dispatch Refinement Laws
  (Zero-Mirror Lean 4 + LeanPoo layer; multi-actor reader/writer/freeze/close
   interleavings live exclusively in `quint/binding_activation_interleaving.qnt`).

  Proves unbounded observational refinement & MOP laws:
    1. Single-page vs. dual-page global directory lookup equivalence for
       arbitrary directory layouts, indices, and fallback values.
    2. Fast-path vs. slow-path binding dispatch observational equivalence
       under context well-formedness.
    3. Freeze & safe-close preserve well-formedness and block fast reads.
    4. Cache-sound MOP dispatch law (`mop_dispatch_cached_eq_reference_and_preserves_soundness`).
-/

namespace Gambit.ModernDesign.BindingActivationLaws

open LeanPoo.Object
open Gambit.PooContracts

structure GlobalPage where
  read : Nat → Option Nat

structure GlobalDirectory where
  primary   : Nat → Option GlobalPage
  secondary : Nat → Option GlobalPage
  agree     : ∀ idx slot,
    (match primary idx with | some p => p.read slot | none => none) =
    (match secondary idx with | some p => p.read slot | none => none)

def dualPagePrimitiveValue (dir : GlobalDirectory) (idx slot fallback : Nat) : Nat :=
  match dir.primary idx with
  | some p => (p.read slot).getD fallback
  | none   => match dir.secondary idx with
              | some p => (p.read slot).getD fallback
              | none   => fallback

def singlePagePrimitiveValue (dir : GlobalDirectory) (idx slot fallback : Nat) : Nat :=
  match dir.primary idx with
  | some p => (p.read slot).getD fallback
  | none   => fallback

theorem singlePage_equiv_dualPage (dir : GlobalDirectory) (idx slot fallback : Nat) :
    singlePagePrimitiveValue dir idx slot fallback =
      dualPagePrimitiveValue dir idx slot fallback := by
  unfold singlePagePrimitiveValue dualPagePrimitiveValue
  have hAg := dir.agree idx slot
  cases hp : dir.primary idx with
  | some p => rfl
  | none =>
    rw [hp] at hAg
    cases hs : dir.secondary idx with
    | none => rfl
    | some q =>
      rw [hs] at hAg
      simp [← hAg]

structure BindingContext where
  closed     : Bool
  frozen     : Bool
  fastReady  : Bool
  vmId       : Nat
  fastVal    : Nat

def ContextWellFormed (ctx : BindingContext) (readForVm : Nat → Nat) : Prop :=
  (ctx.fastReady = true → ctx.closed = false ∧ ctx.frozen = false ∧ ctx.fastVal = readForVm ctx.vmId)

def fastOrSlowDispatch (ctx : BindingContext) (readForVm : Nat → Nat) : Option Nat :=
  if ctx.closed then none
  else if ctx.fastReady then some ctx.fastVal
  else some (readForVm ctx.vmId)

def slowOnlyDispatch (ctx : BindingContext) (readForVm : Nat → Nat) : Option Nat :=
  if ctx.closed then none
  else some (readForVm ctx.vmId)

theorem fast_dispatch_equiv_slow_dispatch (ctx : BindingContext) (readForVm : Nat → Nat)
    (hWf : ContextWellFormed ctx readForVm) :
    fastOrSlowDispatch ctx readForVm = slowOnlyDispatch ctx readForVm := by
  unfold fastOrSlowDispatch slowOnlyDispatch
  cases hCl : ctx.closed with
  | true => rfl
  | false =>
    cases hFr : ctx.fastReady with
    | false => rfl
    | true =>
      have ⟨_, _, hEq⟩ := hWf hFr
      simp [hEq]

def freezeContext (ctx : BindingContext) : BindingContext :=
  { ctx with frozen := true, fastReady := false }

def safeCloseContext (ctx : BindingContext) : BindingContext :=
  { ctx with closed := true, frozen := true, fastReady := false }

theorem freeze_preserves_wellFormed (ctx : BindingContext) (readForVm : Nat → Nat) :
    ContextWellFormed (freezeContext ctx) readForVm := by
  intro h; simp [freezeContext] at h

theorem freeze_blocks_fast_read (ctx : BindingContext) :
    (freezeContext ctx).fastReady = false := rfl

theorem safeClose_preserves_wellFormed (ctx : BindingContext) (readForVm : Nat → Nat) :
    ContextWellFormed (safeCloseContext ctx) readForVm := by
  intro h; simp [safeCloseContext] at h

theorem binding_mop_dispatch_sound
    {Args Method Result : Type}
    (generic updated : Multimethod Args Method Result)
    (hSound : generic.CacheSound)
    (args : Args) (res : Result)
    (hCall : generic.call args = .ok (res, updated)) :
    generic.referenceCall args = .ok res ∧ updated.CacheSound :=
  mop_dispatch_cached_eq_reference_and_preserves_soundness generic updated hSound args res hCall

end Gambit.ModernDesign.BindingActivationLaws
