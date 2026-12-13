import LeanPoo.Proof.Reuse
import LeanPoo.Functional.TransformationResources
import LeanPoo.Functional.ContractJoin
import LeanPoo.Prototype.LinearState
import LeanPoo.Object.MultimethodSemantics
import LeanPoo.Object.MultimethodCombination
import LeanPoo.C4.Linearize

/-!
  Shared LeanPoo-powered verification combinators for Gambit SMP formal models.

  Builds directly on LeanPoo's:
    1. `LeanPoo.Proof.Reuse` — modular `ProofObject` / `Obligation` / `Patch`
       certificate transport so independent runtime subsystem fixes reuse
       untouched proofs without re-verification.
    2. `LeanPoo.Functional.TransformationResources` — state-indexed
       `EffectSystem` / `AuthorizedTrace` invariant induction and composable
       affine `ResourceContract` cost/size budgets.
    3. `LeanPoo.Functional.ContractJoin` / `ContractConsequence` — zero-rebuild
       functional `Certified` contract conjunction and implication.
    4. `LeanPoo.Prototype.LinearState` — associative checked linear-state
       transition composition.
-/

namespace Gambit.PooContracts

open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open LeanPoo.Functional.Requirements
open LeanPoo.Prototype
open LeanPoo.Object

universe u v

/-! ## 1. Authorized Effect-Trace Invariant Preservation (Functional EffectSystem) -/

/-- Any state invariant preserved by every authorized single step of a
    `LeanPoo.Functional.Transformation.EffectSystem` is preserved across
    every unbounded finite `AuthorizedTrace`. -/
theorem authorized_trace_preserves_invariant
    {S : EffectSystem.{u, v}}
    (Inv : S.State → Prop)
    (hStep : ∀ s e s', Inv s → S.Authorized s e → S.Transition s e s' → Inv s')
    {s0 s1 : S.State} {tr : List S.Effect}
    (hInit : Inv s0)
    (hTr : AuthorizedTrace S s0 tr s1) :
    Inv s1 := by
  induction hTr with
  | nil _ => exact hInit
  | step hAuth hTrans _ ih =>
    exact ih (hStep _ _ _ hInit hAuth hTrans)

/-- Composing two authorized traces preserves the invariant end-to-end via
    `LeanPoo.Functional.Transformation.authorized_trace_append`. -/
theorem authorized_trace_compose_preserves_invariant
    {S : EffectSystem.{u, v}}
    (Inv : S.State → Prop)
    (hStep : ∀ s e s', Inv s → S.Authorized s e → S.Transition s e s' → Inv s')
    {a b c : S.State} {tr1 tr2 : List S.Effect}
    (hInit : Inv a)
    (h1 : AuthorizedTrace S a tr1 b)
    (h2 : AuthorizedTrace S b tr2 c) :
    Inv c :=
  authorized_trace_preserves_invariant Inv hStep hInit
    (authorized_trace_append h1 h2)

/-! ## 2. Modular Single-Key Subsystem Obligations & Proof Reuse -/

/-- Construct a `LeanPoo.Proof.Obligation` depending exclusively on a single
    runtime subsystem key `k`. Stability under frame-preserving patches is
    discharged automatically once and for all. -/
def singleSubsystemObligation
    {Key : Type u} {Value : Key → Type v}
    (k : Key) (P : Value k → Prop) :
    Obligation Key Value where
  dependencies := [k]
  holds := fun st => P (st k)
  stable := by
    intro before after hSame hHold
    have hk : before k = after k := hSame k (by simp)
    rw [← hk]
    exact hHold

/-- Updating a distinct subsystem key `kPatch ≠ kObs` leaves any single-key
    obligation on `kObs` strictly unaffected. -/
theorem single_subsystem_unaffected
    {Key : Type u} {Value : Key → Type v} [DecidableEq Key]
    (kObs kPatch : Key) (P : Value kObs → Prop) (v : Value kPatch)
    (hNe : kObs ≠ kPatch) :
    unaffected (singleSubsystemObligation kObs P) (Patch.set kPatch v) := by
  intro key hDep hTouched
  have hEq : key = kObs := by simpa [singleSubsystemObligation] using hDep
  have hEq2 : key = kPatch := by simpa [Patch.set] using hTouched
  exact hNe (hEq.symm.trans hEq2)

/-- Updating one subsystem key via `Patch.set` automatically transports every
    untouched single-key obligation in a certified `ProofObject`, requiring fresh
    evidence only for the patched key. -/
theorem subsystem_patch_reuses_untouched_obligation
    {Key : Type u} {Value : Key → Type v} [DecidableEq Key]
    (obj : ProofObject Key Value)
    (cert : Certificate obj)
    (kObs kPatch : Key) (P : Value kObs → Prop) (v : Value kPatch)
    (hMem : singleSubsystemObligation kObs P ∈ obj.obligations)
    (hNe : kObs ≠ kPatch) :
    (singleSubsystemObligation kObs P).holds (append obj (Patch.set kPatch v)).state :=
  reuse obj (Patch.set kPatch v) cert (singleSubsystemObligation kObs P) hMem
    (single_subsystem_unaffected kObs kPatch P v hNe)

/-! ## 3. Functional Composable Resource Budgets & Contract Conjunction -/

/-- Exact cost bound for a two-stage SMP protocol whose stages carry
    `LeanPoo.Functional.Transformation.ResourceContract` budgets. -/
theorem two_stage_resource_budget_exact
    (stage1 stage2 : ResourceContract) (n : Nat) :
    (stage1.compose stage2).cost.apply n =
      stage1.cost.apply n + stage2.cost.apply (stage1.size.apply n) :=
  resource_compose_cost stage1 stage2 n

/-- Combining two independently certified functional contracts over the same
    factory family preserves the shared factories and entails any joint
    postcondition without re-executing preparation. -/
def joinAndEntailCertified
    {Context : Type u} {Key : Type v} {Value : Context → Key → Type u}
    {keys : List Key}
    {Left Right Joint : ∀ c, Results Value c keys → Prop}
    (cLeft : Certified keys Left)
    (cRight : Certified keys Right)
    (hSame : cLeft.factories = cRight.factories)
    (hDerive : ∀ c data, Left c data ∧ Right c data → Joint c data) :
    Certified keys Joint :=
  (cLeft.conjoin cRight hSame).entails Joint hDerive

theorem join_and_entail_preserves_factories
    {Context : Type u} {Key : Type v} {Value : Context → Key → Type u}
    {keys : List Key}
    {Left Right Joint : ∀ c, Results Value c keys → Prop}
    (cLeft : Certified keys Left)
    (cRight : Certified keys Right)
    (hSame : cLeft.factories = cRight.factories)
    (hDerive : ∀ c data, Left c data ∧ Right c data → Joint c data) :
    (joinAndEntailCertified cLeft cRight hSame hDerive).factories = cLeft.factories :=
  rfl

/-! ## 4. Prototype Linear-State Composition Associativity -/

/-- Checked three-stage linear-state transitions compose associatively via
    `LeanPoo.Prototype.LinearState.compose_assoc`. -/
theorem linear_state_pipeline_assoc
    {α : Type}
    (t3 t2 t1 : α → Except String α) (s0 : α) :
    LinearState.compose (LinearState.compose t3 t2) t1 s0 =
      LinearState.compose t3 (LinearState.compose t2 t1) s0 :=
  LinearState.compose_assoc t3 t2 t1 s0

/-! ## 5. MOP Single- & Multiple-Dispatch Cache Soundness & Reference Equivalence -/

/-- Any MOP generic (single-dispatch `arity = 1` or multiple-dispatch `arity ≥ 2`)
    with a sound shape cache produces the exact same result as uncached
    lexicographic C4 precedence resolution (`Multimethod.referenceCall`) and
    preserves `CacheSound` on the updated table. -/
theorem mop_dispatch_cached_eq_reference_and_preserves_soundness
    {Args Method Result : Type}
    (generic updated : Multimethod Args Method Result)
    (hSound : generic.CacheSound)
    (args : Args) (res : Result)
    (hCall : generic.call args = .ok (res, updated)) :
    generic.referenceCall args = .ok res ∧ updated.CacheSound := by
  have hRef := generic.call_correct hSound args
  rw [hCall] at hRef
  simp only [Except.map] at hRef
  exact ⟨hRef.symm, generic.call_preserves hSound args res updated hCall⟩

/-- Registering a new method specialization into a MOP generic resets the
    shape cache cleanly, guaranteeing `CacheSound` on the updated generic. -/
theorem mop_register_preserves_cache_soundness
    {Args Method Result : Type}
    (generic updated : Multimethod Args Method Result)
    (specs : List Specializer) (m : Method)
    (hArity : specs.length = generic.arity)
    (hReg : generic.register specs m = .ok updated) :
    updated.CacheSound :=
  generic.register_sound updated specs m hArity hReg

end Gambit.PooContracts
