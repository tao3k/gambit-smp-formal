import LeanPoo.Proof.Reuse
import LeanPoo.Functional.TransformationResources
import LeanPoo.Functional.ContractJoin
import LeanPoo.Prototype.LinearState
import LeanPoo.Prototype.MVP
import LeanPoo.Deriving.DictionaryCompiler
import LeanPoo.Object.MultimethodSemantics
import LeanPoo.Object.MultimethodCombination
import LeanPoo.C4.Linearize

/-!
  Shared LeanPoo-powered verification combinators and record-style protocol
  prototypes for Gambit SMP formal models.

  Builds directly on LeanPoo's public APIs:
    1. `LeanPoo.Deriving.DictionaryCompiler` (`derive_dictionary`) +
       `LeanPoo.Prototype.Proto` — record-style `SmpProtocol` prototype class
       with composable mixins (`strengthenInvMixin`, `guardMixin`, `product`)
       and kernel-proven `DictionaryBridge.toPrototype_compose` laws.
    2. `LeanPoo.Functional.TransformationResources` — generic `SmpProtocol.trace_sound`
       eliminating per-file `AuthorizedTrace` induction boilerplate, plus
       composable affine `ResourceContract` cost/size budgets.
    3. `LeanPoo.Proof.Reuse` — generic `registry_patch_preserves_certificate`
       eliminating manual per-subsystem case splits on `ProofObject` patches.
    4. `LeanPoo.Functional.ContractJoin` — zero-rebuild `Certified` contract
       conjunction and entailment.
    5. `LeanPoo.Prototype.LinearState` — associative linear-state pipelines.
    6. `LeanPoo.Object.MultimethodSemantics` / `MultimethodCombination` —
       single- and multiple-dispatch MOP cache soundness & reference equivalence.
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

/-! ## 2. Record-Style `SmpProtocol` Prototype Class (`derive_dictionary` + Mixins) -/

/-- Record-style prototype specification of an unbounded SMP concurrency protocol.
    Compiled via LeanPoo's `derive_dictionary` into dependent fields with a
    kernel-proven `DictionaryBridge` that commutes with `Prototype.compose`. -/
class SmpProtocol (State Effect : Type) where
  inv        : State → Prop
  authorized : State → Effect → Prop
  transition : State → Effect → State → Prop
  step_sound : ∀ s e s', inv s → authorized s e → transition s e s' → inv s'

derive_dictionary SmpProtocol

/-- Convert any record-style `SmpProtocol` into a LeanPoo `EffectSystem`. -/
def SmpProtocol.toEffectSystem {State Effect : Type} (P : SmpProtocol State Effect) :
    EffectSystem where
  State      := State
  Effect     := Effect
  Authorized := P.authorized
  Transition := P.transition

/-- Single universal theorem: EVERY `SmpProtocol` automatically preserves its
    invariant across arbitrary unbounded `AuthorizedTrace`s without duplicating
    trace induction in domain files. -/
theorem SmpProtocol.trace_sound
    {State Effect : Type} (P : SmpProtocol State Effect)
    {s0 s1 : State} {tr : List Effect}
    (hInit : P.inv s0)
    (hTr : AuthorizedTrace P.toEffectSystem s0 tr s1) :
    P.inv s1 :=
  authorized_trace_preserves_invariant (S := P.toEffectSystem) P.inv P.step_sound hInit hTr

/-- Prototype mixin: tighten a protocol's authorization guard while preserving
    `step_sound` automatically (analogous to Scheme POO inherited method wrapping). -/
@[instance_reducible] def guardMixin {State Effect : Type} (extraGuard : State → Effect → Prop) :
    Proto (SmpProtocol State Effect) (SmpProtocol State Effect) (SmpProtocol State Effect) :=
  fun _ inherited =>
    { inv        := inherited.inv
      authorized := fun s e => inherited.authorized s e ∧ extraGuard s e
      transition := inherited.transition
      step_sound := fun s e s' hInv hAuth hTr =>
        inherited.step_sound s e s' hInv hAuth.1 hTr }

/-- Prototype mixin: conjoin an additional inductive invariant `extraInv` onto
    any inherited `SmpProtocol`, narrowing transitions with `stepFilter` so
    `extraInv` is preserved automatically without repeating base proofs. -/
@[instance_reducible] def strengthenInvMixin
    {State Effect : Type}
    (extraInv : State → Prop)
    (stepFilter : State → Effect → State → Prop)
    (hExtra : ∀ s e s', extraInv s → stepFilter s e s' → extraInv s') :
    Proto (SmpProtocol State Effect) (SmpProtocol State Effect) (SmpProtocol State Effect) :=
  fun _ inherited =>
    { inv        := fun s => inherited.inv s ∧ extraInv s
      authorized := inherited.authorized
      transition := fun s e s' => inherited.transition s e s' ∧ stepFilter s e s'
      step_sound := fun s e s' hInv hAuth hTr =>
        ⟨inherited.step_sound s e s' hInv.1 hAuth hTr.1,
         hExtra s e s' hInv.2 hTr.2⟩ }

/-- Guard-only mixin composition commutes with LeanPoo's generated dictionary
    field representation via `DictionaryBridge.toPrototype_compose`. -/
theorem guard_mixin_dictionary_commutes
    {State Effect : Type}
    (g1 g2 : State → Effect → Prop) :
    let bridge := SmpProtocol.dictionaryBridge (State := State) (Effect := Effect)
    bridge.toPrototype bridge bridge (compose (guardMixin g2) (guardMixin g1)) =
      compose (bridge.toPrototype bridge bridge (guardMixin g2))
              (bridge.toPrototype bridge bridge (guardMixin g1)) :=
  DictionaryBridge.toPrototype_compose _ _ _ _ _ _

/-- Composing two guard mixins onto a base `SmpProtocol` preserves the base
    invariant across all unbounded traces whose steps satisfy both guards. -/
theorem guard_mixin_compose_trace_sound
    {State Effect : Type}
    (base : SmpProtocol State Effect)
    (g1 g2 : State → Effect → Prop)
    {s0 s1 : State} {tr : List Effect}
    (hInit : base.inv s0)
    (hTr : AuthorizedTrace
      ((compose (guardMixin g2) (guardMixin g1)) base base).toEffectSystem s0 tr s1) :
    base.inv s1 :=
  ((compose (guardMixin g2) (guardMixin g1)) base base).trace_sound hInit hTr

/-- Independent product combinator: composes two `SmpProtocol` records over
    disjoint state spaces into a single joint `SmpProtocol` with automatic
    conjunctive invariant preservation and zero proof duplication. -/
@[instance_reducible] def SmpProtocol.product
    {S1 E1 S2 E2 : Type}
    (P1 : SmpProtocol S1 E1) (P2 : SmpProtocol S2 E2) :
    SmpProtocol (S1 × S2) (E1 ⊕ E2) where
  inv := fun s => P1.inv s.1 ∧ P2.inv s.2
  authorized := fun s e =>
    match e with
    | .inl e1 => P1.authorized s.1 e1
    | .inr e2 => P2.authorized s.2 e2
  transition := fun s e s' =>
    match e with
    | .inl e1 => P1.transition s.1 e1 s'.1 ∧ s'.2 = s.2
    | .inr e2 => P2.transition s.2 e2 s'.2 ∧ s'.1 = s.1
  step_sound := by
    intro s e s' hInv hAuth hTr
    cases e with
    | inl e1 =>
      exact ⟨P1.step_sound s.1 e1 s'.1 hInv.1 hAuth hTr.1, hTr.2 ▸ hInv.2⟩
    | inr e2 =>
      exact ⟨hTr.2 ▸ hInv.1, P2.step_sound s.2 e2 s'.2 hInv.2 hAuth hTr.1⟩

/-- Product of two `SmpProtocol`s automatically preserves both subsystem
    invariants over arbitrary interleaved traces. -/
theorem SmpProtocol.product_trace_sound
    {S1 E1 S2 E2 : Type}
    (P1 : SmpProtocol S1 E1) (P2 : SmpProtocol S2 E2)
    {s0 s1 : S1 × S2} {tr : List (E1 ⊕ E2)}
    (hInit : P1.inv s0.1 ∧ P2.inv s0.2)
    (hTr : AuthorizedTrace (P1.product P2).toEffectSystem s0 tr s1) :
    P1.inv s1.1 ∧ P2.inv s1.2 :=
  (P1.product P2).trace_sound hInit hTr

/-! ## 2b. Protocol Simulation / Refinement Homomorphisms (Zero-Boilerplate Trait Instantiation) -/

/-- Forward simulation / refinement homomorphism from a concrete runtime state
    machine `(cAuth, cTrans)` onto an abstract architectural trait `abs : SmpProtocol AS AE`.
    Every concrete authorized step either stutters on the projection (`project s' = project s`)
    or simulates an authorized abstract step of `abs`. -/
structure ProtocolRefinement
    {CS CE AS AE : Type}
    (cAuth : CS → CE → Prop)
    (cTrans : CS → CE → CS → Prop)
    (abs : SmpProtocol AS AE) where
  project : CS → AS
  sim : ∀ s e s',
    abs.inv (project s) → cAuth s e → cTrans s e s' →
    project s' = project s ∨
      ∃ ae, abs.authorized (project s) ae ∧ abs.transition (project s) ae (project s')

/-- Any `ProtocolRefinement` automatically yields a concrete `SmpProtocol`
    whose invariant is the pullback `abs.inv ∘ project`. -/
@[instance_reducible] def ProtocolRefinement.toSmpProtocol
    {CS CE AS AE : Type}
    {cAuth : CS → CE → Prop} {cTrans : CS → CE → CS → Prop}
    {abs : SmpProtocol AS AE}
    (R : ProtocolRefinement cAuth cTrans abs) : SmpProtocol CS CE where
  inv        := fun s => abs.inv (R.project s)
  authorized := cAuth
  transition := cTrans
  step_sound := by
    intro s e s' hInv hAuth hTr
    rcases R.sim s e s' hInv hAuth hTr with hStut | ⟨ae, hA, hT⟩
    · rw [hStut]; exact hInv
    · exact abs.step_sound _ _ _ hInv hA hT

/-- Every concrete subsystem refining an abstract architectural trait `abs`
    automatically inherits `abs.inv` across arbitrary unbounded traces. -/
theorem ProtocolRefinement.trace_sound
    {CS CE AS AE : Type}
    {cAuth : CS → CE → Prop} {cTrans : CS → CE → CS → Prop}
    {abs : SmpProtocol AS AE}
    (R : ProtocolRefinement cAuth cTrans abs)
    {s0 s1 : CS} {tr : List CE}
    (hInit : abs.inv (R.project s0))
    (hTr : AuthorizedTrace R.toSmpProtocol.toEffectSystem s0 tr s1) :
    abs.inv (R.project s1) :=
  R.toSmpProtocol.trace_sound hInit hTr

/-- Transitive composition of two protocol refinements `C → M → A`. -/
def ProtocolRefinement.compose
    {S1 E1 S2 E2 S3 E3 : Type}
    {a1 : S1 → E1 → Prop} {t1 : S1 → E1 → S1 → Prop}
    {a2 : S2 → E2 → Prop} {t2 : S2 → E2 → S2 → Prop}
    {abs : SmpProtocol S3 E3}
    (R2 : ProtocolRefinement a2 t2 abs)
    (R1 : ProtocolRefinement a1 t1 R2.toSmpProtocol) :
    ProtocolRefinement a1 t1 abs where
  project := fun s => R2.project (R1.project s)
  sim := by
    intro s e s' hInv hAuth hTr
    rcases R1.sim s e s' hInv hAuth hTr with hStut1 | ⟨e2, hA2, hT2⟩
    · left; exact congrArg R2.project hStut1
    · exact R2.sim (R1.project s) e2 (R1.project s') hInv hA2 hT2

/-! ## 3. Modular Single-Key Subsystem Obligations & Generic Registry Proof Reuse -/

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

/-- Build a uniform list of single-key obligations for any finite subsystem
    registry. -/
def registryObligations
    {Key : Type u} {Value : Key → Type v}
    (keys : List Key) (invs : ∀ k, Value k → Prop) :
    List (Obligation Key Value) :=
  keys.map fun k => singleSubsystemObligation k (invs k)

/-- Universal zero-boilerplate certificate transport for ANY `N`-subsystem
    registry: patching any single key `kPatch` with a valid `nextVal` reuses
    every untouched subsystem's proof via `LeanPoo.Proof.close` with ZERO
    per-subsystem case splits. -/
theorem registry_patch_preserves_certificate
    {Key : Type u} {Value : Key → Type v} [DecidableEq Key]
    (keys : List Key) (invs : ∀ k, Value k → Prop)
    (obj : ProofObject Key Value)
    (hObls : obj.obligations = registryObligations keys invs)
    (cert : Certificate obj)
    (kPatch : Key) (nextVal : Value kPatch)
    (hNextInv : invs kPatch nextVal) :
    Certificate (append obj (Patch.set kPatch nextVal)) := by
  apply close obj (Patch.set kPatch nextVal) cert
  · intro obl hMem hAff
    rw [hObls, registryObligations, List.mem_map] at hMem
    rcases hMem with ⟨k, _, rfl⟩
    by_cases hEq : k = kPatch
    · subst hEq
      simpa [singleSubsystemObligation, append, Patch.set] using hNextInv
    · exact False.elim
        (hAff (single_subsystem_unaffected (Value := Value) k kPatch (invs k) nextVal hEq))
  · intro obl hAdded
    simp [Patch.set] at hAdded

/-! ## 4. Functional Composable Resource Budgets & Contract Conjunction -/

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

/-! ## 5. Prototype Linear-State Composition Associativity -/

/-- Checked three-stage linear-state transitions compose associatively via
    `LeanPoo.Prototype.LinearState.compose_assoc`. -/
theorem linear_state_pipeline_assoc
    {α : Type}
    (t3 t2 t1 : α → Except String α) (s0 : α) :
    LinearState.compose (LinearState.compose t3 t2) t1 s0 =
      LinearState.compose t3 (LinearState.compose t2 t1) s0 :=
  LinearState.compose_assoc t3 t2 t1 s0

/-! ## 6. MOP Single- & Multiple-Dispatch Cache Soundness & Reference Equivalence -/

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
