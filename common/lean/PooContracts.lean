import LeanPoo.Proof.Protocol
import LeanPoo.Proof.Refinement
import LeanPoo.Proof.Registry
import LeanPoo.Proof.DispatchProtocol
import LeanPoo.Proof.EmpiricalRefinement
import LeanPoo.Proof.CodeBoundObject
import LeanPoo.Object.MOP
import LeanPoo.Object.CodeBoundMOP
import LeanPoo.Object.CodeBoundModule
import LeanPoo.Object.CodeContractSyntax
import LeanPoo.Verification.ProbeAttestation
import LeanPoo.Verification.ReceiptBridge
import LeanPoo.Functional.ContractJoin
import LeanPoo.Functional.EmpiricalRefutation
import LeanPoo.Functional.ObjectContractEmpirical
import LeanPoo.Prototype.LinearState

/-!
  Thin Gambit SMP facade over `LeanPoo`'s verified public APIs:
    1. `LeanPoo.Proof.Protocol` — `derive_dictionary`-compiled `Protocol`,
       `trace_sound`, `guardMixin`, `strengthenInvMixin`, `stackMixins`,
       `product`, and `DictionaryBridge.toPrototype_compose` laws.
    2. `LeanPoo.Proof.Refinement` — forward-simulation `ProtocolRefinement`
       homomorphisms (`toProtocol`, `trace_sound`, `compose`, `withGuard`,
       `product`).
    3. `LeanPoo.Proof.Registry` — zero-boilerplate single-key (`Patch.set`)
       and batch (`Patch.setMany`) certificate transport.
    4. `LeanPoo.Object.MOP` & `LeanPoo.Proof.DispatchProtocol` — formal
       `C4Dispatch` single- and multiple-dispatch MOP builders, conjunctive
       policy monotonicity, live warming shape-cache protocols, and CLOS
       standard method-combination soundness.
    5. `LeanPoo.Functional.TransformationResources` / `ContractJoin` &
       `LeanPoo.Prototype.LinearState` — composable resource budgets, certified
       contract conjunction, and associative linear-state pipelines.

  Zero duplicated trace inductions, refinement proofs, or registry case splits
  remain in this repository: every proof delegates directly to upstream `LeanPoo`.
-/

namespace Gambit.PooContracts

open LeanPoo.Proof
open LeanPoo.Proof.DispatchProtocol
open LeanPoo.Functional.Transformation
open LeanPoo.Functional.Requirements
open LeanPoo.Prototype
open LeanPoo.Object

universe u v

/-! ## 1. Effect-Trace Invariant Preservation (Upstream `LeanPoo.Proof.Protocol`) -/

export LeanPoo.Proof (
  authorized_trace_preserves_invariant
  authorized_trace_compose_preserves_invariant
)

/-! ## 2. Record-Style `SmpProtocol` Facade (Upstream `LeanPoo.Proof.Protocol`) -/

abbrev SmpProtocol := LeanPoo.Proof.Protocol

namespace SmpProtocol
export LeanPoo.Proof.Protocol (authorized transition)

abbrev toEffectSystem {State Effect : Type} (P : SmpProtocol State Effect) : EffectSystem :=
  LeanPoo.Proof.Protocol.toEffectSystem P

theorem trace_sound
    {State Effect : Type} (P : SmpProtocol State Effect)
    {s0 s1 : State} {tr : List Effect}
    (hInit : P.inv s0)
    (hTr : AuthorizedTrace P.toEffectSystem s0 tr s1) :
    P.inv s1 :=
  LeanPoo.Proof.Protocol.trace_sound P hInit hTr

@[instance_reducible] def product
    {S1 E1 S2 E2 : Type}
    (P1 : SmpProtocol S1 E1) (P2 : SmpProtocol S2 E2) :
    SmpProtocol (S1 × S2) (E1 ⊕ E2) :=
  LeanPoo.Proof.Protocol.product P1 P2

theorem product_trace_sound
    {S1 E1 S2 E2 : Type}
    (P1 : SmpProtocol S1 E1) (P2 : SmpProtocol S2 E2)
    {s0 s1 : S1 × S2} {tr : List (E1 ⊕ E2)}
    (hInit : P1.inv s0.1 ∧ P2.inv s0.2)
    (hTr : AuthorizedTrace (P1.product P2).toEffectSystem s0 tr s1) :
    P1.inv s1.1 ∧ P2.inv s1.2 :=
  LeanPoo.Proof.Protocol.product_trace_sound P1 P2 hInit hTr
end SmpProtocol

export LeanPoo.Proof.Protocol (
  guardMixin
  strengthenInvMixin
  guard_mixin_dictionary_commutes
)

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

/-! ## 3. Protocol Simulation / Refinement (Upstream `LeanPoo.Proof.Refinement`) -/

export LeanPoo.Proof (ProtocolRefinement)

namespace ProtocolRefinement
export LeanPoo.Proof.ProtocolRefinement (
  trace_sound
  compose
)
end ProtocolRefinement

/-! ## 4. Registry Certificate Reuse (Upstream `LeanPoo.Proof.Registry`) -/

export LeanPoo.Proof (
  registryObligations
  registry_patch_preserves_certificate
  registry_batch_preserves_certificate
)

abbrev singleSubsystemObligation
    {Key : Type u} {Value : Key → Type v}
    (k : Key) (P : Value k → Prop) :
    Obligation Key Value :=
  LeanPoo.Proof.singleKeyObligation k P

theorem single_subsystem_unaffected
    {Key : Type u} {Value : Key → Type v} [DecidableEq Key]
    (kObs kPatch : Key) (P : Value kObs → Prop) (v : Value kPatch)
    (hNe : kObs ≠ kPatch) :
    unaffected (singleSubsystemObligation kObs P) (Patch.set kPatch v) :=
  LeanPoo.Proof.single_key_unaffected kObs kPatch P v hNe

theorem subsystem_patch_reuses_untouched_obligation
    {Key : Type u} {Value : Key → Type v} [DecidableEq Key]
    (obj : ProofObject Key Value)
    (cert : Certificate obj)
    (kObs kPatch : Key) (P : Value kObs → Prop) (v : Value kPatch)
    (hMem : singleSubsystemObligation kObs P ∈ obj.obligations)
    (hNe : kObs ≠ kPatch) :
    (singleSubsystemObligation kObs P).holds (append obj (Patch.set kPatch v)).state :=
  LeanPoo.Proof.patch_reuses_untouched_obligation obj cert kObs kPatch P v hMem hNe

/-! ## 5. Functional Resource Budgets, Contract Join & Linear-State Pipelines -/

theorem two_stage_resource_budget_exact
    (stage1 stage2 : ResourceContract) (n : Nat) :
    (stage1.compose stage2).cost.apply n =
      stage1.cost.apply n + stage2.cost.apply (stage1.size.apply n) :=
  resource_compose_cost stage1 stage2 n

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

theorem linear_state_pipeline_assoc
    {α : Type}
    (t3 t2 t1 : α → Except String α) (s0 : α) :
    LinearState.compose (LinearState.compose t3 t2) t1 s0 =
      LinearState.compose t3 (LinearState.compose t2 t1) s0 :=
  LinearState.compose_assoc t3 t2 t1 s0

/-! ## 6. MOP Cache Soundness & Reference Equivalence (Upstream `LeanPoo.Object.MOP`) -/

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

theorem mop_register_preserves_cache_soundness
    {Args Method Result : Type}
    (generic updated : Multimethod Args Method Result)
    (specs : List Specializer) (m : Method)
    (hArity : specs.length = generic.arity)
    (hReg : generic.register specs m = .ok updated) :
    updated.CacheSound :=
  generic.register_sound updated specs m hArity hReg

/-! ## 7. Native Real-Code Contract Algebra, C4 MOP & Slot Invalidation -/

export LeanPoo.Functional.EmpiricalRefutation (
  AdversarialProbeKind
  CodeSubject
  AdversarialProbe
  ProbeObservation
  RefutationReceipt
  RefutationObligation
)

export LeanPoo.Functional.ObjectContract (
  CodeBinding
  CodeBindingDetail
  refineWithCodeRefutation
  refineWithCodeRefutation_accepts_iff
  refineWithCodeRefutation_rejects_mental_model
  refineWithCodeRefutation_rejects_digest_drift
  refineWithCodeRefutation_rejects_vacuous_oracle
)

export LeanPoo.Object (
  CodeContractFamily
  CodeBoundEntry
)

export LeanPoo.Object.CodeBoundEntry (
  CodeSlotKey
  CodeSlotVal
  standardCodeSlotObligation
)

export LeanPoo.Verification (
  parseAttestedProbeLine
  parseAttestedProbes
  parseDomainProofBindings
  auditDomainProofBindings
  isPlaceholderDigest
)

export LeanPoo.Proof (
  CodeBoundProtocol
  CertifiedEmpiricalProtocol
  realCodeSlotObligation
  digest_patch_invalidates_realCodeSlotObligation
  subject_patch_invalidates_realCodeSlotObligation
  probes_patch_invalidates_realCodeSlotObligation
  unrelated_patch_preserves_empirical_obligation
)

end Gambit.PooContracts
