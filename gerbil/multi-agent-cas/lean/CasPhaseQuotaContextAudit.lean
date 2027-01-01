import LeanPoo.Business.Metatheory
import LeanPoo.Business.Composition
import LeanPoo.Business.Monitor
import LeanPoo.Business.Relational
import LeanPoo.Business.Strategy
import CasBusinessLogicAudit

/-!
  Gerbil Multi-Agent CAS Phase-Tower, Tenured-Quota, Context-Isolation & Layer-2
  Expansion Business-Logic Formal Audit (`GerbilCasFormal.CasPhaseQuotaContextAudit`).

  Applies `LeanPoo.Business` (`Interface`, `Combinators`, `Projection`, `Syntax`,
  `Metatheory`, `Strategy`) to Round 13 production vulnerabilities across
  `:std/make/cas` (`cas.ss`, `make.ss`, `projection.ss`, `store.ss`, `sharding.ss`,
  `test-cache.ss`, `gxtest.ss`):

  1. **5-Layer Multi-Tenant CAS Policy Refinement Stack (`business_refine`)**:
     - Layer 0 (`basePhaseQuotaSpec`): Two-tenant `(tenantA, tenantB)` CAS model
       tracking Flatt phase-tower `for-syntax` runtime `.o1` vs phi-0 early cutoff,
       generational `tenured` inline-manifest quota & pinned-root conservation,
       `gxtest` Layer-2 expansion hermeticity & pre/post torn-commit gate, and
       per-shard L2 quarantine epoch gating.
     - Layer 1 (`sealed_rule` `forSyntaxPhaseTowerGuard`): Stage-0 & Layer-2 cache
       reuse requires matching `for-syntax` runtime `.o1` version while permitting
       phi-0 runtime changes (preserving Semantic Early Cutoff!).
     - Layer 2 (`sealed_rule` `tenuredInlineQuotaGuard`): Generational GC MUST
       reclaim unpinned aged `tenured` inline manifests above quota while never
       evicting pinned worktree roots.
     - Layer 3 (`sealed_rule` `layer2ExpansionTornAndHermeticGuard`): Layer-2
       `gxtest` expansion publication requires hermetic source (`nh = false`) and
       exact pre/post expansion-key match.
     - Layer 4 (`sealed_rule` `shardEpochGateGuard`): Per-shard `.o` publication
       requires `liveEpoch = preShardEpoch`.
     - Layer 5 (`withConservation` + `threat_query` + `contract:`): Conserves
       pinned tenured roots across GC and closes the 6-service Assume-Guarantee DAG.
  2. **O(1) Cross-Tenant Non-Interference Transfer**:
     Proved once on `basePhaseQuotaSpec` and transferred across all 5 layers via
     `BusinessRefines.preserves_nonInterference`.
  3. **4 Constructive Kernel Refutations (`refuteBusinessThreats`)**:
     - R13-2: `for-syntax` pure phi-0 helper runtime edit poisons Stage-0 / Layer-2.
     - R13-3A: `gxtest` Layer-2 expansion torn-commit publish without post-key check.
     - R13-4: Unpinned `tenured` inline-only manifests bypass GC forever.
     - R13-6: Per-shard `.o` publish ignores mid-compile L2 epoch quarantine.
  4. **2 Constructive Relational Key-Confusion Disproofs (`refuteEconomicLaw`)**:
     - R13-1: `cas-make-module-deps-lookup` omits `(pkgPrefix, libdir, loadPath, tcEpoch)`.
     - R13-3C & R13-5: `gxtest` basename aliasing (`sub1/t` vs `sub2/t`) & skipped
       symlinked `extra-inputs`.
  5. **6-Service Assume-Guarantee Closure (`checkBusinessClosure`)** &
     **Strategy Routing (`LeanPoo.Business.Strategy`)**.
-/

namespace GerbilCasFormal.CasPhaseQuotaContextAudit

open LeanPoo.Prototype
open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open LeanPoo.Verification
open LeanPoo.Business
open LeanPoo.Business.Metatheory
open LeanPoo.Quint
open LeanPoo.Quint.Ir
open scoped LeanPoo.Business.Syntax

/-! ## 1. Multi-Tenant Phase-Tower, Quota & Layer-2 Expansion Domain Model -/

inductive Tenant where
  | tenantA
  | tenantB
  deriving DecidableEq, Repr

structure PhaseQuotaSlot where
  phi0RuntimeVer         : Nat
  forSyntaxRuntimeVer    : Nat
  cachedForSyntaxVer     : Nat
  staleMacroHit          : Bool
  pinnedTenuredInline    : Nat
  unpinnedTenuredInline  : Nat
  tenuredBudget          : Nat
  tenuredQuotaViolated   : Bool
  preExpandKey           : Nat
  liveExpandKey          : Nat
  sourceNonHermetic      : Bool
  badLayer2Published     : Bool
  tcEpoch                : Nat
  preShardEpoch          : Nat
  staleShardPublished    : Bool
  deriving DecidableEq, Repr

structure MultiTenantPhaseState where
  slotA : PhaseQuotaSlot
  slotB : PhaseQuotaSlot
  deriving DecidableEq, Repr

inductive PhaseQuotaAction where
  | mutatePhi0Runtime (newVer : Nat)
  | mutateForSyntaxRuntime (newVer : Nat)
  | lookupStage0OrLayer2 (hashForSyntaxRt : Bool)
  | promoteUnpinnedInline
  | runTenuredGc (evictTenuredInline : Bool)
  | startLayer2Expand (nonHermetic : Bool)
  | mutateExpandInput (newKey : Nat)
  | publishLayer2Expand (postKey : Nat) (hermetic : Bool)
  | startShardCompile
  | bumpEpoch
  | publishShard (postEpoch : Nat)
  deriving DecidableEq, Repr

structure PhaseQuotaEffect where
  tenant : Tenant
  action : PhaseQuotaAction
  deriving DecidableEq, Repr

def slotOf (s : MultiTenantPhaseState) (t : Tenant) : PhaseQuotaSlot :=
  match t with
  | .tenantA => s.slotA
  | .tenantB => s.slotB

def slotInv (sl : PhaseQuotaSlot) : Prop :=
  sl.staleMacroHit = false ∧
  sl.tenuredQuotaViolated = false ∧
  sl.badLayer2Published = false ∧
  sl.staleShardPublished = false ∧
  sl.tcEpoch ≥ 1

def multiTenantPhaseInv (s : MultiTenantPhaseState) : Prop :=
  slotInv s.slotA ∧ slotInv s.slotB

def applyPhaseAction (sl : PhaseQuotaSlot) (act : PhaseQuotaAction) (sl' : PhaseQuotaSlot) : Prop :=
  match act with
  | .mutatePhi0Runtime newVer =>
      -- Pure phi-0 runtime change does NOT invalidate Stage-0 / Layer-2 macro expansion!
      sl' = { sl with phi0RuntimeVer := newVer }
  | .mutateForSyntaxRuntime newVer =>
      sl' = { sl with forSyntaxRuntimeVer := newVer }
  | .lookupStage0OrLayer2 hashForSyntaxRt =>
      if hashForSyntaxRt then
        -- Hardened R13-2: detects for-syntax runtime drift and refreshes cached expansion.
        sl' = { sl with cachedForSyntaxVer := sl.forSyntaxRuntimeVer }
      else
        -- Buggy: skips `helper~0.o1`, serving stale macro expansion whenever versions differ!
        let stale := !(decide (sl.cachedForSyntaxVer = sl.forSyntaxRuntimeVer))
        sl' = { sl with staleMacroHit := sl.staleMacroHit || stale }
  | .promoteUnpinnedInline =>
      sl' = { sl with unpinnedTenuredInline := sl.unpinnedTenuredInline + 1 }
  | .runTenuredGc evictTenuredInline =>
      if evictTenuredInline then
        -- Hardened R13-4: reclaims unpinned aged tenured inline manifests down to budget
        -- while conserving `pinnedTenuredInline` untouched.
        let kept := min sl.unpinnedTenuredInline sl.tenuredBudget
        sl' = { sl with unpinnedTenuredInline := kept }
      else
        -- Buggy: skips tenured inline manifests even when over budget!
        let over := decide (sl.unpinnedTenuredInline > sl.tenuredBudget)
        sl' = { sl with tenuredQuotaViolated := sl.tenuredQuotaViolated || over }
  | .startLayer2Expand nonHermetic =>
      sl' = { sl with
        preExpandKey := sl.liveExpandKey
        sourceNonHermetic := nonHermetic }
  | .mutateExpandInput newKey =>
      sl' = { sl with liveExpandKey := newKey }
  | .publishLayer2Expand postKey hermetic =>
      postKey = sl.liveExpandKey ∧
      hermetic = !sl.sourceNonHermetic ∧
      let bad := !(decide (postKey = sl.preExpandKey ∧ hermetic = true))
      sl' = { sl with badLayer2Published := sl.badLayer2Published || bad }
  | .startShardCompile =>
      sl' = { sl with preShardEpoch := sl.tcEpoch }
  | .bumpEpoch =>
      sl' = { sl with tcEpoch := sl.tcEpoch + 1 }
  | .publishShard postEpoch =>
      postEpoch = sl.tcEpoch ∧
      let bad := !(decide (postEpoch = sl.preShardEpoch))
      sl' = { sl with staleShardPublished := sl.staleShardPublished || bad }

def phaseBaseAuthorized (s : MultiTenantPhaseState) (e : PhaseQuotaEffect) : Prop :=
  let sl := slotOf s e.tenant
  match e.action with
  | .mutatePhi0Runtime _ => True
  | .mutateForSyntaxRuntime _ => True
  | .lookupStage0OrLayer2 hashForSyntaxRt => hashForSyntaxRt = true
  | .promoteUnpinnedInline => True
  | .runTenuredGc evictTenuredInline => evictTenuredInline = true
  | .startLayer2Expand _ => True
  | .mutateExpandInput _ => True
  | .publishLayer2Expand postKey hermetic =>
      postKey = sl.preExpandKey ∧ hermetic = true
  | .startShardCompile => True
  | .bumpEpoch => True
  | .publishShard postEpoch => postEpoch = sl.preShardEpoch

def phaseTransition (s : MultiTenantPhaseState) (e : PhaseQuotaEffect) (s' : MultiTenantPhaseState) : Prop :=
  match e.tenant with
  | .tenantA => ∃ sl', applyPhaseAction s.slotA e.action sl' ∧ s' = { s with slotA := sl' }
  | .tenantB => ∃ sl', applyPhaseAction s.slotB e.action sl' ∧ s' = { s with slotB := sl' }

theorem applyPhaseAction_safe (sl sl' : PhaseQuotaSlot) (act : PhaseQuotaAction)
    (hInv : slotInv sl)
    (hAuth : match act with
      | .mutatePhi0Runtime _ => True
      | .mutateForSyntaxRuntime _ => True
      | .lookupStage0OrLayer2 hashForSyntaxRt => hashForSyntaxRt = true
      | .promoteUnpinnedInline => True
      | .runTenuredGc evictTenuredInline => evictTenuredInline = true
      | .startLayer2Expand _ => True
      | .mutateExpandInput _ => True
      | .publishLayer2Expand postKey hermetic =>
          postKey = sl.preExpandKey ∧ hermetic = true
      | .startShardCompile => True
      | .bumpEpoch => True
      | .publishShard postEpoch => postEpoch = sl.preShardEpoch)
    (hStep : applyPhaseAction sl act sl') :
    slotInv sl' := by
  rcases hInv with ⟨hMac, hQuota, hL2, hSh, hEp⟩
  cases act with
  | mutatePhi0Runtime _ =>
      subst hStep; exact ⟨hMac, hQuota, hL2, hSh, hEp⟩
  | mutateForSyntaxRuntime _ =>
      subst hStep; exact ⟨hMac, hQuota, hL2, hSh, hEp⟩
  | lookupStage0OrLayer2 hashForSyntaxRt =>
      subst hAuth
      dsimp only [applyPhaseAction] at hStep
      subst hStep
      exact ⟨hMac, hQuota, hL2, hSh, hEp⟩
  | promoteUnpinnedInline =>
      subst hStep; exact ⟨hMac, hQuota, hL2, hSh, hEp⟩
  | runTenuredGc evictTenuredInline =>
      subst hAuth
      dsimp only [applyPhaseAction] at hStep
      subst hStep
      exact ⟨hMac, hQuota, hL2, hSh, hEp⟩
  | startLayer2Expand _ =>
      subst hStep; exact ⟨hMac, hQuota, hL2, hSh, hEp⟩
  | mutateExpandInput _ =>
      subst hStep; exact ⟨hMac, hQuota, hL2, hSh, hEp⟩
  | publishLayer2Expand postKey hermetic =>
      rcases hStep with ⟨_, _, rfl⟩
      rcases hAuth with ⟨hK, hH⟩
      refine ⟨hMac, hQuota, ?_, hSh, hEp⟩
      simp [hL2, hK, hH]
  | startShardCompile =>
      subst hStep; exact ⟨hMac, hQuota, hL2, hSh, hEp⟩
  | bumpEpoch =>
      subst hStep; exact ⟨hMac, hQuota, hL2, hSh, by dsimp only; omega⟩
  | publishShard postEpoch =>
      rcases hStep with ⟨_, rfl⟩
      refine ⟨hMac, hQuota, hL2, ?_, hEp⟩
      simp [hSh, hAuth]

/-- Layer 0: Base Multi-Tenant Phase-Tower / Tenured-Quota / Layer-2 `BusinessSpec`. -/
def basePhaseQuotaSpec : BusinessSpec MultiTenantPhaseState PhaseQuotaEffect :=
  { name := "gerbil-cas-phase-quota-base"
    protocol :=
      { inv := multiTenantPhaseInv
        authorized := phaseBaseAuthorized
        transition := phaseTransition
        step_sound := by
          intro s e s' hInv hAuth hStep
          rcases hInv with ⟨hA, hB⟩
          cases hT : e.tenant with
          | tenantA =>
              unfold phaseTransition at hStep; rw [hT] at hStep
              rcases hStep with ⟨sl', hAct, rfl⟩
              unfold phaseBaseAuthorized slotOf at hAuth; rw [hT] at hAuth
              exact ⟨applyPhaseAction_safe _ _ _ hA hAuth hAct, hB⟩
          | tenantB =>
              unfold phaseTransition at hStep; rw [hT] at hStep
              rcases hStep with ⟨sl', hAct, rfl⟩
              unfold phaseBaseAuthorized slotOf at hAuth; rw [hT] at hAuth
              exact ⟨hA, applyPhaseAction_safe _ _ _ hB hAuth hAct⟩ } }

/-! ## 2. 5-Layer Declarative `business_refine` Policy Stack -/

def forSyntaxPhaseTowerGuard : SealedGuard MultiTenantPhaseState PhaseQuotaEffect :=
  sealed_rule "for-syntax-phase-tower-rt-digest" (_s : MultiTenantPhaseState) (e : PhaseQuotaEffect)
    reason: "Stage-0 and gxtest Layer-2 expansion keys must hash ~0.o1 of for-syntax deps"
    :- match e.action with
       | .lookupStage0OrLayer2 hashForSyntaxRt => hashForSyntaxRt = true
       | _ => True

def tenuredInlineQuotaGuard : SealedGuard MultiTenantPhaseState PhaseQuotaEffect :=
  sealed_rule "tenured-inline-manifest-quota-gc" (_s : MultiTenantPhaseState) (e : PhaseQuotaEffect)
    reason: "cas-gc-incremental! must reclaim unpinned aged tenured inline manifests above budget"
    :- match e.action with
       | .runTenuredGc evictTenuredInline => evictTenuredInline = true
       | _ => True

def layer2ExpansionTornAndHermeticGuard : SealedGuard MultiTenantPhaseState PhaseQuotaEffect :=
  sealed_rule "gxtest-layer2-torn-and-hermetic-gate" (s : MultiTenantPhaseState) (e : PhaseQuotaEffect)
    reason: "cas-gxtest-publish-expand! must reject non-hermetic sources and pre!=post torn keys"
    :- match e.action with
       | .publishLayer2Expand postKey hermetic =>
           postKey = (slotOf s e.tenant).preExpandKey ∧ hermetic = true
       | _ => True

def shardEpochGateGuard : SealedGuard MultiTenantPhaseState PhaseQuotaEffect :=
  sealed_rule "gvm-shard-l2-epoch-gate" (s : MultiTenantPhaseState) (e : PhaseQuotaEffect)
    reason: "cas-compile-sharded-c-files! must abort shard publish if tc-epoch advanced mid-compile"
    :- match e.action with
       | .publishShard postEpoch => postEpoch = (slotOf s e.tenant).preShardEpoch
       | _ => True

/-- Conservation law: pinned worktree tenured roots across both tenants are strictly
    conserved by every authorized action (GC never evicts pinned roots). -/
def pinnedTenuredRootsConservation : ConservationLaw MultiTenantPhaseState :=
  { name := "pinned-tenured-roots-conserved"
    total := fun s => (s.slotA.pinnedTenuredInline + s.slotB.pinnedTenuredInline : Int) }

def staleMacroThreat : ThreatGoal MultiTenantPhaseState :=
  threat_query "for-syntax-stale-macro-hit" (s : MultiTenantPhaseState)
    severity: "critical"
    ?- (s.slotA.staleMacroHit || s.slotB.staleMacroHit)

def tenuredQuotaLeakThreat : ThreatGoal MultiTenantPhaseState :=
  threat_query "tenured-inline-manifest-quota-leak" (s : MultiTenantPhaseState)
    severity: "high"
    ?- (s.slotA.tenuredQuotaViolated || s.slotB.tenuredQuotaViolated)

def badLayer2Threat : ThreatGoal MultiTenantPhaseState :=
  threat_query "gxtest-layer2-torn-or-nonhermetic-publish" (s : MultiTenantPhaseState)
    severity: "critical"
    ?- (s.slotA.badLayer2Published || s.slotB.badLayer2Published)

def staleShardThreat : ThreatGoal MultiTenantPhaseState :=
  threat_query "gvm-shard-stale-epoch-publish" (s : MultiTenantPhaseState)
    severity: "critical"
    ?- (s.slotA.staleShardPublished || s.slotB.staleShardPublished)

def hardenedPhaseQuotaSpec : BusinessSpec MultiTenantPhaseState PhaseQuotaEffect :=
  business_refine basePhaseQuotaSpec where
    sealed_guard: forSyntaxPhaseTowerGuard
    sealed_guard: tenuredInlineQuotaGuard
    sealed_guard: layer2ExpansionTornAndHermeticGuard
    sealed_guard: shardEpochGateGuard
    conservation: pinnedTenuredRootsConservation total: 2
    threat:       staleMacroThreat
    threat:       tenuredQuotaLeakThreat
    threat:       badLayer2Threat
    threat:       staleShardThreat
    contract:     assumes: ["toolchain-epoch-monotone", "native-scheme-reader"]
                  guarantees: ["phase-tower-sound", "tenured-inline-bounded",
                               "layer2-expand-torn-safe", "shard-epoch-gated"]

/-! ## 3. O(1) Refinement, Pinned-Root Conservation & Cross-Tenant Non-Interference -/

theorem hardenedPhaseQuota_refines_base :
    BusinessRefines hardenedPhaseQuotaSpec basePhaseQuotaSpec := by
  have h1 := (withSealedGuard_conservative forSyntaxPhaseTowerGuard).refines
  have h2 := (withSealedGuard_conservative tenuredInlineQuotaGuard).refines
  have h3 := (withSealedGuard_conservative layer2ExpansionTornAndHermeticGuard).refines
  have h4 := (withSealedGuard_conservative shardEpochGateGuard).refines
  have h5 := withConservation_policyMixin (Effect := PhaseQuotaEffect) pinnedTenuredRootsConservation 2
  have h6 := (withThreat_conservative (Effect := PhaseQuotaEffect) staleMacroThreat).refines
  have h7 := (withThreat_conservative (Effect := PhaseQuotaEffect) tenuredQuotaLeakThreat).refines
  have h8 := (withThreat_conservative (Effect := PhaseQuotaEffect) badLayer2Threat).refines
  have h9 := (withThreat_conservative (Effect := PhaseQuotaEffect) staleShardThreat).refines
  have h10 := (withAssumeGuarantee_conservative (State := MultiTenantPhaseState) (Effect := PhaseQuotaEffect)
                 ["toolchain-epoch-monotone", "native-scheme-reader"]
                 ["phase-tower-sound", "tenured-inline-bounded",
                  "layer2-expand-torn-safe", "shard-epoch-gated"]).refines
  exact (compose_policyMixin h1
    (compose_policyMixin h2
      (compose_policyMixin h3
        (compose_policyMixin h4
          (compose_policyMixin h5
            (compose_policyMixin h6
              (compose_policyMixin h7
                (compose_policyMixin h8
                  (compose_policyMixin h9
                    (compose_policyMixin h10 identity_policyMixin))))))))))
    basePhaseQuotaSpec basePhaseQuotaSpec

theorem hardenedPhaseQuota_trace_sound
    {s0 s1 : MultiTenantPhaseState} {tr : List PhaseQuotaEffect}
    (hInit : multiTenantPhaseInv s0)
    (hTotal : pinnedTenuredRootsConservation.total s0 = 2)
    (hTr : AuthorizedTrace hardenedPhaseQuotaSpec.protocol.toEffectSystem s0 tr s1) :
    multiTenantPhaseInv s1 ∧ pinnedTenuredRootsConservation.total s1 = 2 := by
  have h := hardenedPhaseQuotaSpec.trace_sound ⟨hInit, hTotal, trivial⟩ hTr
  exact ⟨h.1, h.2.1⟩

theorem basePhaseQuota_tenantA_nonInterference :
    SliceNonInterference basePhaseQuotaSpec
      (fun s => s.slotA)
      (fun e => e.tenant = .tenantB) := by
  intro s0 tr s1 hTr hDisj
  induction hTr with
  | nil _ => rfl
  | @step s sm sf e tr' hAuth hStep hRest ih =>
      have hB : e.tenant = .tenantB := hDisj e (List.mem_cons_self ..)
      unfold basePhaseQuotaSpec at hStep
      dsimp only [Protocol.toEffectSystem] at hStep
      unfold phaseTransition at hStep
      rw [hB] at hStep
      rcases hStep with ⟨sl', _, rfl⟩
      exact ih (fun e' hMem => hDisj e' (List.mem_cons_of_mem e hMem))

/-- **O(1) Non-Interference Transfer** across all 5 `business_refine` layers. -/
theorem hardenedPhaseQuota_tenantA_nonInterference :
    SliceNonInterference hardenedPhaseQuotaSpec
      (fun s => s.slotA)
      (fun e => e.tenant = .tenantB) :=
  hardenedPhaseQuota_refines_base.preserves_nonInterference
    (fun s => s.slotA) (fun e => e.tenant = .tenantB)
    basePhaseQuota_tenantA_nonInterference

/-! ## 4. Constructive Kernel Vulnerability Refutations (`refuteBusinessThreats`) -/

/-! ### 4.1 Vuln R13-2: `(for-syntax :pkg/helper)` Runtime Body Edit Poisons Stage-0 / Layer-2 -/

structure PhaseBugState where
  helperRtVer : Nat   -- 1 or 2 (pure phi-0 library; .ssi unchanged!)
  cachedVer   : Nat   -- 1
  staleHit    : Bool
  deriving DecidableEq, Repr

inductive PhaseBugAct where
  | editHelperRuntimeBodySameSsi
  | lookupStage0WithoutForSyntaxRtHash
  deriving DecidableEq, Repr

def phaseBugStates : List PhaseBugState :=
  [1, 2].flatMap fun h =>
  [1].flatMap fun c =>
  [false, true].map fun s =>
    { helperRtVer := h, cachedVer := c, staleHit := s }

def phaseBugStep (s : PhaseBugState) (a : PhaseBugAct) : Option PhaseBugState :=
  match a with
  | .editHelperRuntimeBodySameSsi =>
      if s.helperRtVer == 1 then some { s with helperRtVer := 2 } else none
  | .lookupStage0WithoutForSyntaxRtHash =>
      if s.helperRtVer == 2 && s.cachedVer == 1 && !s.staleHit then
        some { s with staleHit := true }
      else none

def phaseBugBackwardSys : BackwardSystem PhaseBugState PhaseBugAct :=
  { isInit := fun s => s.helperRtVer == 1 && s.cachedVer == 1 && !s.staleHit
    predecessors := fun s' =>
      phaseBugStates.flatMap fun s =>
        [PhaseBugAct.editHelperRuntimeBodySameSsi, .lookupStage0WithoutForSyntaxRtHash].filterMap
          fun a => if phaseBugStep s a == some s' then some (a, s) else none
    stepRel := fun s a s' => phaseBugStep s a = some s'
    pred_sound := by
      intro s' a s hMem
      simp only [List.mem_flatMap, List.mem_filterMap, Option.ite_none_right_eq_some,
                 Option.some.injEq, Prod.mk.injEq, beq_iff_eq] at hMem
      rcases hMem with ⟨s0, _, a0, _, hStep, rfl, rfl⟩
      exact hStep }

def phaseBugSpec : BusinessSpec PhaseBugState PhaseBugAct :=
  { name := "buggy-stage0-and-gxtest-skips-for-syntax-o1"
    protocol :=
      { inv := fun _ => True
        authorized := fun _ _ => True
        transition := fun s a s' => phaseBugStep s a = some s'
        step_sound := fun _ _ _ _ _ _ => trivial }
    threats := [ threat_query "stale-macro-expansion-served" (s : PhaseBugState) ?- s.staleHit ] }

def phaseBugTrace : AttackTrace PhaseBugState PhaseBugAct :=
  { initial := { helperRtVer := 1, cachedVer := 1, staleHit := false }
    steps :=
      [ (.editHelperRuntimeBodySameSsi, { helperRtVer := 2, cachedVer := 1, staleHit := false }),
        (.lookupStage0WithoutForSyntaxRtHash, { helperRtVer := 2, cachedVer := 1, staleHit := true }) ] }

theorem refute_for_syntax_early_cutoff_poison :
    ¬ (∀ s, Reachable phaseBugBackwardSys.isInit phaseBugBackwardSys.stepRel s →
        phaseBugSpec.anyThreatActive s = false) := by
  have hRes : refuteBusinessThreats phaseBugSpec phaseBugBackwardSys phaseBugStates 3 64 =
      .refuted phaseBugTrace := by decide
  exact refuteBusinessThreats_disproves_safety phaseBugSpec phaseBugBackwardSys
    phaseBugStates 3 64 phaseBugTrace hRes

/-! ### 4.2 Vuln R13-3A: `gxtest` Layer-2 Expansion Torn-Commit Publish -/

structure Layer2BugState where
  preSnap      : Bool
  editedMidExp : Bool
  tornExpand   : Bool
  deriving DecidableEq, Repr

inductive Layer2BugAct where
  | computePreExpandKey
  | editTestOrDepMidExpand
  | publishExpandWithoutPostKey
  deriving DecidableEq, Repr

def layer2BugStates : List Layer2BugState :=
  [false, true].flatMap fun a =>
  [false, true].flatMap fun b =>
  [false, true].map fun c =>
    { preSnap := a, editedMidExp := b, tornExpand := c }

def layer2BugStep (s : Layer2BugState) (a : Layer2BugAct) : Option Layer2BugState :=
  match a with
  | .computePreExpandKey =>
      if !s.preSnap then some { s with preSnap := true } else none
  | .editTestOrDepMidExpand =>
      if s.preSnap && !s.editedMidExp then some { s with editedMidExp := true } else none
  | .publishExpandWithoutPostKey =>
      if s.preSnap && s.editedMidExp && !s.tornExpand then
        some { s with tornExpand := true }
      else none

def layer2BugBackwardSys : BackwardSystem Layer2BugState Layer2BugAct :=
  { isInit := fun s => !s.preSnap && !s.editedMidExp && !s.tornExpand
    predecessors := fun s' =>
      layer2BugStates.flatMap fun s =>
        [Layer2BugAct.computePreExpandKey, .editTestOrDepMidExpand, .publishExpandWithoutPostKey].filterMap
          fun a => if layer2BugStep s a == some s' then some (a, s) else none
    stepRel := fun s a s' => layer2BugStep s a = some s'
    pred_sound := by
      intro s' a s hMem
      simp only [List.mem_flatMap, List.mem_filterMap, Option.ite_none_right_eq_some,
                 Option.some.injEq, Prod.mk.injEq, beq_iff_eq] at hMem
      rcases hMem with ⟨s0, _, a0, _, hStep, rfl, rfl⟩
      exact hStep }

def layer2BugSpec : BusinessSpec Layer2BugState Layer2BugAct :=
  { name := "buggy-gxtest-layer2-no-post-key"
    protocol :=
      { inv := fun _ => True
        authorized := fun _ _ => True
        transition := fun s a s' => layer2BugStep s a = some s'
        step_sound := fun _ _ _ _ _ _ => trivial }
    threats := [ threat_query "torn-layer2-expand-published" (s : Layer2BugState) ?- s.tornExpand ] }

def layer2BugTrace : AttackTrace Layer2BugState Layer2BugAct :=
  { initial := { preSnap := false, editedMidExp := false, tornExpand := false }
    steps :=
      [ (.computePreExpandKey, { preSnap := true, editedMidExp := false, tornExpand := false }),
        (.editTestOrDepMidExpand, { preSnap := true, editedMidExp := true, tornExpand := false }),
        (.publishExpandWithoutPostKey, { preSnap := true, editedMidExp := true, tornExpand := true }) ] }

theorem refute_layer2_expansion_torn_publish :
    ¬ (∀ s, Reachable layer2BugBackwardSys.isInit layer2BugBackwardSys.stepRel s →
        layer2BugSpec.anyThreatActive s = false) := by
  have hRes : refuteBusinessThreats layer2BugSpec layer2BugBackwardSys layer2BugStates 4 128 =
      .refuted layer2BugTrace := by decide
  exact refuteBusinessThreats_disproves_safety layer2BugSpec layer2BugBackwardSys
    layer2BugStates 4 128 layer2BugTrace hRes

/-! ### 4.3 Vuln R13-4: Unbounded `tenured` Inline-Manifest Quota Starvation -/

structure QuotaBugState where
  tenuredInlineUnpinned : Nat   -- 0, 1, 2 (budget = 0)
  gcRanWithoutTenured   : Bool
  deriving DecidableEq, Repr

inductive QuotaBugAct where
  | promoteInlineToTenured
  | runNurseryOnlyGc
  deriving DecidableEq, Repr

def quotaBugStates : List QuotaBugState :=
  [0, 1, 2].flatMap fun n =>
  [false, true].map fun g =>
    { tenuredInlineUnpinned := n, gcRanWithoutTenured := g }

def quotaBugStep (s : QuotaBugState) (a : QuotaBugAct) : Option QuotaBugState :=
  match a with
  | .promoteInlineToTenured =>
      if s.tenuredInlineUnpinned < 2 && !s.gcRanWithoutTenured then
        some { s with tenuredInlineUnpinned := s.tenuredInlineUnpinned + 1 }
      else none
  | .runNurseryOnlyGc =>
      -- Zero-budget GC skips tenured-dir & Step 3 sees zero external blobs -> immortal inline leak!
      if s.tenuredInlineUnpinned > 0 && !s.gcRanWithoutTenured then
        some { s with gcRanWithoutTenured := true }
      else none

def quotaBugBackwardSys : BackwardSystem QuotaBugState QuotaBugAct :=
  { isInit := fun s => s.tenuredInlineUnpinned == 0 && !s.gcRanWithoutTenured
    predecessors := fun s' =>
      quotaBugStates.flatMap fun s =>
        [QuotaBugAct.promoteInlineToTenured, .runNurseryOnlyGc].filterMap
          fun a => if quotaBugStep s a == some s' then some (a, s) else none
    stepRel := fun s a s' => quotaBugStep s a = some s'
    pred_sound := by
      intro s' a s hMem
      simp only [List.mem_flatMap, List.mem_filterMap, Option.ite_none_right_eq_some,
                 Option.some.injEq, Prod.mk.injEq, beq_iff_eq] at hMem
      rcases hMem with ⟨s0, _, a0, _, hStep, rfl, rfl⟩
      exact hStep }

def quotaBugSpec : BusinessSpec QuotaBugState QuotaBugAct :=
  { name := "buggy-gc-tenured-inline-immortal"
    protocol :=
      { inv := fun _ => True
        authorized := fun _ _ => True
        transition := fun s a s' => quotaBugStep s a = some s'
        step_sound := fun _ _ _ _ _ _ => trivial }
    threats :=
      [ threat_query "unpinned-tenured-inline-survived-zero-budget-gc" (s : QuotaBugState)
          ?- (s.gcRanWithoutTenured && s.tenuredInlineUnpinned > 0) ] }

def quotaBugTrace : AttackTrace QuotaBugState QuotaBugAct :=
  { initial := { tenuredInlineUnpinned := 0, gcRanWithoutTenured := false }
    steps :=
      [ (.promoteInlineToTenured, { tenuredInlineUnpinned := 1, gcRanWithoutTenured := false }),
        (.runNurseryOnlyGc, { tenuredInlineUnpinned := 1, gcRanWithoutTenured := true }) ] }

theorem refute_unbounded_tenured_inline_leak :
    ¬ (∀ s, Reachable quotaBugBackwardSys.isInit quotaBugBackwardSys.stepRel s →
        quotaBugSpec.anyThreatActive s = false) := by
  have hRes : refuteBusinessThreats quotaBugSpec quotaBugBackwardSys quotaBugStates 3 64 =
      .refuted quotaBugTrace := by decide
  exact refuteBusinessThreats_disproves_safety quotaBugSpec quotaBugBackwardSys
    quotaBugStates 3 64 quotaBugTrace hRes

/-! ### 4.4 Vuln R13-6: Per-Shard `.o` Publish Ignores Mid-Compile L2 Epoch Bump -/

structure ShardBugState where
  started    : Bool
  epochBump  : Bool
  staleShard : Bool
  deriving DecidableEq, Repr

inductive ShardBugAct where
  | startShardAtEp1
  | peerL2QuarantineBumpsEp2
  | publishShardWithoutEpochRecheck
  deriving DecidableEq, Repr

def shardBugStates : List ShardBugState :=
  [false, true].flatMap fun a =>
  [false, true].flatMap fun b =>
  [false, true].map fun c =>
    { started := a, epochBump := b, staleShard := c }

def shardBugStep (s : ShardBugState) (a : ShardBugAct) : Option ShardBugState :=
  match a with
  | .startShardAtEp1 =>
      if !s.started then some { s with started := true } else none
  | .peerL2QuarantineBumpsEp2 =>
      if s.started && !s.epochBump then some { s with epochBump := true } else none
  | .publishShardWithoutEpochRecheck =>
      if s.started && s.epochBump && !s.staleShard then some { s with staleShard := true } else none

def shardBugBackwardSys : BackwardSystem ShardBugState ShardBugAct :=
  { isInit := fun s => !s.started && !s.epochBump && !s.staleShard
    predecessors := fun s' =>
      shardBugStates.flatMap fun s =>
        [ShardBugAct.startShardAtEp1, .peerL2QuarantineBumpsEp2, .publishShardWithoutEpochRecheck].filterMap
          fun a => if shardBugStep s a == some s' then some (a, s) else none
    stepRel := fun s a s' => shardBugStep s a = some s'
    pred_sound := by
      intro s' a s hMem
      simp only [List.mem_flatMap, List.mem_filterMap, Option.ite_none_right_eq_some,
                 Option.some.injEq, Prod.mk.injEq, beq_iff_eq] at hMem
      rcases hMem with ⟨s0, _, a0, _, hStep, rfl, rfl⟩
      exact hStep }

def shardBugSpec : BusinessSpec ShardBugState ShardBugAct :=
  { name := "buggy-shard-publish-no-epoch-recheck"
    protocol :=
      { inv := fun _ => True
        authorized := fun _ _ => True
        transition := fun s a s' => shardBugStep s a = some s'
        step_sound := fun _ _ _ _ _ _ => trivial }
    threats := [ threat_query "stale-epoch-shard-published" (s : ShardBugState) ?- s.staleShard ] }

def shardBugTrace : AttackTrace ShardBugState ShardBugAct :=
  { initial := { started := false, epochBump := false, staleShard := false }
    steps :=
      [ (.startShardAtEp1, { started := true, epochBump := false, staleShard := false }),
        (.peerL2QuarantineBumpsEp2, { started := true, epochBump := true, staleShard := false }),
        (.publishShardWithoutEpochRecheck, { started := true, epochBump := true, staleShard := true }) ] }

theorem refute_shard_l2_epoch_torn_publish :
    ¬ (∀ s, Reachable shardBugBackwardSys.isInit shardBugBackwardSys.stepRel s →
        shardBugSpec.anyThreatActive s = false) := by
  have hRes : refuteBusinessThreats shardBugSpec shardBugBackwardSys shardBugStates 4 128 =
      .refuted shardBugTrace := by decide
  exact refuteBusinessThreats_disproves_safety shardBugSpec shardBugBackwardSys
    shardBugStates 4 128 shardBugTrace hRes

/-! ## 5. Relational Key-Confusion Disproofs (`economic_law`) -/

/-- R13-1: `(abiKey, tcEpoch, pkgPrefix, libdir, searchPaths)`. -/
abbrev ModDepsCtx := Nat × Nat × Nat × Nat × Nat
abbrev ModDepsPair := ModDepsCtx × ModDepsCtx

def buggyModDepsKey (c : ModDepsCtx) : Nat := c.1
def hardenedModDepsKey (c : ModDepsCtx) : ModDepsCtx := c

def buggyModDepsLaw : EconomicLaw ModDepsPair :=
  economic_law "mod-deps-key-binds-context" (p : ModDepsPair)
    witnesses: [((1, 1, 1, 1, 1), (1, 1, 2, 1, 1)), ((1, 1, 1, 1, 1), (1, 2, 1, 1, 1))]
    ?- decide (p.1 ≠ p.2 → buggyModDepsKey p.1 ≠ buggyModDepsKey p.2)

theorem refute_mod_deps_context_confusion :
    ¬ (∀ p : ModDepsPair, buggyModDepsLaw.holds p = true) :=
  refuteEconomicLaw_disproves buggyModDepsLaw ((1, 1, 1, 1, 1), (1, 1, 2, 1, 1)) (by decide)

theorem hardened_mod_deps_key_injective (a b : ModDepsCtx)
    (h : hardenedModDepsKey a = hardenedModDepsKey b) : a = b := h

/-- R13-3C & R13-5: `(basename, pkgRelPath, symlinkTargetVer)`. -/
abbrev AliasSymKey := Nat × Nat × Nat
abbrev AliasSymPair := AliasSymKey × AliasSymKey

def buggyAliasSymKey (x : AliasSymKey) : Nat := x.1
def hardenedAliasSymKey (x : AliasSymKey) : AliasSymKey := x

def buggyAliasSymLaw : EconomicLaw AliasSymPair :=
  economic_law "gxtest-path-and-symlink-extra-inputs-injective" (p : AliasSymPair)
    witnesses: [((1, 10, 1), (1, 20, 1)), ((1, 10, 1), (1, 10, 2))]
    ?- decide (p.1 ≠ p.2 → buggyAliasSymKey p.1 ≠ buggyAliasSymKey p.2)

theorem refute_gxtest_basename_and_symlink_collision :
    ¬ (∀ p : AliasSymPair, buggyAliasSymLaw.holds p = true) :=
  refuteEconomicLaw_disproves buggyAliasSymLaw ((1, 10, 1), (1, 20, 1)) (by decide)

theorem hardened_alias_sym_key_injective (a b : AliasSymKey)
    (h : hardenedAliasSymKey a = hardenedAliasSymKey b) : a = b := h

/-! ## 6. 6-Service Assume-Guarantee Closure (`checkBusinessClosure`) & Strategy -/

def casPhaseQuotaServiceNodes : List ContractNodeSpec :=
  [ { id := "toolchain"
      rank := 1
      assumes := []
      guarantees := ["toolchain-epoch-monotone"] },
    { id := "store"
      rank := 2
      assumes := ["toolchain-epoch-monotone"]
      guarantees := ["tenured-inline-bounded", "pinned-roots-conserved"] },
    { id := "cas-facade"
      rank := 3
      assumes := ["toolchain-epoch-monotone"]
      guarantees := ["mod-deps-context-isolated"] },
    { id := "projection"
      rank := 4
      assumes := ["toolchain-epoch-monotone", "mod-deps-context-isolated"]
      guarantees := ["stage0-for-syntax-rt-bound", "symlink-extra-inputs-followed"] },
    { id := "sharding"
      rank := 5
      assumes := ["toolchain-epoch-monotone"]
      guarantees := ["shard-epoch-post-gated"] },
    { id := "test-cache"
      rank := 6
      assumes := ["toolchain-epoch-monotone", "tenured-inline-bounded"]
      guarantees := ["layer2-for-syntax-rt-bound", "layer2-torn-and-hermetic-gated", "isolated-path-bound"] } ]

theorem cas_phase_quota_closure_ok :
    checkBusinessClosure casPhaseQuotaServiceNodes
      ["toolchain-epoch-monotone", "tenured-inline-bounded", "pinned-roots-conserved",
       "mod-deps-context-isolated", "stage0-for-syntax-rt-bound", "symlink-extra-inputs-followed",
       "shard-epoch-post-gated", "layer2-for-syntax-rt-bound",
       "layer2-torn-and-hermetic-gated", "isolated-path-bound"] = [] := by
  decide

def buggyPhaseQuotaServiceNodes : List ContractNodeSpec :=
  [ { id := "toolchain"
      rank := 1
      assumes := []
      guarantees := ["toolchain-epoch-monotone"] },
    { id := "store"
      rank := 2
      assumes := ["toolchain-epoch-monotone"]
      guarantees := ["pinned-roots-conserved"] }, -- BUG: omitted `tenured-inline-bounded`!
    { id := "test-cache"
      rank := 3
      assumes := ["toolchain-epoch-monotone", "tenured-inline-bounded"]
      guarantees := ["layer2-torn-and-hermetic-gated"] } ]

theorem cas_phase_quota_missing_tenured_gc_caught :
    checkBusinessClosure buggyPhaseQuotaServiceNodes [] ≠ [] := by
  decide

def phaseQuotaQuintIrFeatures : QntIrFeatures :=
  { moduleName := "cas_phase_quota_context_audit"
    varCount := 14
    actionCount := 12
    invariantCount := 6
    hasNondet := true
    hasNonlinearArith := false
    hasQuantifiers := true
    hasMapOrSetVars := true
    maxActionMutations := 5 }

theorem phase_quota_ir_routes_to_state_race :
    recommendProfileForIr phaseQuotaQuintIrFeatures = "business-state-race" := by
  decide

/-! ## 7. Compositional Parallel Product & Certified Runtime Monitor (`LeanPoo.Business` f307a62) -/

/-- Functorial parallel product of Round 12 (`hardenedCasBusinessSpec`) and
    Round 13 (`hardenedPhaseQuotaSpec`) CAS business-logic specifications. -/
abbrev combinedCasAuditProduct :=
  GerbilCasFormal.CasBusinessLogicAudit.hardenedCasBusinessSpec.product hardenedPhaseQuotaSpec

/-- Joint invariant preservation over arbitrary interleaved Round 12 + Round 13 traces. -/
theorem combinedCasAuditProduct_trace_sound
    {s0 s1 : GerbilCasFormal.CasBusinessLogicAudit.MultiTenantCasState × MultiTenantPhaseState}
    {tr : List (GerbilCasFormal.CasBusinessLogicAudit.CasEffect ⊕ PhaseQuotaEffect)}
    (hInit : GerbilCasFormal.CasBusinessLogicAudit.hardenedCasBusinessSpec.protocol.inv s0.1 ∧
             hardenedPhaseQuotaSpec.protocol.inv s0.2)
    (hTr : AuthorizedTrace combinedCasAuditProduct.protocol.toEffectSystem s0 tr s1) :
    GerbilCasFormal.CasBusinessLogicAudit.hardenedCasBusinessSpec.protocol.inv s1.1 ∧
    hardenedPhaseQuotaSpec.protocol.inv s1.2 :=
  BusinessSpec.product_trace_sound
    GerbilCasFormal.CasBusinessLogicAudit.hardenedCasBusinessSpec
    hardenedPhaseQuotaSpec hInit hTr

/-- Free bilateral non-interference: Round 13 phase/quota actions never perturb
    Round 12 clock/epoch/link state, and vice versa! -/
theorem combinedCasAuditProduct_nonInterference_left :
    SliceNonInterference
      (GerbilCasFormal.CasBusinessLogicAudit.hardenedCasBusinessSpec.product hardenedPhaseQuotaSpec)
      Prod.fst
      (fun e => match e with | .inr _ => True | .inl _ => False) := by
  intro s0 tr s1 hTr hDisj
  exact BusinessSpec.product_nonInterference_left
    GerbilCasFormal.CasBusinessLogicAudit.hardenedCasBusinessSpec
    hardenedPhaseQuotaSpec s0 tr s1 hTr (fun e he => by
      have h := hDisj e he
      cases e <;> exact h)

theorem combinedCasAuditProduct_nonInterference_right :
    SliceNonInterference
      (GerbilCasFormal.CasBusinessLogicAudit.hardenedCasBusinessSpec.product hardenedPhaseQuotaSpec)
      Prod.snd
      (fun e => match e with | .inl _ => True | .inr _ => False) := by
  intro s0 tr s1 hTr hDisj
  exact BusinessSpec.product_nonInterference_right
    GerbilCasFormal.CasBusinessLogicAudit.hardenedCasBusinessSpec
    hardenedPhaseQuotaSpec s0 tr s1 hTr (fun e he => by
      have h := hDisj e he
      cases e <;> exact h)

/-- Executable authorization decision procedure for `basePhaseQuotaSpec`. -/
def decidePhaseQuotaAuth (s : MultiTenantPhaseState) (e : PhaseQuotaEffect) : Bool :=
  let sl := slotOf s e.tenant
  match e.action with
  | .mutatePhi0Runtime _ => true
  | .mutateForSyntaxRuntime _ => true
  | .lookupStage0OrLayer2 hashForSyntaxRt => hashForSyntaxRt
  | .promoteUnpinnedInline => true
  | .runTenuredGc evictTenuredInline => evictTenuredInline
  | .startLayer2Expand _ => true
  | .mutateExpandInput _ => true
  | .publishLayer2Expand postKey hermetic =>
      decide (postKey = sl.preExpandKey) && hermetic
  | .startShardCompile => true
  | .bumpEpoch => true
  | .publishShard postEpoch => decide (postEpoch = sl.preShardEpoch)

/-- Executable step evaluator for `basePhaseQuotaSpec`. -/
def evalSlotAction (sl : PhaseQuotaSlot) (act : PhaseQuotaAction) : Option PhaseQuotaSlot :=
  match act with
  | .mutatePhi0Runtime newVer => some { sl with phi0RuntimeVer := newVer }
  | .mutateForSyntaxRuntime newVer => some { sl with forSyntaxRuntimeVer := newVer }
  | .lookupStage0OrLayer2 hashForSyntaxRt =>
      if hashForSyntaxRt then some { sl with cachedForSyntaxVer := sl.forSyntaxRuntimeVer }
      else
        let stale := !(decide (sl.cachedForSyntaxVer = sl.forSyntaxRuntimeVer))
        some { sl with staleMacroHit := sl.staleMacroHit || stale }
  | .promoteUnpinnedInline => some { sl with unpinnedTenuredInline := sl.unpinnedTenuredInline + 1 }
  | .runTenuredGc evictTenuredInline =>
      if evictTenuredInline then
        some { sl with unpinnedTenuredInline := min sl.unpinnedTenuredInline sl.tenuredBudget }
      else
        let over := decide (sl.unpinnedTenuredInline > sl.tenuredBudget)
        some { sl with tenuredQuotaViolated := sl.tenuredQuotaViolated || over }
  | .startLayer2Expand nonHermetic =>
      some { sl with preExpandKey := sl.liveExpandKey, sourceNonHermetic := nonHermetic }
  | .mutateExpandInput newKey => some { sl with liveExpandKey := newKey }
  | .publishLayer2Expand postKey hermetic =>
      if postKey == sl.liveExpandKey && hermetic == !sl.sourceNonHermetic then
        let bad := !(decide (postKey = sl.preExpandKey ∧ hermetic = true))
        some { sl with badLayer2Published := sl.badLayer2Published || bad }
      else none
  | .startShardCompile => some { sl with preShardEpoch := sl.tcEpoch }
  | .bumpEpoch => some { sl with tcEpoch := sl.tcEpoch + 1 }
  | .publishShard postEpoch =>
      if postEpoch == sl.tcEpoch then
        let bad := !(decide (postEpoch = sl.preShardEpoch))
        some { sl with staleShardPublished := sl.staleShardPublished || bad }
      else none

def evalPhaseQuotaStep (s : MultiTenantPhaseState) (e : PhaseQuotaEffect) :
    Option MultiTenantPhaseState :=
  match e.tenant with
  | .tenantA => (evalSlotAction s.slotA e.action).map fun sl' => { s with slotA := sl' }
  | .tenantB => (evalSlotAction s.slotB e.action).map fun sl' => { s with slotB := sl' }

theorem evalSlotAction_sound (sl sl' : PhaseQuotaSlot) (act : PhaseQuotaAction)
    (h : evalSlotAction sl act = some sl') :
    applyPhaseAction sl act sl' := by
  cases act with
  | mutatePhi0Runtime _ =>
      dsimp only [evalSlotAction, applyPhaseAction] at h ⊢
      exact (Option.some.inj h).symm
  | mutateForSyntaxRuntime _ =>
      dsimp only [evalSlotAction, applyPhaseAction] at h ⊢
      exact (Option.some.inj h).symm
  | lookupStage0OrLayer2 b =>
      cases b <;> dsimp only [evalSlotAction, applyPhaseAction] at h ⊢ <;>
        exact (Option.some.inj h).symm
  | promoteUnpinnedInline =>
      dsimp only [evalSlotAction, applyPhaseAction] at h ⊢
      exact (Option.some.inj h).symm
  | runTenuredGc b =>
      cases b <;> dsimp only [evalSlotAction, applyPhaseAction] at h ⊢ <;>
        exact (Option.some.inj h).symm
  | startLayer2Expand _ =>
      dsimp only [evalSlotAction, applyPhaseAction] at h ⊢
      exact (Option.some.inj h).symm
  | mutateExpandInput _ =>
      dsimp only [evalSlotAction, applyPhaseAction] at h ⊢
      exact (Option.some.inj h).symm
  | publishLayer2Expand postKey hermetic =>
      dsimp only [evalSlotAction, applyPhaseAction] at h ⊢
      split at h
      · rename_i hCond
        simp only [Bool.and_eq_true, beq_iff_eq] at hCond
        exact ⟨hCond.1, hCond.2, (Option.some.inj h).symm⟩
      · cases h
  | startShardCompile =>
      dsimp only [evalSlotAction, applyPhaseAction] at h ⊢
      exact (Option.some.inj h).symm
  | bumpEpoch =>
      dsimp only [evalSlotAction, applyPhaseAction] at h ⊢
      exact (Option.some.inj h).symm
  | publishShard postEpoch =>
      dsimp only [evalSlotAction, applyPhaseAction] at h ⊢
      split at h
      · rename_i hCond
        simp only [beq_iff_eq] at hCond
        exact ⟨hCond, (Option.some.inj h).symm⟩
      · cases h

/-- Certified executable `RuntimeMonitor` for `basePhaseQuotaSpec`: filters
    arbitrary untrusted adversarial event streams with kernel-proved safety. -/
def phaseQuotaRuntimeMonitor : RuntimeMonitor basePhaseQuotaSpec where
  decideAuth := decidePhaseQuotaAuth
  applyStep := evalPhaseQuotaStep
  sound_auth := by
    intro s e hAuth
    unfold decidePhaseQuotaAuth at hAuth
    change phaseBaseAuthorized s e
    unfold phaseBaseAuthorized
    cases hAct : e.action with
    | mutatePhi0Runtime _ => trivial
    | mutateForSyntaxRuntime _ => trivial
    | lookupStage0OrLayer2 b =>
        rw [hAct] at hAuth; exact hAuth
    | promoteUnpinnedInline => trivial
    | runTenuredGc b =>
        rw [hAct] at hAuth; exact hAuth
    | startLayer2Expand _ => trivial
    | mutateExpandInput _ => trivial
    | publishLayer2Expand pk h =>
        rw [hAct] at hAuth
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hAuth
        exact hAuth
    | startShardCompile => trivial
    | bumpEpoch => trivial
    | publishShard pe =>
        rw [hAct] at hAuth
        simp only [decide_eq_true_eq] at hAuth
        exact hAuth
  sound_step := by
    intro s e s' _ hStep
    unfold evalPhaseQuotaStep at hStep
    change phaseTransition s e s'
    unfold phaseTransition
    cases hT : e.tenant with
    | tenantA =>
        rw [hT] at hStep
        cases hEv : evalSlotAction s.slotA e.action with
        | none => rw [hEv] at hStep; cases hStep
        | some sl' =>
            rw [hEv] at hStep
            dsimp only [Option.map] at hStep
            exact ⟨sl', evalSlotAction_sound _ _ _ hEv, (Option.some.inj hStep).symm⟩
    | tenantB =>
        rw [hT] at hStep
        cases hEv : evalSlotAction s.slotB e.action with
        | none => rw [hEv] at hStep; cases hStep
        | some sl' =>
            rw [hEv] at hStep
            dsimp only [Option.map] at hStep
            exact ⟨sl', evalSlotAction_sound _ _ _ hEv, (Option.some.inj hStep).symm⟩

/-- Suppression monitoring over ANY untrusted adversarial stream preserves
    `multiTenantPhaseInv` unconditionally inside the Lean 4 kernel. -/
theorem phaseQuotaRuntimeMonitor_enforces_safety
    (s0 : MultiTenantPhaseState) (stream : List PhaseQuotaEffect)
    (hInit : multiTenantPhaseInv s0) :
    multiTenantPhaseInv (phaseQuotaRuntimeMonitor.enforceTrace s0 stream).finalState :=
  phaseQuotaRuntimeMonitor.enforceTrace_preserves_inv s0 stream hInit

/-! ## 8. 2-Trace Relational Non-Interference, Monotone Epoch & Bounded GC Progress (`256f957`) -/

def isTenantAEffect (e : PhaseQuotaEffect) : Bool :=
  match e.tenant with
  | .tenantA => true
  | .tenantB => false

theorem applyPhaseAction_det (sl s1' s2' : PhaseQuotaSlot) (act : PhaseQuotaAction)
    (h1 : applyPhaseAction sl act s1') (h2 : applyPhaseAction sl act s2') :
    s1' = s2' := by
  cases act with
  | mutatePhi0Runtime _ => exact h1.trans h2.symm
  | mutateForSyntaxRuntime _ => exact h1.trans h2.symm
  | lookupStage0OrLayer2 b => cases b <;> exact h1.trans h2.symm
  | promoteUnpinnedInline => exact h1.trans h2.symm
  | runTenuredGc b => cases b <;> exact h1.trans h2.symm
  | startLayer2Expand _ => exact h1.trans h2.symm
  | mutateExpandInput _ => exact h1.trans h2.symm
  | publishLayer2Expand _ _ => exact h1.2.2.trans h2.2.2.symm
  | startShardCompile => exact h1.trans h2.symm
  | bumpEpoch => exact h1.trans h2.symm
  | publishShard _ => exact h1.2.trans h2.2.symm

/-- Local unwinding for Tenant-A 2-trace relational non-interference. -/
theorem basePhaseQuota_stepNonInterference :
    StepNonInterference basePhaseQuotaSpec (fun s => s.slotA) isTenantAEffect where
  private_preserves_obs s e s' _ hPriv _ hTrans := by
    cases hT : e.tenant with
    | tenantA => simp [isTenantAEffect, hT] at hPriv
    | tenantB =>
        change phaseTransition s e s' at hTrans
        unfold phaseTransition at hTrans
        rw [hT] at hTrans
        rcases hTrans with ⟨_, _, rfl⟩
        rfl
  public_step_respects_obs s1 s2 e s1' s2' _ _ hObs hPub _ hT1 _ hT2 := by
    cases hT : e.tenant with
    | tenantB => simp [isTenantAEffect, hT] at hPub
    | tenantA =>
        change phaseTransition s1 e s1' at hT1
        change phaseTransition s2 e s2' at hT2
        unfold phaseTransition at hT1 hT2
        rw [hT] at hT1 hT2
        rcases hT1 with ⟨sl1', hA1, rfl⟩
        rcases hT2 with ⟨sl2', hA2, rfl⟩
        rw [hObs] at hA1
        exact applyPhaseAction_det s2.slotA sl1' sl2' e.action hA1 hA2

/-- **Global 2-Trace Relational Non-Interference** (transferred in O(1) across all 5
    `business_refine` layers!): any two traces starting with identical Tenant-A state
    and identical Tenant-A public events end with identical Tenant-A state regardless
    of arbitrary interleaved Tenant-B builds, GCs, or quarantines. -/
theorem hardenedPhaseQuota_relationalNonInterference :
    RelationalNonInterference hardenedPhaseQuotaSpec (fun s => s.slotA) isTenantAEffect :=
  hardenedPhaseQuota_refines_base.preserves_relationalNonInterference
    (fun s => s.slotA) isTenantAEffect
    (step_to_trace_nonInterference basePhaseQuota_stepNonInterference)

/-- **Monotone Epoch Progression**: Tenant-A `tcEpoch` never regresses across any
    authorized trace of `hardenedPhaseQuotaSpec` (O(1) refinement transfer). -/
theorem hardenedPhaseQuota_tcEpoch_monotone :
    MonotoneProjection hardenedPhaseQuotaSpec (fun s => (s.slotA.tcEpoch : Int)) := by
  refine hardenedPhaseQuota_refines_base.preserves_monotoneProjection
    (fun s => (s.slotA.tcEpoch : Int)) ?_
  intro s e s' _ _ hTrans
  change phaseTransition s e s' at hTrans
  unfold phaseTransition at hTrans
  cases hT : e.tenant with
  | tenantB =>
      rw [hT] at hTrans
      rcases hTrans with ⟨_, _, rfl⟩
      exact Int.le_refl _
  | tenantA =>
      rw [hT] at hTrans
      rcases hTrans with ⟨sl', hAct, rfl⟩
      cases hA : e.action with
      | mutatePhi0Runtime _ => rw [hA] at hAct; subst hAct; exact Int.le_refl _
      | mutateForSyntaxRuntime _ => rw [hA] at hAct; subst hAct; exact Int.le_refl _
      | lookupStage0OrLayer2 b => rw [hA] at hAct; cases b <;> (subst hAct; exact Int.le_refl _)
      | promoteUnpinnedInline => rw [hA] at hAct; subst hAct; exact Int.le_refl _
      | runTenuredGc b => rw [hA] at hAct; cases b <;> (subst hAct; exact Int.le_refl _)
      | startLayer2Expand _ => rw [hA] at hAct; subst hAct; exact Int.le_refl _
      | mutateExpandInput _ => rw [hA] at hAct; subst hAct; exact Int.le_refl _
      | publishLayer2Expand _ _ => rw [hA] at hAct; rcases hAct with ⟨_, _, rfl⟩; exact Int.le_refl _
      | startShardCompile => rw [hA] at hAct; subst hAct; exact Int.le_refl _
      | bumpEpoch =>
          rw [hA] at hAct; subst hAct; dsimp only; omega
      | publishShard _ => rw [hA] at hAct; rcases hAct with ⟨_, rfl⟩; exact Int.le_refl _

/-- **Constructive Bounded-Step GC Convergence (`WellFoundedProgress`)**: from ANY
    valid state where Tenant A or B exceeds its `tenuredBudget`, authorized
    generational GC (`runTenuredGc true`) converges BOTH tenants within budget in
    at most 2 steps (1 step per over-budget tenant, zero deadlock/starvation!). -/
def bothTenantsWithinTenuredBudget (s : MultiTenantPhaseState) : Prop :=
  s.slotA.unpinnedTenuredInline ≤ s.slotA.tenuredBudget ∧
  s.slotB.unpinnedTenuredInline ≤ s.slotB.tenuredBudget

instance : DecidablePred bothTenantsWithinTenuredBudget := fun s =>
  inferInstanceAs (Decidable (s.slotA.unpinnedTenuredInline ≤ s.slotA.tenuredBudget ∧
                              s.slotB.unpinnedTenuredInline ≤ s.slotB.tenuredBudget))

def tenuredOverflowRank (s : MultiTenantPhaseState) : Nat :=
  (if s.slotA.unpinnedTenuredInline > s.slotA.tenuredBudget then 1 else 0) +
  (if s.slotB.unpinnedTenuredInline > s.slotB.tenuredBudget then 1 else 0)

theorem basePhaseQuota_tenuredGc_progress :
    WellFoundedProgress basePhaseQuotaSpec bothTenantsWithinTenuredBudget tenuredOverflowRank where
  progress s _ hNotGoal := by
    by_cases hA : s.slotA.unpinnedTenuredInline > s.slotA.tenuredBudget
    · refine ⟨{ tenant := .tenantA, action := .runTenuredGc true },
              { s with slotA := { s.slotA with unpinnedTenuredInline := min s.slotA.unpinnedTenuredInline s.slotA.tenuredBudget } },
              rfl, ⟨_, rfl, rfl⟩, ?_⟩
      unfold tenuredOverflowRank
      dsimp only
      have hMin : ¬ (min s.slotA.unpinnedTenuredInline s.slotA.tenuredBudget > s.slotA.tenuredBudget) := by omega
      simp [hA, hMin]
    · have hB : s.slotB.unpinnedTenuredInline > s.slotB.tenuredBudget := by
        unfold bothTenantsWithinTenuredBudget at hNotGoal
        omega
      refine ⟨{ tenant := .tenantB, action := .runTenuredGc true },
              { s with slotB := { s.slotB with unpinnedTenuredInline := min s.slotB.unpinnedTenuredInline s.slotB.tenuredBudget } },
              rfl, ⟨_, rfl, rfl⟩, ?_⟩
      unfold tenuredOverflowRank
      dsimp only
      have hMin : ¬ (min s.slotB.unpinnedTenuredInline s.slotB.tenuredBudget > s.slotB.tenuredBudget) := by omega
      simp [hA, hB, hMin]

/-- Constructive liveness guarantee: every valid state converges to
    `bothTenantsWithinTenuredBudget` in at most `tenuredOverflowRank s0 ≤ 2` steps. -/
theorem basePhaseQuota_tenuredGc_converges (s0 : MultiTenantPhaseState)
    (hInit : multiTenantPhaseInv s0) :
    ∃ tr sGoal,
      tr.length ≤ tenuredOverflowRank s0 ∧
      AuthorizedTrace basePhaseQuotaSpec.protocol.toEffectSystem s0 tr sGoal ∧
      bothTenantsWithinTenuredBudget sGoal :=
  basePhaseQuota_tenuredGc_progress.terminates s0 hInit

end GerbilCasFormal.CasPhaseQuotaContextAudit
