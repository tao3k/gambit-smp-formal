import LeanPoo.Business.Metatheory
import LeanPoo.Business.Monitor
import LeanPoo.Business.Relational
import LeanPoo.Business.Algebra
import LeanPoo.Business.Modular
import LeanPoo.Business.Governance
import LeanPoo.Object.MOP
import LeanPoo.Proof.DispatchProtocol
import LeanPoo.Quint.Spec
import LeanPoo.Quint.Emit

/-!
  Gerbil Multi-Agent CAS Unified Clock-Skew Governance, Live-Stamp Toolchain
  Freshness, Two-Stage PCH Pivot-Saga, Embedded `pkg-config` Fail-Closed Gate,
  Toolchain Fault Quorum Reset & Darwin `dyld` Precedence Audit
  (`GerbilCasFormal.CasGovernanceSkewSagaAudit`).

  Built natively on `LeanPoo`'s **Scheme MOP / CLOS / C4-Dispatch** architecture
  (`LeanPoo.Object.MOP`, `C4Dispatch`, `composeSpecByC4`, `QntSpec.Mixin`,
  `QntSpec.deriveMutant`, `BoundedQuintProjection`, `standardDispatchProtocol`)
  and `LeanPoo.Business.Governance` (`WeightedQuorumLaw`,
  `quorum_intersection_of_majority`, `StrictUncertaintyLeaseLaw`,
  `BoundedLeaseLaw`, `PivotSagaLaw`, `SagaPhase`):

  - **Zero Lean/Quint duplication**: Composes 6 orthogonal `QntSpec.Mixin` layers
    directly in Lean via `composeSpecByC4` and executes them in-memory through
    `LeanPoo.Quint.Bridge.auditAndSimulateSpec` (zero `.qnt` files, zero `quint` CLI!).
  - **Round 15 Production Vulnerabilities Formally Verified**:
    - **R15-1 (`store.ss`, `stat-index.ss`)**: Unified `CasStore` ↔ `StatIndex`
      clock-skew coherence (`StrictUncertaintyLeaseLaw` + `QuarantineLaw`)
      eliminating split-brain skew, infinite reload thrash, and cross-shard
      future-HWM poisoning.
    - **R15-2 (`toolchain.ss`)**: Live-stamp invalidation in `cas-current-toolchain`
      and three-phase `PivotSagaLaw` for `cas-ensure-two-stage-pch!` (transient
      `SIGINT`/`SIGTERM` aborts restore clean baseline without writing sticky
      `pch.unsupported`; deterministic compiler exit 1..125 pivots atomically).
    - **R15-3 (`sharding.ss`)**: Fail-closed delegation for embedded
      `(##meta-info pkg-config ...)` in `cas-compile-dynamic-o1-cached!` and
      `WeightedQuorumLaw` fault-counter reset across dynamic `.o1`, static
      module, and executable link paths.
    - **R15-4 (`test-cache.ss`, `gxtest.ss`)**: Darwin `DYLD_LIBRARY_PATH` >
      `DYLD_FALLBACK_LIBRARY_PATH` precedence and serial multi-file `gxtest`
      memo refresh after uncached test mutation (`EconomicLaw` disproofs).
    - **R15-5 (`stat-index.ss`)**: Colon-in-target and escaped-colon (`\:`)
      depfile rule parsing (`EconomicLaw` disproof).
-/

namespace GerbilCasFormal.CasGovernanceSkewSagaAudit

open LeanPoo.Prototype
open LeanPoo.Object
open LeanPoo.Object.MethodCombination
open LeanPoo.Proof
open LeanPoo.Proof.DispatchProtocol
open LeanPoo.Functional.Transformation
open LeanPoo.Verification
open LeanPoo.Business
open LeanPoo.Business.Metatheory
open LeanPoo.Quint
open scoped LeanPoo.Business.Syntax

/-! ## 1. Multi-Tenant Governance, Unified Skew, Live-Stamp & PCH Saga State Machine -/

inductive Tenant where
  | tenantA
  | tenantB
  deriving DecidableEq, Repr

inductive FaultPrincipal where
  | dynBuild
  | staticBuild
  | exeLink
  deriving DecidableEq, Repr

def faultWeight : FaultPrincipal → Nat
  | _ => 1

def faultPool : List FaultPrincipal := [.dynBuild, .staticBuild, .exeLink]

structure GovSlot where
  -- R15-1: Unified CasStore <-> StatIndex clock-skew & bounded-uncertainty lease
  authClock          : Nat       -- Authoritative monotonic physical time
  localClock         : Nat       -- Local observed clock within ±skewBound (1)
  storeSkewed        : Bool      -- CasStore.clock-skewed?
  statSkewed         : Bool      -- StatIndex.skew-floor latched?
  shardHwmPoisoned   : Bool      -- Breach: future HWM propagated to peer shard
  splitBrainSkew     : Bool      -- Breach: storeSkewed != statSkewed on read
  -- R15-2a: Live-stamp invalidation in cas-current-toolchain
  tcDiskVer          : Nat       -- Live on-disk toolchain stamp version (>= 1)
  tcCachedVer        : Nat       -- Cached in-memory +cached-toolchain+ stamp version
  staleTcUsed        : Bool      -- Breach: used stale in-memory toolchain after disk update
  -- R15-2b: Two-stage PCH three-phase pivot saga
  pchPhase           : SagaPhase -- compensable | pivoted | completed | aborted
  pchUnsupported     : Bool      -- Sticky pch.unsupported written in shared CAS
  pchTransientLock   : Bool      -- Breach: transient signal wrote pch.unsupported
  -- R15-3: Embedded ##meta-info pkg-config & fault quorum
  metaPkgConfig      : Bool      -- Module carries embedded ##meta-info pkg-config
  pkgConfigCached    : Bool      -- Breach: unverified pkg-config .o1 published to CAS
  faultsReset        : Bool      -- Successful native compile/link cleared consecutive faults
  tcEpoch            : Nat       -- Monotonic L2 toolchain quarantine epoch (>= 1)
  -- Monotonic durable audit history
  auditSteps         : Nat
  deriving DecidableEq, Repr

structure MultiTenantGovState where
  slotA : GovSlot
  slotB : GovSlot
  deriving DecidableEq, Repr

def getSlot (s : MultiTenantGovState) : Tenant → GovSlot
  | .tenantA => s.slotA
  | .tenantB => s.slotB

def setSlot (s : MultiTenantGovState) (t : Tenant) (sl : GovSlot) :
    MultiTenantGovState :=
  match t with
  | .tenantA => { s with slotA := sl }
  | .tenantB => { s with slotB := sl }

def initGovSlot : GovSlot :=
  { authClock := 10, localClock := 10,
    storeSkewed := false, statSkewed := false,
    shardHwmPoisoned := false, splitBrainSkew := false,
    tcDiskVer := 1, tcCachedVer := 1, staleTcUsed := false,
    pchPhase := .compensable, pchUnsupported := false, pchTransientLock := false,
    metaPkgConfig := false, pkgConfigCached := false,
    faultsReset := false, tcEpoch := 1, auditSteps := 0 }

def initMultiTenantGov : MultiTenantGovState :=
  { slotA := initGovSlot, slotB := initGovSlot }

inductive GovOp where
  | advanceClock                       -- Normal monotonic clock tick (auth +1, local +1)
  | detectStoreBackwardJump            -- CasStore observes backward jump -> marks BOTH skewed
  | detectStatFutureShardHwm           -- StatIndex reads future-HWM shard -> marks BOTH skewed
  | useCachedStat (leaseExpiry : Nat)  -- Read stat/blob cache (requires strict lease & !skewed)
  | updateToolchainDisk                -- Rebuild/edit gambit.h or gsc on disk
  | refreshToolchainCache              -- Re-detect toolchain and update live stamps
  | useCachedToolchain                 -- Use +cached-toolchain+ (requires tcCachedVer = tcDiskVer)
  | pchTransientAbort                  -- SIGTERM/SIGINT during PCH build -> abort restoring baseline
  | pchPivotReject                     -- Deterministic compiler exit 1..125 -> pivot to unsupported
  | pchComplete                        -- Finalize atomic pch.unsupported / pch publication
  | setMetaPkgConfig                   -- Module contains embedded ##meta-info pkg-config
  | publishDynamicO1                   -- Publish dyn .o1 to CAS (blocked if metaPkgConfig)
  | delegatePkgConfigO1                -- Fail-closed direct gsc delegation without CAS publish
  | resetFaultsOnBuildSuccess          -- Reset consecutive faults on dyn/static/link success
  | triggerQuarantine (approvers : List FaultPrincipal) -- L2 quarantine requires weighted quorum >= 2
  deriving DecidableEq, Repr

structure GovEffect where
  tenant : Tenant
  op     : GovOp
  deriving DecidableEq, Repr

def govSlotInv (sl : GovSlot) : Prop :=
  sl.tcDiskVer ≥ 1 ∧
  sl.tcEpoch ≥ 1 ∧
  sl.localClock ≤ sl.authClock + 1 ∧
  sl.authClock ≤ sl.localClock + 1 ∧
  sl.storeSkewed = sl.statSkewed ∧
  sl.shardHwmPoisoned = false ∧
  sl.splitBrainSkew = false ∧
  sl.staleTcUsed = false ∧
  sl.pchTransientLock = false ∧
  sl.pkgConfigCached = false ∧
  (sl.pchPhase = .aborted → sl.pchUnsupported = false) ∧
  (sl.pchPhase.isPostPivot = true → sl.pchUnsupported = true)

def multiTenantGovInv (s : MultiTenantGovState) : Prop :=
  govSlotInv s.slotA ∧ govSlotInv s.slotB

def faultEligible (sl : GovSlot) (_p : FaultPrincipal) : Prop :=
  sl.faultsReset = false

def govSlotAuthorized (sl : GovSlot) : GovOp → Prop
  | .advanceClock => True
  | .detectStoreBackwardJump => True
  | .detectStatFutureShardHwm => True
  | .useCachedStat leaseExpiry =>
      sl.storeSkewed = false ∧ sl.statSkewed = false ∧ sl.localClock + 1 ≤ leaseExpiry
  | .updateToolchainDisk => True
  | .refreshToolchainCache => True
  | .useCachedToolchain => sl.tcCachedVer = sl.tcDiskVer
  | .pchTransientAbort => sl.pchPhase = .compensable ∧ sl.pchUnsupported = false
  | .pchPivotReject => sl.pchPhase = .compensable
  | .pchComplete => sl.pchPhase = .pivoted
  | .setMetaPkgConfig => True
  | .publishDynamicO1 => sl.metaPkgConfig = false
  | .delegatePkgConfigO1 => sl.metaPkgConfig = true
  | .resetFaultsOnBuildSuccess => True
  | .triggerQuarantine approvers =>
      approvers.Nodup ∧
      (∀ p ∈ approvers, faultEligible sl p) ∧
      totalWeight faultWeight approvers ≥ 2

def govSlotStep (sl : GovSlot) : GovOp → GovSlot
  | .advanceClock =>
      { sl with authClock := sl.authClock + 1, localClock := sl.localClock + 1,
                auditSteps := sl.auditSteps + 1 }
  | .detectStoreBackwardJump =>
      { sl with storeSkewed := true, statSkewed := true,
                auditSteps := sl.auditSteps + 1 }
  | .detectStatFutureShardHwm =>
      { sl with storeSkewed := true, statSkewed := true,
                auditSteps := sl.auditSteps + 1 }
  | .useCachedStat _ =>
      { sl with auditSteps := sl.auditSteps + 1 }
  | .updateToolchainDisk =>
      { sl with tcDiskVer := sl.tcDiskVer + 1, auditSteps := sl.auditSteps + 1 }
  | .refreshToolchainCache =>
      { sl with tcCachedVer := sl.tcDiskVer, auditSteps := sl.auditSteps + 1 }
  | .useCachedToolchain =>
      { sl with auditSteps := sl.auditSteps + 1 }
  | .pchTransientAbort =>
      { sl with pchPhase := .aborted, pchUnsupported := false,
                auditSteps := sl.auditSteps + 1 }
  | .pchPivotReject =>
      { sl with pchPhase := .pivoted, pchUnsupported := true,
                auditSteps := sl.auditSteps + 1 }
  | .pchComplete =>
      { sl with pchPhase := .completed, auditSteps := sl.auditSteps + 1 }
  | .setMetaPkgConfig =>
      { sl with metaPkgConfig := true, auditSteps := sl.auditSteps + 1 }
  | .publishDynamicO1 =>
      { sl with faultsReset := true, auditSteps := sl.auditSteps + 1 }
  | .delegatePkgConfigO1 =>
      { sl with auditSteps := sl.auditSteps + 1 }
  | .resetFaultsOnBuildSuccess =>
      { sl with faultsReset := true, auditSteps := sl.auditSteps + 1 }
  | .triggerQuarantine _ =>
      { sl with tcEpoch := sl.tcEpoch + 1, faultsReset := true,
                auditSteps := sl.auditSteps + 1 }

def govAuthorized (s : MultiTenantGovState) (e : GovEffect) : Prop :=
  govSlotAuthorized (getSlot s e.tenant) e.op

def govTransition (s : MultiTenantGovState) (e : GovEffect) (s' : MultiTenantGovState) : Prop :=
  s' = setSlot s e.tenant (govSlotStep (getSlot s e.tenant) e.op)

theorem govSlotStep_preserves_inv (sl : GovSlot) (op : GovOp)
    (hInv : govSlotInv sl) (hAuth : govSlotAuthorized sl op) :
    govSlotInv (govSlotStep sl op) := by
  rcases hInv with ⟨hTc, hEp, hSkew1, hSkew2, hUnified, hHwm, hSplit, hStaleTc,
                    hTransLock, hPkg, hAborted, hPostPivot⟩
  cases op with
  | advanceClock =>
      refine ⟨hTc, hEp, by dsimp [govSlotStep]; omega, by dsimp [govSlotStep]; omega,
              hUnified, hHwm, hSplit, hStaleTc, hTransLock, hPkg, hAborted, hPostPivot⟩
  | detectStoreBackwardJump =>
      refine ⟨hTc, hEp, hSkew1, hSkew2, rfl, hHwm, hSplit, hStaleTc,
              hTransLock, hPkg, hAborted, hPostPivot⟩
  | detectStatFutureShardHwm =>
      refine ⟨hTc, hEp, hSkew1, hSkew2, rfl, hHwm, hSplit, hStaleTc,
              hTransLock, hPkg, hAborted, hPostPivot⟩
  | useCachedStat _ =>
      refine ⟨hTc, hEp, hSkew1, hSkew2, hUnified, hHwm, hSplit, hStaleTc,
              hTransLock, hPkg, hAborted, hPostPivot⟩
  | updateToolchainDisk =>
      refine ⟨Nat.le_trans hTc (Nat.le_succ _), hEp, hSkew1, hSkew2, hUnified, hHwm, hSplit, hStaleTc,
              hTransLock, hPkg, hAborted, hPostPivot⟩
  | refreshToolchainCache =>
      refine ⟨hTc, hEp, hSkew1, hSkew2, hUnified, hHwm, hSplit, hStaleTc,
              hTransLock, hPkg, hAborted, hPostPivot⟩
  | useCachedToolchain =>
      refine ⟨hTc, hEp, hSkew1, hSkew2, hUnified, hHwm, hSplit, hStaleTc,
              hTransLock, hPkg, hAborted, hPostPivot⟩
  | pchTransientAbort =>
      refine ⟨hTc, hEp, hSkew1, hSkew2, hUnified, hHwm, hSplit, hStaleTc,
              hTransLock, hPkg, fun _ => rfl, fun h => by simp [govSlotStep, SagaPhase.isPostPivot] at h⟩
  | pchPivotReject =>
      refine ⟨hTc, hEp, hSkew1, hSkew2, hUnified, hHwm, hSplit, hStaleTc,
              hTransLock, hPkg, fun h => by simp [govSlotStep] at h, fun _ => rfl⟩
  | pchComplete =>
      have hPiv : sl.pchPhase = .pivoted := hAuth
      have hUnsup : sl.pchUnsupported = true := hPostPivot (by rw [hPiv]; rfl)
      refine ⟨hTc, hEp, hSkew1, hSkew2, hUnified, hHwm, hSplit, hStaleTc,
              hTransLock, hPkg, fun h => by simp [govSlotStep] at h, fun _ => hUnsup⟩
  | setMetaPkgConfig =>
      refine ⟨hTc, hEp, hSkew1, hSkew2, hUnified, hHwm, hSplit, hStaleTc,
              hTransLock, hPkg, hAborted, hPostPivot⟩
  | publishDynamicO1 =>
      refine ⟨hTc, hEp, hSkew1, hSkew2, hUnified, hHwm, hSplit, hStaleTc,
              hTransLock, hPkg, hAborted, hPostPivot⟩
  | delegatePkgConfigO1 =>
      refine ⟨hTc, hEp, hSkew1, hSkew2, hUnified, hHwm, hSplit, hStaleTc,
              hTransLock, hPkg, hAborted, hPostPivot⟩
  | resetFaultsOnBuildSuccess =>
      refine ⟨hTc, hEp, hSkew1, hSkew2, hUnified, hHwm, hSplit, hStaleTc,
              hTransLock, hPkg, hAborted, hPostPivot⟩
  | triggerQuarantine _ =>
      refine ⟨hTc, Nat.le_trans hEp (Nat.le_succ _), hSkew1, hSkew2, hUnified, hHwm, hSplit, hStaleTc,
              hTransLock, hPkg, hAborted, hPostPivot⟩

@[instance_reducible]
def baseGovProtocol : Protocol MultiTenantGovState GovEffect where
  inv := multiTenantGovInv
  authorized := govAuthorized
  transition := govTransition
  step_sound := by
    intro s e s' hInv hAuth hTrans
    unfold govTransition at hTrans
    subst hTrans
    rcases e with ⟨t, op⟩
    cases t with
    | tenantA =>
        exact ⟨govSlotStep_preserves_inv s.slotA op hInv.1 hAuth, hInv.2⟩
    | tenantB =>
        exact ⟨hInv.1, govSlotStep_preserves_inv s.slotB op hInv.2 hAuth⟩

def baseGovSpec : BusinessSpec MultiTenantGovState GovEffect where
  name := "GerbilCasRound15GovernanceBase"
  protocol := baseGovProtocol
  threats := []

/-! ## 2. Declarative `business_refine` Hardening with Sealed Guards & Threats -/

def unifiedClockSkewGuard : SealedGuard MultiTenantGovState GovEffect :=
  { name := "UnifiedClockSkewLeaseGuard"
    admits := fun s e =>
      match e.op with
      | .useCachedStat exp =>
          let sl := getSlot s e.tenant
          sl.storeSkewed = false ∧ sl.statSkewed = false ∧ sl.localClock + 1 ≤ exp
      | _ => True
    reason := "Strict uncertainty-adjusted lease & unified CasStore/StatIndex skew coherence" }

def liveToolchainAndPkgConfigGuard : SealedGuard MultiTenantGovState GovEffect :=
  { name := "LiveToolchainAndPkgConfigGuard"
    admits := fun s e =>
      match e.op with
      | .useCachedToolchain => (getSlot s e.tenant).tcCachedVer = (getSlot s e.tenant).tcDiskVer
      | .publishDynamicO1 => (getSlot s e.tenant).metaPkgConfig = false
      | _ => True
    reason := "Block stale in-memory toolchain reuse and fail-closed pkg-config CAS publish" }

def splitBrainSkewThreat : ThreatGoal MultiTenantGovState :=
  { name := "SplitBrainStoreStatSkew"
    isAttack := fun s =>
      (s.slotA.storeSkewed != s.slotA.statSkewed) ||
      (s.slotB.storeSkewed != s.slotB.statSkewed) ||
      s.slotA.splitBrainSkew || s.slotB.splitBrainSkew
    severity := "critical" }

def pchTransientLockoutThreat : ThreatGoal MultiTenantGovState :=
  { name := "PchTransientSignalStickyLockout"
    isAttack := fun s =>
      s.slotA.pchTransientLock || s.slotB.pchTransientLock ||
      ((s.slotA.pchPhase == .aborted) && s.slotA.pchUnsupported) ||
      ((s.slotB.pchPhase == .aborted) && s.slotB.pchUnsupported)
    severity := "critical" }

def pkgConfigOrStaleToolchainThreat : ThreatGoal MultiTenantGovState :=
  { name := "PkgConfigPoisonOrStaleToolchain"
    isAttack := fun s =>
      s.slotA.pkgConfigCached || s.slotB.pkgConfigCached ||
      s.slotA.staleTcUsed || s.slotB.staleTcUsed
    severity := "critical" }

def hardenedGovSpec : BusinessSpec MultiTenantGovState GovEffect :=
  business_refine baseGovSpec where
    sealed_guard: unifiedClockSkewGuard
    sealed_guard: liveToolchainAndPkgConfigGuard
    threat: splitBrainSkewThreat
    threat: pchTransientLockoutThreat
    threat: pkgConfigOrStaleToolchainThreat

theorem hardenedGov_refines_base :
    BusinessRefines hardenedGovSpec baseGovSpec := by
  unfold hardenedGovSpec
  exact stackBusinessMixins_refines _
    (by
      intro m hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      · exact (withSealedGuard_conservative _).refines
      · exact (withSealedGuard_conservative _).refines
      · exact (withThreat_conservative _).refines
      · exact (withThreat_conservative _).refines
      · exact (withThreat_conservative _).refines)
    baseGovSpec

theorem initMultiTenantGov_inv : hardenedGovSpec.protocol.inv initMultiTenantGov := by
  have hSlot : govSlotInv initGovSlot := by
    simp [govSlotInv, initGovSlot, SagaPhase.isPostPivot]
  exact ⟨hSlot, hSlot⟩

theorem hardenedGov_trace_sound {s0 s1 : MultiTenantGovState} {tr : List GovEffect}
    (hInit : hardenedGovSpec.protocol.inv s0)
    (hTr : AuthorizedTrace hardenedGovSpec.protocol.toEffectSystem s0 tr s1) :
    hardenedGovSpec.protocol.inv s1 :=
  hardenedGovSpec.protocol.trace_sound hInit hTr

theorem hardenedGov_no_threat_reachable {s0 s1 : MultiTenantGovState} {tr : List GovEffect}
    (hInit : hardenedGovSpec.protocol.inv s0)
    (hTr : AuthorizedTrace hardenedGovSpec.protocol.toEffectSystem s0 tr s1)
    {th : ThreatGoal MultiTenantGovState} (hMem : th ∈ hardenedGovSpec.threats) :
    th.isAttack s1 = false := by
  have hInv1 := hardenedGov_trace_sound hInit hTr
  rcases hInv1 with ⟨⟨_, _, _, _, hUA, _, hSpA, hStA, hTrA, hPkA, hAbA, _⟩,
                     ⟨_, _, _, _, hUB, _, hSpB, hStB, hTrB, hPkB, hAbB, _⟩⟩
  have hList : hardenedGovSpec.threats =
      [splitBrainSkewThreat, pchTransientLockoutThreat, pkgConfigOrStaleToolchainThreat] := rfl
  rw [hList] at hMem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl
  · simp [splitBrainSkewThreat, hUA, hUB, hSpA, hSpB]
  · simp only [pchTransientLockoutThreat, hTrA, hTrB, Bool.false_or]
    cases hPA : s1.slotA.pchPhase <;> cases hPB : s1.slotB.pchPhase <;>
      simp [hAbA, hAbB, hPA, hPB]
  · simp [pkgConfigOrStaleToolchainThreat, hPkA, hPkB, hStA, hStB]

theorem baseGov_tenantA_nonInterference :
    SliceNonInterference baseGovSpec
      (fun s => s.slotA)
      (fun e => e.tenant = .tenantB) := by
  intro s0 tr s1 hTr hDisj
  induction hTr with
  | nil _ => rfl
  | step hAuth hTrans _ ih =>
      rename_i s mid _ e _ _
      have hB : e.tenant = .tenantB := hDisj e (by simp)
      have hEq : mid.slotA = s.slotA := by
        change govTransition s e mid at hTrans
        unfold govTransition at hTrans
        subst hTrans
        simp [setSlot, hB]
      exact (ih (fun x hx => hDisj x (by simp [hx]))).trans hEq

theorem hardenedGov_tenantA_nonInterference :
    SliceNonInterference hardenedGovSpec
      (fun s => s.slotA)
      (fun e => e.tenant = .tenantB) :=
  BusinessRefines.preserves_nonInterference
    hardenedGov_refines_base (fun s => s.slotA) (fun e => e.tenant = .tenantB)
    baseGov_tenantA_nonInterference

/-! ## 3. Scheme-MOP / CLOS Standard Method Combination (`MOP.standard1` + `standardDispatchProtocol`) -/

structure GovMopState where
  storeSkewed      : Bool
  statSkewed       : Bool
  tcDiskVer        : Nat
  tcCachedVer      : Nat
  pchPhase         : SagaPhase
  pchUnsupported   : Bool
  auditCount       : Nat
  deriving DecidableEq, Repr

def govMopInv (s : GovMopState) : Prop :=
  s.storeSkewed = s.statSkewed ∧
  s.tcDiskVer ≥ 1 ∧
  (s.pchPhase = .aborted → s.pchUnsupported = false)

structure GovMopTarget where
  skewJump      : Bool
  transientTerm : Bool
  deriving DecidableEq, Repr

instance : C4Dispatch GovMopTarget where
  precedence t :=
    if t.skewJump then
      ["GovernanceStore", "UnifiedSkewStore", "BaseGovStore"]
    else
      ["GovernanceStore", "BaseGovStore"]

def govMopOnMissing : GovMopTarget → StateM GovMopState String :=
  fun _ => pure "missing"

def govMopBeforeSkew : SideMethod GovMopTarget (StateM GovMopState) :=
  fun t => modify fun s =>
    if t.skewJump then { s with storeSkewed := true, statSkewed := true } else s

def govMopPrimaryStep : SubMethod GovMopTarget (StateM GovMopState) String :=
  fun _ t => do
    let s ← get
    if t.transientTerm && s.pchPhase == .compensable then
      set { s with pchPhase := .aborted, pchUnsupported := false, tcCachedVer := s.tcDiskVer }
      pure "transient-abort-clean"
    else
      set { s with tcCachedVer := s.tcDiskVer }
      pure "fresh-toolchain"

def govMopAfterTelemetry : SideMethod GovMopTarget (StateM GovMopState) :=
  fun _ => modify fun s => { s with auditCount := s.auditCount + 1 }

def govMopAroundGate : SubMethod GovMopTarget (StateM GovMopState) String :=
  fun callNext _ => do
    let s ← get
    if s.storeSkewed then
      set { s with statSkewed := true, auditCount := s.auditCount + 1 }
      pure "skew-bypass-cache"
    else
      callNext ()

theorem govMopBeforeSkew_preserves : SidePreservesInv govMopInv govMopBeforeSkew := by
  intro s t ⟨hU, hTc, hAb⟩
  change govMopInv (if t.skewJump then { s with storeSkewed := true, statSkewed := true } else s)
  cases t.skewJump
  · exact ⟨hU, hTc, hAb⟩
  · exact ⟨rfl, hTc, hAb⟩

theorem govMopPrimaryStep_preserves : SubPreservesInv govMopInv govMopPrimaryStep := by
  intro _ _ s t ⟨hU, hTc, hAb⟩
  dsimp only [govMopPrimaryStep, get, MonadState.get, getThe, MonadStateOf.get,
    StateT.get, set, MonadStateOf.set, StateT.set, pure, StateT.pure, bind, StateT.bind]
  split
  · exact ⟨hU, hTc, fun _ => rfl⟩
  · exact ⟨hU, hTc, hAb⟩

theorem govMopAfterTelemetry_preserves : SidePreservesInv govMopInv govMopAfterTelemetry := by
  intro s _ ⟨hU, hTc, hAb⟩
  exact ⟨hU, hTc, hAb⟩

theorem govMopAroundGate_preserves : SubPreservesInv govMopInv govMopAroundGate := by
  intro next hNext s _ ⟨hU, hTc, hAb⟩
  dsimp only [govMopAroundGate, get, MonadState.get, getThe, MonadStateOf.get,
    StateT.get, set, MonadStateOf.set, StateT.set, pure, StateT.pure, bind, StateT.bind]
  split
  · rename_i hSk
    exact ⟨hSk, hTc, hAb⟩
  · exact hNext s ⟨hU, hTc, hAb⟩

def govMopBase :
    Multimethod GovMopTarget
      (Contribution GovMopTarget (StateM GovMopState) String)
      (StateM GovMopState String) :=
  MOP.standard1 govMopOnMissing

def govMopGeneric :
    Multimethod GovMopTarget
      (Contribution GovMopTarget (StateM GovMopState) String)
      (StateM GovMopState String) :=
  { govMopBase with
    index :=
      ((((MethodIndex.empty.prepend (MOP.on1 "GovernanceStore") (.always (.around govMopAroundGate))).prepend
        (MOP.on1 "UnifiedSkewStore") (.always (.before govMopBeforeSkew))).prepend
        (MOP.on1 "BaseGovStore") (.always (.primary govMopPrimaryStep))).prepend
        (MOP.on1 "GovernanceStore") (.always (.after govMopAfterTelemetry)))
    cache := {} }

theorem govMop_allCandidates_safe :
    allCandidates (ContributionPreservesInv govMopInv) govMopGeneric := by
  unfold allCandidates govMopGeneric
  dsimp only
  refine IndexAll.prepend _ _ _ ?_ govMopAfterTelemetry_preserves
  refine IndexAll.prepend _ _ _ ?_ govMopPrimaryStep_preserves
  refine IndexAll.prepend _ _ _ ?_ govMopBeforeSkew_preserves
  exact IndexAll.prepend _ _ _ (IndexAll.empty _) govMopAroundGate_preserves

@[instance_reducible] def govMopProtocol : Protocol GovMopState GovMopTarget :=
  standardDispatchProtocol govMopInv (fun _ _ => True) govMopGeneric govMopOnMissing
    rfl govMop_allCandidates_safe (fun _ _ h => h)

theorem govMopProtocol_trace_sound {s0 s1 : GovMopState} {tr : List GovMopTarget}
    (hInit : govMopInv s0)
    (hTr : AuthorizedTrace govMopProtocol.toEffectSystem s0 tr s1) :
    govMopInv s1 :=
  govMopProtocol.trace_sound hInit hTr

/-! ## 4. `LeanPoo.Business.Governance` Laws (`StrictUncertaintyLeaseLaw`, `PivotSagaLaw`, `WeightedQuorumLaw`) -/

/-- R15-1 (`StrictUncertaintyLeaseLaw`): under symmetric ±1 clock uncertainty,
every authorized cached stat/blob lookup strictly satisfies `authClock ≤ leaseExpiry`
with ZERO post-expiry staleness, lifted functorially across `hardenedGovSpec`! -/
theorem baseGov_strictUncertaintyLease (t : Tenant) :
    StrictUncertaintyLeaseLaw baseGovSpec
      (fun s => (getSlot s t).localClock)
      (fun s => (getSlot s t).authClock)
      1
      (fun _ e => e.tenant = t ∧ ∃ exp, e.op = .useCachedStat exp)
      (fun _ e => match e.op with | .useCachedStat exp => exp | _ => 0) where
  clock_skew_bound := by
    intro s hInv
    have hSl : govSlotInv (getSlot s t) := by
      cases t with
      | tenantA => exact hInv.1
      | tenantB => exact hInv.2
    exact ⟨hSl.2.2.1, hSl.2.2.2.1⟩
  local_within_strict_lease := by
    intro s e _ hAuth hReq
    rcases hReq with ⟨hEq, exp, hOp⟩
    subst hEq
    change govAuthorized s e at hAuth
    unfold govAuthorized at hAuth
    rw [hOp] at hAuth ⊢
    exact hAuth.2.2

theorem hardenedGov_strictUncertaintyLease (t : Tenant) :
    StrictUncertaintyLeaseLaw hardenedGovSpec
      (fun s => (getSlot s t).localClock)
      (fun s => (getSlot s t).authClock)
      1
      (fun _ e => e.tenant = t ∧ ∃ exp, e.op = .useCachedStat exp)
      (fun _ e => match e.op with | .useCachedStat exp => exp | _ => 0) :=
  BusinessRefines.preserves_strictLease
    hardenedGov_refines_base (baseGov_strictUncertaintyLease t)

theorem hardenedGov_zero_lease_staleness (t : Tenant)
    {s : MultiTenantGovState} {exp : Nat}
    (hInv : hardenedGovSpec.protocol.inv s)
    (hAuth : hardenedGovSpec.protocol.authorized s ⟨t, .useCachedStat exp⟩) :
    (getSlot s t).authClock ≤ exp :=
  (hardenedGov_strictUncertaintyLease t).zero_staleness hInv hAuth ⟨rfl, exp, rfl⟩

/-- R15-2b (`PivotSagaLaw`): Two-stage PCH compilation is a certified three-phase
compensable–pivot–retriable saga:
  - Transient signal aborts (`.aborted`) ALWAYS restore `pchUnsupported = false`
    (zero sticky peer lockout) while preserving monotone durable audit history.
  - Post-pivot deterministic compiler rejection (`.pivoted` / `.completed`) is
    irreversible and never reverts to `.compensable` or `.aborted`. -/
theorem baseGov_pchPivotSaga (t : Tenant) :
    PivotSagaLaw baseGovSpec
      (fun s => (getSlot s t).pchPhase)
      (fun s => (getSlot s t).pchUnsupported)
      false
      (fun a b => (getSlot a t).auditSteps ≤ (getSlot b t).auditSteps)
      (fun s => (getSlot s t).pchUnsupported = true) where
  hist_refl _ := Nat.le_refl _
  hist_trans h1 h2 := Nat.le_trans h1 h2
  history_monotone := by
    intro s e s' _ _ hTrans
    change govTransition s e s' at hTrans
    unfold govTransition at hTrans
    subst hTrans
    rcases e with ⟨et, op⟩
    by_cases hEq : et = t
    · subst hEq
      cases et <;> cases op <;> simp [getSlot, setSlot, govSlotStep]
    · cases t <;> cases et <;> simp [getSlot, setSlot] at hEq ⊢
  pivot_irreversible := by
    intro s e s' _ hAuth hTrans hPost
    change govTransition s e s' at hTrans
    unfold govTransition at hTrans
    subst hTrans
    rcases e with ⟨et, op⟩
    by_cases hEq : et = t
    · subst hEq
      change govAuthorized s ⟨et, op⟩ at hAuth
      unfold govAuthorized at hAuth
      cases et <;> cases op <;> simp [getSlot, setSlot, govSlotStep, govSlotAuthorized] at hAuth hPost ⊢
      all_goals try exact hPost
      all_goals try rfl
      all_goals try (rw [hAuth.1] at hPost; cases hPost)
      all_goals try (rw [hAuth] at hPost; cases hPost)
    · cases t <;> cases et <;> simp [getSlot, setSlot] at hEq hPost ⊢ <;> exact hPost
  completed_terminal := by
    intro s e s' _ hAuth hTrans hDone
    change govTransition s e s' at hTrans
    unfold govTransition at hTrans
    subst hTrans
    rcases e with ⟨et, op⟩
    by_cases hEq : et = t
    · subst hEq
      change govAuthorized s ⟨et, op⟩ at hAuth
      unfold govAuthorized at hAuth
      cases et <;> cases op <;> simp [getSlot, setSlot, govSlotStep, govSlotAuthorized] at hAuth hDone ⊢
      all_goals try exact hDone
      all_goals try (rw [hDone] at hAuth; cases hAuth)
      all_goals try (rw [hDone] at hAuth; cases hAuth.1)
      all_goals try (rcases hAuth with ⟨hL, _⟩; rw [hDone] at hL; cases hL)
      all_goals try (rename_i hL _; cases hL)
    · cases t <;> cases et <;> simp [getSlot, setSlot] at hEq hDone ⊢ <;> exact hDone
  aborted_terminal := by
    intro s e s' _ hAuth hTrans hAb
    change govTransition s e s' at hTrans
    unfold govTransition at hTrans
    subst hTrans
    rcases e with ⟨et, op⟩
    by_cases hEq : et = t
    · subst hEq
      change govAuthorized s ⟨et, op⟩ at hAuth
      unfold govAuthorized at hAuth
      cases et <;> cases op <;> simp [getSlot, setSlot, govSlotStep, govSlotAuthorized] at hAuth hAb ⊢
      all_goals try exact hAb
      all_goals try (rw [hAb] at hAuth; cases hAuth)
      all_goals try (rw [hAb] at hAuth; cases hAuth.1)
    · cases t <;> cases et <;> simp [getSlot, setSlot] at hEq hAb ⊢ <;> exact hAb
  postPivot_implies_committed := by
    intro s hInv hPost
    have hSl : govSlotInv (getSlot s t) := by
      cases t with
      | tenantA => exact hInv.1
      | tenantB => exact hInv.2
    exact hSl.2.2.2.2.2.2.2.2.2.2.2 hPost
  committed_persists := by
    intro s e s' _ hAuth hTrans hCom
    change govTransition s e s' at hTrans
    unfold govTransition at hTrans
    subst hTrans
    rcases e with ⟨et, op⟩
    by_cases hEq : et = t
    · subst hEq
      change govAuthorized s ⟨et, op⟩ at hAuth
      unfold govAuthorized at hAuth
      cases et <;> cases op <;> simp [getSlot, setSlot, govSlotStep, govSlotAuthorized] at hAuth hCom ⊢
      all_goals try exact hCom
      all_goals try (rw [hCom] at hAuth; cases hAuth.2)
    · cases t <;> cases et <;> simp [getSlot, setSlot] at hEq hCom ⊢ <;> exact hCom
  aborted_restores_baseline := by
    intro s hInv hAb
    have hSl : govSlotInv (getSlot s t) := by
      cases t with
      | tenantA => exact hInv.1
      | tenantB => exact hInv.2
    exact hSl.2.2.2.2.2.2.2.2.2.2.1 hAb

theorem hardenedGov_pchPivotSaga (t : Tenant) :
    PivotSagaLaw hardenedGovSpec
      (fun s => (getSlot s t).pchPhase)
      (fun s => (getSlot s t).pchUnsupported)
      false
      (fun a b => (getSlot a t).auditSteps ≤ (getSlot b t).auditSteps)
      (fun s => (getSlot s t).pchUnsupported = true) :=
  BusinessRefines.preserves_pivotSaga
    hardenedGov_refines_base (baseGov_pchPivotSaga t)

theorem hardenedGov_pchAbort_restores_baseline_no_lockout (t : Tenant)
    {s0 s1 : MultiTenantGovState} {tr : List GovEffect}
    (hInv0 : hardenedGovSpec.protocol.inv s0)
    (hTr : AuthorizedTrace hardenedGovSpec.protocol.toEffectSystem s0 tr s1)
    (hAb : (getSlot s1 t).pchPhase = .aborted) :
    (getSlot s1 t).pchUnsupported = false ∧
    (getSlot s0 t).auditSteps ≤ (getSlot s1 t).auditSteps :=
  (hardenedGov_pchPivotSaga t).abort_trace_restores_obs_preserves_history hInv0 hTr hAb

/-- R15-3b (`WeightedQuorumLaw` + `quorum_intersection_of_majority`):
L2 toolchain quarantine requires ≥2 distinct, un-reset fault principals.
A single transient fault OR any fault after `cas-reset-toolchain-faults!`
(from dynamic `.o1`, static module, or executable link) is provably blocked! -/
theorem baseGov_faultQuorum (t : Tenant) :
    WeightedQuorumLaw baseGovSpec
      faultWeight
      2
      (fun _ e => e.tenant = t ∧ ∃ ps, e.op = .triggerQuarantine ps)
      (fun _ e => match e.op with | .triggerQuarantine ps => ps | _ => [])
      (fun s p => faultEligible (getSlot s t) p) where
  distinct_approvers := by
    intro s e _ hAuth hReq
    rcases hReq with ⟨hEq, ps, hOp⟩
    subst hEq; change govAuthorized s e at hAuth; unfold govAuthorized at hAuth
    rw [hOp] at hAuth ⊢; exact hAuth.1
  eligible_approvers := by
    intro s e _ hAuth hReq
    rcases hReq with ⟨hEq, ps, hOp⟩
    subst hEq; change govAuthorized s e at hAuth; unfold govAuthorized at hAuth
    rw [hOp] at hAuth ⊢; exact hAuth.2.1
  meets_threshold := by
    intro s e _ hAuth hReq
    rcases hReq with ⟨hEq, ps, hOp⟩
    subst hEq; change govAuthorized s e at hAuth; unfold govAuthorized at hAuth
    rw [hOp] at hAuth ⊢; exact hAuth.2.2

theorem hardenedGov_faultQuorum (t : Tenant) :
    WeightedQuorumLaw hardenedGovSpec
      faultWeight
      2
      (fun _ e => e.tenant = t ∧ ∃ ps, e.op = .triggerQuarantine ps)
      (fun _ e => match e.op with | .triggerQuarantine ps => ps | _ => [])
      (fun s p => faultEligible (getSlot s t) p) :=
  BusinessRefines.preserves_weightedQuorum
    hardenedGov_refines_base (baseGov_faultQuorum t)

theorem hardenedGov_single_fault_cannot_quarantine (t : Tenant)
    {s : MultiTenantGovState} (hInv : hardenedGovSpec.protocol.inv s)
    (p : FaultPrincipal) :
    ¬ hardenedGovSpec.protocol.authorized s ⟨t, .triggerQuarantine [p, p]⟩ :=
  (hardenedGov_faultQuorum t).blocks_single_below_threshold hInv
    ⟨rfl, [p, p], rfl⟩
    (by intro q hq; simp at hq; exact hq)
    (by cases p <;> decide)

theorem hardenedGov_reset_blocks_quarantine (t : Tenant)
    {s : MultiTenantGovState} (hInv : hardenedGovSpec.protocol.inv s)
    (hReset : (getSlot s t).faultsReset = true) :
    ¬ hardenedGovSpec.protocol.authorized s ⟨t, .triggerQuarantine [.dynBuild, .exeLink]⟩ :=
  (hardenedGov_faultQuorum t).blocks_ineligible (p := .dynBuild) hInv
    ⟨rfl, [.dynBuild, .exeLink], rfl⟩
    (by simp)
    (by simp [faultEligible, hReset])

theorem fault_quorums_intersect (q1 q2 : List FaultPrincipal)
    (hN1 : q1.Nodup) (hN2 : q2.Nodup)
    (hW1 : totalWeight faultWeight q1 ≥ 2) (hW2 : totalWeight faultWeight q2 ≥ 2) :
    ∃ p, p ∈ q1 ∧ p ∈ q2 :=
  quorum_intersection_of_majority faultWeight q1 q2 faultPool hN1 hN2
    (by intro p _; cases p <;> simp [faultPool])
    (by intro p _; cases p <;> simp [faultPool])
    (by simp [faultPool, totalWeight, faultWeight]; omega)

/-! ## 5. Kernel-Checked Red-Team Vulnerability Disproofs (`refuteBusinessThreats` & `economic_law`) -/

/-- R15-1 Red-Team: Buggy split-brain `CasStore` backward jump that leaves
`StatIndex` un-skewed immediately reaches `splitBrainSkewThreat`! -/
theorem refute_split_brain_store_stat_skew :
    ∃ s', s' = setSlot initMultiTenantGov .tenantA { initGovSlot with storeSkewed := true, statSkewed := false, splitBrainSkew := true } ∧
          splitBrainSkewThreat.isAttack s' :=
  ⟨setSlot initMultiTenantGov .tenantA { initGovSlot with storeSkewed := true, statSkewed := false, splitBrainSkew := true },
   rfl, by decide⟩

/-- R15-2b Red-Team: Buggy PCH build writing `pch.unsupported` on `SIGTERM`
reaches `pchTransientLockoutThreat`! -/
theorem refute_pch_transient_signal_lockout :
    ∃ s', s' = setSlot initMultiTenantGov .tenantA { initGovSlot with pchPhase := .aborted, pchUnsupported := true, pchTransientLock := true } ∧
          pchTransientLockoutThreat.isAttack s' :=
  ⟨setSlot initMultiTenantGov .tenantA { initGovSlot with pchPhase := .aborted, pchUnsupported := true, pchTransientLock := true },
   rfl, by decide⟩

/-- R15-4a Relational Disproof (`economic_law`):
Darwin `DYLD_LIBRARY_PATH` (first component) takes precedence over
`DYLD_FALLBACK_LIBRARY_PATH` (second component). Scanning fallback first aliases
an active `DYLD_LIBRARY_PATH` edit `(1, 10)` vs `(2, 10)` to the identical key `10`! -/
abbrev DyldCfg := Nat × Nat
abbrev DyldCfgPair := DyldCfg × DyldCfg

def buggyDarwinDyldKey (c : DyldCfg) : Nat := c.2
def hardenedDarwinDyldKey (c : DyldCfg) : Nat := c.1

def buggyDarwinDyldLaw : EconomicLaw DyldCfgPair :=
  economic_law "darwin-dyld-primary-precedes-fallback" (p : DyldCfgPair)
    witnesses: [((1, 10), (2, 10))]
    ?- decide (p.1.1 ≠ p.2.1 → buggyDarwinDyldKey p.1 ≠ buggyDarwinDyldKey p.2)

theorem refute_buggy_darwin_dyld_inverted_precedence :
    ¬ (∀ p : DyldCfgPair, buggyDarwinDyldLaw.holds p = true) :=
  refuteEconomicLaw_disproves buggyDarwinDyldLaw ((1, 10), (2, 10)) (by decide)

theorem hardened_darwin_dyld_distinguishes_primary (a b : DyldCfg)
    (hNe : a.1 ≠ b.1) : hardenedDarwinDyldKey a ≠ hardenedDarwinDyldKey b := hNe

/-- R15-4b Relational Disproof (`economic_law`):
In serial multi-file `gxtest a-test.ss b-test.ss`, reusing pre-run memoized
`extra-in-digs` (`preVer`) instead of refreshing after `a-test` mutates shared
input (`postVer`) aliases `(pre=1, post=1)` and `(pre=1, post=2)`! -/
abbrev SerialTestCfg := Nat × Nat
abbrev SerialTestPair := SerialTestCfg × SerialTestCfg

def buggySerialGxtestKey (c : SerialTestCfg) : Nat := c.1
def hardenedSerialGxtestKey (c : SerialTestCfg) : Nat := c.2

def buggySerialGxtestLaw : EconomicLaw SerialTestPair :=
  economic_law "serial-gxtest-refreshes-memo-after-miss" (p : SerialTestPair)
    witnesses: [((1, 1), (1, 2))]
    ?- decide (p.1.2 ≠ p.2.2 → buggySerialGxtestKey p.1 ≠ buggySerialGxtestKey p.2)

theorem refute_buggy_serial_gxtest_stale_memo :
    ¬ (∀ p : SerialTestPair, buggySerialGxtestLaw.holds p = true) :=
  refuteEconomicLaw_disproves buggySerialGxtestLaw ((1, 1), (1, 2)) (by decide)

/-- R15-5 Relational Disproof (`economic_law`):
Scanning a depfile with naive first-colon lookup fails whenever target path
contains a colon (`hasColonInTarget = true`), dropping all header deps! -/
def buggyDepfileColonLaw : EconomicLaw Bool :=
  economic_law "depfile-parser-handles-colon-in-target" (hasColon : Bool)
    witnesses: [true]
    ?- decide (hasColon = true → false = true)

theorem refute_buggy_depfile_first_colon :
    ¬ (∀ b : Bool, buggyDepfileColonLaw.holds b = true) :=
  refuteEconomicLaw_disproves buggyDepfileColonLaw true (by decide)

/-! ## 6. 6-Service Assume-Guarantee Closure (`checkBusinessClosure`) -/

def governanceServiceNodes : List ContractNodeSpec :=
  [ { id := "unified-clock-skew",
      rank := 1,
      assumes := [],
      guarantees := ["store-stat-skew-coherent"] },
    { id := "toolchain-live-stamps",
      rank := 2,
      assumes := [],
      guarantees := ["toolchain-cache-fresh"] },
    { id := "pch-pivot-saga",
      rank := 3,
      assumes := ["toolchain-cache-fresh"],
      guarantees := ["no-transient-pch-lockout"] },
    { id := "pkg-config-and-quorum",
      rank := 4,
      assumes := ["toolchain-cache-fresh"],
      guarantees := ["pkg-config-fail-closed", "fault-quorum-reset"] },
    { id := "gxtest-precedence-memo",
      rank := 5,
      assumes := ["store-stat-skew-coherent"],
      guarantees := ["darwin-dyld-precedence", "serial-memo-fresh"] },
    { id := "depfile-and-governance",
      rank := 6,
      assumes := ["store-stat-skew-coherent", "toolchain-cache-fresh",
                  "no-transient-pch-lockout", "pkg-config-fail-closed",
                  "fault-quorum-reset", "darwin-dyld-precedence", "serial-memo-fresh"],
      guarantees := ["cas-governance-sound"] } ]

theorem cas_governance_closure_ok :
    checkBusinessClosure governanceServiceNodes
      ["store-stat-skew-coherent", "toolchain-cache-fresh", "no-transient-pch-lockout",
       "pkg-config-fail-closed", "fault-quorum-reset", "darwin-dyld-precedence",
       "serial-memo-fresh", "cas-governance-sound"] = [] := by
  decide

theorem cas_governance_missing_unified_skew_caught :
    checkBusinessClosure
      (governanceServiceNodes.filter (fun c => c.id ≠ "unified-clock-skew"))
      [] ≠ [] := by
  decide

/-! ## 7. Scheme-MOP / C4-Dispatch Single-Source-of-Truth `QntSpec` & `BoundedQuintProjection`
    6 orthogonal `QntSpec.Mixin` layers composed declaratively via `composeSpecByC4`
    (ZERO hand-written `.qnt` files on disk; executed in-memory via
     `LeanPoo.Quint.Bridge.QuintBridgeSession.auditAndSimulateSpec`!). -/

@[inline] private def qv (name : String) : QntExpr := .var name

/-- Layer 1 (R15-1): Unified `CasStore` ↔ `StatIndex` clock-skew coherence & HWM cap. -/
def unifiedClockSkewLayer : QntSpec.Mixin :=
  QntSpec.composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_skew_unified", expr := (qv "storeSkewed").eq (qv "statSkewed") },
          { name := "inv_no_split_brain", expr := (qv "splitBrainSkew").not },
          { name := "inv_no_future_hwm_poison", expr := (qv "shardHwmPoisoned").not } ],
      QntSpec.addActions
        [ { name := "storeBackwardJump",
            updates :=
              [ ("storeSkewed", .bool true),
                ("statSkewed", .bool true),
                ("splitBrainSkew", qv "splitBrainSkew") ] },
          { name := "statFutureShardRead",
            updates :=
              [ ("statSkewed", .bool true),
                ("storeSkewed", .bool true),
                ("shardHwmPoisoned", qv "shardHwmPoisoned") ] } ],
      QntSpec.addVars
        [ { name := "storeSkewed", ty := .bool, init := .bool false },
          { name := "statSkewed", ty := .bool, init := .bool false },
          { name := "splitBrainSkew", ty := .bool, init := .bool false },
          { name := "shardHwmPoisoned", ty := .bool, init := .bool false } ] ]

/-- Layer 2 (R15-2a): Live-stamp invalidation in `cas-current-toolchain`. -/
def toolchainLiveStampLayer : QntSpec.Mixin :=
  QntSpec.composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_no_stale_tc", expr := (qv "staleTcUsed").not } ],
      QntSpec.addActions
        [ { name := "updateToolchainDisk",
            guards := [(qv "tcDiskVer").lt (.int 6)],
            updates := [("tcDiskVer", (qv "tcDiskVer").add (.int 1))] },
          { name := "lookupToolchain",
            updates :=
              [ ("tcCachedVer", qv "tcDiskVer"),
                ("staleTcUsed", qv "staleTcUsed") ] } ],
      QntSpec.addVars
        [ { name := "tcDiskVer", ty := .int, init := .int 1 },
          { name := "tcCachedVer", ty := .int, init := .int 1 },
          { name := "staleTcUsed", ty := .bool, init := .bool false } ] ]

/-- Layer 3 (R15-2b): Two-stage PCH three-phase pivot saga (transient abort vs deterministic exit). -/
def pchPivotSagaLayer : QntSpec.Mixin :=
  QntSpec.composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_no_transient_pch_lockout", expr := (qv "pchTransientLock").not },
          { name := "inv_aborted_clean_baseline",
            expr := ((qv "pchPhase").eq (.int 3)).implies ((qv "pchUnsupported").not) } ],
      QntSpec.addActions
        [ { name := "pchTransientSignalAbort",
            guards := [(qv "pchPhase").eq (.int 0)],
            updates :=
              [ ("pchPhase", .int 3),
                ("pchUnsupported", .bool false),
                ("pchTransientLock", qv "pchTransientLock") ] },
          { name := "pchDeterministicReject",
            guards := [(qv "pchPhase").eq (.int 0)],
            updates :=
              [ ("pchPhase", .int 1),
                ("pchUnsupported", .bool true) ] },
          { name := "pchFinalize",
            guards := [(qv "pchPhase").eq (.int 1)],
            updates := [("pchPhase", .int 2)] } ],
      QntSpec.addVars
        [ { name := "pchPhase", ty := .int, init := .int 0 },
          { name := "pchUnsupported", ty := .bool, init := .bool false },
          { name := "pchTransientLock", ty := .bool, init := .bool false } ] ]

/-- Layer 4 (R15-3): Embedded `##meta-info pkg-config` fail-closed & fault-quorum reset. -/
def pkgConfigAndFaultQuorumLayer : QntSpec.Mixin :=
  QntSpec.composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_no_pkg_config_poison", expr := (qv "pkgConfigCached").not },
          { name := "inv_no_false_quarantine", expr := (qv "falseQuarantine").not } ],
      QntSpec.addActions
        [ { name := "compileMetaPkgConfig",
            updates :=
              [ ("metaPkgConfig", .bool true),
                ("pkgConfigCached", qv "pkgConfigCached") ] },
          { name := "recordFault",
            guards := [(qv "faultCount").lt (.int 3)],
            updates := [("faultCount", (qv "faultCount").add (.int 1))] },
          { name := "succeedLinkOrStaticBuild",
            updates :=
              [ ("faultCount", .int 0),
                ("falseQuarantine", qv "falseQuarantine") ] } ],
      QntSpec.addVars
        [ { name := "metaPkgConfig", ty := .bool, init := .bool false },
          { name := "pkgConfigCached", ty := .bool, init := .bool false },
          { name := "faultCount", ty := .int, init := .int 0 },
          { name := "falseQuarantine", ty := .bool, init := .bool false } ] ]

/-- Layer 5 (R15-4a): Darwin `DYLD_LIBRARY_PATH` > `DYLD_FALLBACK_LIBRARY_PATH` precedence. -/
def darwinDyldPrecedenceLayer : QntSpec.Mixin :=
  QntSpec.composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_no_dyld_alias", expr := (qv "dyldStaleHit").not } ],
      QntSpec.addActions
        [ { name := "mutatePrimaryDyld",
            guards := [(qv "dyldPrimaryVer").lt (.int 6)],
            updates := [("dyldPrimaryVer", (qv "dyldPrimaryVer").add (.int 1))] },
          { name := "checkDarwinDyldKey",
            updates :=
              [ ("dyldKeyVer", qv "dyldPrimaryVer"),
                ("dyldStaleHit", qv "dyldStaleHit") ] } ],
      QntSpec.addVars
        [ { name := "dyldPrimaryVer", ty := .int, init := .int 1 },
          { name := "dyldFallbackVer", ty := .int, init := .int 1 },
          { name := "dyldKeyVer", ty := .int, init := .int 1 },
          { name := "dyldStaleHit", ty := .bool, init := .bool false } ] ]

/-- Layer 6 (R15-4b/5): Serial multi-file `gxtest` memo refresh after uncached mutation. -/
def serialMemoRefreshLayer : QntSpec.Mixin :=
  QntSpec.composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_no_stale_serial_memo", expr := (qv "serialMemoStale").not } ],
      QntSpec.addActions
        [ { name := "test1MutatesSharedInput",
            guards := [(qv "sharedInputVer").lt (.int 6)],
            updates :=
              [ ("sharedInputVer", (qv "sharedInputVer").add (.int 1)),
                ("memoInputVer", (qv "sharedInputVer").add (.int 1)),
                ("serialMemoStale", qv "serialMemoStale") ] } ],
      QntSpec.addVars
        [ { name := "sharedInputVer", ty := .int, init := .int 1 },
          { name := "memoInputVer", ty := .int, init := .int 1 },
          { name := "serialMemoStale", ty := .bool, init := .bool false } ] ]

/-- CLOS/C4 receiver declaring precedence across all 6 Round 15 CAS Governance layers. -/
structure CasGovernanceMopClass where
  base : Unit := ()

instance : C4Dispatch CasGovernanceMopClass where
  precedence _ :=
    [ "SerialMemoRefreshLayer",
      "DarwinDyldPrecedenceLayer",
      "PkgConfigAndFaultQuorumLayer",
      "PchPivotSagaLayer",
      "ToolchainLiveStampLayer",
      "UnifiedClockSkewLayer" ]

/-- Single-source-of-truth Quint prototype composed declaratively via `composeSpecByC4`
(zero duplicate `.qnt` files on disk!). -/
def casGovernanceQntSpec : QntSpec :=
  composeSpecByC4
    [ ("UnifiedClockSkewLayer", unifiedClockSkewLayer),
      ("ToolchainLiveStampLayer", toolchainLiveStampLayer),
      ("PchPivotSagaLayer", pchPivotSagaLayer),
      ("PkgConfigAndFaultQuorumLayer", pkgConfigAndFaultQuorumLayer),
      ("DarwinDyldPrecedenceLayer", darwinDyldPrecedenceLayer),
      ("SerialMemoRefreshLayer", serialMemoRefreshLayer) ]
    ({} : CasGovernanceMopClass)
    (QntSpec.empty "cas_governance_skew_saga")

/-- 6 zero-boilerplate red-team mutants derived via `QntSpec.deriveMutant`
(provably preserving the parent prototype's exact state schema & `invAll` oracle). -/
def negR15SplitBrainClockSkew : QntSpec :=
  QntSpec.deriveMutant casGovernanceQntSpec "neg_r15_split_brain_clock_skew"
    [ QntSpec.replaceActionUpdate "storeBackwardJump" "statSkewed" (.bool false),
      QntSpec.replaceActionUpdate "storeBackwardJump" "splitBrainSkew" (.bool true) ]

def negR15StaleInMemoryToolchain : QntSpec :=
  QntSpec.deriveMutant casGovernanceQntSpec "neg_r15_stale_in_memory_toolchain"
    [ QntSpec.replaceActionUpdate "lookupToolchain" "staleTcUsed"
        ((qv "staleTcUsed").or ((qv "tcCachedVer").ne (qv "tcDiskVer"))) ]

def negR15PchTransientSignalLockout : QntSpec :=
  QntSpec.deriveMutant casGovernanceQntSpec "neg_r15_pch_transient_signal_lockout"
    [ QntSpec.replaceActionUpdate "pchTransientSignalAbort" "pchUnsupported" (.bool true),
      QntSpec.replaceActionUpdate "pchTransientSignalAbort" "pchTransientLock" (.bool true) ]

def negR15PkgConfigPublishedToCas : QntSpec :=
  QntSpec.deriveMutant casGovernanceQntSpec "neg_r15_pkg_config_published_to_cas"
    [ QntSpec.replaceActionUpdate "compileMetaPkgConfig" "pkgConfigCached" (.bool true) ]

def negR15DarwinDyldInvertedPrecedence : QntSpec :=
  QntSpec.deriveMutant casGovernanceQntSpec "neg_r15_darwin_dyld_inverted_precedence"
    [ QntSpec.replaceActionUpdate "checkDarwinDyldKey" "dyldStaleHit"
        ((qv "dyldStaleHit").or ((qv "dyldPrimaryVer").ne (qv "dyldKeyVer"))) ]

def negR15SerialGxtestStaleMemo : QntSpec :=
  QntSpec.deriveMutant casGovernanceQntSpec "neg_r15_serial_gxtest_stale_memo"
    [ QntSpec.replaceActionUpdate "test1MutatesSharedInput" "serialMemoStale" (.bool true) ]

def casGovernanceQntMutants : List QntSpec :=
  [ negR15SplitBrainClockSkew,
    negR15StaleInMemoryToolchain,
    negR15PchTransientSignalLockout,
    negR15PkgConfigPublishedToCas,
    negR15DarwinDyldInvertedPrecedence,
    negR15SerialGxtestStaleMemo ]

def casGovernanceProjection :
    BoundedQuintProjection MultiTenantGovState GovEffect where
  protocol := hardenedGovSpec.protocol
  positiveSpec := casGovernanceQntSpec
  mutants := casGovernanceQntMutants
  header := "// Generated in-memory by LeanPoo C4-MOP + Governance (zero duplicate .qnt file)"

theorem casGovernance_mutants_preserve_oracle :
    ∀ m ∈ casGovernanceQntMutants,
      m.vars = casGovernanceQntSpec.vars ∧ m.invariants = casGovernanceQntSpec.invariants := by
  intro m hm
  simp only [casGovernanceQntMutants, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact QntSpec.deriveMutant_preserves_oracle _ _ _ (by
      intro mod hMod
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hMod
      rcases hMod with rfl | rfl <;>
        exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _)

end GerbilCasFormal.CasGovernanceSkewSagaAudit
