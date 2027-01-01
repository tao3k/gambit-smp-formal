import LeanPoo.Business.Metatheory
import LeanPoo.Business.Strategy

/-!
  Gerbil Multi-Agent CAS Business-Logic Vulnerability Audit & Kernel Proofs
  (`GerbilCasFormal.CasBusinessLogicAudit`).

  Applies `LeanPoo.Business` (`Interface`, `Combinators`, `Projection`, `Syntax`,
  `Metatheory`, `Strategy`) directly to Gerbil `:std/make/cas` (`stat-index.ss`,
  `toolchain.ss`, `store.ss`, `sharding.ss`, `projection.ss`, `test-cache.ss`):

  1. **5-Layer Multi-Tenant CAS Policy Refinement Hierarchy (`business_refine`)**:
     - Layer 0 (`baseCasBusinessSpec`): Unbounded two-tenant `(slotA, slotB)` CAS
       state machine with monotonic toolchain epochs, epoch-versioned PCH/ThinLTO
       directories, stat-index clock high-water marks, FFI depfile verification,
       and executable-link / gxtest pre-post torn-commit gates.
     - Layer 1 (`sealed_rule` `epochScopedQuarantineGuard`): L2 quarantine bumps
       `epoch → epoch + 1` and moves ONLY `e<prev>` to quarantine, preserving
       concurrent `e<next>` directories.
     - Layer 2 (`sealed_rule` `tornCommitGateGuard`): Executable linking and
       `gxtest` pass-receipt publication require exact pre/post equality of
       toolchain epoch, object/source inputs, and external/symlinked fixtures.
     - Layer 3 (`sealed_rule` `nadirClockQuarantineGuard`): Any backward wall-clock
       step (`clockNow < statHwm`) quarantines the stat shard regardless of file
       mtime nadir.
     - Layer 4 (`sealed_rule` `ffiDepIntegrityGuard`): Two-level FFI `deps.sexp`
       reads enforce content-digest verification (`verify? = #t`).
     - Layer 5 (`withIdempotency` + `threat_query` + `contract:`): Prevents double
       quarantine of the same epoch and closes cross-service Assume-Guarantee
       obligations across all 6 CAS modules.
  2. **O(1) Cross-Tenant Non-Interference Transfer**:
     Proved once on `baseCasBusinessSpec` and transferred across all 5 layers via
     `BusinessRefines.preserves_nonInterference` (zero Dynamic Frames boilerplate).
  3. **Constructive Kernel Refutations (`refuteBusinessThreats`)**:
     Synthesizes shortest concrete `AttackTrace`s inside Lean's kernel (`0 sorryAx`,
     `0 native_decide`, zero SMT in TCB) for four real Round 12 bugs:
     - R12-1: Backward clock-jump nadir poisoning (`skew-floor = now - 2`).
     - R12-2: Unversioned `pch/` / `thinlto/` L2 quarantine split-brain.
     - R12-3: `cas-gxtest-fresh-memo-context` stale epoch/extra-input torn commit.
     - R12-4: `cas-link-executable-cached!` missing pre/post torn-commit gate.
  4. **Relational Key-Confusion Refutation (`refuteEconomicLaw`)**:
     Constructively disproves key-injection soundness when `cc-stamp` / unresolved
     local imports are omitted from the cache key.
  5. **Cross-Service Assume-Guarantee Closure (`checkBusinessClosure`)** &
     **Strategy Routing (`LeanPoo.Business.Strategy`)**.
-/

namespace GerbilCasFormal.CasBusinessLogicAudit

open LeanPoo.Prototype
open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open LeanPoo.Verification
open LeanPoo.Business
open LeanPoo.Business.Metatheory
open LeanPoo.Quint
open LeanPoo.Quint.Ir
open scoped LeanPoo.Business.Syntax

/-! ## 1. Multi-Tenant Gerbil CAS Domain Model -/

inductive CasTenant where
  | tenantA
  | tenantB
  deriving DecidableEq, Repr

/-- Per-toolchain/workspace CAS operational slot. -/
structure CasSlot where
  tcEpoch            : Nat
  activeDirEpoch     : Nat
  quarantinedEpochs  : List Nat
  clockNow           : Nat
  statHwm            : Nat
  statShardClean     : Bool
  preBuildEpoch      : Nat
  preInputVer        : Nat
  liveInputVer       : Nat
  publishedTorn      : Bool
  ffiDepsVerified    : Bool
  deriving DecidableEq, Repr

structure MultiTenantCasState where
  slotA : CasSlot
  slotB : CasSlot
  deriving DecidableEq, Repr

inductive CasAction where
  | l2Quarantine (prevEp : Nat)
  | mutateInput (newVer : Nat)
  | startBuild
  | publishLink (postEp postInputVer : Nat)
  | publishGxtestPass (postEp postInputVer : Nat)
  | clockJumpAndReadStat (newNow : Nat) (quarantineShard : Bool)
  | readFfiDeps (verifyDigest : Bool)
  deriving DecidableEq, Repr

structure CasEffect where
  tenant : CasTenant
  action : CasAction
  deriving DecidableEq, Repr

def slotFor (s : MultiTenantCasState) (t : CasTenant) : CasSlot :=
  match t with
  | .tenantA => s.slotA
  | .tenantB => s.slotB

/-- Core safety invariant per tenant slot:
    1. Toolchain epoch is positive (`tcEpoch ≥ 1`) and active PCH/ThinLTO dir
       always matches `tcEpoch` (`activeDirEpoch = tcEpoch`).
    2. Current active epoch is NEVER in `quarantinedEpochs` (no split-brain!).
    3. No torn executable or gxtest pass receipt is ever published.
    4. Stat shard is clean whenever current wall clock is below high-water mark.
    5. Every FFI depfile read enforces digest verification. -/
def slotSafe (sl : CasSlot) : Prop :=
  sl.tcEpoch ≥ 1 ∧
  sl.activeDirEpoch = sl.tcEpoch ∧
  (∀ q, q ∈ sl.quarantinedEpochs → q < sl.tcEpoch) ∧
  sl.publishedTorn = false ∧
  (sl.clockNow < sl.statHwm → sl.statShardClean = true) ∧
  sl.ffiDepsVerified = true

def multiTenantCasInv (s : MultiTenantCasState) : Prop :=
  slotSafe s.slotA ∧ slotSafe s.slotB

def applySlotAction (sl : CasSlot) (act : CasAction) (sl' : CasSlot) : Prop :=
  match act with
  | .l2Quarantine prevEp =>
      prevEp = sl.tcEpoch ∧
      sl' = { sl with
        tcEpoch := sl.tcEpoch + 1
        activeDirEpoch := sl.tcEpoch + 1
        quarantinedEpochs := prevEp :: sl.quarantinedEpochs }
  | .mutateInput newVer =>
      sl' = { sl with liveInputVer := newVer }
  | .startBuild =>
      sl' = { sl with
        preBuildEpoch := sl.tcEpoch
        preInputVer := sl.liveInputVer }
  | .publishLink postEp postInputVer =>
      postEp = sl.tcEpoch ∧
      postInputVer = sl.liveInputVer ∧
      let torn := !(decide (postEp = sl.preBuildEpoch ∧ postInputVer = sl.preInputVer))
      sl' = { sl with publishedTorn := sl.publishedTorn || torn }
  | .publishGxtestPass postEp postInputVer =>
      postEp = sl.tcEpoch ∧
      postInputVer = sl.liveInputVer ∧
      let torn := !(decide (postEp = sl.preBuildEpoch ∧ postInputVer = sl.preInputVer))
      sl' = { sl with publishedTorn := sl.publishedTorn || torn }
  | .clockJumpAndReadStat newNow quarantineShard =>
      let newClean := if newNow < sl.statHwm then quarantineShard else sl.statShardClean
      let newHwm := if newNow < sl.statHwm then (if quarantineShard then newNow else sl.statHwm)
                    else max sl.statHwm newNow
      sl' = { sl with
        clockNow := newNow
        statHwm := newHwm
        statShardClean := newClean }
  | .readFfiDeps verifyDigest =>
      sl' = { sl with ffiDepsVerified := sl.ffiDepsVerified && verifyDigest }

def casBaseAuthorized (s : MultiTenantCasState) (e : CasEffect) : Prop :=
  let sl := slotFor s e.tenant
  match e.action with
  | .l2Quarantine prevEp => prevEp = sl.tcEpoch
  | .mutateInput _ => True
  | .startBuild => True
  | .publishLink postEp postInputVer =>
      postEp = sl.preBuildEpoch ∧ postInputVer = sl.preInputVer
  | .publishGxtestPass postEp postInputVer =>
      postEp = sl.preBuildEpoch ∧ postInputVer = sl.preInputVer
  | .clockJumpAndReadStat newNow quarantineShard =>
      newNow < sl.statHwm → quarantineShard = true
  | .readFfiDeps verifyDigest =>
      verifyDigest = true

def casTransition (s : MultiTenantCasState) (e : CasEffect) (s' : MultiTenantCasState) : Prop :=
  match e.tenant with
  | .tenantA =>
      ∃ sl', applySlotAction s.slotA e.action sl' ∧ s' = { s with slotA := sl' }
  | .tenantB =>
      ∃ sl', applySlotAction s.slotB e.action sl' ∧ s' = { s with slotB := sl' }

theorem applySlotAction_safe (sl sl' : CasSlot) (act : CasAction)
    (hInv : slotSafe sl)
    (hAuth : match act with
      | .l2Quarantine prevEp => prevEp = sl.tcEpoch
      | .mutateInput _ => True
      | .startBuild => True
      | .publishLink postEp postInputVer =>
          postEp = sl.preBuildEpoch ∧ postInputVer = sl.preInputVer
      | .publishGxtestPass postEp postInputVer =>
          postEp = sl.preBuildEpoch ∧ postInputVer = sl.preInputVer
      | .clockJumpAndReadStat newNow quarantineShard =>
          newNow < sl.statHwm → quarantineShard = true
      | .readFfiDeps verifyDigest => verifyDigest = true)
    (hStep : applySlotAction sl act sl') :
    slotSafe sl' := by
  rcases hInv with ⟨hPos, hDir, hQuars, hTorn, hClock, hFfi⟩
  cases act with
  | l2Quarantine prevEp =>
      rcases hStep with ⟨hEq, rfl⟩
      refine ⟨by dsimp only; omega, rfl, ?_, hTorn, hClock, hFfi⟩
      intro q hMem
      dsimp only at hMem ⊢
      rcases List.mem_cons.mp hMem with rfl | hOld
      · omega
      · have := hQuars q hOld
        omega
  | mutateInput newVer =>
      subst hStep
      exact ⟨hPos, hDir, hQuars, hTorn, hClock, hFfi⟩
  | startBuild =>
      subst hStep
      exact ⟨hPos, hDir, hQuars, hTorn, hClock, hFfi⟩
  | publishLink postEp postInputVer =>
      rcases hStep with ⟨_, _, rfl⟩
      rcases hAuth with ⟨hEp, hIn⟩
      refine ⟨hPos, hDir, hQuars, ?_, hClock, hFfi⟩
      simp [hTorn, hEp, hIn]
  | publishGxtestPass postEp postInputVer =>
      rcases hStep with ⟨_, _, rfl⟩
      rcases hAuth with ⟨hEp, hIn⟩
      refine ⟨hPos, hDir, hQuars, ?_, hClock, hFfi⟩
      simp [hTorn, hEp, hIn]
  | clockJumpAndReadStat newNow quarantineShard =>
      subst hStep
      refine ⟨hPos, hDir, hQuars, hTorn, ?_, hFfi⟩
      intro hLt
      by_cases hJump : newNow < sl.statHwm
      · have hQ : quarantineShard = true := hAuth hJump
        simp [hJump, hQ]
      · simp [hJump] at hLt
        omega
  | readFfiDeps verifyDigest =>
      subst hStep
      refine ⟨hPos, hDir, hQuars, hTorn, hClock, ?_⟩
      simp [hFfi, hAuth]

/-- Layer 0: Base Multi-Tenant Gerbil CAS `BusinessSpec` Prototype. -/
def baseCasBusinessSpec : BusinessSpec MultiTenantCasState CasEffect :=
  { name := "gerbil-cas-base"
    protocol :=
      { inv := multiTenantCasInv
        authorized := casBaseAuthorized
        transition := casTransition
        step_sound := by
          intro s e s' hInv hAuth hStep
          rcases hInv with ⟨hA, hB⟩
          cases hT : e.tenant with
          | tenantA =>
              unfold casTransition at hStep
              rw [hT] at hStep
              rcases hStep with ⟨sl', hAct, rfl⟩
              unfold casBaseAuthorized slotFor at hAuth
              rw [hT] at hAuth
              exact ⟨applySlotAction_safe _ _ _ hA hAuth hAct, hB⟩
          | tenantB =>
              unfold casTransition at hStep
              rw [hT] at hStep
              rcases hStep with ⟨sl', hAct, rfl⟩
              unfold casBaseAuthorized slotFor at hAuth
              rw [hT] at hAuth
              exact ⟨hA, applySlotAction_safe _ _ _ hB hAuth hAct⟩ } }

/-! ## 2. 5-Layer Declarative `business_refine` Policy Stack -/

/-- Layer 1 (`sealed_rule`): L2 quarantine MUST only quarantine the exact prior
    epoch (`prevEp = tcEpoch`), never an already-active next-epoch directory. -/
def epochScopedQuarantineGuard : SealedGuard MultiTenantCasState CasEffect :=
  sealed_rule "epoch-scoped-l2-quarantine" (s : MultiTenantCasState) (e : CasEffect)
    reason: "L2 quarantine must move only e<prevEpoch> after monotonic epoch bump"
    :- match e.action with
       | .l2Quarantine prevEp => prevEp = (slotFor s e.tenant).tcEpoch
       | _ => True

/-- Layer 2 (`sealed_rule`): Pre/Post Torn-Commit Gate on executable linking
    and `gxtest` pass-receipt publication. -/
def tornCommitGateGuard : SealedGuard MultiTenantCasState CasEffect :=
  sealed_rule "pre-post-torn-commit-gate" (s : MultiTenantCasState) (e : CasEffect)
    reason: "publishLink and publishGxtestPass must match pre-snapshot epoch and inputs"
    :- match e.action with
       | .publishLink postEp postIn =>
           postEp = (slotFor s e.tenant).preBuildEpoch ∧
           postIn = (slotFor s e.tenant).preInputVer
       | .publishGxtestPass postEp postIn =>
           postEp = (slotFor s e.tenant).preBuildEpoch ∧
           postIn = (slotFor s e.tenant).preInputVer
       | _ => True

/-- Layer 3 (`sealed_rule`): Backward clock-jump nadir quarantine gate. -/
def nadirClockQuarantineGuard : SealedGuard MultiTenantCasState CasEffect :=
  sealed_rule "backward-clock-nadir-quarantine" (s : MultiTenantCasState) (e : CasEffect)
    reason: "backward wall-clock step below statHwm must quarantine stat shard"
    :- match e.action with
       | .clockJumpAndReadStat newNow qShard =>
           newNow < (slotFor s e.tenant).statHwm → qShard = true
       | _ => True

/-- Layer 4 (`sealed_rule`): FFI two-level depfile digest verification gate. -/
def ffiDepIntegrityGuard : SealedGuard MultiTenantCasState CasEffect :=
  sealed_rule "ffi-depfile-verify-digest" (_s : MultiTenantCasState) (e : CasEffect)
    reason: "every two-level FFI deps.sexp read must enforce verify? = #t"
    :- match e.action with
       | .readFfiDeps verifyDigest => verifyDigest = true
       | _ => True

/-- Layer 5 (`IdempotencyLaw`): No `(tenant, epoch)` can be quarantined twice. -/
def quarantineIdempotencyLaw : IdempotencyLaw MultiTenantCasState CasEffect (CasTenant × Nat) :=
  { name := "l2-quarantine-epoch-idempotency"
    reqKey := fun e =>
      match e.action with
      | .l2Quarantine prevEp => some (e.tenant, prevEp)
      | _ => none
    seenKeys := fun s k => k.2 ∈ (slotFor s k.1).quarantinedEpochs }

/-- Prolog-style adversarial `threat_query` predicates (`$appendOnly`). -/
def tornPublishThreat : ThreatGoal MultiTenantCasState :=
  threat_query "torn-artifact-published" (s : MultiTenantCasState)
    severity: "critical"
    ?- (s.slotA.publishedTorn || s.slotB.publishedTorn)

def nadirClockPoisonThreat : ThreatGoal MultiTenantCasState :=
  threat_query "backward-clock-nadir-poison" (s : MultiTenantCasState)
    severity: "critical"
    ?- ((s.slotA.clockNow < s.slotA.statHwm && !s.slotA.statShardClean) ||
        (s.slotB.clockNow < s.slotB.statHwm && !s.slotB.statShardClean))

def splitBrainQuarantineThreat : ThreatGoal MultiTenantCasState :=
  threat_query "l2-quarantine-active-epoch-splitbrain" (s : MultiTenantCasState)
    severity: "critical"
    ?- (s.slotA.activeDirEpoch ∈ s.slotA.quarantinedEpochs ||
        s.slotB.activeDirEpoch ∈ s.slotB.quarantinedEpochs)

/-- Production Hardened Gerbil CAS `BusinessSpec` composed via `business_refine`. -/
def hardenedCasBusinessSpec : BusinessSpec MultiTenantCasState CasEffect :=
  business_refine baseCasBusinessSpec where
    sealed_guard: epochScopedQuarantineGuard
    sealed_guard: tornCommitGateGuard
    sealed_guard: nadirClockQuarantineGuard
    sealed_guard: ffiDepIntegrityGuard
    idempotency:  quarantineIdempotencyLaw
    threat:       tornPublishThreat
    threat:       nadirClockPoisonThreat
    threat:       splitBrainQuarantineThreat
    contract:     assumes: ["os-atomic-rename", "toolchain-epoch-monotone"]
                  guarantees: ["no-torn-publish", "nadir-clock-safe", "epoch-isolated-quarantine"]

/-! ## 3. O(1) Refinement & Cross-Tenant Non-Interference Transfer -/

/-- `hardenedCasBusinessSpec` is a strict behavioral refinement of `baseCasBusinessSpec`. -/
theorem hardenedCas_refines_base :
    BusinessRefines hardenedCasBusinessSpec baseCasBusinessSpec := by
  have h1 := (withSealedGuard_conservative epochScopedQuarantineGuard).refines
  have h2 := (withSealedGuard_conservative tornCommitGateGuard).refines
  have h3 := (withSealedGuard_conservative nadirClockQuarantineGuard).refines
  have h4 := (withSealedGuard_conservative ffiDepIntegrityGuard).refines
  have h5 := (withIdempotency_conservative quarantineIdempotencyLaw).refines
  have h6 := (withThreat_conservative (Effect := CasEffect) tornPublishThreat).refines
  have h7 := (withThreat_conservative (Effect := CasEffect) nadirClockPoisonThreat).refines
  have h8 := (withThreat_conservative (Effect := CasEffect) splitBrainQuarantineThreat).refines
  have h9 := (withAssumeGuarantee_conservative (State := MultiTenantCasState) (Effect := CasEffect)
                ["os-atomic-rename", "toolchain-epoch-monotone"]
                ["no-torn-publish", "nadir-clock-safe", "epoch-isolated-quarantine"]).refines
  exact (compose_policyMixin h1
    (compose_policyMixin h2
      (compose_policyMixin h3
        (compose_policyMixin h4
          (compose_policyMixin h5
            (compose_policyMixin h6
              (compose_policyMixin h7
                (compose_policyMixin h8
                  (compose_policyMixin h9 identity_policyMixin)))))))))
    baseCasBusinessSpec baseCasBusinessSpec

/-- Kernel soundness across arbitrary unbounded traces of `hardenedCasBusinessSpec`. -/
theorem hardenedCas_trace_sound
    {s0 s1 : MultiTenantCasState} {tr : List CasEffect}
    (hInit : multiTenantCasInv s0)
    (hTr : AuthorizedTrace hardenedCasBusinessSpec.protocol.toEffectSystem s0 tr s1) :
    multiTenantCasInv s1 :=
  hardenedCasBusinessSpec.trace_sound hInit hTr

/-- Base Cross-Tenant Non-Interference: actions on `tenantB` NEVER perturb `slotA`. -/
theorem baseCas_tenantA_nonInterference :
    SliceNonInterference baseCasBusinessSpec
      (fun s => s.slotA)
      (fun e => e.tenant = .tenantB) := by
  intro s0 tr s1 hTr hDisj
  induction hTr with
  | nil _ => rfl
  | @step s sm sf e tr' hAuth hStep hRest ih =>
      have hB : e.tenant = .tenantB := hDisj e (List.mem_cons_self ..)
      unfold baseCasBusinessSpec at hStep
      dsimp only [Protocol.toEffectSystem] at hStep
      unfold casTransition at hStep
      rw [hB] at hStep
      rcases hStep with ⟨sl', _, rfl⟩
      exact ih (fun e' hMem => hDisj e' (List.mem_cons_of_mem e hMem))

/-- **O(1) Non-Interference Transfer**: transfers `tenantA` isolation through
    all 5 `business_refine` layers in ONE line without re-proving any step! -/
theorem hardenedCas_tenantA_nonInterference :
    SliceNonInterference hardenedCasBusinessSpec
      (fun s => s.slotA)
      (fun e => e.tenant = .tenantB) :=
  hardenedCas_refines_base.preserves_nonInterference
    (fun s => s.slotA) (fun e => e.tenant = .tenantB)
    baseCas_tenantA_nonInterference

/-! ## 4. Constructive Kernel Business-Logic Vulnerability Refutations (`refuteBusinessThreats`) -/

/-! ### 4.1 Vuln R12-1: Backward Clock-Jump Nadir Poisoning (`stat-index.ss`) -/

structure ClockBugState where
  clockNow     : Nat   -- 0 = nadir (999), 1 = post-nadir (1005), 2 = pre-jump (2000)
  diskHwm      : Nat   -- 0 = none, 2 = 2000
  fileEditedAt : Nat   -- 0 = nadir (999), 2 = old clean
  cachedStale  : Bool
  servedPoison : Bool
  deriving DecidableEq, Repr

inductive ClockBugAct where
  | flushAt2000
  | jumpBackEditAtNadir999
  | startAt1005WithNaiveSkewFloor
  deriving DecidableEq, Repr

def clockBugStates : List ClockBugState :=
  [0, 1, 2].flatMap fun c =>
  [0, 2].flatMap fun h =>
  [0, 2].flatMap fun f =>
  [false, true].flatMap fun cs =>
  [false, true].map fun sp =>
    { clockNow := c, diskHwm := h, fileEditedAt := f, cachedStale := cs, servedPoison := sp }

def clockBugStep (s : ClockBugState) (a : ClockBugAct) : Option ClockBugState :=
  match a with
  | .flushAt2000 =>
      if s.clockNow == 2 && s.diskHwm == 0 then
        some { s with diskHwm := 2 }
      else none
  | .jumpBackEditAtNadir999 =>
      -- NTP steps clock backward to 999 (0); file edited at 999 while no process runs
      if s.diskHwm == 2 && s.clockNow == 2 && !s.cachedStale then
        some { s with clockNow := 0, fileEditedAt := 0, cachedStale := true }
      else none
  | .startAt1005WithNaiveSkewFloor =>
      -- Process starts at 1005 (1) < 2000 (2); naive skew-floor = 1005 misses nadir mtime 999!
      if s.clockNow == 0 && s.diskHwm == 2 && s.cachedStale && s.fileEditedAt < 1 then
        some { s with clockNow := 1, servedPoison := true }
      else none

def clockBugBackwardSys : BackwardSystem ClockBugState ClockBugAct :=
  { isInit := fun s =>
      s.clockNow == 2 && s.diskHwm == 0 && s.fileEditedAt == 2 &&
      !s.cachedStale && !s.servedPoison
    predecessors := fun s' =>
      clockBugStates.flatMap fun s =>
        [ClockBugAct.flushAt2000, .jumpBackEditAtNadir999, .startAt1005WithNaiveSkewFloor].filterMap
          fun a => if clockBugStep s a == some s' then some (a, s) else none
    stepRel := fun s a s' => clockBugStep s a = some s'
    pred_sound := by
      intro s' a s hMem
      simp only [List.mem_flatMap, List.mem_filterMap, Option.ite_none_right_eq_some,
                 Option.some.injEq, Prod.mk.injEq, beq_iff_eq] at hMem
      rcases hMem with ⟨s0, _, a0, _, hStep, rfl, rfl⟩
      exact hStep }

def clockBugSpec : BusinessSpec ClockBugState ClockBugAct :=
  { name := "buggy-stat-index-naive-skew-floor"
    protocol :=
      { inv := fun _ => True
        authorized := fun _ _ => True
        transition := fun s a s' => clockBugStep s a = some s'
        step_sound := fun _ _ _ _ _ _ => trivial }
    threats :=
      [ threat_query "nadir-poison-served" (s : ClockBugState) ?- s.servedPoison ] }

def clockBugTrace : AttackTrace ClockBugState ClockBugAct :=
  { initial := { clockNow := 2, diskHwm := 0, fileEditedAt := 2, cachedStale := false, servedPoison := false }
    steps :=
      [ (.flushAt2000,
         { clockNow := 2, diskHwm := 2, fileEditedAt := 2, cachedStale := false, servedPoison := false }),
        (.jumpBackEditAtNadir999,
         { clockNow := 0, diskHwm := 2, fileEditedAt := 0, cachedStale := true, servedPoison := false }),
        (.startAt1005WithNaiveSkewFloor,
         { clockNow := 1, diskHwm := 2, fileEditedAt := 0, cachedStale := true, servedPoison := true }) ] }

/-- Constructive kernel proof: `refuteBusinessThreats` finds the exact 3-step
    nadir clock-jump exploit on buggy `stat-index.ss` and disproves safety. -/
theorem refute_nadir_clock_jump_poison :
    ¬ (∀ s, Reachable clockBugBackwardSys.isInit clockBugBackwardSys.stepRel s →
        clockBugSpec.anyThreatActive s = false) := by
  have hRes : refuteBusinessThreats clockBugSpec clockBugBackwardSys clockBugStates 4 256 =
      .refuted clockBugTrace := by decide
  exact refuteBusinessThreats_disproves_safety clockBugSpec clockBugBackwardSys
    clockBugStates 4 256 clockBugTrace hRes

/-! ### 4.2 Vuln R12-2: Unversioned `pch/` / `thinlto/` L2 Quarantine Split-Brain -/

structure L2BugState where
  epoch          : Nat   -- 1 or 2
  peerDirActive  : Bool  -- epoch-2 builder wrote into unversioned shared `pch/`
  quarantinedNew : Bool  -- epoch-1 quarantine moved the shared `pch/` away!
  deriving DecidableEq, Repr

inductive L2BugAct where
  | bumpEpoch1To2
  | peerCreatesSharedPchDir
  | renameUnversionedPchToQuarantine
  deriving DecidableEq, Repr

def l2BugStates : List L2BugState :=
  [1, 2].flatMap fun e =>
  [false, true].flatMap fun p =>
  [false, true].map fun q =>
    { epoch := e, peerDirActive := p, quarantinedNew := q }

def l2BugStep (s : L2BugState) (a : L2BugAct) : Option L2BugState :=
  match a with
  | .bumpEpoch1To2 =>
      if s.epoch == 1 then some { s with epoch := 2 } else none
  | .peerCreatesSharedPchDir =>
      if s.epoch == 2 && !s.peerDirActive then some { s with peerDirActive := true } else none
  | .renameUnversionedPchToQuarantine =>
      if s.epoch == 2 && s.peerDirActive && !s.quarantinedNew then
        some { s with peerDirActive := false, quarantinedNew := true }
      else none

def l2BugBackwardSys : BackwardSystem L2BugState L2BugAct :=
  { isInit := fun s => s.epoch == 1 && !s.peerDirActive && !s.quarantinedNew
    predecessors := fun s' =>
      l2BugStates.flatMap fun s =>
        [L2BugAct.bumpEpoch1To2, .peerCreatesSharedPchDir, .renameUnversionedPchToQuarantine].filterMap
          fun a => if l2BugStep s a == some s' then some (a, s) else none
    stepRel := fun s a s' => l2BugStep s a = some s'
    pred_sound := by
      intro s' a s hMem
      simp only [List.mem_flatMap, List.mem_filterMap, Option.ite_none_right_eq_some,
                 Option.some.injEq, Prod.mk.injEq, beq_iff_eq] at hMem
      rcases hMem with ⟨s0, _, a0, _, hStep, rfl, rfl⟩
      exact hStep }

def l2BugSpec : BusinessSpec L2BugState L2BugAct :=
  { name := "buggy-unversioned-l2-pch-thinlto"
    protocol :=
      { inv := fun _ => True
        authorized := fun _ _ => True
        transition := fun s a s' => l2BugStep s a = some s'
        step_sound := fun _ _ _ _ _ _ => trivial }
    threats :=
      [ threat_query "epoch2-pch-clobbered-by-epoch1-quarantine" (s : L2BugState) ?- s.quarantinedNew ] }

def l2BugTrace : AttackTrace L2BugState L2BugAct :=
  { initial := { epoch := 1, peerDirActive := false, quarantinedNew := false }
    steps :=
      [ (.bumpEpoch1To2, { epoch := 2, peerDirActive := false, quarantinedNew := false }),
        (.peerCreatesSharedPchDir, { epoch := 2, peerDirActive := true, quarantinedNew := false }),
        (.renameUnversionedPchToQuarantine, { epoch := 2, peerDirActive := false, quarantinedNew := true }) ] }

/-- Constructive kernel proof: `refuteBusinessThreats` refutes unversioned L2
    `pch/` / `thinlto/` quarantine via a 3-step concurrent split-brain trace. -/
theorem refute_unversioned_l2_quarantine_splitbrain :
    ¬ (∀ s, Reachable l2BugBackwardSys.isInit l2BugBackwardSys.stepRel s →
        l2BugSpec.anyThreatActive s = false) := by
  have hRes : refuteBusinessThreats l2BugSpec l2BugBackwardSys l2BugStates 4 256 =
      .refuted l2BugTrace := by decide
  exact refuteBusinessThreats_disproves_safety l2BugSpec l2BugBackwardSys
    l2BugStates 4 256 l2BugTrace hRes

/-! ### 4.3 Vulns R12-3 & R12-4: Stale `fresh-memo` / Unchecked Executable Link Torn Commit -/

structure TornBugState where
  snapshotted   : Bool
  inputMutated  : Bool
  tornPublished : Bool
  deriving DecidableEq, Repr

inductive TornBugAct where
  | takePreSnapshot
  | peerMutatesLibOrEpoch
  | publishWithoutPostRehash
  deriving DecidableEq, Repr

def tornBugStates : List TornBugState :=
  [false, true].flatMap fun a =>
  [false, true].flatMap fun b =>
  [false, true].map fun c =>
    { snapshotted := a, inputMutated := b, tornPublished := c }

def tornBugStep (s : TornBugState) (a : TornBugAct) : Option TornBugState :=
  match a with
  | .takePreSnapshot =>
      if !s.snapshotted then some { s with snapshotted := true } else none
  | .peerMutatesLibOrEpoch =>
      if s.snapshotted && !s.inputMutated then some { s with inputMutated := true } else none
  | .publishWithoutPostRehash =>
      if s.snapshotted && s.inputMutated && !s.tornPublished then
        some { s with tornPublished := true }
      else none

def tornBugBackwardSys : BackwardSystem TornBugState TornBugAct :=
  { isInit := fun s => !s.snapshotted && !s.inputMutated && !s.tornPublished
    predecessors := fun s' =>
      tornBugStates.flatMap fun s =>
        [TornBugAct.takePreSnapshot, .peerMutatesLibOrEpoch, .publishWithoutPostRehash].filterMap
          fun a => if tornBugStep s a == some s' then some (a, s) else none
    stepRel := fun s a s' => tornBugStep s a = some s'
    pred_sound := by
      intro s' a s hMem
      simp only [List.mem_flatMap, List.mem_filterMap, Option.ite_none_right_eq_some,
                 Option.some.injEq, Prod.mk.injEq, beq_iff_eq] at hMem
      rcases hMem with ⟨s0, _, a0, _, hStep, rfl, rfl⟩
      exact hStep }

def tornBugSpec : BusinessSpec TornBugState TornBugAct :=
  { name := "buggy-torn-commit-publish"
    protocol :=
      { inv := fun _ => True
        authorized := fun _ _ => True
        transition := fun s a s' => tornBugStep s a = some s'
        step_sound := fun _ _ _ _ _ _ => trivial }
    threats :=
      [ threat_query "torn-cache-poison" (s : TornBugState) ?- s.tornPublished ] }

def tornBugTrace : AttackTrace TornBugState TornBugAct :=
  { initial := { snapshotted := false, inputMutated := false, tornPublished := false }
    steps :=
      [ (.takePreSnapshot, { snapshotted := true, inputMutated := false, tornPublished := false }),
        (.peerMutatesLibOrEpoch, { snapshotted := true, inputMutated := true, tornPublished := false }),
        (.publishWithoutPostRehash, { snapshotted := true, inputMutated := true, tornPublished := true }) ] }

/-- Constructive kernel proof: omitting live post-rehash of `tc-epoch`, external libs,
    or symlinked fixtures enables a 3-step torn-commit cache poisoning attack. -/
theorem refute_torn_commit_bypass :
    ¬ (∀ s, Reachable tornBugBackwardSys.isInit tornBugBackwardSys.stepRel s →
        tornBugSpec.anyThreatActive s = false) := by
  have hRes : refuteBusinessThreats tornBugSpec tornBugBackwardSys tornBugStates 4 256 =
      .refuted tornBugTrace := by decide
  exact refuteBusinessThreats_disproves_safety tornBugSpec tornBugBackwardSys
    tornBugStates 4 256 tornBugTrace hRes

/-! ## 5. Relational / Algebraic Cache-Key Confusion Refutation (`economic_law`) -/

/-- Relational input pair: `(gscVer, ccStamp, localHelperVer)`. -/
abbrev KeyInput := (Nat × Nat × Nat) × (Nat × Nat × Nat)

/-- Buggy key omits `ccStamp` (R12-5) and uncompiled `localHelperVer` (R12-3b). -/
def buggyToolchainAndTestKey (x : Nat × Nat × Nat) : Nat := x.1

/-- Hardened key binds all three dimensions injectively. -/
def hardenedToolchainAndTestKey (x : Nat × Nat × Nat) : Nat × Nat × Nat := x

def buggyKeyCollisionLaw : EconomicLaw KeyInput :=
  economic_law "cache-key-injective-over-cc-and-local-pkg" (p : KeyInput)
    witnesses: [((1, 10, 1), (1, 11, 1)), ((1, 10, 1), (1, 10, 2))]
    ?- decide (p.1 ≠ p.2 → buggyToolchainAndTestKey p.1 ≠ buggyToolchainAndTestKey p.2)

/-- Constructive kernel disproof via `refuteEconomicLaw`: omitting `ccStamp`
    causes a direct cache-key collision on in-place compiler upgrades. -/
theorem refute_buggy_key_omits_cc_stamp :
    ¬ (∀ p : KeyInput, buggyKeyCollisionLaw.holds p = true) :=
  refuteEconomicLaw_disproves buggyKeyCollisionLaw ((1, 10, 1), (1, 11, 1)) (by decide)

/-- Hardened key is unconditionally injective over `(gscVer, ccStamp, localHelperVer)`. -/
theorem hardened_key_injective (a b : Nat × Nat × Nat)
    (hEq : hardenedToolchainAndTestKey a = hardenedToolchainAndTestKey b) : a = b :=
  hEq

/-! ## 6. Cross-Service Assume-Guarantee Closure (`checkBusinessClosure`) & Strategy -/

def casServiceNodes : List ContractNodeSpec :=
  [ { id := "toolchain"
      rank := 1
      assumes := []
      guarantees := ["cc-stamp-bound", "epoch-versioned-pch-thinlto"] },
    { id := "stat-index"
      rank := 2
      assumes := []
      guarantees := ["nadir-clock-shard-quarantine"] },
    { id := "store"
      rank := 3
      assumes := ["epoch-versioned-pch-thinlto"]
      guarantees := ["atomic-l2-epoch-quarantine", "dead-shards-tmp-reaped"] },
    { id := "sharding"
      rank := 4
      assumes := ["cc-stamp-bound", "atomic-l2-epoch-quarantine", "nadir-clock-shard-quarantine"]
      guarantees := ["exec-link-torn-gate", "ffi-deps-verified"] },
    { id := "test-cache"
      rank := 5
      assumes := ["atomic-l2-epoch-quarantine", "nadir-clock-shard-quarantine"]
      guarantees := ["fresh-post-epoch-and-extra-inputs", "local-pkg-import-closed"] } ]

/-- Full 5-service Gerbil CAS Assume-Guarantee DAG closes with ZERO missing premises. -/
theorem cas_service_assume_guarantee_closed :
    checkBusinessClosure casServiceNodes
      ["cc-stamp-bound", "epoch-versioned-pch-thinlto", "nadir-clock-shard-quarantine",
       "atomic-l2-epoch-quarantine", "dead-shards-tmp-reaped", "exec-link-torn-gate",
       "ffi-deps-verified", "fresh-post-epoch-and-extra-inputs", "local-pkg-import-closed"] = [] := by
  decide

def buggyCasServiceNodes : List ContractNodeSpec :=
  [ { id := "toolchain"
      rank := 1
      assumes := []
      guarantees := ["cc-stamp-bound"] }, -- BUG: omitted `epoch-versioned-pch-thinlto`!
    { id := "stat-index"
      rank := 2
      assumes := []
      guarantees := ["nadir-clock-shard-quarantine"] },
    { id := "store"
      rank := 3
      assumes := ["epoch-versioned-pch-thinlto"]
      guarantees := ["atomic-l2-epoch-quarantine", "dead-shards-tmp-reaped"] },
    { id := "sharding"
      rank := 4
      assumes := ["cc-stamp-bound", "atomic-l2-epoch-quarantine", "nadir-clock-shard-quarantine"]
      guarantees := ["exec-link-torn-gate", "ffi-deps-verified"] },
    { id := "test-cache"
      rank := 5
      assumes := ["atomic-l2-epoch-quarantine", "nadir-clock-shard-quarantine"]
      guarantees := ["fresh-post-epoch-and-extra-inputs", "local-pkg-import-closed"] } ]

/-- Negative check: if `toolchain` drops `epoch-versioned-pch-thinlto`,
    `checkBusinessClosure` catches the broken cross-service obligation fail-closed! -/
theorem cas_service_missing_epoch_dir_caught :
    checkBusinessClosure buggyCasServiceNodes [] ≠ [] := by
  decide

/-- Non-SMT Quint profile guarantee for `LeanPoo.Business` inner loop. -/
theorem cas_non_smt_profile_ok :
    strictNonSmtQuintProfile.includeApalache = false :=
  strictNonSmtQuintProfile_disables_apalache

/-- IR-adaptive strategy routing: Gerbil CAS's bounded nondeterministic state
    machine is automatically routed to `business-state-race` (`sim` + `tlc`). -/
def casQuintIrFeatures : QntIrFeatures :=
  { moduleName := "cas_business_logic_audit"
    varCount := 12
    actionCount := 10
    invariantCount := 6
    hasNondet := true
    hasNonlinearArith := false
    hasQuantifiers := true
    hasMapOrSetVars := true
    maxActionMutations := 4 }

theorem cas_ir_routes_to_state_race :
    recommendProfileForIr casQuintIrFeatures = "business-state-race" := by
  decide

end GerbilCasFormal.CasBusinessLogicAudit
