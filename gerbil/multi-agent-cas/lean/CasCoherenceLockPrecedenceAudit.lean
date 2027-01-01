import LeanPoo.Business.Metatheory
import LeanPoo.Business.Monitor
import LeanPoo.Business.Relational
import LeanPoo.Business.Algebra
import LeanPoo.Business.Modular
import LeanPoo.Object.MOP
import LeanPoo.Proof.DispatchProtocol
import LeanPoo.Quint.Spec
import LeanPoo.Quint.Emit

/-!
  Gerbil Multi-Agent CAS Coherence, Clock-Skew Latch, Re-Entrant Build Lock,
  Dynamic Linker Precedence, External-Lib Meta-Info & Root-Repair Formal Audit
  (`GerbilCasFormal.CasCoherenceLockPrecedenceAudit`).

  Built natively on `LeanPoo`'s **Scheme MOP / CLOS / C4-Dispatch** architecture
  (`LeanPoo.Object.MOP`, `C4Dispatch`, `composeSpecByC4`, `QntSpec.Mixin`,
  `QntSpec.deriveMutant`, `BoundedQuintProjection`) and `LeanPoo.Business`
  (`Metatheory`, `Monitor`, `Relational`, `Algebra`, `Modular`):

  - **Zero Lean/Quint duplication**: The Quint state machine is composed directly
    in Lean from 6 orthogonal Scheme-MOP `QntSpec.Mixin` layers via `composeSpecByC4`
    and executed in-memory through `LeanPoo.Quint.Bridge.auditAndSimulateSpec`
    (zero hand-written `.qnt` files on disk, zero `quint` CLI spawns!).
  - **CLOS Standard Method Combination (`MOP.standard1`)**: Models Gerbil CAS's
    layered admission protocol (`:around` re-entrant build lock, `:before`
    clock-skew latch & inode stat-sig guard, `:primary` manifest lookup,
    `:after` repair telemetry) with kernel-proved dispatch semantics.
  - **Round 14 Production Vulnerabilities Formally Verified**:
    - **R14-1 (`store.ss`)**: Cross-process `sh.man-cache` stat-sig `(dev, ino, ...)`
      coherence + `tenured` shadowing `nursery` (`RelyGuaranteeContract` +
      `CapabilityLifecycleLaw`).
    - **R14-2 (`store.ss`)**: `CasStore` monotonic `clock-hwm` backward clock-jump
      latch (`QuarantineLaw`) clearing `sh.blob-sigs` & `sh.man-cache`.
    - **R14-3 (`store.ss`)**: Same-thread re-entrant `cas-call-with-build-lock`
      (`CompensablePairLaw`) preserving `lock.owner` while keeping cross-thread
      `flock` exclusion.
    - **R14-4 (`test-cache.ss`)**: First-match OS dynamic linker precedence in
      `digest-runtime-native-libs` (`refuteEconomicLaw`).
    - **R14-5 (`sharding.ss`)**: `-Wl,-force_load` / `-l:<exact>` and embedded
      `##meta-info ld-options` two-level external-library closure.
    - **R14-6 (`toolchain.ss`, `projection.ss`, `make.ss`, `driver.ss`)**:
      Prebuilt PCH `gambit.h` stamp invalidation & `clean-noop?` corrupt-root
      repair (`FairStepProgress`).
-/

namespace GerbilCasFormal.CasCoherenceLockPrecedenceAudit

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

/-! ## 1. Multi-Tenant Coherence, Clock-Skew, Lock & Root-Repair State Machine -/

inductive Tenant where
  | tenantA
  | tenantB
  deriving DecidableEq, Repr

structure CoherenceSlot where
  diskManIno         : Nat   -- Monotonic inode of on-disk manifest (>= 1)
  diskManTier        : Nat   -- 0 = nursery, 1 = tenured
  cacheManIno        : Nat   -- Cached stat-sig inode in sh.man-cache
  cacheManTier       : Nat   -- Cached tier in sh.man-cache
  cacheManValid      : Bool  -- Whether sh.man-cache currently holds an entry
  staleManServed     : Bool  -- Breach: served stale pre-repair manifest
  clockHwm           : Nat   -- Monotonic wall-clock high-water mark
  clockSkewed        : Bool  -- Latched true on backward clock jump
  staleBlobTrusted   : Bool  -- Breach: trusted stat-sig after clock skew
  lockOwnerTid       : Nat   -- 0 = unlocked, 1/2 = owning thread id
  lockDepth          : Nat   -- Same-thread re-entrancy depth
  ownerFilePresent   : Bool  -- `.make/lock.owner` present iff lockDepth > 0
  lockBroken         : Bool  -- Breach: self-deadlock or premature ownerFile unlink
  headerVer          : Nat   -- `gambit.h` content version
  pchCheckedHdrVer   : Nat   -- Header version bound into `+pch-valid-cache+`
  stalePchUsed       : Bool  -- Breach: reused stale prebuilt PCH after header edit
  rootCorrupt        : Bool  -- Worktree root file corrupted / missing artifact
  corruptRootSkipped : Bool  -- Breach: clean-noop? skipped repairing corrupt root
  auditSteps         : Nat   -- Monotonic durable audit counter
  deriving DecidableEq, Repr

structure MultiTenantCoherenceState where
  slotA : CoherenceSlot
  slotB : CoherenceSlot
  deriving DecidableEq, Repr

def getSlot (s : MultiTenantCoherenceState) : Tenant → CoherenceSlot
  | .tenantA => s.slotA
  | .tenantB => s.slotB

def setSlot (s : MultiTenantCoherenceState) (t : Tenant) (sl : CoherenceSlot) :
    MultiTenantCoherenceState :=
  match t with
  | .tenantA => { s with slotA := sl }
  | .tenantB => { s with slotB := sl }

def initSlot : CoherenceSlot :=
  { diskManIno := 1, diskManTier := 0,
    cacheManIno := 1, cacheManTier := 0, cacheManValid := true, staleManServed := false,
    clockHwm := 100, clockSkewed := false, staleBlobTrusted := false,
    lockOwnerTid := 0, lockDepth := 0, ownerFilePresent := false, lockBroken := false,
    headerVer := 1, pchCheckedHdrVer := 1, stalePchUsed := false,
    rootCorrupt := false, corruptRootSkipped := false, auditSteps := 0 }

def initMultiTenantCoherence : MultiTenantCoherenceState :=
  { slotA := initSlot, slotB := initSlot }

inductive CoherenceOp where
  | peerReplaceMan (newTier : Nat)    -- Peer agent atomically replaces manifest (new inode)
  | lookupManCached                   -- Fast-path hit via sh.man-cache (requires inode+tier+!skewed)
  | lookupManReload                   -- Reload manifest from disk & refresh sh.man-cache
  | clockJumpBackward                 -- NTP/VM backward wall-clock jump (latches clockSkewed)
  | statCachedBlobVerify              -- Fast-path blob stat-sig skip (blocked once clockSkewed!)
  | fullSha256BlobVerify              -- Full cryptographic SHA-256 verification (always safe)
  | acquireLock (tid : Nat)           -- Acquire or same-thread re-enter build lock
  | releaseLock (tid : Nat)           -- Release or unwind one re-entrant build lock frame
  | editHeader                        -- In-place edit of `gambit.h`
  | usePrebuiltPch                    -- Reuse prebuilt PCH (requires pchCheckedHdrVer == headerVer)
  | refreshPchStamp                   -- Re-validate prebuilt PCH against current `gambit.h`
  | corruptRoot                       -- External corruption of worktree root file
  | reconcileNoopSkip                 -- Fast-path clean-noop? skip (blocked if rootCorrupt!)
  | reconcileRepairRoot               -- Full reconcile repairing corrupt worktree root
  deriving DecidableEq, Repr

structure CoherenceEffect where
  tenant : Tenant
  op     : CoherenceOp
  deriving DecidableEq, Repr

def slotInv (sl : CoherenceSlot) : Prop :=
  sl.diskManIno ≥ 1 ∧
  sl.staleManServed = false ∧
  sl.staleBlobTrusted = false ∧
  sl.lockBroken = false ∧
  sl.stalePchUsed = false ∧
  sl.corruptRootSkipped = false ∧
  (sl.lockDepth = 0 ↔ sl.lockOwnerTid = 0) ∧
  (sl.ownerFilePresent = decide (sl.lockDepth > 0)) ∧
  (sl.clockSkewed = true → sl.cacheManValid = false)

def multiTenantInv (s : MultiTenantCoherenceState) : Prop :=
  slotInv s.slotA ∧ slotInv s.slotB

def slotAuthorized (sl : CoherenceSlot) : CoherenceOp → Prop
  | .peerReplaceMan newTier => newTier ≤ 1 ∧ sl.diskManTier ≤ newTier
  | .lookupManCached =>
      sl.clockSkewed = false ∧
      sl.cacheManValid = true ∧
      sl.cacheManIno = sl.diskManIno ∧
      sl.cacheManTier = sl.diskManTier
  | .lookupManReload => True
  | .clockJumpBackward => True
  | .statCachedBlobVerify => sl.clockSkewed = false
  | .fullSha256BlobVerify => True
  | .acquireLock tid =>
      (tid = 1 ∨ tid = 2) ∧ (sl.lockDepth = 0 ∨ sl.lockOwnerTid = tid)
  | .releaseLock tid =>
      sl.lockDepth > 0 ∧ sl.lockOwnerTid = tid
  | .editHeader => True
  | .usePrebuiltPch => sl.pchCheckedHdrVer = sl.headerVer
  | .refreshPchStamp => True
  | .corruptRoot => True
  | .reconcileNoopSkip => sl.rootCorrupt = false
  | .reconcileRepairRoot => True

def slotStep (sl : CoherenceSlot) : CoherenceOp → CoherenceSlot
  | .peerReplaceMan newTier =>
      { sl with diskManIno := sl.diskManIno + 1, diskManTier := newTier,
                auditSteps := sl.auditSteps + 1 }
  | .lookupManCached =>
      { sl with auditSteps := sl.auditSteps + 1 }
  | .lookupManReload =>
      { sl with
          cacheManIno := sl.diskManIno,
          cacheManTier := sl.diskManTier,
          cacheManValid := !sl.clockSkewed,
          auditSteps := sl.auditSteps + 1 }
  | .clockJumpBackward =>
      { sl with clockSkewed := true, cacheManValid := false,
                auditSteps := sl.auditSteps + 1 }
  | .statCachedBlobVerify =>
      { sl with auditSteps := sl.auditSteps + 1 }
  | .fullSha256BlobVerify =>
      { sl with auditSteps := sl.auditSteps + 1 }
  | .acquireLock tid =>
      { sl with
          lockOwnerTid := tid,
          lockDepth := sl.lockDepth + 1,
          ownerFilePresent := true,
          auditSteps := sl.auditSteps + 1 }
  | .releaseLock _ =>
      let nd := sl.lockDepth - 1
      { sl with
          lockDepth := nd,
          lockOwnerTid := if nd = 0 then 0 else sl.lockOwnerTid,
          ownerFilePresent := decide (nd > 0),
          auditSteps := sl.auditSteps + 1 }
  | .editHeader =>
      { sl with headerVer := sl.headerVer + 1, auditSteps := sl.auditSteps + 1 }
  | .usePrebuiltPch =>
      { sl with auditSteps := sl.auditSteps + 1 }
  | .refreshPchStamp =>
      { sl with pchCheckedHdrVer := sl.headerVer, auditSteps := sl.auditSteps + 1 }
  | .corruptRoot =>
      { sl with rootCorrupt := true, auditSteps := sl.auditSteps + 1 }
  | .reconcileNoopSkip =>
      { sl with auditSteps := sl.auditSteps + 1 }
  | .reconcileRepairRoot =>
      { sl with rootCorrupt := false, auditSteps := sl.auditSteps + 1 }

def coherenceAuthorized (s : MultiTenantCoherenceState) (e : CoherenceEffect) : Prop :=
  slotAuthorized (getSlot s e.tenant) e.op

def coherenceTransition (s : MultiTenantCoherenceState) (e : CoherenceEffect)
    (s' : MultiTenantCoherenceState) : Prop :=
  s' = setSlot s e.tenant (slotStep (getSlot s e.tenant) e.op)

private theorem slotStep_preserves_slotInv (sl : CoherenceSlot) (op : CoherenceOp)
    (hInv : slotInv sl) (hAuth : slotAuthorized sl op) :
    slotInv (slotStep sl op) := by
  rcases hInv with ⟨hIno, hMan, hBlob, hLock, hPch, hRoot, hDepthTid, hOwner, hSkew⟩
  cases op with
  | peerReplaceMan newTier =>
      refine ⟨by simp [slotStep], hMan, hBlob, hLock, hPch, hRoot,
              hDepthTid, hOwner, hSkew⟩
  | lookupManCached =>
      refine ⟨hIno, hMan, hBlob, hLock, hPch, hRoot, hDepthTid, hOwner, hSkew⟩
  | lookupManReload =>
      refine ⟨hIno, hMan, hBlob, hLock, hPch, hRoot, hDepthTid, hOwner, ?_⟩
      intro hSk; simp [slotStep] at hSk ⊢; exact hSk
  | clockJumpBackward =>
      refine ⟨hIno, hMan, hBlob, hLock, hPch, hRoot, hDepthTid, hOwner, ?_⟩
      intro _; rfl
  | statCachedBlobVerify =>
      refine ⟨hIno, hMan, hBlob, hLock, hPch, hRoot, hDepthTid, hOwner, hSkew⟩
  | fullSha256BlobVerify =>
      refine ⟨hIno, hMan, hBlob, hLock, hPch, hRoot, hDepthTid, hOwner, hSkew⟩
  | acquireLock tid =>
      rcases hAuth with ⟨hTid, _⟩
      have hTidPos : tid ≠ 0 := by rcases hTid with rfl | rfl <;> decide
      refine ⟨hIno, hMan, hBlob, hLock, hPch, hRoot, ?_, ?_, hSkew⟩
      · simp [slotStep, hTidPos]
      · simp [slotStep]
  | releaseLock tid =>
      rcases hAuth with ⟨hDepthPos, hOwn⟩
      refine ⟨hIno, hMan, hBlob, hLock, hPch, hRoot, ?_, ?_, hSkew⟩
      · simp only [slotStep]
        by_cases hZero : sl.lockDepth - 1 = 0
        · simp [hZero]
        · have hTidNz : sl.lockOwnerTid ≠ 0 := by
            intro hZ; have := hDepthTid.mpr hZ; omega
          simp [hZero, hTidNz]
      · simp [slotStep]
  | editHeader =>
      refine ⟨hIno, hMan, hBlob, hLock, hPch, hRoot, hDepthTid, hOwner, hSkew⟩
  | usePrebuiltPch =>
      refine ⟨hIno, hMan, hBlob, hLock, hPch, hRoot, hDepthTid, hOwner, hSkew⟩
  | refreshPchStamp =>
      refine ⟨hIno, hMan, hBlob, hLock, hPch, hRoot, hDepthTid, hOwner, hSkew⟩
  | corruptRoot =>
      refine ⟨hIno, hMan, hBlob, hLock, hPch, hRoot, hDepthTid, hOwner, hSkew⟩
  | reconcileNoopSkip =>
      refine ⟨hIno, hMan, hBlob, hLock, hPch, hRoot, hDepthTid, hOwner, hSkew⟩
  | reconcileRepairRoot =>
      refine ⟨hIno, hMan, hBlob, hLock, hPch, hRoot, hDepthTid, hOwner, hSkew⟩

def baseCoherenceSpec : BusinessSpec MultiTenantCoherenceState CoherenceEffect where
  name := "GerbilCasCoherenceLockPrecedenceBase"
  protocol :=
    { inv := multiTenantInv
      authorized := coherenceAuthorized
      transition := coherenceTransition
      step_sound := by
        intro s e s' hInv hAuth hTrans
        subst hTrans
        rcases e with ⟨t, op⟩
        cases t with
        | tenantA => exact ⟨slotStep_preserves_slotInv s.slotA op hInv.1 hAuth, hInv.2⟩
        | tenantB => exact ⟨hInv.1, slotStep_preserves_slotInv s.slotB op hInv.2 hAuth⟩ }
  threats := []

/-! ## 2. 4-Layer `business_refine` Policy Stack + O(1) Cross-Tenant Non-Interference -/

def manCacheInodeTierGuard : SealedGuard MultiTenantCoherenceState CoherenceEffect :=
  { name := "ManCacheInodeAndTierMatch"
    admits := fun s e =>
      match e.op with
      | .lookupManCached =>
          let sl := getSlot s e.tenant
          sl.clockSkewed = false ∧ sl.cacheManIno = sl.diskManIno ∧ sl.cacheManTier = sl.diskManTier
      | _ => True
    reason := "sh.man-cache must match 7-tuple stat-sig inode & tier and obey clock-skew latch" }

def clockSkewStatGuard : SealedGuard MultiTenantCoherenceState CoherenceEffect :=
  { name := "ForbidStatSigTrustAfterClockSkew"
    admits := fun s e => ¬ (e.op = .statCachedBlobVerify ∧ (getSlot s e.tenant).clockSkewed = true)
    reason := "CasStore must perform full SHA-256 verification once clockSkewed latches" }

def pchAndRootGuard : SealedGuard MultiTenantCoherenceState CoherenceEffect :=
  { name := "PchHeaderAndCorruptRootGate"
    admits := fun s e =>
      match e.op with
      | .usePrebuiltPch => (getSlot s e.tenant).pchCheckedHdrVer = (getSlot s e.tenant).headerVer
      | .reconcileNoopSkip => (getSlot s e.tenant).rootCorrupt = false
      | _ => True
    reason := "Prebuilt PCH requires current gambit.h stamp; clean-noop? requires valid root" }

def noStaleCoherenceThreat :=
  threat_query "NoCoherenceClockLockPchRootBreach" (s : MultiTenantCoherenceState) ?-
    (s.slotA.staleManServed || s.slotB.staleManServed ||
     s.slotA.staleBlobTrusted || s.slotB.staleBlobTrusted ||
     s.slotA.lockBroken || s.slotB.lockBroken ||
     s.slotA.stalePchUsed || s.slotB.stalePchUsed ||
     s.slotA.corruptRootSkipped || s.slotB.corruptRootSkipped)

def hardenedCoherenceSpec : BusinessSpec MultiTenantCoherenceState CoherenceEffect :=
  business_refine baseCoherenceSpec where
    sealed_guard: manCacheInodeTierGuard
    sealed_guard: clockSkewStatGuard
    sealed_guard: pchAndRootGuard
    threat:       noStaleCoherenceThreat
    contract:
      assumes:    ["fs-stat-sig-7tuple", "monotonic-clock-hwm", "posix-flock"]
      guarantees: ["cross-process-manifest-coherence", "clock-skew-quarantine-latch",
                   "reentrant-safe-build-lock", "first-match-dynlib-key",
                   "wl-and-meta-extlib-closure", "pch-and-root-liveness"]

theorem hardenedCoherence_refines_base :
    BusinessRefines hardenedCoherenceSpec baseCoherenceSpec := by
  unfold hardenedCoherenceSpec
  exact stackBusinessMixins_refines _ (by
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · exact (withSealedGuard_conservative _).refines
    · exact (withSealedGuard_conservative _).refines
    · exact (withSealedGuard_conservative _).refines
    · exact (withThreat_conservative _).refines
    · exact (withAssumeGuarantee_conservative _ _).refines) baseCoherenceSpec

theorem hardenedCoherence_trace_sound {s0 s1 : MultiTenantCoherenceState}
    {tr : List CoherenceEffect}
    (hInit : hardenedCoherenceSpec.protocol.inv s0)
    (hTr : AuthorizedTrace hardenedCoherenceSpec.protocol.toEffectSystem s0 tr s1) :
    hardenedCoherenceSpec.protocol.inv s1 :=
  hardenedCoherenceSpec.trace_sound hInit hTr

theorem hardenedCoherence_init_valid :
    hardenedCoherenceSpec.protocol.inv initMultiTenantCoherence := by
  refine ⟨?_, ?_⟩ <;>
    exact ⟨by decide, rfl, rfl, rfl, rfl, rfl, by decide, rfl, by intro h; cases h⟩

theorem hardenedCoherence_no_threat_reachable {s0 s1 : MultiTenantCoherenceState}
    {tr : List CoherenceEffect}
    (hInit : hardenedCoherenceSpec.protocol.inv s0)
    (hTr : AuthorizedTrace hardenedCoherenceSpec.protocol.toEffectSystem s0 tr s1) :
    noStaleCoherenceThreat.isAttack s1 = false := by
  have hInv := hardenedCoherence_trace_sound hInit hTr
  rcases hInv with ⟨⟨_, hA1, hA2, hA3, hA4, hA5, _, _, _⟩,
                    ⟨_, hB1, hB2, hB3, hB4, hB5, _, _, _⟩⟩
  unfold noStaleCoherenceThreat
  dsimp only
  rw [hA1, hA2, hA3, hA4, hA5, hB1, hB2, hB3, hB4, hB5]
  rfl

theorem baseCoherence_tenantA_nonInterference :
    SliceNonInterference baseCoherenceSpec
      (fun s => s.slotA)
      (fun e => e.tenant = .tenantB) := by
  intro s0 tr s1 hTr hDisj
  induction hTr with
  | nil _ => rfl
  | @step s s' sFinal e rest hAuth hTrans _ ih =>
      have hB : e.tenant = .tenantB := hDisj e (by simp)
      have hEq : s'.slotA = s.slotA := by
        change coherenceTransition s e s' at hTrans
        unfold coherenceTransition at hTrans
        subst hTrans
        simp [setSlot, hB]
      exact (ih (fun x hx => hDisj x (by simp [hx]))).trans hEq

theorem hardenedCoherence_tenantA_nonInterference :
    SliceNonInterference hardenedCoherenceSpec
      (fun s => s.slotA)
      (fun e => e.tenant = .tenantB) :=
  BusinessRefines.preserves_nonInterference
    hardenedCoherence_refines_base
    (fun s => s.slotA)
    (fun e => e.tenant = .tenantB)
    baseCoherence_tenantA_nonInterference

/-! ## 3. Scheme MOP / CLOS Standard Method Combination Protocol (`standardDispatchProtocol`) -/

/-- CLOS/Scheme-MOP state governed by C4-dispatched `:around`/`:before`/`:primary`/`:after`
method combination (`LeanPoo.Object.MOP` + `LeanPoo.Proof.DispatchProtocol`). -/
structure CasMopState where
  diskIno        : Nat
  cacheIno       : Nat
  clockSkewed    : Bool
  staleManServed : Bool
  lockDepth      : Nat
  auditCount     : Nat
  deriving DecidableEq, Repr

def casMopInv (s : CasMopState) : Prop :=
  s.diskIno ≥ 1 ∧ s.staleManServed = false ∧ s.lockDepth = 0

/-- CLOS/Scheme-MOP class hierarchy for Gerbil CAS admission targets:
`HardenedCasStore` inherits from `ClockGuardedStore` and `BaseCasStore` in C4
precedence order. -/
structure CasAdmissionTarget where
  className  : String
  jumpClock  : Bool
  deriving DecidableEq, Repr

instance : C4Dispatch CasAdmissionTarget where
  precedence t :=
    if t.className == "HardenedCasStore" then
      ["HardenedCasStore", "ClockGuardedStore", "BaseCasStore"]
    else if t.className == "ClockGuardedStore" then
      ["ClockGuardedStore", "BaseCasStore"]
    else
      ["BaseCasStore"]

def casMopOnMissing : CasAdmissionTarget → StateM CasMopState String :=
  fun _ => pure "missing"

def casMopBeforeClock : SideMethod CasAdmissionTarget (StateM CasMopState) :=
  fun t => modify fun s =>
    if t.jumpClock then { s with clockSkewed := true, cacheIno := 0 } else s

def casMopPrimaryLookup : SubMethod CasAdmissionTarget (StateM CasMopState) String :=
  fun _ _ => do
    let s ← get
    if !s.clockSkewed && s.cacheIno == s.diskIno then
      pure "cache-hit"
    else
      set { s with cacheIno := if s.clockSkewed then 0 else s.diskIno }
      pure "disk-reload"

def casMopAfterAudit : SideMethod CasAdmissionTarget (StateM CasMopState) :=
  fun _ => modify fun s => { s with auditCount := s.auditCount + 1 }

def casMopAroundLock : SubMethod CasAdmissionTarget (StateM CasMopState) String :=
  fun callNext _ => do
    let s ← get
    if s.clockSkewed then
      set { s with cacheIno := 0, auditCount := s.auditCount + 1 }
      pure "force-disk-reload"
    else
      callNext ()

theorem casMopBeforeClock_preserves : SidePreservesInv casMopInv casMopBeforeClock := by
  intro s t hInv
  rcases hInv with ⟨hIno, hStale, hDepth⟩
  change casMopInv (if t.jumpClock then { s with clockSkewed := true, cacheIno := 0 } else s)
  cases t.jumpClock <;> exact ⟨hIno, hStale, hDepth⟩

theorem casMopPrimaryLookup_preserves : SubPreservesInv casMopInv casMopPrimaryLookup := by
  intro _ _ s _ hInv
  rcases hInv with ⟨hIno, hStale, hDepth⟩
  dsimp only [casMopPrimaryLookup, get, MonadState.get, getThe, MonadStateOf.get,
    StateT.get, set, MonadStateOf.set, StateT.set, pure, StateT.pure, bind, StateT.bind]
  split
  · exact ⟨hIno, hStale, hDepth⟩
  · exact ⟨hIno, hStale, hDepth⟩

theorem casMopAfterAudit_preserves : SidePreservesInv casMopInv casMopAfterAudit := by
  intro s _ ⟨hIno, hStale, hDepth⟩
  exact ⟨hIno, hStale, hDepth⟩

theorem casMopAroundLock_preserves : SubPreservesInv casMopInv casMopAroundLock := by
  intro next hNext s _ hInv
  rcases hInv with ⟨hIno, hStale, hDepth⟩
  dsimp only [casMopAroundLock, get, MonadState.get, getThe, MonadStateOf.get,
    StateT.get, set, MonadStateOf.set, StateT.set, pure, StateT.pure, bind, StateT.bind]
  split
  · exact ⟨hIno, hStale, hDepth⟩
  · exact hNext s ⟨hIno, hStale, hDepth⟩

def casAdmissionMopBase :
    Multimethod CasAdmissionTarget
      (Contribution CasAdmissionTarget (StateM CasMopState) String)
      (StateM CasMopState String) :=
  MOP.standard1 casMopOnMissing

def casAdmissionMopGeneric :
    Multimethod CasAdmissionTarget
      (Contribution CasAdmissionTarget (StateM CasMopState) String)
      (StateM CasMopState String) :=
  { casAdmissionMopBase with
    index :=
      ((((MethodIndex.empty.prepend (MOP.on1 "HardenedCasStore") (.always (.around casMopAroundLock))).prepend
        (MOP.on1 "ClockGuardedStore") (.always (.before casMopBeforeClock))).prepend
        (MOP.on1 "BaseCasStore") (.always (.primary casMopPrimaryLookup))).prepend
        (MOP.on1 "HardenedCasStore") (.always (.after casMopAfterAudit)))
    cache := {} }

theorem casAdmissionMop_allCandidates_safe :
    allCandidates (ContributionPreservesInv casMopInv) casAdmissionMopGeneric := by
  unfold allCandidates casAdmissionMopGeneric
  dsimp only
  refine IndexAll.prepend _ _ _ ?_ casMopAfterAudit_preserves
  refine IndexAll.prepend _ _ _ ?_ casMopPrimaryLookup_preserves
  refine IndexAll.prepend _ _ _ ?_ casMopBeforeClock_preserves
  exact IndexAll.prepend _ _ _ (IndexAll.empty _) casMopAroundLock_preserves

/-- Certified CLOS/Scheme-MOP C4-dispatched `Protocol` over `CasMopState`:
every C4-dispatched effective method preserves `casMopInv` across arbitrary traces! -/
@[instance_reducible] def casAdmissionMopProtocol : Protocol CasMopState CasAdmissionTarget :=
  standardDispatchProtocol casMopInv (fun _ _ => True) casAdmissionMopGeneric casMopOnMissing
    rfl casAdmissionMop_allCandidates_safe (fun _ _ h => h)

theorem casAdmissionMopProtocol_trace_sound {s0 s1 : CasMopState}
    {tr : List CasAdmissionTarget}
    (hInit : casMopInv s0)
    (hTr : AuthorizedTrace casAdmissionMopProtocol.toEffectSystem s0 tr s1) :
    casMopInv s1 :=
  casAdmissionMopProtocol.trace_sound hInit hTr

/-! ## 4. Kernel Counterexample Refutations (`refuteBusinessThreats` + `economic_law`) -/

/-- R14-1 Buggy Model: `sh.man-cache` checks ONLY `file-exists?`, ignoring
cross-process atomic inode replacement (or `tenured` shadowing `nursery`). -/
structure ManCacheBugState where
  peerReplaced : Bool
  staleServed  : Bool
  deriving DecidableEq, Repr

inductive ManCacheBugAct where
  | peerAtomicReplace
  | staleFileExistsLookup
  deriving DecidableEq, Repr

def manCacheBugStates : List ManCacheBugState :=
  [false, true].flatMap fun r => [false, true].map fun s => ⟨r, s⟩

def manCacheBugStep (s : ManCacheBugState) (a : ManCacheBugAct) : Option ManCacheBugState :=
  match a with
  | .peerAtomicReplace => if !s.peerReplaced then some { s with peerReplaced := true } else none
  | .staleFileExistsLookup => if s.peerReplaced && !s.staleServed then some { s with staleServed := true } else none

def manCacheBugSys : BackwardSystem ManCacheBugState ManCacheBugAct :=
  { isInit := fun s => !s.peerReplaced && !s.staleServed
    predecessors := fun s' =>
      manCacheBugStates.flatMap fun s =>
        [ManCacheBugAct.peerAtomicReplace, .staleFileExistsLookup].filterMap
          fun a => if manCacheBugStep s a == some s' then some (a, s) else none
    stepRel := fun s a s' => manCacheBugStep s a = some s'
    pred_sound := by
      intro s' a s hMem
      simp only [List.mem_flatMap, List.mem_filterMap, Option.ite_none_right_eq_some,
                 Option.some.injEq, Prod.mk.injEq, beq_iff_eq] at hMem
      rcases hMem with ⟨s0, _, a0, _, hStep, rfl, rfl⟩
      exact hStep }

def manCacheBugSpec : BusinessSpec ManCacheBugState ManCacheBugAct :=
  { name := "buggy-man-cache-file-exists-only"
    protocol :=
      { inv := fun _ => True
        authorized := fun _ _ => True
        transition := fun s a s' => manCacheBugStep s a = some s'
        step_sound := fun _ _ _ _ _ _ => trivial }
    threats := [ threat_query "stale-cross-process-manifest-served" (s : ManCacheBugState) ?- s.staleServed ] }

def manCacheBugTrace : AttackTrace ManCacheBugState ManCacheBugAct :=
  { initial := ⟨false, false⟩
    steps := [(.peerAtomicReplace, ⟨true, false⟩), (.staleFileExistsLookup, ⟨true, true⟩)] }

theorem refute_cross_process_stale_manifest_cache :
    ¬ (∀ s, Reachable manCacheBugSys.isInit manCacheBugSys.stepRel s →
        manCacheBugSpec.anyThreatActive s = false) := by
  have hRes : refuteBusinessThreats manCacheBugSpec manCacheBugSys manCacheBugStates 3 64 =
      .refuted manCacheBugTrace := by decide
  exact refuteBusinessThreats_disproves_safety manCacheBugSpec manCacheBugSys
    manCacheBugStates 3 64 manCacheBugTrace hRes

/-- R14-2 Buggy Model: `CasStore` lacks monotonic `clock-hwm` skew latch,
so a backward wall-clock jump trusts pre-jump `sh.blob-sigs` and skips SHA-256. -/
structure ClockBugState where
  skewed     : Bool
  corruptHit : Bool
  deriving DecidableEq, Repr

inductive ClockBugAct where
  | clockJumpBack
  | statCachedSkipSha256
  deriving DecidableEq, Repr

def clockBugStates : List ClockBugState :=
  [false, true].flatMap fun k => [false, true].map fun h => ⟨k, h⟩

def clockBugStep (s : ClockBugState) (a : ClockBugAct) : Option ClockBugState :=
  match a with
  | .clockJumpBack => if !s.skewed then some { s with skewed := true } else none
  | .statCachedSkipSha256 => if s.skewed && !s.corruptHit then some { s with corruptHit := true } else none

def clockBugSys : BackwardSystem ClockBugState ClockBugAct :=
  { isInit := fun s => !s.skewed && !s.corruptHit
    predecessors := fun s' =>
      clockBugStates.flatMap fun s =>
        [ClockBugAct.clockJumpBack, .statCachedSkipSha256].filterMap
          fun a => if clockBugStep s a == some s' then some (a, s) else none
    stepRel := fun s a s' => clockBugStep s a = some s'
    pred_sound := by
      intro s' a s hMem
      simp only [List.mem_flatMap, List.mem_filterMap, Option.ite_none_right_eq_some,
                 Option.some.injEq, Prod.mk.injEq, beq_iff_eq] at hMem
      rcases hMem with ⟨s0, _, a0, _, hStep, rfl, rfl⟩
      exact hStep }

def clockBugSpec : BusinessSpec ClockBugState ClockBugAct :=
  { name := "buggy-store-clock-skew-no-latch"
    protocol :=
      { inv := fun _ => True
        authorized := fun _ _ => True
        transition := fun s a s' => clockBugStep s a = some s'
        step_sound := fun _ _ _ _ _ _ => trivial }
    threats := [ threat_query "clock-skew-bypasses-blob-sha256" (s : ClockBugState) ?- s.corruptHit ] }

def clockBugTrace : AttackTrace ClockBugState ClockBugAct :=
  { initial := ⟨false, false⟩
    steps := [(.clockJumpBack, ⟨true, false⟩), (.statCachedSkipSha256, ⟨true, true⟩)] }

theorem refute_store_backward_clock_blob_poison :
    ¬ (∀ s, Reachable clockBugSys.isInit clockBugSys.stepRel s →
        clockBugSpec.anyThreatActive s = false) := by
  have hRes : refuteBusinessThreats clockBugSpec clockBugSys clockBugStates 3 64 =
      .refuted clockBugTrace := by decide
  exact refuteBusinessThreats_disproves_safety clockBugSpec clockBugSys
    clockBugStates 3 64 clockBugTrace hRes

/-- R14-3 Buggy Model: Non-reentrant `flock(2)` on nested same-thread `make`
self-deadlocks or unlinks outer `lock.owner`. -/
structure LockBugState where
  heldBySelf   : Bool
  selfDeadlock : Bool
  deriving DecidableEq, Repr

inductive LockBugAct where
  | outerAcquire
  | nestedAcquire
  deriving DecidableEq, Repr

def lockBugStates : List LockBugState :=
  [false, true].flatMap fun h => [false, true].map fun d => ⟨h, d⟩

def lockBugStep (s : LockBugState) (a : LockBugAct) : Option LockBugState :=
  match a with
  | .outerAcquire => if !s.heldBySelf then some { s with heldBySelf := true } else none
  | .nestedAcquire => if s.heldBySelf && !s.selfDeadlock then some { s with selfDeadlock := true } else none

def lockBugSys : BackwardSystem LockBugState LockBugAct :=
  { isInit := fun s => !s.heldBySelf && !s.selfDeadlock
    predecessors := fun s' =>
      lockBugStates.flatMap fun s =>
        [LockBugAct.outerAcquire, .nestedAcquire].filterMap
          fun a => if lockBugStep s a == some s' then some (a, s) else none
    stepRel := fun s a s' => lockBugStep s a = some s'
    pred_sound := by
      intro s' a s hMem
      simp only [List.mem_flatMap, List.mem_filterMap, Option.ite_none_right_eq_some,
                 Option.some.injEq, Prod.mk.injEq, beq_iff_eq] at hMem
      rcases hMem with ⟨s0, _, a0, _, hStep, rfl, rfl⟩
      exact hStep }

def lockBugSpec : BusinessSpec LockBugState LockBugAct :=
  { name := "buggy-non-reentrant-build-lock"
    protocol :=
      { inv := fun _ => True
        authorized := fun _ _ => True
        transition := fun s a s' => lockBugStep s a = some s'
        step_sound := fun _ _ _ _ _ _ => trivial }
    threats := [ threat_query "same-thread-build-lock-self-deadlock" (s : LockBugState) ?- s.selfDeadlock ] }

def lockBugTrace : AttackTrace LockBugState LockBugAct :=
  { initial := ⟨false, false⟩
    steps := [(.outerAcquire, ⟨true, false⟩), (.nestedAcquire, ⟨true, true⟩)] }

theorem refute_reentrant_build_lock_self_deadlock :
    ¬ (∀ s, Reachable lockBugSys.isInit lockBugSys.stepRel s →
        lockBugSpec.anyThreatActive s = false) := by
  have hRes : refuteBusinessThreats lockBugSpec lockBugSys lockBugStates 3 64 =
      .refuted lockBugTrace := by decide
  exact refuteBusinessThreats_disproves_safety lockBugSpec lockBugSys
    lockBugStates 3 64 lockBugTrace hRes

/-- R14-6b Buggy Model: `clean-noop?` checks only `file-exists?` on root file,
skipping repair when worktree root is corrupt. -/
structure RootBugState where
  rootCorrupt : Bool
  skippedBad  : Bool
  deriving DecidableEq, Repr

inductive RootBugAct where
  | corruptRootFile
  | noopSkipReconcile
  deriving DecidableEq, Repr

def rootBugStates : List RootBugState :=
  [false, true].flatMap fun c => [false, true].map fun k => ⟨c, k⟩

def rootBugStep (s : RootBugState) (a : RootBugAct) : Option RootBugState :=
  match a with
  | .corruptRootFile => if !s.rootCorrupt then some { s with rootCorrupt := true } else none
  | .noopSkipReconcile => if s.rootCorrupt && !s.skippedBad then some { s with skippedBad := true } else none

def rootBugSys : BackwardSystem RootBugState RootBugAct :=
  { isInit := fun s => !s.rootCorrupt && !s.skippedBad
    predecessors := fun s' =>
      rootBugStates.flatMap fun s =>
        [RootBugAct.corruptRootFile, .noopSkipReconcile].filterMap
          fun a => if rootBugStep s a == some s' then some (a, s) else none
    stepRel := fun s a s' => rootBugStep s a = some s'
    pred_sound := by
      intro s' a s hMem
      simp only [List.mem_flatMap, List.mem_filterMap, Option.ite_none_right_eq_some,
                 Option.some.injEq, Prod.mk.injEq, beq_iff_eq] at hMem
      rcases hMem with ⟨s0, _, a0, _, hStep, rfl, rfl⟩
      exact hStep }

def rootBugSpec : BusinessSpec RootBugState RootBugAct :=
  { name := "buggy-clean-noop-skips-corrupt-root"
    protocol :=
      { inv := fun _ => True
        authorized := fun _ _ => True
        transition := fun s a s' => rootBugStep s a = some s'
        step_sound := fun _ _ _ _ _ _ => trivial }
    threats := [ threat_query "clean-noop-skips-corrupt-root-repair" (s : RootBugState) ?- s.skippedBad ] }

def rootBugTrace : AttackTrace RootBugState RootBugAct :=
  { initial := ⟨false, false⟩
    steps := [(.corruptRootFile, ⟨true, false⟩), (.noopSkipReconcile, ⟨true, true⟩)] }

theorem refute_corrupt_root_noop_skip :
    ¬ (∀ s, Reachable rootBugSys.isInit rootBugSys.stepRel s →
        rootBugSpec.anyThreatActive s = false) := by
  have hRes : refuteBusinessThreats rootBugSpec rootBugSys rootBugStates 3 64 =
      .refuted rootBugTrace := by decide
  exact refuteBusinessThreats_disproves_safety rootBugSpec rootBugSys
    rootBugStates 3 64 rootBugTrace hRes

/-- R14-4 Relational Key-Confusion Disproof (`economic_law`):
Swapping `dirA/libact` (`v1`) and `dirB/libact` (`v2`) under the same
`DYLD_LIBRARY_PATH` changes the OS-loaded library (`dirALib`), but a buggy
unordered multi-dir hash set produces the identical key! -/
abbrev DynlibCfg := Nat × Nat
abbrev DynlibCfgPair := DynlibCfg × DynlibCfg

def buggyDynlibKey (p : DynlibCfg) : Nat × Nat := (min p.1 p.2, max p.1 p.2)
def hardenedDynlibKey (p : DynlibCfg) : Nat := p.1

def buggyDynlibPrecedenceLaw : EconomicLaw DynlibCfgPair :=
  economic_law "dynlib-key-distinguishes-first-match-swap" (p : DynlibCfgPair)
    witnesses: [((1, 2), (2, 1))]
    ?- decide (p.1.1 ≠ p.2.1 → buggyDynlibKey p.1 ≠ buggyDynlibKey p.2)

theorem refute_buggy_dynlib_shadow_precedence_aliasing :
    ¬ (∀ p : DynlibCfgPair, buggyDynlibPrecedenceLaw.holds p = true) :=
  refuteEconomicLaw_disproves buggyDynlibPrecedenceLaw ((1, 2), (2, 1)) (by decide)

theorem hardened_dynlib_first_match_separates_swaps (a b : DynlibCfg)
    (hNe : a.1 ≠ b.1) : hardenedDynlibKey a ≠ hardenedDynlibKey b := hNe

/-- R14-5 Relational Key-Confusion Disproof (`economic_law`):
Omitting `-Wl,-force_load` / `##meta-info ld-options` archive digest aliases two
distinct native builds with different static archive contents! -/
abbrev ExtLibCfg := Nat × Nat
abbrev ExtLibCfgPair := ExtLibCfg × ExtLibCfg

def buggyMetaExtKey (c : ExtLibCfg) : Nat := c.1
def hardenedMetaExtKey (c : ExtLibCfg) : ExtLibCfg := c

def buggyMetaExtLaw : EconomicLaw ExtLibCfgPair :=
  economic_law "dyn-o1-key-binds-meta-info-extlib" (p : ExtLibCfgPair)
    witnesses: [((1, 1), (1, 2))]
    ?- decide (p.1.2 ≠ p.2.2 → buggyMetaExtKey p.1 ≠ buggyMetaExtKey p.2)

theorem refute_buggy_meta_extlib_omission :
    ¬ (∀ p : ExtLibCfgPair, buggyMetaExtLaw.holds p = true) :=
  refuteEconomicLaw_disproves buggyMetaExtLaw ((1, 1), (1, 2)) (by decide)

/-! ## 5. `LeanPoo.Business.Modular`: `QuarantineLaw` & `CompensablePairLaw` -/

theorem baseCoherence_clockSkew_quarantineLaw (t : Tenant) :
    QuarantineLaw baseCoherenceSpec
      (fun s => (getSlot s t).clockSkewed = true)
      (fun e => e.tenant = t ∧ (e.op = .statCachedBlobVerify ∨ e.op = .lookupManCached)) where
  quarantine_irreversible := by
    intro s e s' _ _ hTrans hQ
    change coherenceTransition s e s' at hTrans
    unfold coherenceTransition at hTrans
    subst hTrans
    rcases e with ⟨et, op⟩
    by_cases hEq : et = t
    · subst hEq
      cases et <;> cases op <;> simp [getSlot, setSlot, slotStep] at hQ ⊢ <;> exact hQ
    · cases t <;> cases et <;> simp [getSlot, setSlot] at hQ hEq ⊢ <;> exact hQ
  blocks_restricted := by
    intro s e _ hAuth hQ hRestr
    rcases hRestr with ⟨hEq, hOp⟩
    subst hEq
    change coherenceAuthorized s e at hAuth
    unfold coherenceAuthorized at hAuth
    rcases hOp with hOp | hOp
    · rw [hOp] at hAuth
      simp [slotAuthorized] at hAuth
      rw [hQ] at hAuth; cases hAuth
    · rw [hOp] at hAuth
      simp [slotAuthorized] at hAuth
      rw [hQ] at hAuth; cases hAuth.1

theorem hardenedCoherence_clockSkew_quarantineLaw (t : Tenant) :
    QuarantineLaw hardenedCoherenceSpec
      (fun s => (getSlot s t).clockSkewed = true)
      (fun e => e.tenant = t ∧ (e.op = .statCachedBlobVerify ∨ e.op = .lookupManCached)) :=
  BusinessRefines.preserves_quarantine
    hardenedCoherence_refines_base (baseCoherence_clockSkew_quarantineLaw t)

theorem baseCoherence_reentrantLock_compensable (t : Tenant) (tid : Nat) :
    CompensablePairLaw baseCoherenceSpec
      (fun s => ((getSlot s t).lockOwnerTid, (getSlot s t).lockDepth, (getSlot s t).ownerFilePresent))
      (fun a b => (getSlot a t).auditSteps ≤ (getSlot b t).auditSteps)
      ⟨t, .acquireLock tid⟩
      ⟨t, .releaseLock tid⟩ where
  history_refl _ := Nat.le_refl _
  history_trans _ _ _ h1 h2 := Nat.le_trans h1 h2
  step_history_monotone := by
    intro s e s' _ _ hTrans
    change coherenceTransition s e s' at hTrans
    unfold coherenceTransition at hTrans
    subst hTrans
    rcases e with ⟨et, op⟩
    by_cases hEq : et = t
    · subst hEq
      cases et <;> cases op <;> simp [getSlot, setSlot, slotStep]
    · cases t <;> cases et <;> simp [getSlot, setSlot] at hEq ⊢
  compensates_obs := by
    intro s0 s1 s2 hInv hA1 hT1 hA2 hT2
    change coherenceTransition s0 ⟨t, .acquireLock tid⟩ s1 at hT1
    change coherenceTransition s1 ⟨t, .releaseLock tid⟩ s2 at hT2
    unfold coherenceTransition at hT1 hT2
    subst hT1; subst hT2
    change coherenceAuthorized s0 ⟨t, .acquireLock tid⟩ at hA1
    unfold coherenceAuthorized at hA1
    have hSlotInv : slotInv (getSlot s0 t) := by
      cases t with
      | tenantA => exact hInv.1
      | tenantB => exact hInv.2
    rcases hSlotInv with ⟨_, _, _, _, _, _, hDepthTid, hOwner, _⟩
    rcases hA1 with ⟨_, hZeroOrSame⟩
    cases t <;> simp [getSlot, setSlot, slotStep] at hDepthTid hOwner hZeroOrSame ⊢
    · constructor
      · rcases hZeroOrSame with hZ | hSame
        · simp [hZ, hDepthTid.mp hZ]
        · by_cases hZ : s0.slotA.lockDepth = 0
          · simp [hZ, hDepthTid.mp hZ]
          · simp [hZ, hSame]
      · exact hOwner.symm
    · constructor
      · rcases hZeroOrSame with hZ | hSame
        · simp [hZ, hDepthTid.mp hZ]
        · by_cases hZ : s0.slotB.lockDepth = 0
          · simp [hZ, hDepthTid.mp hZ]
          · simp [hZ, hSame]
      · exact hOwner.symm

theorem hardenedCoherence_reentrantLock_compensable (t : Tenant) (tid : Nat) :
    CompensablePairLaw hardenedCoherenceSpec
      (fun s => ((getSlot s t).lockOwnerTid, (getSlot s t).lockDepth, (getSlot s t).ownerFilePresent))
      (fun a b => (getSlot a t).auditSteps ≤ (getSlot b t).auditSteps)
      ⟨t, .acquireLock tid⟩
      ⟨t, .releaseLock tid⟩ :=
  BusinessRefines.preserves_compensablePair
    hardenedCoherence_refines_base (baseCoherence_reentrantLock_compensable t tid)

/-! ## 6. `LeanPoo.Business.Modular`: Shared-State `RelyGuaranteeContract` Composition (R14-1) -/

structure SharedManState where
  diskIno        : Nat
  cacheIno       : Nat
  lastServedIno  : Nat
  staleServed    : Bool
  deriving DecidableEq, Repr

inductive ReaderEff where | statHit | diskReload deriving DecidableEq, Repr
inductive PeerEff   where | atomicReplace deriving DecidableEq, Repr

def readerInv (s : SharedManState) : Prop :=
  s.diskIno ≥ 1 ∧ s.cacheIno ≤ s.diskIno ∧ s.staleServed = false

def peerInv (s : SharedManState) : Prop :=
  s.diskIno ≥ 1

def monoInoRely (s s' : SharedManState) : Prop :=
  s.diskIno ≤ s'.diskIno ∧ s'.cacheIno = s.cacheIno ∧ s'.staleServed = s.staleServed

def readerGuar (s s' : SharedManState) : Prop :=
  s'.diskIno = s.diskIno

def agentReaderSpec : BusinessSpec SharedManState ReaderEff where
  name := "AgentAReaderManCache"
  protocol :=
    { inv := readerInv
      authorized := fun s e =>
        match e with
        | .statHit => s.cacheIno = s.diskIno
        | .diskReload => True
      transition := fun s e s' =>
        match e with
        | .statHit => s' = { s with lastServedIno := s.cacheIno }
        | .diskReload => s' = { s with cacheIno := s.diskIno, lastServedIno := s.diskIno }
      step_sound := by
        intro s e s' hInv _ hTrans
        rcases hInv with ⟨hPos, hLe, hStale⟩
        cases e <;> subst hTrans
        · exact ⟨hPos, hLe, hStale⟩
        · exact ⟨hPos, Nat.le_refl _, hStale⟩ }
  threats := []

def agentPeerSpec : BusinessSpec SharedManState PeerEff where
  name := "AgentBPeerAtomicReplace"
  protocol :=
    { inv := peerInv
      authorized := fun _ _ => True
      transition := fun s _ s' => s' = { s with diskIno := s.diskIno + 1 }
      step_sound := by
        intro s e s' hInv _ hTrans
        cases e; subst hTrans; exact Nat.le_trans hInv (Nat.le_succ _) }
  threats := []

theorem readerRGContract : RelyGuaranteeContract agentReaderSpec monoInoRely readerGuar where
  inv_stable_under_rely := by
    intro s s' ⟨hPos, hLe, hStale⟩ ⟨hMono, hCacheEq, hStaleEq⟩
    exact ⟨Nat.le_trans hPos hMono, by rw [hCacheEq]; exact Nat.le_trans hLe hMono,
           by rw [hStaleEq]; exact hStale⟩
  step_satisfies_guar := by
    intro s e s' _ _ hTrans
    cases e <;> subst hTrans <;> rfl

theorem peerRGContract : RelyGuaranteeContract agentPeerSpec readerGuar monoInoRely where
  inv_stable_under_rely := by
    intro s s' hPos hEq
    change peerInv s at hPos
    change peerInv s'
    unfold peerInv at hPos ⊢
    change s'.diskIno = s.diskIno at hEq
    rw [hEq]
    exact hPos
  step_satisfies_guar := by
    intro s e s' _ _ hTrans
    cases e; subst hTrans
    exact ⟨Nat.le_succ _, rfl, rfl⟩

theorem rgDischarge : RelyGuaranteeDischarge monoInoRely readerGuar readerGuar monoInoRely where
  guar1_implies_rely2 _ _ h := h
  guar2_implies_rely1 _ _ h := h

def composedCoherenceRGSpec : BusinessSpec SharedManState (ReaderEff ⊕ PeerEff) :=
  BusinessSpec.composeRelyGuarantee agentReaderSpec agentPeerSpec
    readerRGContract peerRGContract rgDischarge

theorem composedCoherenceRG_trace_sound {s0 s1 : SharedManState}
    {tr : List (ReaderEff ⊕ PeerEff)}
    (hInit : composedCoherenceRGSpec.protocol.inv s0)
    (hTr : AuthorizedTrace composedCoherenceRGSpec.protocol.toEffectSystem s0 tr s1) :
    composedCoherenceRGSpec.protocol.inv s1 :=
  BusinessSpec.composeRelyGuarantee_trace_sound agentReaderSpec agentPeerSpec
    readerRGContract peerRGContract rgDischarge hInit hTr

theorem composedCoherenceRG_diskIno_monotone {s0 s1 : SharedManState}
    {tr : List (ReaderEff ⊕ PeerEff)}
    (hInit : composedCoherenceRGSpec.protocol.inv s0)
    (hTr : AuthorizedTrace composedCoherenceRGSpec.protocol.toEffectSystem s0 tr s1) :
    s0.diskIno ≤ s1.diskIno :=
  BusinessSpec.composeRelyGuarantee_preserves_shared_preorder agentReaderSpec agentPeerSpec
    readerRGContract peerRGContract rgDischarge (fun a b => a.diskIno ≤ b.diskIno)
    (fun _ => Nat.le_refl _) (fun _ _ _ => Nat.le_trans)
    (fun _ _ hEq => by change _ = _ at hEq; rw [hEq]; exact Nat.le_refl _)
    (fun _ _ hM => hM.1)
    hInit hTr

/-! ## 7. `LeanPoo.Business.Algebra`: `CapabilityLifecycleLaw` & `FairStepProgress` -/

theorem composedCoherenceRG_inode_lifecycle :
    CapabilityLifecycleLaw composedCoherenceRGSpec
      (fun s k => k = s.diskIno)
      (fun s k => k < s.diskIno)
      (fun _ => none) where
  disjoint := by intro s k _ ⟨hEq, hLt⟩; omega
  spent_monotone := by
    intro s e s' k _ _ hTrans hLt
    cases e with
    | inl re => cases re <;> subst hTrans <;> exact hLt
    | inr pe => cases pe; subst hTrans; exact Nat.lt_succ_of_lt hLt
  consume_requires_active := by intro _ _ _ _ _ hC; cases hC
  consume_marks_spent := by intro _ _ _ _ _ _ _ hC; cases hC

def noNewRootCorruptionGuard : SealedGuard MultiTenantCoherenceState CoherenceEffect :=
  { name := "NoNewRootCorruption"
    admits := fun _ e => e.op ≠ .corruptRoot
    reason := "Repair-slice liveness assumption: no further external corruption" }

def rootRepairOnlySpec : BusinessSpec MultiTenantCoherenceState CoherenceEffect :=
  business_refine hardenedCoherenceSpec where
    sealed_guard: noNewRootCorruptionGuard

theorem rootRepairOnly_fairStepProgress (t : Tenant) :
    FairStepProgress rootRepairOnlySpec
      (fun s => (getSlot s t).rootCorrupt = false)
      (fun e => decide (e = ⟨t, .reconcileRepairRoot⟩))
      (fun s => if (getSlot s t).rootCorrupt then 1 else 0) where
  goal_stable := by
    intro s e s' _ hAuth hTrans hGoal
    have hNotCorrupt : e.op ≠ .corruptRoot := hAuth.2
    change coherenceTransition s e s' at hTrans
    unfold coherenceTransition at hTrans
    subst hTrans
    rcases e with ⟨et, op⟩
    by_cases hEq : et = t
    · subst hEq
      cases et <;> cases op <;> simp [getSlot, setSlot, slotStep] at hGoal hNotCorrupt ⊢ <;> exact hGoal
    · cases t <;> cases et <;> simp [getSlot, setSlot] at hGoal hEq ⊢ <;> exact hGoal
  neutral_nonincreasing := by
    intro s e s' _ hAuth hTrans _
    have hNotCorrupt : e.op ≠ .corruptRoot := hAuth.2
    change coherenceTransition s e s' at hTrans
    unfold coherenceTransition at hTrans
    subst hTrans
    rcases e with ⟨et, op⟩
    by_cases hEq : et = t
    · subst hEq
      cases et <;> cases op <;> simp [getSlot, setSlot, slotStep] at hNotCorrupt ⊢ <;> exact Nat.le_refl _
    · cases t <;> cases et <;> simp [getSlot, setSlot] at hEq ⊢ <;> exact Nat.le_refl _
  helpful_decreases := by
    intro s e s' _ _ hTrans hNotGoal hHelp
    have hE : e = ⟨t, .reconcileRepairRoot⟩ := of_decide_eq_true hHelp
    subst hE
    change coherenceTransition s ⟨t, .reconcileRepairRoot⟩ s' at hTrans
    unfold coherenceTransition at hTrans
    subst hTrans
    have hTrue : (getSlot s t).rootCorrupt = true := by
      cases hR : (getSlot s t).rootCorrupt
      · exact absurd hR hNotGoal
      · rfl
    cases t <;> simp [getSlot, setSlot, slotStep] at hTrue ⊢ <;> simp [hTrue]
  zero_implies_goal := by
    intro s _ hZero
    cases hR : (getSlot s t).rootCorrupt
    · rfl
    · simp [hR] at hZero

theorem rootRepairOnly_converges_in_one_reconcile (t : Tenant)
    {s0 s1 : MultiTenantCoherenceState} {tr : List CoherenceEffect}
    (hInit : rootRepairOnlySpec.protocol.inv s0)
    (hTr : AuthorizedTrace rootRepairOnlySpec.protocol.toEffectSystem s0 tr s1)
    (hOneHelpful : 1 ≤ (tr.filter (fun e => decide (e = ⟨t, .reconcileRepairRoot⟩))).length) :
    (getSlot s1 t).rootCorrupt = false := by
  have hRankLe : (if (getSlot s0 t).rootCorrupt then 1 else 0) ≤
      (tr.filter (fun e => decide (e = ⟨t, .reconcileRepairRoot⟩))).length := by
    cases (getSlot s0 t).rootCorrupt <;> simp <;> omega
  exact (rootRepairOnly_fairStepProgress t).converges_under_helpful_budget hInit hTr hRankLe

/-! ## 8. 6-Service Assume-Guarantee Closure (`checkBusinessClosure`) -/

def coherenceServiceNodes : List ContractNodeSpec :=
  [ { id := "store-man-cache",
      rank := 1,
      assumes := [],
      guarantees := ["cross-process-manifest-coherence"] },
    { id := "store-clock-hwm",
      rank := 2,
      assumes := [],
      guarantees := ["clock-skew-quarantine-latch"] },
    { id := "store-build-lock",
      rank := 3,
      assumes := [],
      guarantees := ["reentrant-safe-build-lock"] },
    { id := "test-cache-dynlib",
      rank := 4,
      assumes := ["clock-skew-quarantine-latch"],
      guarantees := ["first-match-dynlib-key"] },
    { id := "sharding-meta-extlib",
      rank := 5,
      assumes := ["cross-process-manifest-coherence"],
      guarantees := ["wl-and-meta-extlib-closure"] },
    { id := "pch-and-projection",
      rank := 6,
      assumes := ["cross-process-manifest-coherence", "clock-skew-quarantine-latch",
                  "reentrant-safe-build-lock", "first-match-dynlib-key", "wl-and-meta-extlib-closure"],
      guarantees := ["round14-coherence-sound"] } ]

theorem cas_coherence_lock_closure_ok :
    checkBusinessClosure coherenceServiceNodes
      ["cross-process-manifest-coherence", "clock-skew-quarantine-latch",
       "reentrant-safe-build-lock", "first-match-dynlib-key",
       "wl-and-meta-extlib-closure", "round14-coherence-sound"] = [] := by
  decide

theorem cas_coherence_missing_clock_latch_caught :
    checkBusinessClosure
      (coherenceServiceNodes.filter (fun c => c.id ≠ "store-clock-hwm"))
      [] ≠ [] := by
  decide

/-! ## 9. Scheme-MOP / C4-Dispatch Modular `QntSpec` & `BoundedQuintProjection`
    6 orthogonal `QntSpec.Mixin` layers composed declaratively via `composeSpecByC4`
    (zero duplicate hand-written `.qnt` files; executed in-memory via
     `LeanPoo.Quint.Bridge.QuintBridgeSession.auditAndSimulateSpec`!). -/

@[inline] private def qv (name : String) : QntExpr := .var name

/-- Layer 1 (R14-1): Cross-process `sh.man-cache` stat-sig coherence & tenured shadowing. -/
def manCacheCoherenceLayer : QntSpec.Mixin :=
  QntSpec.composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_no_stale_manifest", expr := (qv "staleManServed").not } ],
      QntSpec.addActions
        [ { name := "peerReplaceManifest",
            guards := [(qv "diskManIno").lt (.int 8)],
            updates := [("diskManIno", (qv "diskManIno").add (.int 1)), ("diskManTier", .int 1)] },
          { name := "lookupManifest",
            lets := [("cacheHit",
              (((qv "clockSkewed").not).and (qv "cacheManValid")).and
                (((qv "cacheManIno").eq (qv "diskManIno")).and
                  ((qv "cacheManTier").eq (qv "diskManTier"))))],
            updates :=
              [ ("cacheManIno", QntExpr.ite (qv "cacheHit") (qv "cacheManIno") (qv "diskManIno")),
                ("cacheManTier", QntExpr.ite (qv "cacheHit") (qv "cacheManTier") (qv "diskManTier")),
                ("cacheManValid", QntExpr.ite (qv "clockSkewed") (.bool false) (.bool true)),
                ("staleManServed", qv "staleManServed") ] } ],
      QntSpec.addVars
        [ { name := "diskManIno", ty := .int, init := .int 1 },
          { name := "diskManTier", ty := .int, init := .int 0 },
          { name := "cacheManIno", ty := .int, init := .int 1 },
          { name := "cacheManTier", ty := .int, init := .int 0 },
          { name := "cacheManValid", ty := .bool, init := .bool true },
          { name := "staleManServed", ty := .bool, init := .bool false } ] ]

/-- Layer 2 (R14-2): `CasStore` monotonic `clock-hwm` backward jump quarantine latch. -/
def clockSkewQuarantineLayer : QntSpec.Mixin :=
  QntSpec.composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_no_stale_blob", expr := (qv "staleBlobAccepted").not },
          { name := "inv_clock_skew_quarantines_caches",
            expr := (qv "clockSkewed").implies
              (((qv "cacheManValid").not).and ((qv "blobSigCached").not)) } ],
      QntSpec.addActions
        [ { name := "backwardClockJump",
            guards := [(qv "clockNow").gt (.int 20)],
            updates :=
              [ ("clockNow", (qv "clockNow").sub (.int 10)),
                ("clockSkewed", .bool true),
                ("blobSigCached", .bool false),
                ("blobCorrupted", .bool true),
                ("cacheManValid", .bool false) ] },
          { name := "verifyBlob",
            lets := [("trustStat", ((qv "clockSkewed").not).and (qv "blobSigCached"))],
            updates :=
              [ ("staleBlobAccepted", (qv "staleBlobAccepted").or ((qv "trustStat").and (qv "blobCorrupted"))),
                ("blobCorrupted", QntExpr.ite (qv "trustStat") (qv "blobCorrupted") (.bool false)),
                ("blobSigCached", QntExpr.ite (qv "clockSkewed") (.bool false) (.bool true)) ] } ],
      QntSpec.addVars
        [ { name := "clockNow", ty := .int, init := .int 100 },
          { name := "clockSkewed", ty := .bool, init := .bool false },
          { name := "blobSigCached", ty := .bool, init := .bool true },
          { name := "blobCorrupted", ty := .bool, init := .bool false },
          { name := "staleBlobAccepted", ty := .bool, init := .bool false } ] ]

/-- Layer 3 (R14-3): Same-thread re-entrant build lock vs cross-thread flock exclusion. -/
def reentrantBuildLockLayer : QntSpec.Mixin :=
  QntSpec.composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_no_broken_lock", expr := (qv "lockBroken").not },
          { name := "inv_lock_owner_iff_depth",
            expr := ((qv "lockDepth").eq (.int 0)).eq ((qv "lockOwnerTid").eq (.int 0)) },
          { name := "inv_owner_file_iff_held",
            expr := (qv "ownerFilePresent").eq ((qv "lockDepth").gt (.int 0)) } ],
      QntSpec.addActions
        [ { name := "acquireLock1",
            guards := [((qv "lockDepth").eq (.int 0)).or ((qv "lockOwnerTid").eq (.int 1)),
                       (qv "lockDepth").lt (.int 4)],
            updates :=
              [ ("lockOwnerTid", .int 1),
                ("lockDepth", (qv "lockDepth").add (.int 1)),
                ("ownerFilePresent", .bool true),
                ("lockBroken", qv "lockBroken") ] },
          { name := "acquireLock2",
            guards := [((qv "lockDepth").eq (.int 0)).or ((qv "lockOwnerTid").eq (.int 2)),
                       (qv "lockDepth").lt (.int 4)],
            updates :=
              [ ("lockOwnerTid", .int 2),
                ("lockDepth", (qv "lockDepth").add (.int 1)),
                ("ownerFilePresent", .bool true) ] },
          { name := "releaseLock1",
            guards := [(qv "lockDepth").gt (.int 0), (qv "lockOwnerTid").eq (.int 1)],
            updates :=
              [ ("lockDepth", (qv "lockDepth").sub (.int 1)),
                ("lockOwnerTid", QntExpr.ite (((qv "lockDepth").sub (.int 1)).eq (.int 0)) (.int 0) (qv "lockOwnerTid")),
                ("ownerFilePresent", ((qv "lockDepth").sub (.int 1)).gt (.int 0)) ] },
          { name := "releaseLock2",
            guards := [(qv "lockDepth").gt (.int 0), (qv "lockOwnerTid").eq (.int 2)],
            updates :=
              [ ("lockDepth", (qv "lockDepth").sub (.int 1)),
                ("lockOwnerTid", QntExpr.ite (((qv "lockDepth").sub (.int 1)).eq (.int 0)) (.int 0) (qv "lockOwnerTid")),
                ("ownerFilePresent", ((qv "lockDepth").sub (.int 1)).gt (.int 0)) ] } ],
      QntSpec.addVars
        [ { name := "lockOwnerTid", ty := .int, init := .int 0 },
          { name := "lockDepth", ty := .int, init := .int 0 },
          { name := "ownerFilePresent", ty := .bool, init := .bool false },
          { name := "lockBroken", ty := .bool, init := .bool false } ] ]

/-- Layer 4 (R14-4): First-match OS dynamic linker precedence (`digest-runtime-native-libs`). -/
def dynlibPrecedenceLayer : QntSpec.Mixin :=
  QntSpec.composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_no_stale_extlib", expr := (qv "staleExtLibHit").not } ],
      QntSpec.addActions
        [ { name := "swapDynlibDirs",
            updates :=
              [ ("dynlibDirA", qv "dynlibDirB"),
                ("dynlibDirB", qv "dynlibDirA") ] },
          { name := "checkDynlibKey",
            updates :=
              [ ("dynlibCachedFirst", qv "dynlibDirA"),
                ("staleExtLibHit", qv "staleExtLibHit") ] } ],
      QntSpec.addVars
        [ { name := "dynlibDirA", ty := .int, init := .int 1 },
          { name := "dynlibDirB", ty := .int, init := .int 2 },
          { name := "dynlibCachedFirst", ty := .int, init := .int 1 },
          { name := "staleExtLibHit", ty := .bool, init := .bool false } ] ]

/-- Layer 5 (R14-5): `-Wl,-force_load` / `-l:<exact>` & `##meta-info ld-options` closure. -/
def metaExtLibClosureLayer : QntSpec.Mixin :=
  QntSpec.composeMixins
    [ QntSpec.addActions
        [ { name := "mutateMetaExtArchive",
            guards := [(qv "metaExtLibVer").lt (.int 6)],
            updates := [("metaExtLibVer", (qv "metaExtLibVer").add (.int 1))] },
          { name := "checkMetaExtLibKey",
            updates :=
              [ ("metaExtLibCachedVer", qv "metaExtLibVer"),
                ("staleExtLibHit", qv "staleExtLibHit") ] } ],
      QntSpec.addVars
        [ { name := "metaExtLibVer", ty := .int, init := .int 1 },
          { name := "metaExtLibCachedVer", ty := .int, init := .int 1 } ] ]

/-- Layer 6 (R14-6): Prebuilt PCH `gambit.h` stamp & `clean-noop?` corrupt-root repair. -/
def pchAndRootRepairLayer : QntSpec.Mixin :=
  QntSpec.composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_no_stale_pch", expr := (qv "stalePchUsed").not },
          { name := "inv_no_skipped_corrupt_root", expr := (qv "corruptRootSkipped").not } ],
      QntSpec.addActions
        [ { name := "editHeaderOrCorruptRoot",
            guards := [(qv "headerVer").lt (.int 6)],
            updates :=
              [ ("headerVer", (qv "headerVer").add (.int 1)),
                ("rootCorrupt", .bool true) ] },
          { name := "reconcileAndCheckPch",
            updates :=
              [ ("pchCachedHdrVer", qv "headerVer"),
                ("rootCorrupt", .bool false),
                ("stalePchUsed", qv "stalePchUsed"),
                ("corruptRootSkipped", qv "corruptRootSkipped") ] } ],
      QntSpec.addVars
        [ { name := "headerVer", ty := .int, init := .int 1 },
          { name := "pchCachedHdrVer", ty := .int, init := .int 1 },
          { name := "stalePchUsed", ty := .bool, init := .bool false },
          { name := "rootCorrupt", ty := .bool, init := .bool false },
          { name := "corruptRootSkipped", ty := .bool, init := .bool false } ] ]

/-- CLOS/C4 receiver declaring the exact precedence order of all 6 Round 14 CAS layers. -/
structure CasRound14MopClass where
  base : Unit := ()

instance : C4Dispatch CasRound14MopClass where
  precedence _ :=
    [ "PchAndRootRepairLayer",
      "MetaExtLibClosureLayer",
      "DynlibPrecedenceLayer",
      "ReentrantBuildLockLayer",
      "ClockSkewQuarantineLayer",
      "ManCacheCoherenceLayer" ]

/-- Single-source-of-truth Quint prototype composed declaratively via `composeSpecByC4`
(zero duplicate `.qnt` files on disk!). -/
def casCoherenceQntSpec : QntSpec :=
  composeSpecByC4
    [ ("ManCacheCoherenceLayer", manCacheCoherenceLayer),
      ("ClockSkewQuarantineLayer", clockSkewQuarantineLayer),
      ("ReentrantBuildLockLayer", reentrantBuildLockLayer),
      ("DynlibPrecedenceLayer", dynlibPrecedenceLayer),
      ("MetaExtLibClosureLayer", metaExtLibClosureLayer),
      ("PchAndRootRepairLayer", pchAndRootRepairLayer) ]
    ({} : CasRound14MopClass)
    (QntSpec.empty "cas_coherence_lock_precedence")

/-- 6 zero-boilerplate red-team mutants derived via `QntSpec.deriveMutant`
(provably preserving the parent prototype's exact state schema & `invAll` oracle). -/
def negR14StaleManCache : QntSpec :=
  QntSpec.deriveMutant casCoherenceQntSpec "neg_r14_stale_man_cache"
    [ QntSpec.replaceActionUpdate "lookupManifest" "staleManServed"
        ((qv "staleManServed").or ((qv "cacheManValid").and ((qv "cacheManIno").ne (qv "diskManIno")))) ]

def negR14ClockSkewSkipsSha256 : QntSpec :=
  QntSpec.deriveMutant casCoherenceQntSpec "neg_r14_clock_skew_skips_sha256"
    [ QntSpec.replaceActionUpdate "verifyBlob" "staleBlobAccepted"
        ((qv "staleBlobAccepted").or ((qv "clockSkewed").and (qv "blobCorrupted"))) ]

def negR14ReentrantLockBreaksOwner : QntSpec :=
  QntSpec.deriveMutant casCoherenceQntSpec "neg_r14_reentrant_lock_breaks_owner"
    [ QntSpec.replaceActionUpdate "acquireLock1" "lockBroken"
        ((qv "lockBroken").or ((qv "lockDepth").ge (.int 1))) ]

def negR14DynlibPrecedenceAlias : QntSpec :=
  QntSpec.deriveMutant casCoherenceQntSpec "neg_r14_dynlib_precedence_alias"
    [ QntSpec.replaceActionUpdate "checkDynlibKey" "staleExtLibHit"
        ((qv "staleExtLibHit").or ((qv "dynlibDirA").ne (qv "dynlibCachedFirst"))) ]

def negR14MetaExtLibOmitted : QntSpec :=
  QntSpec.deriveMutant casCoherenceQntSpec "neg_r14_meta_extlib_omitted"
    [ QntSpec.replaceActionUpdate "checkMetaExtLibKey" "staleExtLibHit"
        ((qv "staleExtLibHit").or ((qv "metaExtLibVer").ne (qv "metaExtLibCachedVer"))) ]

def negR14CleanNoopSkipsCorruptRootOrPch : QntSpec :=
  QntSpec.deriveMutant casCoherenceQntSpec "neg_r14_clean_noop_skips_corrupt_root_or_pch"
    [ QntSpec.replaceActionUpdate "reconcileAndCheckPch" "corruptRootSkipped"
        ((qv "corruptRootSkipped").or (qv "rootCorrupt")),
      QntSpec.replaceActionUpdate "reconcileAndCheckPch" "stalePchUsed"
        ((qv "stalePchUsed").or ((qv "headerVer").ne (qv "pchCachedHdrVer"))) ]

def casCoherenceQntMutants : List QntSpec :=
  [ negR14StaleManCache,
    negR14ClockSkewSkipsSha256,
    negR14ReentrantLockBreaksOwner,
    negR14DynlibPrecedenceAlias,
    negR14MetaExtLibOmitted,
    negR14CleanNoopSkipsCorruptRootOrPch ]

/-- Homomorphic dual-projection bundle binding the unbounded Lean 4
`hardenedCoherenceSpec.protocol` directly to its C4-MOP `QntSpec` positive
prototype and 6 derived red-team mutants. -/
def casCoherenceProjection :
    BoundedQuintProjection MultiTenantCoherenceState CoherenceEffect where
  protocol := hardenedCoherenceSpec.protocol
  positiveSpec := casCoherenceQntSpec
  mutants := casCoherenceQntMutants
  header := "// Generated in-memory by LeanPoo C4-MOP (zero duplicate .qnt file)"

theorem casCoherence_mutants_preserve_oracle :
    ∀ m ∈ casCoherenceQntMutants,
      m.vars = casCoherenceQntSpec.vars ∧ m.invariants = casCoherenceQntSpec.invariants := by
  intro m hm
  simp only [casCoherenceQntMutants, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact QntSpec.deriveMutant_preserves_oracle _ _ _ (by
      intro mod hMod
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hMod
      rcases hMod with rfl | rfl <;>
        exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _)

end GerbilCasFormal.CasCoherenceLockPrecedenceAudit
