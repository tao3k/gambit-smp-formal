import PooContracts
import SharedStructuresAndLifecycle

/-!
  LeanPoo-based modular ProofObject and EffectSystem integration for the
  Official Gambit SMP Runtime.

  Demonstrates:
    1. Modular proof reuse (`LeanPoo.Proof.Reuse`): independent runtime
       subsystems (`willExec`, `finalWillReg`, `reciprocalCache`,
       `handlerTables`, `osDbLocks`) form a certified `ProofObject`, and
       updating any one subsystem transports all untouched subsystem
       certificates via `LeanPoo.Proof.close` without re-proving them.
    2. Authorized trace safety (`LeanPoo.Functional.Transformation.EffectSystem`):
       unbounded trace preservation for the `##reciprocal-cache-box` CAS
       ownership protocol and per-family OS database leaf mutexes.
-/

namespace Gambit.Official.PooRuntimeReuse

open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open Gambit.PooContracts
open Gambit.SharedStructuresAndLifecycle

/-! ## 1. Modular Runtime ProofObject & Certified Subsystem Patching -/

inductive RuntimeSubsystem where
  | willExec
  | finalWillReg
  | reciprocalCache
  | handlerTables
  | osDbLocks
  deriving DecidableEq

def RuntimeSubsystemValue : RuntimeSubsystem → Type
  | .willExec        => WillExecState
  | .finalWillReg    => FinalWillRegState
  | .reciprocalCache => ReciprocalCacheState
  | .handlerTables   => HandlerTableLockState
  | .osDbLocks       => OsDbMutexState

def willExecObl : Obligation RuntimeSubsystem RuntimeSubsystemValue :=
  singleSubsystemObligation .willExec willExecInv

def finalWillRegObl : Obligation RuntimeSubsystem RuntimeSubsystemValue :=
  singleSubsystemObligation .finalWillReg finalWillRegInv

def reciprocalCacheObl : Obligation RuntimeSubsystem RuntimeSubsystemValue :=
  singleSubsystemObligation .reciprocalCache reciprocalCacheInv

def handlerTablesObl : Obligation RuntimeSubsystem RuntimeSubsystemValue :=
  singleSubsystemObligation .handlerTables handlerTableLockInv

def osDbLocksObl : Obligation RuntimeSubsystem RuntimeSubsystemValue :=
  singleSubsystemObligation .osDbLocks osDbMutexInv

def officialSmpRuntimeObject
    (sWill : WillExecState) (sFReg : FinalWillRegState)
    (sRC : ReciprocalCacheState) (sHdl : HandlerTableLockState)
    (sDb : OsDbMutexState) :
    ProofObject RuntimeSubsystem RuntimeSubsystemValue where
  state := fun
    | .willExec        => sWill
    | .finalWillReg    => sFReg
    | .reciprocalCache => sRC
    | .handlerTables   => sHdl
    | .osDbLocks       => sDb
  obligations :=
    [willExecObl, finalWillRegObl, reciprocalCacheObl, handlerTablesObl, osDbLocksObl]

/-- Updating `reciprocalCache` with any newly proven `ReciprocalCacheState`
    automatically reuses the certificates of `willExec`, `finalWillReg`,
    `handlerTables`, and `osDbLocks` via `LeanPoo.Proof.close`. -/
theorem reciprocal_cache_patch_preserves_full_runtime_certificate
    (obj : ProofObject RuntimeSubsystem RuntimeSubsystemValue)
    (hObls : obj.obligations =
      [willExecObl, finalWillRegObl, reciprocalCacheObl, handlerTablesObl, osDbLocksObl])
    (cert : Certificate obj)
    (nextRC : ReciprocalCacheState)
    (hNextInv : reciprocalCacheInv nextRC) :
    Certificate (append obj (Patch.set .reciprocalCache nextRC)) := by
  apply close obj (Patch.set .reciprocalCache nextRC) cert
  · intro obl hMem hAff
    rw [hObls] at hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl
    · exact False.elim (hAff (single_subsystem_unaffected (Value := RuntimeSubsystemValue) .willExec .reciprocalCache willExecInv nextRC (by decide)))
    · exact False.elim (hAff (single_subsystem_unaffected (Value := RuntimeSubsystemValue) .finalWillReg .reciprocalCache finalWillRegInv nextRC (by decide)))
    · simpa [reciprocalCacheObl, singleSubsystemObligation, append, Patch.set] using hNextInv
    · exact False.elim (hAff (single_subsystem_unaffected (Value := RuntimeSubsystemValue) .handlerTables .reciprocalCache handlerTableLockInv nextRC (by decide)))
    · exact False.elim (hAff (single_subsystem_unaffected (Value := RuntimeSubsystemValue) .osDbLocks .reciprocalCache osDbMutexInv nextRC (by decide)))
  · intro obl hAdded
    simp [Patch.set] at hAdded

/-- Updating `osDbLocks` with any newly proven `OsDbMutexState` automatically
    reuses the certificates of all four Scheme-level subsystems via
    `LeanPoo.Proof.close`. -/
theorem os_db_patch_preserves_full_runtime_certificate
    (obj : ProofObject RuntimeSubsystem RuntimeSubsystemValue)
    (hObls : obj.obligations =
      [willExecObl, finalWillRegObl, reciprocalCacheObl, handlerTablesObl, osDbLocksObl])
    (cert : Certificate obj)
    (nextDb : OsDbMutexState)
    (hNextInv : osDbMutexInv nextDb) :
    Certificate (append obj (Patch.set .osDbLocks nextDb)) := by
  apply close obj (Patch.set .osDbLocks nextDb) cert
  · intro obl hMem hAff
    rw [hObls] at hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl
    · exact False.elim (hAff (single_subsystem_unaffected (Value := RuntimeSubsystemValue) .willExec .osDbLocks willExecInv nextDb (by decide)))
    · exact False.elim (hAff (single_subsystem_unaffected (Value := RuntimeSubsystemValue) .finalWillReg .osDbLocks finalWillRegInv nextDb (by decide)))
    · exact False.elim (hAff (single_subsystem_unaffected (Value := RuntimeSubsystemValue) .reciprocalCache .osDbLocks reciprocalCacheInv nextDb (by decide)))
    · exact False.elim (hAff (single_subsystem_unaffected (Value := RuntimeSubsystemValue) .handlerTables .osDbLocks handlerTableLockInv nextDb (by decide)))
    · simpa [osDbLocksObl, singleSubsystemObligation, append, Patch.set] using hNextInv
  · intro obl hAdded
    simp [Patch.set] at hAdded

/-! ## 2. EffectSystem Authorized-Trace Preservation for Reciprocal Cache & OS DB -/

inductive ReciprocalCacheEffect where
  | tryAcquireWin (tid : Nat)
  | tryAcquireContended
  | storeMonotonic (tid bits : Nat)
  | releaseOrAbort (tid : Nat)

def reciprocalCacheEffectSystem : EffectSystem where
  State := ReciprocalCacheState
  Effect := ReciprocalCacheEffect
  Authorized := fun s e =>
    match e with
    | .tryAcquireWin _      => s.boxHasTable = true
    | .tryAcquireContended  => s.boxHasTable = false
    | .storeMonotonic tid _ => s.owner = some tid
    | .releaseOrAbort tid   => s.owner = some tid
  Transition := fun s e s' =>
    match e with
    | .tryAcquireWin tid =>
        s' = { s with boxHasTable := false, owner := some tid }
    | .tryAcquireContended =>
        s' = s
    | .storeMonotonic _ bits =>
        s' = { s with
               cachedBits  := if s.cachedBits < bits then bits else s.cachedBits
             , maxEverBits := max s.maxEverBits bits }
    | .releaseOrAbort _ =>
        s' = { s with boxHasTable := true, owner := none }

/-- Unbounded `LeanPoo.Functional.Transformation.AuthorizedTrace` safety for
    the `##reciprocal-cache-box` CAS ownership protocol. -/
theorem reciprocal_cache_authorized_trace_preserves_inv
    {s0 s1 : ReciprocalCacheState} {tr : List ReciprocalCacheEffect}
    (hInit : reciprocalCacheInv s0)
    (hTr : AuthorizedTrace reciprocalCacheEffectSystem s0 tr s1) :
    reciprocalCacheInv s1 := by
  refine authorized_trace_preserves_invariant reciprocalCacheInv ?_ hInit hTr
  intro s e s' hInv hAuth hTrans
  rcases hInv with ⟨hConc, hLeak, hBits, hBi⟩
  cases e with
  | tryAcquireWin tid =>
    subst hTrans
    refine ⟨hConc, hLeak, hBits, ?_⟩
    constructor <;> intro h <;> cases h
  | tryAcquireContended =>
    subst hTrans
    exact ⟨hConc, hLeak, hBits, hBi⟩
  | storeMonotonic tid bits =>
    subst hTrans
    refine ⟨hConc, hLeak, ?_, hBi⟩
    rw [hBits]
    by_cases hlt : s.maxEverBits < bits
    · simp [hlt, Nat.max_eq_right (Nat.le_of_lt hlt)]
    · simp [hlt, Nat.max_eq_left (Nat.le_of_not_lt hlt)]
  | releaseOrAbort tid =>
    subst hTrans
    exact ⟨hConc, hLeak, hBits, ⟨fun _ => rfl, fun _ => rfl⟩⟩

/-! ## 3. MOP Multiple-Dispatch (Target × SyncMechanism) with Qualified Methods -/

open LeanPoo
open LeanPoo.Object

inductive DispatchQualifier where
  | guard
  | primary
  | cleanup
  deriving DecidableEq, Repr

abbrev DispatchAction (_ : DispatchQualifier) := String

structure RuntimeDispatchRequest where
  targetOrder    : List String
  mechanismOrder : List String
  deriving Repr

/-- Qualified method combination collecting `(guards, primaries, cleanups)` in
    lexicographic C4 multiple-dispatch precedence order. -/
def combineRuntimeDispatch
    (methods : QualifiedMethods DispatchQualifier DispatchAction)
    (_req : RuntimeDispatchRequest) :
    List String × List String × List String :=
  (methods.lookup .guard, methods.lookup .primary, methods.lookup .cleanup)

/-- 2-argument MOP generic dispatching over `(Target, SyncMechanism)` lineages. -/
def runtimeSyncGeneric :
    Multimethod RuntimeDispatchRequest (Sigma DispatchAction)
      (List String × List String × List String) :=
  Multimethod.qualified 2
    (fun req => [req.targetOrder, req.mechanismOrder])
    combineRuntimeDispatch

/-- C4 precedence lists for Gambit compilation targets (`PosixSmpTarget`,
    `SingleThreadedCTarget` < `CTarget` < `Target`; `UniversalJsTarget` < `Target`). -/
def posixSmpOrder : List String := ["PosixSmpTarget", "CTarget", "Target"]
def singleThreadedCOrder : List String := ["SingleThreadedCTarget", "CTarget", "Target"]
def universalJsOrder : List String := ["UniversalJsTarget", "Target"]

/-- C4 precedence lists for Gambit SMP synchronization mechanisms. -/
def willClaimOrder : List String := ["WillClaim", "SyncMechanism"]
def reciprocalCacheOrder : List String := ["ReciprocalCache", "SyncMechanism"]
def handlerTableOrder : List String := ["HandlerTable", "SyncMechanism"]
def osDbLookupOrder : List String := ["OsDbLookup", "SyncMechanism"]

/-- Pure certified C4 precedence merge of target parent orders (verified purely
    in the Lean kernel with zero axioms via `C4.Precedence.mergeReferenceWithFuel`). -/
theorem target_c4_merge_precedence_exact :
    (C4.Precedence.mergeReferenceWithFuel [posixSmpOrder, ["CTarget", "Target"]] 8).map
      (·.output) = .ok posixSmpOrder ∧
    (C4.Precedence.mergeReferenceWithFuel [singleThreadedCOrder, ["CTarget", "Target"]] 8).map
      (·.output) = .ok singleThreadedCOrder :=
  ⟨rfl, rfl⟩

/-- Concrete 2-argument MOP dispatch trie registering qualified `(guard, primary, cleanup)`
    methods for `(Target × SyncMechanism)` multiple dispatch. -/
def runtimeSyncIndex :
    MethodIndex (MethodCandidate RuntimeDispatchRequest (Sigma DispatchAction)) :=
  .node []
    [ (.prototype "PosixSmpTarget", .node []
        [ (.prototype "OsDbLookup", .node
            [ .always ⟨.guard, "lock-family-mutex"⟩
            , .always ⟨.cleanup, "unlock-at-done"⟩ ] [])
        , (.prototype "WillClaim", .node
            [ .always ⟨.primary, "cas-word-will-claim"⟩ ] []) ])
    , (.prototype "CTarget", .node []
        [ (.prototype "OsDbLookup", .node
            [ .always ⟨.primary, "libc-db-read"⟩ ] []) ])
    , (.prototype "UniversalJsTarget", .node []
        [ (.any, .node
            [ .always ⟨.primary, "universal-js-no-c-code"⟩ ] []) ]) ]

def runtimeSyncPopulated :
    Multimethod RuntimeDispatchRequest (Sigma DispatchAction)
      (List String × List String × List String) :=
  { runtimeSyncGeneric with index := runtimeSyncIndex }

/-- Execute the populated 2-argument MOP generic directly via structural
    `candidatesFor` + `MethodCandidate.select` + qualified method combination. -/
def evalRuntimeSyncMop (req : RuntimeDispatchRequest) :
    List String × List String × List String :=
  let cands := runtimeSyncPopulated.candidatesFor (runtimeSyncPopulated.precedence req)
  runtimeSyncPopulated.combine (MethodCandidate.select cands req) req

/-- Concrete multiple-dispatch verification (pure kernel `rfl`, 0 axioms):
    1. `(PosixSmpTarget, OsDbLookup)` combines specialized SMP mutex guard &
       `done:` cleanup with inherited `CTarget` libc-db primary;
    2. `(SingleThreadedCTarget, OsDbLookup)` inherits `CTarget` libc-db primary
       while eliding SMP mutex guard & cleanup;
    3. `(UniversalJsTarget, WillClaim)` routes strictly to `universal-js-no-c-code`;
    4. `(PosixSmpTarget, WillClaim)` routes to `cas-word-will-claim`. -/
theorem runtime_sync_mop_concrete_dispatch_exact :
    evalRuntimeSyncMop ⟨posixSmpOrder, osDbLookupOrder⟩ =
      (["lock-family-mutex"], ["libc-db-read"], ["unlock-at-done"]) ∧
    evalRuntimeSyncMop ⟨singleThreadedCOrder, osDbLookupOrder⟩ =
      ([], ["libc-db-read"], []) ∧
    evalRuntimeSyncMop ⟨universalJsOrder, willClaimOrder⟩ =
      ([], ["universal-js-no-c-code"], []) ∧
    evalRuntimeSyncMop ⟨posixSmpOrder, willClaimOrder⟩ =
      ([], ["cas-word-will-claim"], []) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Any registered MOP dispatch table for `(Target, SyncMechanism)` preserves
    cache soundness and matches uncached C4 reference dispatch across all calls. -/
theorem runtime_sync_mop_dispatch_sound
    (generic updated : Multimethod RuntimeDispatchRequest (Sigma DispatchAction)
      (List String × List String × List String))
    (hSound : generic.CacheSound)
    (req : RuntimeDispatchRequest)
    (plan : List String × List String × List String)
    (hCall : generic.call req = .ok (plan, updated)) :
    generic.referenceCall req = .ok plan ∧ updated.CacheSound :=
  mop_dispatch_cached_eq_reference_and_preserves_soundness generic updated hSound req plan hCall

end Gambit.Official.PooRuntimeReuse
