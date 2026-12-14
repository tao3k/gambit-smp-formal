import PooContracts

/-!
  Top-Level 2-Axis `C4Dispatch` MOP Capability Architecture for Gambit SMP
  (`GambitCommon`), built directly on `LeanPoo.Object.MOP` and
  `LeanPoo.Proof.DispatchProtocol`.

  Covers BOTH `official-gambit` and `modern-design` tracks via Lean 4 native
  OOP (`inductive` + `class C4Dispatch` instances) driving 2-axis C4 multiple
  dispatch (`RuntimeContext × RuntimeOp`):
    1. Inherited capability boundaries (`Restricted` → `AsyncSignal`,
       `PostForkChild`, `GcSafepoint`; `BlockingOp` → `SharedMutate`,
       `BlockingSync`, `LeafMutexOp`; `GcSensitiveOp` → `HeapAlloc`).
    2. Value-guarded dynamic capability rule: holding a leaf mutex
       (`leafLockHolders > 0`) forbids GC-triggering `HeapAlloc` even in
       ordinary `Mutator` context.
    3. Monotonic track specialization via `contribute` / `registerWhen`
       (`officialGambitCapabilityPolicy`, `modernDesignCapabilityPolicy`) with
       automatic `ProtocolRefinement` and `cachedPolicyProtocol` trace safety.
    4. Kernel-verified Red-Team vs Blue-Team proofs (0 `sorryAx`, 0 `native_decide`).
-/

namespace Gambit.Common.RuntimeCapabilityDispatch

open LeanPoo.Object
open LeanPoo.Object.MOP
open LeanPoo.Object.MethodCombination
open LeanPoo.Proof
open LeanPoo.Proof.DispatchProtocol
open LeanPoo.Functional.Transformation
open Gambit.PooContracts

/-! ## 1. Orthogonal Runtime Axes (`C4Dispatch` Instances) -/

/-- Axis 1: Execution context hierarchy across Official Gambit and Modern Design. -/
inductive RuntimeContext where
  | mutator
  | restricted
  | asyncSignal
  | postForkChild
  | gcSafepoint
  | foreignCallback
  deriving DecidableEq, Repr

instance : C4Dispatch RuntimeContext where
  precedence
    | .mutator         => ["Mutator", "RuntimeContext"]
    | .restricted      => ["Restricted", "Mutator", "RuntimeContext"]
    | .asyncSignal     => ["AsyncSignal", "Restricted", "Mutator", "RuntimeContext"]
    | .postForkChild   => ["PostForkChild", "Restricted", "Mutator", "RuntimeContext"]
    | .gcSafepoint     => ["GcSafepoint", "Restricted", "Mutator", "RuntimeContext"]
    | .foreignCallback => ["ForeignCallback", "Mutator", "RuntimeContext"]

/-- Axis 2: Low-level runtime operation hierarchy. -/
inductive RuntimeOp where
  | heapAlloc (words : Nat)
  | sharedMutate
  | blockingSync
  | leafMutexOp
  | atomicSignalBump
  | lockFreeReset
  deriving DecidableEq, Repr

instance : C4Dispatch RuntimeOp where
  precedence
    | .heapAlloc _      => ["HeapAlloc", "GcSensitiveOp", "RuntimeOp"]
    | .sharedMutate     => ["SharedMutate", "BlockingOp", "RuntimeOp"]
    | .blockingSync     => ["BlockingSync", "BlockingOp", "RuntimeOp"]
    | .leafMutexOp      => ["LeafMutexOp", "BlockingOp", "RuntimeOp"]
    | .atomicSignalBump => ["AtomicSignalBump", "LockFreeOp", "RuntimeOp"]
    | .lockFreeReset    => ["LockFreeReset", "LockFreeOp", "RuntimeOp"]

/-! ## 2. Base Runtime Protocol & 2-Axis Conjunctive MOP Capability Matrix -/

structure RuntimeDispatchState where
  leafLockHolders : Nat
  gcActive        : Bool
  signalEpoch     : Nat
  drainedEpoch    : Nat
  unsafeOps       : Nat
  deriving DecidableEq, Repr

def runtimeDispatchInv (s : RuntimeDispatchState) : Prop :=
  (s.gcActive = true → s.leafLockHolders = 0) ∧
  s.drainedEpoch ≤ s.signalEpoch ∧
  s.unsafeOps = 0

abbrev CapabilityCall := RuntimeContext × RuntimeOp
abbrev CapabilityInput := RuntimeDispatchState × CapabilityCall

@[instance_reducible] def runtimeDispatchBaseProtocol :
    SmpProtocol RuntimeDispatchState CapabilityCall where
  inv := runtimeDispatchInv
  authorized s call :=
    match call.2 with
    | .leafMutexOp => s.gcActive = false
    | _            => True
  transition s call s' :=
    match call.2 with
    | .atomicSignalBump => s' = { s with signalEpoch := s.signalEpoch + 1 }
    | _                 => s' = s
  step_sound := by
    intro s call s' hInv _ hStep
    rcases call with ⟨ctx, op⟩
    rcases hInv with ⟨hGc, hEpoch, hSafe⟩
    cases op <;> (dsimp only at hStep; subst hStep; exact ⟨hGc, by (try dsimp only); omega, hSafe⟩)

def emptyCapabilityPolicy :
    Multimethod CapabilityInput (CapabilityInput → Bool) Bool :=
  conjunctivePolicy2

/-- Shared Gambit SMP 2-axis capability policy (covers both tracks):
    - `Restricted × GcSensitiveOp` → deny (blocks `HeapAlloc` in `AsyncSignal`,
      `PostForkChild`, `GcSafepoint` via C4 inheritance).
    - `Restricted × BlockingOp` → deny (blocks `SharedMutate`, `BlockingSync`,
      `LeafMutexOp` in all restricted contexts via C4 inheritance).
    - `AsyncSignal × LockFreeReset` → deny; `PostForkChild × AtomicSignalBump` → deny.
    - Value-guarded `Mutator × GcSensitiveOp`: deny whenever `leafLockHolders > 0`
      (prevents holding leaf mutexes across GC-triggering allocations). -/
def gambitCapabilityBasePolicy :
    Multimethod CapabilityInput (CapabilityInput → Bool) Bool :=
  { emptyCapabilityPolicy with
    index :=
      (((((MethodIndex.empty.prepend (on2 "Restricted" "GcSensitiveOp")
          (.always (fun _ => false))).prepend
        (on2 "Restricted" "BlockingOp")
          (.always (fun _ => false))).prepend
        (on2 "AsyncSignal" "LockFreeReset")
          (.always (fun _ => false))).prepend
        (on2 "PostForkChild" "AtomicSignalBump")
          (.always (fun _ => false))).prepend
        (on2 "Mutator" "GcSensitiveOp")
          (.when (fun inp => inp.1.leafLockHolders > 0) (fun _ => false)))
    cache := {} }

theorem gambitCapabilityBasePolicy_cacheSound :
    gambitCapabilityBasePolicy.CacheSound :=
  Multimethod.cacheSound_of_empty _ rfl

theorem gambitCapabilityBasePolicy_combine :
    gambitCapabilityBasePolicy.combine = fun checks args =>
      SimplePolicy.all.reduce (checks.toList.map (fun check => check args)) :=
  rfl

/-! ## 3. Monotonic Track Extensions (`Official Gambit` & `Modern Design`) -/

/-- Official Gambit specialization: monotonically forbids Scheme-level
    `BlockingSync` inside `ForeignCallback` via `contribute`. -/
def officialGambitCapabilityPolicy :
    Multimethod CapabilityInput (CapabilityInput → Bool) Bool :=
  { gambitCapabilityBasePolicy with
    index := gambitCapabilityBasePolicy.index.prepend
      (on2 "ForeignCallback" "BlockingSync") (.always (fun _ => false))
    cache := {} }

theorem officialGambit_contribute_ok :
    gambitCapabilityBasePolicy.contribute
      (on2 "ForeignCallback" "BlockingSync") (fun _ => false) =
      .ok officialGambitCapabilityPolicy :=
  rfl

/-- Modern Design specialization: monotonically forbids `HeapAlloc` while
    `gcActive = true` via value-guarded `registerWhen`. -/
def modernDesignCapabilityPolicy :
    Multimethod CapabilityInput (CapabilityInput → Bool) Bool :=
  { gambitCapabilityBasePolicy with
    index := gambitCapabilityBasePolicy.index.prepend
      (on2 "Mutator" "HeapAlloc")
      (.when (fun inp => inp.1.gcActive) (fun _ => false))
    cache := {} }

theorem modernDesign_registerWhen_ok :
    gambitCapabilityBasePolicy.registerWhen
      (on2 "Mutator" "HeapAlloc")
      (fun inp => inp.1.gcActive)
      (fun _ => false) =
      .ok modernDesignCapabilityPolicy :=
  rfl

/-- **BLUE TEAM**: Both `officialGambitCapabilityPolicy` and
    `modernDesignCapabilityPolicy` monotonically refine `gambitCapabilityBasePolicy`
    and preserve `CacheSound` with ZERO re-proof of base transitions. -/
theorem blue_official_and_modern_tracks_monotonically_refine_base :
    officialGambitCapabilityPolicy.CacheSound ∧
    modernDesignCapabilityPolicy.CacheSound ∧
    (∀ inp, officialGambitCapabilityPolicy.referenceCall inp = .ok true →
      gambitCapabilityBasePolicy.referenceCall inp = .ok true) ∧
    (∀ inp, modernDesignCapabilityPolicy.referenceCall inp = .ok true →
      gambitCapabilityBasePolicy.referenceCall inp = .ok true) := by
  have hOff := conjunctive_contribute_refines
    gambitCapabilityBasePolicy_combine officialGambit_contribute_ok
  have hMod := conjunctive_registerWhen_refines
    gambitCapabilityBasePolicy_combine modernDesign_registerWhen_ok
  exact ⟨hOff.1, hMod.1, hOff.2.2, hMod.2.2⟩

/-- Explicit `ProtocolRefinement` lifting Official Gambit capability traces onto
    the shared base capability protocol. -/
def officialGambitCapabilityRefinement :
    ProtocolRefinement
      (withMopPolicy runtimeDispatchBaseProtocol officialGambitCapabilityPolicy).authorized
      (withMopPolicy runtimeDispatchBaseProtocol officialGambitCapabilityPolicy).transition
      (withMopPolicy runtimeDispatchBaseProtocol gambitCapabilityBasePolicy) :=
  conjunctivePolicyRefinement runtimeDispatchBaseProtocol
    gambitCapabilityBasePolicy officialGambitCapabilityPolicy
    blue_official_and_modern_tracks_monotonically_refine_base.2.2.1

/-- Explicit `ProtocolRefinement` lifting Modern Design capability traces onto
    the shared base capability protocol. -/
def modernDesignCapabilityRefinement :
    ProtocolRefinement
      (withMopPolicy runtimeDispatchBaseProtocol modernDesignCapabilityPolicy).authorized
      (withMopPolicy runtimeDispatchBaseProtocol modernDesignCapabilityPolicy).transition
      (withMopPolicy runtimeDispatchBaseProtocol gambitCapabilityBasePolicy) :=
  conjunctivePolicyRefinement runtimeDispatchBaseProtocol
    gambitCapabilityBasePolicy modernDesignCapabilityPolicy
    blue_official_and_modern_tracks_monotonically_refine_base.2.2.2

/-- Live cached MOP execution preserves BOTH `runtimeDispatchInv` AND
    `CacheSound` across arbitrary unbounded traces for ANY policy track. -/
theorem blue_live_cached_capability_trace_sound
    {cs0 cs1 : CachedState RuntimeDispatchState CapabilityCall (CapabilityInput → Bool)}
    {tr : List CapabilityCall}
    (hInit : runtimeDispatchInv cs0.domain ∧ cs0.policy.CacheSound)
    (hTr : AuthorizedTrace (cachedPolicyProtocol runtimeDispatchBaseProtocol).toEffectSystem
      cs0 tr cs1) :
    runtimeDispatchInv cs1.domain ∧ cs1.policy.CacheSound :=
  cachedPolicy_trace_sound runtimeDispatchBaseProtocol hInit hTr

/-! ## 4. Kernel-Checked Red-Team vs Blue-Team Proofs (0 `sorryAx`, 0 `native_decide`) -/

private theorem lookup_node_nil {M : Type} (v : List M) (cs : List (Specializer × MethodIndex M)) :
    (MethodIndex.node v cs).lookup [] = v := by
  conv => lhs; unfold MethodIndex.lookup

private theorem lookup_node_cons {M : Type} (v : List M) (cs : List (Specializer × MethodIndex M))
    (k : Specializer) (ks : List Specializer) :
    (MethodIndex.node v cs).lookup (k :: ks) =
      ((MethodIndex.child? cs k).map (fun c => c.lookup ks)).getD [] := by
  conv => lhs; unfold MethodIndex.lookup

private theorem alter_node_nil {M : Type} (v : List M) (cs : List (Specializer × MethodIndex M))
    (f : List M → List M) :
    (MethodIndex.node v cs).alter [] f = .node (f v) cs := by
  conv => lhs; unfold MethodIndex.alter

private theorem alter_node_cons {M : Type} (v : List M) (cs : List (Specializer × MethodIndex M))
    (k : Specializer) (ks : List Specializer) (f : List M → List M) :
    (MethodIndex.node v cs).alter (k :: ks) f =
      let child := (MethodIndex.child? cs k).getD MethodIndex.empty
      let updated := child.alter ks f
      let children :=
        if cs.any (fun entry => entry.1 == k) then
          cs.map fun entry => if entry.1 == k then (k, updated) else entry
        else cs ++ [(k, updated)]
      .node v children := by
  conv => lhs; unfold MethodIndex.alter

def cleanRuntimeState : RuntimeDispatchState := ⟨0, false, 0, 0, 0⟩
def leafLockHeldState : RuntimeDispatchState := ⟨1, false, 0, 0, 0⟩

macro "eval_gambit_mop" : tactic =>
  `(tactic| simp [
      gambitCapabilityBasePolicy, officialGambitCapabilityPolicy,
      modernDesignCapabilityPolicy, emptyCapabilityPolicy,
      conjunctivePolicy2, conjunctivePolicy,
      cleanRuntimeState, leafLockHeldState,
      on1, on2, onAny,
      C4Dispatch.precedence,
      Multimethod.referenceCall, Multimethod.register,
      MethodIndex.prepend, MethodIndex.insert, MethodIndex.empty,
      MethodIndex.reference, MethodIndex.tuples, MethodIndex.child?,
      alter_node_nil, alter_node_cons, lookup_node_nil, lookup_node_cons,
      MethodCandidate.selected, MethodCandidate.applies, MethodCandidate.method,
      SimplePolicy.all_values,
      List.headD,
      BEq.beq, instBEqSpecializer.beq])

/-- **RED TEAM 1 (Flat Dispatch Blindspot)**: A flat exact-match policy that
    only inspects the leaf type names (`["PostForkChild"] × ["LeafMutexOp"]`)
    misses the inherited `("Restricted", "BlockingOp")` rule and ALLOWS
    acquiring a leaf mutex in a post-fork child (deadlock risk on peer-held
    `heartbeat_mut`). -/
def flatExactCapabilityPolicy :
    Multimethod CapabilityInput (CapabilityInput → Bool) Bool :=
  { gambitCapabilityBasePolicy with
    precedence := fun inp =>
      [[(C4Dispatch.precedence inp.2.1).headD ""], [(C4Dispatch.precedence inp.2.2).headD ""]]
    cache := {} }

theorem red_flat_dispatch_misses_postfork_leaf_mutex :
    flatExactCapabilityPolicy.referenceCall (cleanRuntimeState, (.postForkChild, .leafMutexOp)) =
      .ok true := by
  unfold flatExactCapabilityPolicy
  eval_gambit_mop

/-- **BLUE TEAM 1 (C4 Multi-Axis Inheritance)**: 2-axis C4 dispatch rejects
    BOTH `PostForkChild × LeafMutexOp` and `AsyncSignal × HeapAlloc` via
    inherited `Restricted × BlockingOp` / `Restricted × GcSensitiveOp` rules,
    while allowing `AsyncSignal × AtomicSignalBump` and `PostForkChild × LockFreeReset`. -/
theorem blue_c4_dispatch_blocks_restricted_blocking_and_alloc :
    gambitCapabilityBasePolicy.referenceCall (cleanRuntimeState, (.postForkChild, .leafMutexOp)) = .ok false ∧
    gambitCapabilityBasePolicy.referenceCall (cleanRuntimeState, (.asyncSignal, .heapAlloc 4)) = .ok false ∧
    gambitCapabilityBasePolicy.referenceCall (cleanRuntimeState, (.asyncSignal, .atomicSignalBump)) = .ok true ∧
    gambitCapabilityBasePolicy.referenceCall (cleanRuntimeState, (.postForkChild, .lockFreeReset)) = .ok true := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> eval_gambit_mop

/-- **RED TEAM 2 (Shape-Cache Poisoning)**: A stale shape cache retaining `#[]`
    for `AsyncSignal × BlockingSync` approves the forbidden call through `call`,
    violating `CacheSound` and disagreeing with `referenceCall`. -/
def poisonedCapabilityPolicy :
    Multimethod CapabilityInput (CapabilityInput → Bool) Bool :=
  { gambitCapabilityBasePolicy with
    cache := ({} : ShapeCache (Array (MethodCandidate CapabilityInput (CapabilityInput → Bool)))).remember
      (gambitCapabilityBasePolicy.precedence (cleanRuntimeState, (.asyncSignal, .blockingSync))) #[] }

theorem red_stale_cache_allows_signal_blocking_sync :
    (poisonedCapabilityPolicy.call (cleanRuntimeState, (.asyncSignal, .blockingSync))).map Prod.fst = .ok true ∧
    poisonedCapabilityPolicy.referenceCall (cleanRuntimeState, (.asyncSignal, .blockingSync)) = .ok false ∧
    ¬ poisonedCapabilityPolicy.CacheSound := by
  have hCached :
      poisonedCapabilityPolicy.cache.get?
        (poisonedCapabilityPolicy.precedence (cleanRuntimeState, (.asyncSignal, .blockingSync))) = some #[] := by
    change (({} : Std.HashMap DispatchShape _).insert
      (gambitCapabilityBasePolicy.precedence (cleanRuntimeState, (.asyncSignal, .blockingSync))) #[]).get?
      (gambitCapabilityBasePolicy.precedence (cleanRuntimeState, (.asyncSignal, .blockingSync))) = some #[]
    simp
  have hRes := poisonedCapabilityPolicy.resolve_cached
    (cleanRuntimeState, (.asyncSignal, .blockingSync)) #[] rfl hCached
  have hCall : (poisonedCapabilityPolicy.call (cleanRuntimeState, (.asyncSignal, .blockingSync))).map Prod.fst = .ok true := by
    unfold Multimethod.call
    rw [hRes]
    rfl
  have hRef : poisonedCapabilityPolicy.referenceCall (cleanRuntimeState, (.asyncSignal, .blockingSync)) = .ok false := by
    unfold poisonedCapabilityPolicy
    eval_gambit_mop
  refine ⟨hCall, hRef, ?_⟩
  intro hSound
  have hCorr := poisonedCapabilityPolicy.call_correct hSound (cleanRuntimeState, (.asyncSignal, .blockingSync))
  rw [hCall, hRef] at hCorr
  cases hCorr

/-- **BLUE TEAM 3 (Dynamic Value-Guard)**: Even in ordinary `Mutator` context,
    holding a leaf mutex (`leafLockHolders = 1`) causes `gambitCapabilityBasePolicy`
    to reject GC-triggering `HeapAlloc`, while releasing the leaf mutex permits it. -/
theorem blue_leaf_mutex_blocks_gc_alloc_even_for_mutator :
    (gambitCapabilityBasePolicy.call (leafLockHeldState, (.mutator, .heapAlloc 4))).map Prod.fst = .ok false ∧
    (gambitCapabilityBasePolicy.call (cleanRuntimeState, (.mutator, .heapAlloc 4))).map Prod.fst = .ok true := by
  have hSound := gambitCapabilityBasePolicy_cacheSound
  rw [gambitCapabilityBasePolicy.call_correct hSound,
      gambitCapabilityBasePolicy.call_correct hSound]
  constructor <;> eval_gambit_mop

/-- **RED TEAM 4 (`register` Overwrite Breaks Monotonicity)**: Replacing
    `("Restricted", "BlockingOp")` with `fun _ => true` via `register` erases
    the inherited safety boundary and re-allows `AsyncSignal × BlockingSync`. -/
theorem red_register_overwrite_reopens_signal_blocking :
    ∃ overwritten,
      gambitCapabilityBasePolicy.register (on2 "Restricted" "BlockingOp") (fun _ => true) = .ok overwritten ∧
      overwritten.referenceCall (cleanRuntimeState, (.asyncSignal, .blockingSync)) = .ok true ∧
      gambitCapabilityBasePolicy.referenceCall (cleanRuntimeState, (.asyncSignal, .blockingSync)) = .ok false := by
  refine ⟨{ gambitCapabilityBasePolicy with
      index := gambitCapabilityBasePolicy.index.insert
        (on2 "Restricted" "BlockingOp") (.always (fun _ => true))
      cache := {} }, rfl, ?_, ?_⟩
  · eval_gambit_mop
  · eval_gambit_mop

/-- **BLUE TEAM 4 (Track Specialization Enforcement)**: `officialGambitCapabilityPolicy`
    rejects `ForeignCallback × BlockingSync` (which base permits), and
    `modernDesignCapabilityPolicy` rejects `Mutator × HeapAlloc` during `gcActive = true`. -/
theorem blue_track_specializations_enforce_extra_guards :
    officialGambitCapabilityPolicy.referenceCall (cleanRuntimeState, (.foreignCallback, .blockingSync)) = .ok false ∧
    modernDesignCapabilityPolicy.referenceCall (⟨0, true, 0, 0, 0⟩, (.mutator, .heapAlloc 4)) = .ok false := by
  constructor <;> eval_gambit_mop

/-! ## 5. CLOS Standard Method Combination (`:around`/`:before`/`:primary`/`:after`) Lifecycle Protocol -/

/-- Fallback action when no `:primary` method applies: safe no-op returning `false`. -/
def lifecycleOnMissing (_call : CapabilityCall) : StateM RuntimeDispatchState Bool :=
  fun s => (false, s)

/-- `:around` gate on `Restricted × BlockingOp`: short-circuits without calling
    `next` so restricted contexts never execute blocking primaries. -/
def restrictedBlockingAround :
    SubMethod CapabilityCall (StateM RuntimeDispatchState) Bool :=
  fun _next _call s => (false, s)

/-- `:before` hook on `Mutator × RuntimeOp`: non-allocating pre-dispatch check
    (leaves `gcActive` and `leafLockHolders` strictly untouched). -/
def mutatorPreCheckBefore :
    SideMethod CapabilityCall (StateM RuntimeDispatchState) :=
  fun _call s => ((), s)

/-- `:primary` on `RuntimeContext × AtomicSignalBump`: increments `signalEpoch`
    lock-free without touching `gcActive` or `leafLockHolders`. -/
def atomicSignalBumpPrimary :
    SubMethod CapabilityCall (StateM RuntimeDispatchState) Bool :=
  fun _next _call s => (true, { s with signalEpoch := s.signalEpoch + 1 })

/-- `:primary` on `Mutator × LeafMutexOp`: bounded leaf-lock critical section
    only when `gcActive = false`, never triggering a GC safepoint. -/
def leafMutexOpPrimary :
    SubMethod CapabilityCall (StateM RuntimeDispatchState) Bool :=
  fun _next _call s =>
    if s.gcActive then (false, s) else (true, s)

/-- `:after` cleanup on `RuntimeContext × RuntimeOp`: drains observed epoch
    monotonically (`drainedEpoch := s.signalEpoch`). -/
def epochDrainAfter :
    SideMethod CapabilityCall (StateM RuntimeDispatchState) :=
  fun _call s => ((), { s with drainedEpoch := s.signalEpoch })

def gambitLifecycleBase :
    Multimethod CapabilityCall
      (Contribution CapabilityCall (StateM RuntimeDispatchState) Bool)
      (StateM RuntimeDispatchState Bool) :=
  MOP.standard2 lifecycleOnMissing

/-- Populated 2-axis CLOS standard generic (`:around` / `:before` / `:primary` /
    `:after`) governing Gambit SMP runtime operations across both tracks. -/
def gambitLifecycleGeneric :
    Multimethod CapabilityCall
      (Contribution CapabilityCall (StateM RuntimeDispatchState) Bool)
      (StateM RuntimeDispatchState Bool) :=
  { gambitLifecycleBase with
    index :=
      (((((MethodIndex.empty.prepend (on2 "Restricted" "BlockingOp")
          (.always (.around restrictedBlockingAround))).prepend
        (on2 "Mutator" "RuntimeOp")
          (.always (.before mutatorPreCheckBefore))).prepend
        (on2 "RuntimeContext" "AtomicSignalBump")
          (.always (.primary atomicSignalBumpPrimary))).prepend
        (on2 "Mutator" "LeafMutexOp")
          (.always (.primary leafMutexOpPrimary))).prepend
        (on2 "RuntimeContext" "RuntimeOp")
          (.always (.after epochDrainAfter)))
    cache := {} }

theorem gambitLifecycleGeneric_combine :
    gambitLifecycleGeneric.combine = fun contributions args =>
      let methods := contributions.toList.foldr
        (fun contribution methods => methods.prepend contribution)
        ({} : Methods CapabilityCall (StateM RuntimeDispatchState) Bool)
      (effective methods lifecycleOnMissing) args :=
  rfl

/-- Modular per-contribution invariant proof: each `:around`/`:before`/`:primary`/`:after`
    method is verified independently via `IndexAll.prepend`. -/
theorem gambitLifecycleGeneric_allPreserves :
    allCandidates (ContributionPreservesInv runtimeDispatchInv) gambitLifecycleGeneric := by
  unfold allCandidates gambitLifecycleGeneric
  apply IndexAll.prepend
  · apply IndexAll.prepend
    · apply IndexAll.prepend
      · apply IndexAll.prepend
        · apply IndexAll.prepend
          · exact IndexAll.empty _
          · intro _ _ s _ hInv; exact hInv
        · intro s _ hInv; exact hInv
      · intro _ _ s _ hInv
        rcases hInv with ⟨hGc, hEp, hSafe⟩
        exact ⟨hGc, by dsimp [atomicSignalBumpPrimary]; omega, hSafe⟩
    · intro _ _ s _ hInv
      dsimp [leafMutexOpPrimary]
      split <;> exact hInv
  · intro s _ hInv
    rcases hInv with ⟨hGc, _, hSafe⟩
    exact ⟨hGc, Nat.le_refl _, hSafe⟩

/-- Certified `SmpProtocol` generated automatically from `gambitLifecycleGeneric`
    via `LeanPoo.Proof.DispatchProtocol.standardDispatchProtocol`. -/
@[instance_reducible] def gambitLifecycleProtocol :
    SmpProtocol RuntimeDispatchState CapabilityCall :=
  standardDispatchProtocol runtimeDispatchInv
    (fun _ _ => True)
    gambitLifecycleGeneric
    lifecycleOnMissing
    gambitLifecycleGeneric_combine
    gambitLifecycleGeneric_allPreserves
    (fun _ _ hInv => hInv)

/-- **BLUE TEAM 5 (CLOS Standard Combination Trace Soundness)**: Arbitrary
    unbounded traces of CLOS `:around`/`:before`/`:primary`/`:after` dispatched
    operations preserve `runtimeDispatchInv`. -/
theorem blue_standard_lifecycle_trace_sound
    {s0 s1 : RuntimeDispatchState} {tr : List CapabilityCall}
    (hInit : runtimeDispatchInv s0)
    (hTr : AuthorizedTrace gambitLifecycleProtocol.toEffectSystem s0 tr s1) :
    runtimeDispatchInv s1 :=
  gambitLifecycleProtocol.trace_sound hInit hTr

/-- **RED TEAM 5 (Rogue `:before` Enters GC While Holding Leaf Lock)**: A rogue
    `:before` side method that flips `gcActive := true` without releasing held
    leaf locks breaks `runtimeDispatchInv` on `leafLockHeldState` and is rejected
    by `ContributionPreservesInv`. -/
def rogueGcTriggerBefore :
    SideMethod CapabilityCall (StateM RuntimeDispatchState) :=
  fun _call s => ((), { s with gcActive := true })

theorem red_rogue_before_breaks_leaf_gc_invariant :
    runtimeDispatchInv leafLockHeldState ∧
    ¬ runtimeDispatchInv (rogueGcTriggerBefore (.mutator, .leafMutexOp) leafLockHeldState).2 ∧
    ¬ ContributionPreservesInv (R := Bool) runtimeDispatchInv (.before rogueGcTriggerBefore) := by
  have hInit : runtimeDispatchInv leafLockHeldState := by
    refine ⟨?_, Nat.le_refl 0, rfl⟩
    intro h; cases h
  have hBroken : ¬ runtimeDispatchInv (rogueGcTriggerBefore (.mutator, .leafMutexOp) leafLockHeldState).2 := by
    intro hInv
    have hZ := hInv.1 rfl
    cases hZ
  refine ⟨hInit, hBroken, ?_⟩
  intro hPres
  exact hBroken (hPres leafLockHeldState (.mutator, .leafMutexOp) hInit)

end Gambit.Common.RuntimeCapabilityDispatch
