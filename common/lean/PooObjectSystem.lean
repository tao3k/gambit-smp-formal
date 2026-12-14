import LeanPoo.Object.Definition
import LeanPoo.Functional.MetadataClosure
import LeanPoo.Functional.ContractJoin
import LeanPoo.Object.MOP
import LeanPoo.C4.Precedence

/-!
  Scheme/Gerbil POO record-style prototype object system for Gambit SMP formal
  models, built directly on LeanPoo's public APIs:

    1. `LeanPoo.Object.Definition` — Scheme-POO `.def name [proto1 proto2 ...]`
       typed `do`-builder prototype definitions (`Object.define`,
       `Memoized.extendWith`, `Memoized.defineWith`, `Declaration.Builder`)
       with C4 precedence and lazy `self` / `inherited` slots.
    2. `LeanPoo.Functional.MetadataClosure` — 100% kernel-safe record-style
       `MetadataFamily.Parent` & `MetadataFamily.prepareClosed` with
       fixed-point uniqueness (`closed_unique`) and cross-slot certified
       invariants (`prepareCertified`).
    3. `LeanPoo.C4.Precedence` — kernel-verified C4 diamond linearization
       (`mergeReferenceWithFuel`) for official-gambit and modern-design
       runtime profiles (`rfl`, zero axioms).
    4. `LeanPoo.Object.MultimethodSemantics` / `MultimethodCombination` —
       2-argument `(RuntimeTarget × Subsystem)` MOP dispatch with qualified
       `(guard, primary, cleanup)` method combination.
-/

namespace Gambit.PooObjectSystem

open LeanPoo
open LeanPoo.Prototype
open LeanPoo.Object
open LeanPoo.Functional
open LeanPoo.Functional.Requirements

/-! ## 1. Record-Style Runtime Slot Schema (Scheme POO Record Keys & Types) -/

inductive RuntimeSlot where
  | allowCCode
  | leafLockNoGcSafepoint
  | maxSpinLockDepth
  | atomicWordMode
  | schedulerPolicy
  | gcPolicy
  | summary
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Hashable, Repr

/-- Typed record-style slot family indexed by `RuntimeSlot` and core count `cores`. -/
abbrev RuntimeSlotValue (_cores : Nat) : RuntimeSlot → Type
  | .allowCCode            => Bool
  | .leafLockNoGcSafepoint => Bool
  | .maxSpinLockDepth      => {depth : Nat // depth ≤ 2}
  | .atomicWordMode        => String
  | .schedulerPolicy       => String
  | .gcPolicy              => String
  | .summary               => String

abbrev RuntimeFields := FactoryRecord Nat RuntimeSlot RuntimeSlotValue

def emptyRuntimeFields : RuntimeFields := Record.empty

/-! ## 2. Scheme-POO-Style Declarative Prototype Slot Helpers -/

/-- Set a constant record slot in a `MetaPrototype.Layer` (corresponds to a
    constant slot in Scheme POO `.def`). -/
def slotConst (k : RuntimeSlot) (v : ∀ c, RuntimeSlotValue c k) :
    MetaPrototype.Layer RuntimeFields :=
  Object.recordSlotGen k (fun _ _ => some v)

/-- Modify an inherited record slot (corresponds to `=>` in Scheme POO `.def`). -/
def slotModify (k : RuntimeSlot)
    (f : ∀ c, RuntimeSlotValue c k → RuntimeSlotValue c k) :
    MetaPrototype.Layer RuntimeFields :=
  Object.recordSlotGen k (fun _ inherited =>
    inherited.get.map (fun fac => Factory.map f fac))

/-- Compose a list of record-style slot declarations into one prototype layer
    (analogous to the body of Scheme POO `.def name self [proto1 proto2 ...]`). -/
def protoBody (slots : List (MetaPrototype.Layer RuntimeFields)) :
    MetaPrototype.Layer RuntimeFields :=
  DelayedProto.composeAll slots

/-- Explicit dependency graph for final-self slots (zero cycles). -/
def runtimeSlotReads : RuntimeSlot → List RuntimeSlot
  | .summary => [.atomicWordMode, .schedulerPolicy, .gcPolicy]
  | _        => []

abbrev RuntimeLocal :=
  MetadataFamily.LayerLocal (Context := Nat) (Value := RuntimeSlotValue) runtimeSlotReads

theorem slotConst_local (k : RuntimeSlot) (v : ∀ c, RuntimeSlotValue c k) :
    RuntimeLocal (slotConst k v) := by
  apply MetadataFamily.LayerLocal.slot
  intro _ _ _ _ _ _
  rfl

theorem slotModify_local (k : RuntimeSlot)
    (f : ∀ c, RuntimeSlotValue c k → RuntimeSlotValue c k) :
    RuntimeLocal (slotModify k f) := by
  apply MetadataFamily.LayerLocal.slot
  intro _ _ _ _ _ hSame
  subst hSame
  rfl

/-- Computed `summary` slot reading final `self` (`atomicWordMode`,
    `schedulerPolicy`, `gcPolicy`) — observes later child overrides lazily! -/
def summaryFromSelf : MetaPrototype.Layer RuntimeFields :=
  Object.recordSlotGen .summary fun self _ => do
    let atom  ← self.get.lookup .atomicWordMode
    let sched ← self.get.lookup .schedulerPolicy
    let gc    ← self.get.lookup .gcPolicy
    return fun c => s!"{atom c}|{sched c}|{gc c}"

theorem summaryFromSelf_local : RuntimeLocal summaryFromSelf := by
  apply MetadataFamily.LayerLocal.slot
  intro left right _ _ hSame _
  have hAtom  := hSame .atomicWordMode (by simp [runtimeSlotReads])
  have hSched := hSame .schedulerPolicy (by simp [runtimeSlotReads])
  have hGc    := hSame .gcPolicy (by simp [runtimeSlotReads])
  simp only [Thunk.get, Thunk.pure]
  rw [hAtom, hSched, hGc]

/-! ## 3. Record-Style Prototype Definitions (`.def` Hierarchy for Official + Modern) -/

/-- `BaseRuntime`: shared root prototype for all Gambit runtime profiles. -/
def baseRuntimeLayer : MetaPrototype.Layer RuntimeFields :=
  DelayedProto.compose (slotConst .allowCCode (fun _ => false))
    (DelayedProto.compose (slotConst .leafLockNoGcSafepoint (fun _ => true))
      (DelayedProto.compose (slotConst .maxSpinLockDepth (fun _ => ⟨2, by decide⟩))
        (DelayedProto.compose (slotConst .atomicWordMode (fun _ => "portable-vector-cas"))
          (DelayedProto.compose (slotConst .schedulerPolicy (fun _ => "canonical-btq-thread-order"))
            (DelayedProto.compose (slotConst .gcPolicy (fun _ => "stw-safepoint"))
              summaryFromSelf)))))

theorem baseRuntime_local : RuntimeLocal baseRuntimeLayer := by
  apply MetadataFamily.LayerLocal.compose (slotConst_local _ _)
  apply MetadataFamily.LayerLocal.compose (slotConst_local _ _)
  apply MetadataFamily.LayerLocal.compose (slotConst_local _ _)
  apply MetadataFamily.LayerLocal.compose (slotConst_local _ _)
  apply MetadataFamily.LayerLocal.compose (slotConst_local _ _)
  apply MetadataFamily.LayerLocal.compose (slotConst_local _ _)
  exact summaryFromSelf_local

/-- `CTargetRuntime` extends `[BaseRuntime]`: enables native C primitives and
    acquire/release hardware atomics. -/
def cTargetRuntimeLayer : MetaPrototype.Layer RuntimeFields :=
  DelayedProto.compose (slotConst .allowCCode (fun _ => true))
    (slotConst .atomicWordMode (fun _ => "c-acq-rel-cas"))

theorem cTargetRuntime_local : RuntimeLocal cTargetRuntimeLayer :=
  MetadataFamily.LayerLocal.compose (slotConst_local _ _) (slotConst_local _ _)

/-- `PosixSmpRuntime` extends `[CTargetRuntime]`: official Gambit POSIX SMP
    runtime with Dekker interrupt fences and per-family OS DB leaf mutexes. -/
def posixSmpRuntimeLayer : MetaPrototype.Layer RuntimeFields :=
  slotConst .gcPolicy (fun _ => "parallel-stw-multi-vm-roots")

theorem posixSmpRuntime_local : RuntimeLocal posixSmpRuntimeLayer :=
  slotConst_local _ _

/-- `UniversalJsRuntime` extends `[BaseRuntime]`: universal JS backend strictly
    forbidding `##c-code` (`allowCCode = false` inherited from `BaseRuntime`). -/
def universalJsRuntimeLayer : MetaPrototype.Layer RuntimeFields :=
  slotConst .atomicWordMode (fun _ => "js-vector-cas-no-c-code")

theorem universalJsRuntime_local : RuntimeLocal universalJsRuntimeLayer :=
  slotConst_local _ _

/-- `ModernDesignRuntime` extends `[CTargetRuntime]`: shared base for the
    modern C runtime architecture. -/
def modernDesignRuntimeLayer : MetaPrototype.Layer RuntimeFields :=
  slotConst .atomicWordMode (fun _ => "c11-atomic-relaxed-acqrel")

theorem modernDesignRuntime_local : RuntimeLocal modernDesignRuntimeLayer :=
  slotConst_local _ _

/-- `FiberWorkStealingMixin` extends `[ModernDesignRuntime]`: Chase-Lev
    work-stealing + heterogeneous straggler parker + structured nurseries. -/
def fiberWorkStealingLayer : MetaPrototype.Layer RuntimeFields :=
  slotConst .schedulerPolicy (fun _ => "chase-lev-hetero-parker-fibers")

theorem fiberWorkStealing_local : RuntimeLocal fiberWorkStealingLayer :=
  slotConst_local _ _

/-- `ImmixLxrGcMixin` extends `[ModernDesignRuntime]`: generational nursery +
    Chez/Immix big-oldgen + concurrent SATB major GC. -/
def immixLxrGcLayer : MetaPrototype.Layer RuntimeFields :=
  slotConst .gcPolicy (fun _ => "generational-immix-satb-concurrent")

theorem immixLxrGc_local : RuntimeLocal immixLxrGcLayer :=
  slotConst_local _ _

/-- Complete prototype registry (C4 DAG with diamond inheritance for
    `FullModernRuntime` extending `[FiberWorkStealingMixin, ImmixLxrGcMixin]`). -/
def runtimePrototypeParents :
    List (MetadataFamily.Parent (Context := Nat) (Value := RuntimeSlotValue) runtimeSlotReads) := [
  ⟨"BaseRuntime", [], ["BaseRuntime"], baseRuntimeLayer, baseRuntime_local⟩,
  ⟨"CTargetRuntime", ["BaseRuntime"], ["CTargetRuntime", "BaseRuntime"],
    cTargetRuntimeLayer, cTargetRuntime_local⟩,
  ⟨"PosixSmpRuntime", ["CTargetRuntime"], ["PosixSmpRuntime", "CTargetRuntime", "BaseRuntime"],
    posixSmpRuntimeLayer, posixSmpRuntime_local⟩,
  ⟨"UniversalJsRuntime", ["BaseRuntime"], ["UniversalJsRuntime", "BaseRuntime"],
    universalJsRuntimeLayer, universalJsRuntime_local⟩,
  ⟨"ModernDesignRuntime", ["CTargetRuntime"],
    ["ModernDesignRuntime", "CTargetRuntime", "BaseRuntime"],
    modernDesignRuntimeLayer, modernDesignRuntime_local⟩,
  ⟨"FiberWorkStealingMixin", ["ModernDesignRuntime"],
    ["FiberWorkStealingMixin", "ModernDesignRuntime", "CTargetRuntime", "BaseRuntime"],
    fiberWorkStealingLayer, fiberWorkStealing_local⟩,
  ⟨"ImmixLxrGcMixin", ["ModernDesignRuntime"],
    ["ImmixLxrGcMixin", "ModernDesignRuntime", "CTargetRuntime", "BaseRuntime"],
    immixLxrGcLayer, immixLxrGc_local⟩
]

abbrev allRuntimeSlots : List RuntimeSlot :=
  [.summary, .allowCCode, .leafLockNoGcSafepoint, .maxSpinLockDepth,
   .atomicWordMode, .schedulerPolicy, .gcPolicy]

theorem runtimeSlotReads_closed :
    ∀ key dep, dep ∈ runtimeSlotReads key → key ∈ allRuntimeSlots := by
  intro key dep hMem
  cases key <;> simp_all [runtimeSlotReads, allRuntimeSlots]

/-- Close any child runtime prototype extending an arbitrary ordered list of
    parent prototypes `[proto1, proto2, ...]` via `MetadataFamily.prepareClosed`. -/
def closeRuntimeProfile
    (name : String)
    (parents : List String)
    (ownLayer : MetaPrototype.Layer RuntimeFields)
    (ownLocal : RuntimeLocal ownLayer) :=
  MetadataFamily.prepareClosed name ownLayer parents
    (MetadataFamily.Parent.registry runtimePrototypeParents)
    emptyRuntimeFields
    allRuntimeSlots
    runtimeSlotReads
    runtimeSlotReads_closed
    ownLocal
    (MetadataFamily.Parent.registry_local runtimePrototypeParents)

/-- Diamond-composed `FullModernRuntime` extending
    `["FiberWorkStealingMixin", "ImmixLxrGcMixin"]` (both sharing
    `ModernDesignRuntime` → `CTargetRuntime` → `BaseRuntime`). -/
def fullModernRuntimeClosed :=
  closeRuntimeProfile "FullModernRuntime"
    ["FiberWorkStealingMixin", "ImmixLxrGcMixin"]
    (slotConst .maxSpinLockDepth (fun _ => ⟨1, by decide⟩))
    (slotConst_local _ _)

/-- Official Gambit POSIX SMP profile closed from `["PosixSmpRuntime"]`. -/
def officialPosixSmpClosed :=
  closeRuntimeProfile "OfficialPosixSmp"
    ["PosixSmpRuntime"]
    (slotConst .leafLockNoGcSafepoint (fun _ => true))
    (slotConst_local _ _)

/-- Universal JS profile closed from `["UniversalJsRuntime"]`. -/
def universalJsClosed :=
  closeRuntimeProfile "UniversalJs"
    ["UniversalJsRuntime"]
    (slotConst .allowCCode (fun _ => false))
    (slotConst_local _ _)

/-! ## 4. Kernel-Verified C4 Precedence, Fixed-Point Uniqueness & Slot Laws -/

/-- Uniqueness theorem for ANY closed runtime prototype profile: every other
    fixed point of the same C4 plan agrees identically at every slot. -/
theorem runtime_profile_closed_unique
    (construction : MetadataFamily.Construction emptyRuntimeFields)
    (other : MetadataFamily construction.plan emptyRuntimeFields)
    (slot : RuntimeSlot) :
    other.provider slot = construction.family.provider slot :=
  construction.scheduled.unique other slot

/-- Certified C4 diamond merge for `FullModernRuntime` extending
    `[FiberWorkStealingMixin, ImmixLxrGcMixin]`: shared ancestors
    `ModernDesignRuntime`, `CTargetRuntime`, `BaseRuntime` appear strictly once
    in exact C4 order (kernel `rfl`, zero axioms). -/
theorem full_modern_diamond_c4_merge_exact :
    let fiberOrder := ["FiberWorkStealingMixin", "ModernDesignRuntime", "CTargetRuntime", "BaseRuntime"]
    let gcOrder    := ["ImmixLxrGcMixin", "ModernDesignRuntime", "CTargetRuntime", "BaseRuntime"]
    (C4.Precedence.mergeReferenceWithFuel [fiberOrder, gcOrder, ["FiberWorkStealingMixin", "ImmixLxrGcMixin"]] 16).map
      (·.output) =
      .ok ["FiberWorkStealingMixin", "ImmixLxrGcMixin", "ModernDesignRuntime", "CTargetRuntime", "BaseRuntime"] :=
  rfl

/-- Certified C4 precedence lists for official and modern runtime profiles. -/
def officialPosixSmpOrder : List String :=
  ["OfficialPosixSmp", "PosixSmpRuntime", "CTargetRuntime", "BaseRuntime"]

def universalJsOrder : List String :=
  ["UniversalJs", "UniversalJsRuntime", "BaseRuntime"]

def fullModernOrder : List String :=
  ["FullModernRuntime", "FiberWorkStealingMixin", "ImmixLxrGcMixin",
   "ModernDesignRuntime", "CTargetRuntime", "BaseRuntime"]

/-! ## 5. Executable `Object.define` / `Memoized.defineWith` Builder (Gerbil `.def`) -/

/-- Author-facing Scheme-POO `.def`-style object family using `LeanPoo.Object.Definition`
    (`Object.define`, `Memoized.extendWith`, `Memoized.defineWith`) over the
    exact same `RuntimeSlot` record schema. -/
def buildRuntimeObjectFamily : Except C4.Error (Object.Memoized RuntimeSlot (RuntimeSlotValue 8)) := do
  let base ← Object.define (Key := RuntimeSlot) (Value := RuntimeSlotValue 8) "BaseRuntime" do
    Object.Declaration.Builder.value .allowCCode false
    Object.Declaration.Builder.value .leafLockNoGcSafepoint true
    Object.Declaration.Builder.value .maxSpinLockDepth ⟨2, by decide⟩
    Object.Declaration.Builder.value .atomicWordMode "portable-vector-cas"
    Object.Declaration.Builder.value .schedulerPolicy "canonical-btq-thread-order"
    Object.Declaration.Builder.value .gcPolicy "stw-safepoint"
    Object.Declaration.Builder.slot .summary (.self fun self => do
      let a ← self .atomicWordMode
      let s ← self .schedulerPolicy
      let g ← self .gcPolicy
      return s!"{a}|{s}|{g}")
  let cTarget ← base.extendWith "CTargetRuntime" do
    Object.Declaration.Builder.value .allowCCode true
    Object.Declaration.Builder.value .atomicWordMode "c-acq-rel-cas"
  let modernBase ← cTarget.extendWith "ModernDesignRuntime" do
    Object.Declaration.Builder.value .atomicWordMode "c11-atomic-relaxed-acqrel"
  let fiberMixin ← modernBase.extendWith "FiberWorkStealingMixin" do
    Object.Declaration.Builder.value .schedulerPolicy "chase-lev-hetero-parker-fibers"
  let gcMixin ← fiberMixin.defineWith "ImmixLxrGcMixin" ["ModernDesignRuntime"] do
    Object.Declaration.Builder.value .gcPolicy "generational-immix-satb-concurrent"
  gcMixin.defineWith "FullModernRuntime" ["FiberWorkStealingMixin", "ImmixLxrGcMixin"] do
    Object.Declaration.Builder.value .maxSpinLockDepth ⟨1, by decide⟩

/-! ## 6. Shared MOP Single- & Multiple-Dispatch (`RuntimeProfile × RuntimeSubsystemKind`) + `DispatchTable` -/

inductive MopPhase where
  | guard
  | primary
  | cleanup
  deriving DecidableEq, Repr

abbrev MopStep (_ : MopPhase) := String

/-- Lean 4 native runtime profile hierarchy with C4 precedence via `C4Dispatch`. -/
inductive RuntimeProfile where
  | officialPosixSmp
  | universalJs
  | fullModernRuntime
  deriving DecidableEq, Repr

instance : C4Dispatch RuntimeProfile where
  precedence
    | .officialPosixSmp  => officialPosixSmpOrder
    | .universalJs       => universalJsOrder
    | .fullModernRuntime => fullModernOrder

/-- Lean 4 native runtime subsystem hierarchy with C4 precedence via `C4Dispatch`. -/
inductive RuntimeSubsystemKind where
  | gcAllocation
  | fiberScheduler
  | osDbLookup
  | willClaim
  | reciprocalCache
  deriving DecidableEq, Repr

instance : C4Dispatch RuntimeSubsystemKind where
  precedence
    | .gcAllocation    => ["GcAllocation", "RuntimeSubsystem"]
    | .fiberScheduler  => ["FiberScheduler", "RuntimeSubsystem"]
    | .osDbLookup      => ["OsDbLookup", "RuntimeSubsystem"]
    | .willClaim       => ["WillClaim", "RuntimeSubsystem"]
    | .reciprocalCache => ["ReciprocalCache", "RuntimeSubsystem"]

abbrev TargetSubsystemRequest := RuntimeProfile × RuntimeSubsystemKind

/-- Qualified MOP method combination collecting `(guards, primaries, cleanups)`
    in lexicographic C4 multiple-dispatch precedence order. -/
def combineTargetSubsystem
    (methods : QualifiedMethods MopPhase MopStep)
    (_req : TargetSubsystemRequest) :
    List String × List String × List String :=
  (methods.lookup .guard, methods.lookup .primary, methods.lookup .cleanup)

/-- Shared 2-argument MOP generic dispatching on `(RuntimeProfile × RuntimeSubsystemKind)`
    lineages via `LeanPoo.Object.MOP.qualified2` across both `official-gambit`
    and `modern-design`. -/
def runtimeSubsystemGeneric :
    Multimethod TargetSubsystemRequest (Sigma MopStep)
      (List String × List String × List String) :=
  MOP.qualified2 combineTargetSubsystem

/-- Declarative `Multimethod.Edit` script populating the 2-axis MOP generic via
    `MOP.defqual` and `MOP.on2` (zero hand-assembled `MethodIndex.node` trees). -/
def unifiedRuntimeMopEdit :
    Multimethod.Edit TargetSubsystemRequest (Sigma MopStep)
      (List String × List String × List String) Unit := do
  MOP.defqual .primary [.prototype "UniversalJsRuntime", .any] "universal-js-zero-c-code"
  MOP.defqual .primary (MOP.on2 "CTargetRuntime" "OsDbLookup") "libc-db-static-read"
  MOP.defqual .primary (MOP.on2 "PosixSmpRuntime" "WillClaim") "cas-word-will-claim"
  MOP.defqual .cleanup (MOP.on2 "PosixSmpRuntime" "OsDbLookup") "unlock-os-db-at-done"
  MOP.defqual .guard   (MOP.on2 "PosixSmpRuntime" "OsDbLookup") "lock-os-db-family-mutex"
  MOP.defqual .primary (MOP.on2 "FullModernRuntime" "FiberScheduler") "chase-lev-hetero-parker-steal"
  MOP.defqual .primary (MOP.on2 "FullModernRuntime" "GcAllocation") "immix-line-recycle-alloc"
  MOP.defqual .guard   (MOP.on2 "FullModernRuntime" "GcAllocation") "nursery-local-bump-check"

/-- Populated 2-argument MOP generic built via `MethodIndex.prepend` and proven
    equal to `runtimeSubsystemGeneric.build unifiedRuntimeMopEdit`. -/
def unifiedRuntimePopulated :
    Multimethod TargetSubsystemRequest (Sigma MopStep)
      (List String × List String × List String) :=
  { runtimeSubsystemGeneric with
    index :=
      ((((((((MethodIndex.empty.prepend [.prototype "UniversalJsRuntime", .any]
          (.always ⟨.primary, "universal-js-zero-c-code"⟩)).prepend
        (MOP.on2 "CTargetRuntime" "OsDbLookup")
          (.always ⟨.primary, "libc-db-static-read"⟩)).prepend
        (MOP.on2 "PosixSmpRuntime" "WillClaim")
          (.always ⟨.primary, "cas-word-will-claim"⟩)).prepend
        (MOP.on2 "PosixSmpRuntime" "OsDbLookup")
          (.always ⟨.cleanup, "unlock-os-db-at-done"⟩)).prepend
        (MOP.on2 "PosixSmpRuntime" "OsDbLookup")
          (.always ⟨.guard, "lock-os-db-family-mutex"⟩)).prepend
        (MOP.on2 "FullModernRuntime" "FiberScheduler")
          (.always ⟨.primary, "chase-lev-hetero-parker-steal"⟩)).prepend
        (MOP.on2 "FullModernRuntime" "GcAllocation")
          (.always ⟨.primary, "immix-line-recycle-alloc"⟩)).prepend
        (MOP.on2 "FullModernRuntime" "GcAllocation")
          (.always ⟨.guard, "nursery-local-bump-check"⟩))
    cache := {} }

theorem unifiedRuntimePopulated_built_via_mop_edit :
    runtimeSubsystemGeneric.build unifiedRuntimeMopEdit = .ok unifiedRuntimePopulated := by
  rfl

theorem unifiedRuntimePopulated_cacheSound :
    unifiedRuntimePopulated.CacheSound :=
  Multimethod.cacheSound_of_empty _ rfl

/-- Typed multi-generic `DispatchTable` key for shared runtime MOP generics. -/
inductive RuntimeGenericKey where
  | subsystemStrategy
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Hashable, Repr

abbrev RuntimeGenericArgs : RuntimeGenericKey → Type
  | .subsystemStrategy => TargetSubsystemRequest

abbrev RuntimeGenericMethod : RuntimeGenericKey → Type
  | .subsystemStrategy => Sigma MopStep

abbrev RuntimeGenericResult : RuntimeGenericKey → Type
  | .subsystemStrategy => List String × List String × List String

/-- Shared `DispatchTable` installing `unifiedRuntimePopulated`. -/
def runtimeDispatchTable :
    DispatchTable RuntimeGenericKey RuntimeGenericArgs RuntimeGenericMethod RuntimeGenericResult :=
  DispatchTable.empty.install .subsystemStrategy unifiedRuntimePopulated

theorem runtimeDispatchTable_sound : runtimeDispatchTable.Sound := by
  unfold runtimeDispatchTable
  exact DispatchTable.install_sound
    (Key := RuntimeGenericKey) (Args := RuntimeGenericArgs)
    (Method := RuntimeGenericMethod) (Result := RuntimeGenericResult)
    DispatchTable.empty DispatchTable.sound_empty
    RuntimeGenericKey.subsystemStrategy unifiedRuntimePopulated unifiedRuntimePopulated_cacheSound

/-- Calling `.subsystemStrategy` through the cached `DispatchTable` yields the
    exact same result as uncached C4 `referenceCall` and preserves table-wide
    `DispatchTable.Sound`. -/
theorem runtimeDispatchTable_call_correct
    (req : TargetSubsystemRequest)
    (res : List String × List String × List String)
    (updated : DispatchTable RuntimeGenericKey RuntimeGenericArgs RuntimeGenericMethod RuntimeGenericResult)
    (hCall : runtimeDispatchTable.call .subsystemStrategy req = .ok (res, updated)) :
    unifiedRuntimePopulated.referenceCall req = .ok res ∧ updated.Sound := by
  have hGet : runtimeDispatchTable.get? .subsystemStrategy = some unifiedRuntimePopulated := by
    simp [runtimeDispatchTable, DispatchTable.install, DispatchTable.get?]
  have hCorr := DispatchTable.call_correct runtimeDispatchTable runtimeDispatchTable_sound
    .subsystemStrategy unifiedRuntimePopulated hGet req
  rw [hCall] at hCorr
  have hRef : unifiedRuntimePopulated.referenceCall req = .ok res := by
    cases hR : unifiedRuntimePopulated.referenceCall req with
    | error e => simp [hR, Except.map, Except.mapError] at hCorr
    | ok r =>
      simp [hR, Except.map, Except.mapError] at hCorr
      rw [hCorr]
  exact ⟨hRef, DispatchTable.call_sound runtimeDispatchTable updated
    runtimeDispatchTable_sound .subsystemStrategy req res hCall⟩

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

/-- Kernel-verified 2-axis `C4Dispatch` MOP multiple dispatch across all three
    runtime profiles (`FullModernRuntime`, `OfficialPosixSmp`, `UniversalJs`)
    via `referenceCall` (zero axioms, zero `native_decide`). -/
theorem unified_mop_dispatch_official_modern_js_exact :
    unifiedRuntimePopulated.referenceCall (.fullModernRuntime, .gcAllocation) =
      .ok (["nursery-local-bump-check"], ["immix-line-recycle-alloc"], []) ∧
    unifiedRuntimePopulated.referenceCall (.officialPosixSmp, .osDbLookup) =
      .ok (["lock-os-db-family-mutex"], ["libc-db-static-read"], ["unlock-os-db-at-done"]) ∧
    unifiedRuntimePopulated.referenceCall (.universalJs, .reciprocalCache) =
      .ok ([], ["universal-js-zero-c-code"], []) := by
  refine ⟨?_, ?_, ?_⟩ <;> (
    simp [unifiedRuntimePopulated, runtimeSubsystemGeneric,
      MOP.qualified2, MOP.on2, Multimethod.qualified, combineTargetSubsystem,
      QualifiedMethods.lookup,
      officialPosixSmpOrder, universalJsOrder, fullModernOrder,
      C4Dispatch.precedence,
      Multimethod.referenceCall,
      MethodIndex.prepend, MethodIndex.empty,
      MethodIndex.reference, MethodIndex.tuples, MethodIndex.child?,
      alter_node_nil, alter_node_cons, lookup_node_nil, lookup_node_cons,
      MethodCandidate.selected, MethodCandidate.applies, MethodCandidate.method,
      BEq.beq, instBEqSpecializer.beq]
    exact ⟨rfl, rfl, rfl⟩)

end Gambit.PooObjectSystem
