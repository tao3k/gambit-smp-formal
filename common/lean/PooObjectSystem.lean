import LeanPoo.Object.Definition
import LeanPoo.Functional.MetadataClosure
import LeanPoo.Functional.ContractJoin
import LeanPoo.Object.MultimethodSemantics
import LeanPoo.Object.MultimethodCombination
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

/-! ## 6. Shared MOP Single- & Multiple-Dispatch (`Target × Subsystem`) -/

inductive MopPhase where
  | guard
  | primary
  | cleanup
  deriving DecidableEq, Repr

abbrev MopStep (_ : MopPhase) := String

structure TargetSubsystemRequest where
  runtimeOrder   : List String
  subsystemOrder : List String
  deriving Repr

/-- Qualified MOP method combination collecting `(guards, primaries, cleanups)`
    in lexicographic C4 multiple-dispatch precedence order. -/
def combineTargetSubsystem
    (methods : QualifiedMethods MopPhase MopStep)
    (_req : TargetSubsystemRequest) :
    List String × List String × List String :=
  (methods.lookup .guard, methods.lookup .primary, methods.lookup .cleanup)

/-- Shared 2-argument MOP generic dispatching on `(RuntimeProfile × Subsystem)`
    lineages across both `official-gambit` and `modern-design`. -/
def runtimeSubsystemGeneric :
    Multimethod TargetSubsystemRequest (Sigma MopStep)
      (List String × List String × List String) :=
  Multimethod.qualified 2
    (fun req => [req.runtimeOrder, req.subsystemOrder])
    combineTargetSubsystem

/-- Unified MOP dispatch trie demonstrating inherited single- and multi-axis
    specialization across `OfficialPosixSmp`, `UniversalJs`, and
    `FullModernRuntime`. -/
def unifiedRuntimeDispatchIndex :
    MethodIndex (MethodCandidate TargetSubsystemRequest (Sigma MopStep)) :=
  .node []
    [ (.prototype "FullModernRuntime", .node []
        [ (.prototype "GcAllocation", .node
            [ .always ⟨.guard, "nursery-local-bump-check"⟩
            , .always ⟨.primary, "immix-line-recycle-alloc"⟩ ] [])
        , (.prototype "FiberScheduler", .node
            [ .always ⟨.primary, "chase-lev-hetero-parker-steal"⟩ ] []) ])
    , (.prototype "PosixSmpRuntime", .node []
        [ (.prototype "OsDbLookup", .node
            [ .always ⟨.guard, "lock-os-db-family-mutex"⟩
            , .always ⟨.cleanup, "unlock-os-db-at-done"⟩ ] [])
        , (.prototype "WillClaim", .node
            [ .always ⟨.primary, "cas-word-will-claim"⟩ ] []) ])
    , (.prototype "CTargetRuntime", .node []
        [ (.prototype "OsDbLookup", .node
            [ .always ⟨.primary, "libc-db-static-read"⟩ ] []) ])
    , (.prototype "UniversalJsRuntime", .node []
        [ (.any, .node
            [ .always ⟨.primary, "universal-js-zero-c-code"⟩ ] []) ]) ]

def unifiedRuntimePopulated :
    Multimethod TargetSubsystemRequest (Sigma MopStep)
      (List String × List String × List String) :=
  { runtimeSubsystemGeneric with index := unifiedRuntimeDispatchIndex }

def evalUnifiedRuntimeMop (req : TargetSubsystemRequest) :
    List String × List String × List String :=
  let cands := unifiedRuntimePopulated.candidatesFor (unifiedRuntimePopulated.precedence req)
  unifiedRuntimePopulated.combine (MethodCandidate.select cands req) req

/-- Kernel-verified MOP multiple dispatch across all three runtime profiles
    (`FullModernRuntime`, `OfficialPosixSmp`, `UniversalJs`) via `rfl`
    (zero axioms, zero `native_decide`). -/
theorem unified_mop_dispatch_official_modern_js_exact :
    evalUnifiedRuntimeMop ⟨fullModernOrder, ["GcAllocation", "RuntimeSubsystem"]⟩ =
      (["nursery-local-bump-check"], ["immix-line-recycle-alloc"], []) ∧
    evalUnifiedRuntimeMop ⟨officialPosixSmpOrder, ["OsDbLookup", "RuntimeSubsystem"]⟩ =
      (["lock-os-db-family-mutex"], ["libc-db-static-read"], ["unlock-os-db-at-done"]) ∧
    evalUnifiedRuntimeMop ⟨universalJsOrder, ["ReciprocalCache", "RuntimeSubsystem"]⟩ =
      ([], ["universal-js-zero-c-code"], []) :=
  ⟨rfl, rfl, rfl⟩

end Gambit.PooObjectSystem
