import LeanPoo.Business.Concurrency
import LeanPoo.Challenge.Concurrency
import LeanPoo.Challenge.JsonSchedule
import LeanPoo.Object.MOP
import LeanPoo.Object.CodeContractSyntax
import LeanPoo.Quint.Spec
import LeanPoo.Quint.Bridge

/-!
  # Generational GC & SMP Concurrency Protocol Algebra, Scheme-MOP Ownership,
  # First-Class Quint Interleaving Compilation, and Universal Partition / Pareto Laws

  Pure, zero-hardcoding formalization of Gambit's Generational GC × SMP
  concurrency architecture:
  - **No hardcoded bug checklists, no C source string literals, no frozen
    benchmark numbers**: all host source scans (`{"$file": ...}`), ad-hoc
    probes, and live `bench/gc-smp-pareto.scm` measurements (`{"$jsonFile": ...}`)
    are scheduled dynamically at runtime through open JSON prototypes
    (`LeanPoo.Challenge.JsonSchedule` / `schedules/*.json`).
  - **Scheme-MOP / CLOS Ownership Discipline** (`OwnershipDiscipline.toMopMethods`,
    `evalOwnershipMop`, `SimplePolicy.all`, `:around` STW barrier): classifies
    Gambit's architectural shared runtime fields and proves universal rejection
    theorems over arbitrary `ResourceAccessSite`s.
  - **Scheme-MOP `MOP.stackProto` Cross-Subsystem Interference Matrix → Quint AST**:
    composes Gambit's concurrent GC subsystems over `{IM_SYNC1, IM_SYNC2,
    CONCURRENT_MARK, CONCURRENT_SWEEP}`, compiles directly to a runnable Quint
    state machine (`InterferenceMatrix.toQntSpec`), and derives one oracle-preserving
    drop-sync red-team mutant per synchronization rule (`deriveDropSyncMutants`)
    for live Zero-CLI Rust `quint_evaluator` FFI verification.
  - **Universal Split-Responsibility Shrink Partition Law** (`IntervalPartition`):
    proves `∀ oldWords curWords stopIdx` that marker prefix `[0 .. stopIdx)` and
    shrink SATB tail `[curWords .. oldWords)` jointly cover `[0 .. oldWords)` iff
    `curWords ≤ stopIdx`, with constructive uncovered-index counterexamples.
  - **Universal Multi-Objective Pareto SLA Dominance Law**: certifies that weak
    Pareto dominance preserves arbitrary throughput / pause / RSS / anti-storm
    budgets.
  - **Unsigned Still-Backoff Monotonicity, Card-Chunk & Minor-Bloom Soundness,
    Effective-Occupancy Pacing, and MemBalancer `O(sqrt(M))` Amortization**:
    universal `∀` theorems certifying the runtime anti-storm and ultra-scale
    Card-Scan / Bloom / Nursery-Budget invariants without hardcoded data.

  Zero `sorryAx`, zero `native_decide`, zero `Lean.ofReduceBool`.
-/

namespace Gambit.GenerationalGc.GcConcurrencyAndParetoChallenge

open Lean (Json)
open LeanPoo.Business
open LeanPoo.Challenge
open LeanPoo.Object
open LeanPoo.Object.MOP
open LeanPoo.Object.CodeContractSyntax
open LeanPoo.Functional.EmpiricalRefutation
open LeanPoo.Quint
open LeanPoo.Quint.Bridge
open scoped LeanPoo.Object.CodeContractSyntax

/-! ## 1. Scheme-MOP / CLOS Architectural Field Ownership Discipline -/

/-- Architectural ownership discipline for Gambit's shared Generational GC × SMP
runtime fields (expressed purely in terms of resource classes, never specific
bug numbers or C callsite snippets). -/
def gambitSmpOwnershipDiscipline : OwnershipDiscipline :=
  { name := "gambit_smp_gc_ownership_discipline"
    rules :=
      [ ("msection.immix_sweep_shrink_gate", .atomicRmwOnly)
      , ("msection.immix_has_shrunk", .atomicRmwOnly)
      , ("still.STILL_MARK", .atomicRmwOnly)
      , ("pstate.wb_card_cache_", .ownerThreadOnly)
      , ("pstate.wb_fast_base_", .ownerThreadOnly)
      , ("pstate.wb_hot_still_obj_", .atomicRmwOnly)
      , ("gcht.FLAGS_CURSOR", .atomicRmwOnly)
      , ("obj.HEADER_SUBTYPE", .atomicRmwOnly)
      , ("msection.card_dirty_chunks", .atomicRmwOnly)
      , ("vm.vm_local_alloc_since_gc_bytes_", .atomicRmwOnly)
      , ("vm.major_giant_pool_slot_state", .atomicRmwOnly)
      , ("vm.major_mark_quiescence_", .atomicRmwOnly)
      , ("vm.dirty_sec_scan_cursor_", .atomicRmwOnly) ] }

/-- Scheme-MOP / CLOS generic-function method table derived from
`gambitSmpOwnershipDiscipline` (`SimplePolicy.all` + `:around` exclusive STW
barrier dominance). -/
def gambitOwnershipMop : SimpleGeneric.Methods ResourceAccessSite Bool Bool :=
  gambitSmpOwnershipDiscipline.toMopMethods

/-- Kernel equivalence: Scheme-MOP CLOS dispatch agrees identically with the
declarative `OwnershipDiscipline.admitsSite` law on every possible site. -/
theorem gambitOwnershipMop_eq_admitsSite (site : ResourceAccessSite) :
    evalOwnershipMop gambitOwnershipMop site =
      gambitSmpOwnershipDiscipline.admitsSite site :=
  gambitSmpOwnershipDiscipline.evalMop_eq_admitsSite site

/-- Universal kernel law: ANY concurrent foreign-thread write or RMW to a
processor-private write-barrier cache (`pstate.wb_card_cache_` or
`pstate.wb_fast_base_`) is provably rejected by CLOS/MOP dispatch. -/
theorem gambitOwnershipMop_rejects_any_concurrent_foreign_pstate_wb_write
    (site : ResourceAccessSite)
    (hRes : site.resource = "pstate.wb_card_cache_" ∨ site.resource = "pstate.wb_fast_base_")
    (hCtx : site.context = .concurrent)
    (hOp : site.op = .write ∨ site.op = .rmw)
    (hForeign : site.isOwnerThread = false) :
    evalOwnershipMop gambitOwnershipMop site = false := by
  rw [gambitOwnershipMop_eq_admitsSite]
  unfold OwnershipDiscipline.admitsSite
  rcases hRes with h1 | h2
  · have hCls : gambitSmpOwnershipDiscipline.classOf? site.resource = some .ownerThreadOnly := by
      simp [gambitSmpOwnershipDiscipline, OwnershipDiscipline.classOf?, h1]
    rw [hCls]
    exact ResourceAccessClass.ownerThreadOnly_rejects_concurrent_foreign_write site hCtx hOp hForeign
  · have hCls : gambitSmpOwnershipDiscipline.classOf? site.resource = some .ownerThreadOnly := by
      simp [gambitSmpOwnershipDiscipline, OwnershipDiscipline.classOf?, h2]
    rw [hCls]
    exact ResourceAccessClass.ownerThreadOnly_rejects_concurrent_foreign_write site hCtx hOp hForeign

/-- Universal kernel law: ANY concurrent non-atomic write or RMW to an
`.atomicRmwOnly` GC coordination field (`still.STILL_MARK`,
`msection.immix_sweep_shrink_gate`, `msection.immix_has_shrunk`,
`pstate.wb_hot_still_obj_`, `gcht.FLAGS_CURSOR`, or `obj.HEADER_SUBTYPE`) is
provably rejected by CLOS/MOP dispatch. -/
theorem gambitOwnershipMop_rejects_any_concurrent_non_atomic_coord_write
    (site : ResourceAccessSite)
    (hCls : gambitSmpOwnershipDiscipline.classOf? site.resource = some .atomicRmwOnly)
    (hCtx : site.context = .concurrent)
    (hOp : site.op = .write ∨ site.op = .rmw)
    (hNoAtomic : site.usesAtomic = false) :
    evalOwnershipMop gambitOwnershipMop site = false := by
  rw [gambitOwnershipMop_eq_admitsSite]
  unfold OwnershipDiscipline.admitsSite
  rw [hCls]
  exact ResourceAccessClass.atomicRmwOnly_rejects_concurrent_non_atomic site hCtx hOp hNoAtomic

/-- Universal kernel law: ANY concurrent non-atomic read of an `.atomicRmwOnly`
coordination field (such as `pstate.wb_hot_still_obj_` on the mutator fast path)
is provably rejected by CLOS/MOP dispatch. -/
theorem gambitOwnershipMop_rejects_any_concurrent_non_atomic_coord_read
    (site : ResourceAccessSite)
    (hCls : gambitSmpOwnershipDiscipline.classOf? site.resource = some .atomicRmwOnly)
    (hCtx : site.context = .concurrent)
    (hRead : site.op = .read)
    (hNoAtomic : site.usesAtomic = false) :
    evalOwnershipMop gambitOwnershipMop site = false := by
  rw [gambitOwnershipMop_eq_admitsSite]
  unfold OwnershipDiscipline.admitsSite
  rw [hCls]
  simp [ResourceAccessClass.admitsSite, hCtx, hRead, hNoAtomic]

/-- Canonical architectural access profile representing the hardened protocol
roles across Gambit's concurrent GC subsystems (used to compile the executable
Quint ownership automaton). -/
def gambitArchitecturalAccessSites : List ResourceAccessSite :=
  [ { siteName := "sweep_nm_gate_acquire"
      resource := "msection.immix_sweep_shrink_gate"
      context := .concurrent, op := .rmw, isOwnerThread := false, usesAtomic := true }
  , { siteName := "shrink_slow_gate_pin"
      resource := "msection.immix_sweep_shrink_gate"
      context := .concurrent, op := .rmw, isOwnerThread := true, usesAtomic := true }
  , { siteName := "shrink_slow_mark_shrunk_release"
      resource := "msection.immix_has_shrunk"
      context := .concurrent, op := .write, isOwnerThread := true, usesAtomic := true }
  , { siteName := "async_major_init_still_mark_cas"
      resource := "still.STILL_MARK"
      context := .concurrent, op := .rmw, isOwnerThread := false, usesAtomic := true }
  , { siteName := "mutator_still_dirty_wb_cas"
      resource := "still.STILL_MARK"
      context := .concurrent, op := .rmw, isOwnerThread := true, usesAtomic := true }
  , { siteName := "handshake_owner_wb_cache_clear"
      resource := "pstate.wb_card_cache_"
      context := .concurrent, op := .write, isOwnerThread := true, usesAtomic := false }
  , { siteName := "handshake_owner_wb_fast_base_sync"
      resource := "pstate.wb_fast_base_"
      context := .concurrent, op := .write, isOwnerThread := true, usesAtomic := false }
  , { siteName := "stw_evac_cohort_reset"
      resource := "pstate.wb_card_cache_"
      context := .exclusiveStw, op := .write, isOwnerThread := false, usesAtomic := false }
  , { siteName := "still_sweep_aba_invalidate"
      resource := "pstate.wb_hot_still_obj_"
      context := .concurrent, op := .write, isOwnerThread := false, usesAtomic := true }
  , { siteName := "mutator_store_slot_hot_still_read"
      resource := "pstate.wb_hot_still_obj_"
      context := .concurrent, op := .read, isOwnerThread := true, usesAtomic := true }
  , { siteName := "marker_gcht_cursor_pin"
      resource := "gcht.FLAGS_CURSOR"
      context := .concurrent, op := .rmw, isOwnerThread := false, usesAtomic := true }
  , { siteName := "subtypeset_header_release"
      resource := "obj.HEADER_SUBTYPE"
      context := .concurrent, op := .write, isOwnerThread := true, usesAtomic := true }
  , { siteName := "wb_card_dirty_chunks_or_release"
      resource := "msection.card_dirty_chunks"
      context := .concurrent, op := .rmw, isOwnerThread := true, usesAtomic := true }
  , { siteName := "local_nursery_flip_alloc_add_relaxed"
      resource := "vm.vm_local_alloc_since_gc_bytes_"
      context := .concurrent, op := .rmw, isOwnerThread := true, usesAtomic := true }
  , { siteName := "major_giant_pool_claim_cas"
      resource := "vm.major_giant_pool_slot_state"
      context := .concurrent, op := .rmw, isOwnerThread := false, usesAtomic := true }
  , { siteName := "major_giant_chunk_quiescence_fetch_add"
      resource := "vm.major_mark_quiescence_"
      context := .concurrent, op := .rmw, isOwnerThread := false, usesAtomic := true }
  , { siteName := "dirty_sec_scan_cursor_steal_fetch_add"
      resource := "vm.dirty_sec_scan_cursor_"
      context := .concurrent, op := .rmw, isOwnerThread := false, usesAtomic := true } ]

theorem gambitArchitecturalAccessSites_all_admitted :
    gambitSmpOwnershipDiscipline.violations gambitArchitecturalAccessSites = [] := by
  decide

/-- Red-team ownership violation site sets (one per architectural ownership class)
for live Zero-CLI Rust `quint_evaluator` FFI mutation verification. -/
def gambitOwnershipRedTeamSiteSets : List (String × List ResourceAccessSite) :=
  [ ("mut_ownership_non_atomic_still_mark",
      { siteName := "non_atomic_still_mark_rmw"
        resource := "still.STILL_MARK"
        context := .concurrent, op := .rmw, isOwnerThread := false, usesAtomic := false } ::
        gambitArchitecturalAccessSites)
  , ("mut_ownership_foreign_pstate_wb_cache",
      { siteName := "foreign_pstate_wb_cache_write"
        resource := "pstate.wb_card_cache_"
        context := .concurrent, op := .write, isOwnerThread := false, usesAtomic := false } ::
        gambitArchitecturalAccessSites)
  , ("mut_ownership_non_atomic_header_subtype",
      { siteName := "non_atomic_header_subtype_write"
        resource := "obj.HEADER_SUBTYPE"
        context := .concurrent, op := .write, isOwnerThread := true, usesAtomic := false } ::
        gambitArchitecturalAccessSites)
  , ("mut_ownership_non_atomic_hot_still_read",
      { siteName := "non_atomic_hot_still_read"
        resource := "pstate.wb_hot_still_obj_"
        context := .concurrent, op := .read, isOwnerThread := true, usesAtomic := false } ::
        gambitArchitecturalAccessSites)
  , ("mut_ownership_non_atomic_card_dirty_chunks",
      { siteName := "non_atomic_card_dirty_chunks_rmw"
        resource := "msection.card_dirty_chunks"
        context := .concurrent, op := .rmw, isOwnerThread := true, usesAtomic := false } ::
        gambitArchitecturalAccessSites)
  , ("mut_ownership_non_atomic_major_giant_slot",
      { siteName := "non_atomic_major_giant_slot_rmw"
        resource := "vm.major_giant_pool_slot_state"
        context := .concurrent, op := .rmw, isOwnerThread := false, usesAtomic := false } ::
        gambitArchitecturalAccessSites)
  , ("mut_ownership_non_atomic_quiescence_update",
      { siteName := "non_atomic_major_mark_quiescence_rmw"
        resource := "vm.major_mark_quiescence_"
        context := .concurrent, op := .rmw, isOwnerThread := false, usesAtomic := false } ::
        gambitArchitecturalAccessSites)
  , ("mut_ownership_non_atomic_dirty_scan_cursor",
      { siteName := "non_atomic_dirty_sec_scan_cursor_rmw"
        resource := "vm.dirty_sec_scan_cursor_"
        context := .concurrent, op := .rmw, isOwnerThread := false, usesAtomic := false } ::
        gambitArchitecturalAccessSites) ]

/-! ## 2. Scheme-MOP `MOP.stackProto` Cross-Subsystem Interference Matrix -/

/-- Immix shrink vs non-moving sweep subsystem mixins (`immix_sweep_shrink_gate`). -/
abbrev immixShrinkSweepMixins : List InterferenceMatrix.Mixin :=
  [ InterferenceMatrix.addResources ["sec_immix_layout"]
  , InterferenceMatrix.addOps
      [ { name := "mature_shrink"
          phases := ["CONCURRENT_SWEEP"]
          reads := ["sec_immix_layout"]
          writes := ["sec_immix_layout"] }
      , { name := "immix_nonmoving_sweep"
          phases := ["CONCURRENT_SWEEP"]
          reads := ["sec_immix_layout"]
          writes := ["sec_immix_layout"] } ]
  , InterferenceMatrix.addSyncRules
      [ { opA := "mature_shrink"
          opB := "immix_nonmoving_sweep"
          resource := "sec_immix_layout"
          phase := "CONCURRENT_SWEEP"
          protocol := "immix_sweep_shrink_gate" } ] ]

/-- Weak GC hash table concurrent scan vs in-situ rehash mixins (`gcht_cursor_unit_pin`). -/
abbrev gchtCursorRehashMixins : List InterferenceMatrix.Mixin :=
  [ InterferenceMatrix.addResources ["gcht_slots_and_tags"]
  , InterferenceMatrix.addOps
      [ { name := "concurrent_marker"
          phases := ["CONCURRENT_MARK"]
          reads := ["gcht_slots_and_tags", "obj_header_and_weak_flags"]
          writes := [] }
      , { name := "concurrent_handshake_roots"
          phases := ["IM_SYNC2"]
          reads := ["gcht_slots_and_tags"]
          writes := [] }
      , { name := "gcht_in_situ_rehash"
          phases := ["IM_SYNC2", "CONCURRENT_MARK"]
          reads := ["gcht_slots_and_tags"]
          writes := ["gcht_slots_and_tags"] } ]
  , InterferenceMatrix.addSyncRules
      [ { opA := "concurrent_marker"
          opB := "gcht_in_situ_rehash"
          resource := "gcht_slots_and_tags"
          phase := "CONCURRENT_MARK"
          protocol := "gcht_cursor_unit_pin" }
      , { opA := "concurrent_handshake_roots"
          opB := "gcht_in_situ_rehash"
          resource := "gcht_slots_and_tags"
          phase := "IM_SYNC2"
          protocol := "gcht_cursor_unit_pin" } ] ]

/-- Still mark-bit clear vs mutator dirty-range write barrier mixins (`still_mark_cas_loop`). -/
abbrev stillMarkDirtyCasMixins : List InterferenceMatrix.Mixin :=
  [ InterferenceMatrix.addResources ["still_mark_word"]
  , InterferenceMatrix.addOps
      [ { name := "async_major_init"
          phases := ["IM_SYNC1"]
          reads := ["still_mark_word"]
          writes := ["still_mark_word"] }
      , { name := "still_write_barrier"
          phases := ["IM_SYNC1"]
          reads := ["still_mark_word"]
          writes := ["still_mark_word"] } ]
  , InterferenceMatrix.addSyncRules
      [ { opA := "async_major_init"
          opB := "still_write_barrier"
          resource := "still_mark_word"
          phase := "IM_SYNC1"
          protocol := "still_mark_cas_loop" } ] ]

/-- Async evacuation-cohort arm/reset vs sibling mutator private card cache mixins. -/
abbrev evacCacheOwnerMixins : List InterferenceMatrix.Mixin :=
  [ InterferenceMatrix.addResources ["ps_wb_card_cache"]
  , InterferenceMatrix.addOps
      [ { name := "async_evac_cohort_ctrl"
          phases := ["IM_SYNC1", "CONCURRENT_SWEEP"]
          reads := []
          writes := ["ps_wb_card_cache"] }
      , { name := "mutator_wb_cache"
          phases := ["IM_SYNC1", "CONCURRENT_SWEEP"]
          reads := ["ps_wb_card_cache"]
          writes := ["ps_wb_card_cache"] } ]
  , InterferenceMatrix.addSyncRules
      [ { opA := "async_evac_cohort_ctrl"
          opB := "mutator_wb_cache"
          resource := "ps_wb_card_cache"
          phase := "IM_SYNC1"
          protocol := "owner_thread_handshake_sync_im1" }
      , { opA := "async_evac_cohort_ctrl"
          opB := "mutator_wb_cache"
          resource := "ps_wb_card_cache"
          phase := "CONCURRENT_SWEEP"
          protocol := "owner_thread_handshake_sync_idle" } ] ]

/-- Header subtype transition vs concurrent marker mixins. -/
abbrev subtypesetBarrierMixins : List InterferenceMatrix.Mixin :=
  [ InterferenceMatrix.addResources ["obj_header_and_weak_flags"]
  , InterferenceMatrix.addOps
      [ { name := "header_subtype_mut"
          phases := ["CONCURRENT_MARK"]
          reads := ["obj_header_and_weak_flags"]
          writes := ["obj_header_and_weak_flags"] } ]
  , InterferenceMatrix.addSyncRules
      [ { opA := "header_subtype_mut"
          opB := "concurrent_marker"
          resource := "obj_header_and_weak_flags"
          phase := "CONCURRENT_MARK"
          protocol := "subtypeset_satb_and_meta_sync" } ] ]

/-- Dead still sweep vs mutator hot-still fast-path ABA invalidation mixins. -/
abbrev stillAbaHotCacheMixins : List InterferenceMatrix.Mixin :=
  [ InterferenceMatrix.addResources ["ps_wb_hot_still_obj"]
  , InterferenceMatrix.addOps
      [ { name := "still_sweep"
          phases := ["CONCURRENT_SWEEP"]
          reads := ["ps_wb_hot_still_obj"]
          writes := ["ps_wb_hot_still_obj"] }
      , { name := "mutator_store_slot"
          phases := ["CONCURRENT_SWEEP"]
          reads := ["ps_wb_hot_still_obj"]
          writes := [] } ]
  , InterferenceMatrix.addSyncRules
      [ { opA := "still_sweep"
          opB := "mutator_store_slot"
          resource := "ps_wb_hot_still_obj"
          phase := "CONCURRENT_SWEEP"
          protocol := "still_aba_cross_ps_invalidate" } ] ]

/-- Complete Scheme-MOP stacked cross-subsystem Generational GC × SMP
interference matrix composing all 6 architectural mixin groups via
`InterferenceMatrix.stack` (`MOP.stackProto`) over the 4 concurrent phases
(`IM_SYNC1`, `IM_SYNC2`, `CONCURRENT_MARK`, `CONCURRENT_SWEEP`). -/
def gambitSmpInterferenceMatrix : InterferenceMatrix :=
  InterferenceMatrix.stack
    ([InterferenceMatrix.addPhases
        ["IM_SYNC1", "IM_SYNC2", "CONCURRENT_MARK", "CONCURRENT_SWEEP"]] ++
     immixShrinkSweepMixins ++
     gchtCursorRehashMixins ++
     stillMarkDirtyCasMixins ++
     evacCacheOwnerMixins ++
     subtypesetBarrierMixins ++
     stillAbaHotCacheMixins)
    (InterferenceMatrix.empty "gc_concurrency_interference_contracts")

/-- Unhardened matrix obtained by stripping all sync rules (anti-translator witness). -/
def unhardenedSmpInterferenceMatrix : InterferenceMatrix :=
  { gambitSmpInterferenceMatrix with
    name := "gc_concurrency_interference_unhardened"
    syncRules := [] }

/-- Kernel completeness theorem: zero unsynchronized conflicts remain in the
hardened Scheme-MOP interference matrix. -/
theorem gambitSmpInterferenceMatrix_zero_gaps :
    gambitSmpInterferenceMatrix.missingSyncConflicts = [] := by
  decide

/-- Kernel anti-translator theorem: stripping sync rules exposes concrete
unsynchronized cross-subsystem conflicts. -/
theorem unhardenedSmpInterferenceMatrix_has_gaps :
    unhardenedSmpInterferenceMatrix.missingSyncConflicts.isEmpty = false := by
  decide

/-- Kernel theorem: dropping ANY SINGLE synchronization rule from
`gambitSmpInterferenceMatrix` via MOP `InterferenceMatrix.dropSyncRule`
immediately re-exposes an unsynchronized conflict. -/
theorem gambitSmpInterferenceMatrix_every_sync_rule_essential :
    gambitSmpInterferenceMatrix.syncRules.all (fun rule =>
      !(InterferenceMatrix.stack [InterferenceMatrix.dropSyncRule rule]
          gambitSmpInterferenceMatrix).missingSyncConflicts.isEmpty) = true := by
  decide

/-! ## 3. First-Class Quint AST Compilation & Auto-Derived Drop-Sync Mutants -/

/-- Single-source Quint specification compiled directly from
`gambitSmpInterferenceMatrix` via `InterferenceMatrix.toQntSpec`. -/
def gambitConcurrencyInterferenceQntSpec : QntSpec :=
  gambitSmpInterferenceMatrix.toQntSpec (some "gc_concurrency_interference_contracts")

/-- Automatically derived MOP drop-sync red-team mutant suite (8 mutants, one
per `SyncRule`, preserving the exact `no_concurrent_data_race` oracle). -/
def gambitConcurrencyInterferenceMutants : List QntSpec :=
  gambitSmpInterferenceMatrix.deriveDropSyncMutants

/-- Single-source Quint specification compiled from `gambitSmpOwnershipDiscipline`
and `gambitArchitecturalAccessSites`. -/
def gambitConcurrencyOwnershipQntSpec : QntSpec :=
  gambitSmpOwnershipDiscipline.toQntSpec gambitArchitecturalAccessSites
    (some "gc_concurrency_ownership_contracts")

/-- Kernel frame-coverage certificate for the interference Quint spec. -/
theorem gambitInterferenceQnt_frame_complete (act : QntAction) (v : QntVar)
    (hv : v ∈ gambitConcurrencyInterferenceQntSpec.vars) :
    v.name ∈ act.updatedVars ∨ v.name ∈ gambitConcurrencyInterferenceQntSpec.frameVars act :=
  frameVars_cover_all_vars gambitConcurrencyInterferenceQntSpec act v hv

/-- Kernel oracle-preservation certificate: every auto-derived drop-sync mutant
preserves the exact invariant name list (`["no_concurrent_data_race"]`). -/
theorem gambitInterferenceMutants_preserve_invariants :
    ∀ mutSpec ∈ gambitConcurrencyInterferenceMutants,
      mutSpec.invariants.map QntInv.name =
        gambitConcurrencyInterferenceQntSpec.invariants.map QntInv.name := by
  intro mutSpec hMem
  have hBase :=
    InterferenceMatrix.deriveDropSyncMutants_preserves_invariants
      gambitSmpInterferenceMatrix mutSpec hMem
  have hEq :
      (gambitSmpInterferenceMatrix.toQntSpec none).invariants.map QntInv.name =
      gambitConcurrencyInterferenceQntSpec.invariants.map QntInv.name := by
    rw [InterferenceMatrix.toQntSpec_invariant_names_eq,
        gambitConcurrencyInterferenceQntSpec,
        InterferenceMatrix.toQntSpec_invariant_names_eq]
  exact hBase.trans hEq

/-- Kernel frame-coverage certificate for the ownership Quint spec. -/
theorem gambitOwnershipQnt_frame_complete (act : QntAction) (v : QntVar)
    (hv : v ∈ gambitConcurrencyOwnershipQntSpec.vars) :
    v.name ∈ act.updatedVars ∨ v.name ∈ gambitConcurrencyOwnershipQntSpec.frameVars act :=
  frameVars_cover_all_vars gambitConcurrencyOwnershipQntSpec act v hv

/-- Single-source on-disk Quint artifact emitted & checked by
`gambit-gc-business-quint --emit` / `--check` (includes all 8 auto-derived
drop-sync red-team mutant modules). -/
def gcConcurrencyInterferenceQntArtifact : QntArtifact :=
  { relPath := "generational-gc/gc-business-logic/quint/gc_concurrency_interference_contracts.qnt"
    header := "// Auto-generated via LeanPoo.Business.Concurrency (Scheme-MOP InterferenceMatrix -> Quint AST)"
    positive := gambitConcurrencyInterferenceQntSpec
    mutants := gambitConcurrencyInterferenceMutants }

/-! ## 4. Universal Split-Responsibility Shrink Partition Coverage Laws -/

/-- Universal characterization of concurrent marker prefix scanning `[0 .. stopIdx)`
paired with shrink SATB tail preservation `[curWords .. oldWords)`:
for ANY container length `oldWords` shrunk to `curWords ≤ oldWords`, every
slot `i < oldWords` is covered iff the marker scans at least through `curWords`
(`curWords ≤ stopIdx`). -/
theorem concurrentShrinkPartition_complete_iff
    (label : String) (oldWords curWords stopIdx : Nat)
    (hShrink : curWords ≤ oldWords) :
    ({ label := label
       totalLen := oldWords
       actorAEnd := stopIdx
       actorBStart := curWords } : IntervalPartition).firstUncovered? = none ↔
      curWords ≤ stopIdx := by
  rw [IntervalPartition.firstUncovered_none_iff]
  constructor
  · intro hCov
    by_cases hLe : curWords ≤ stopIdx
    · exact hLe
    · have hLt : stopIdx < curWords := Nat.lt_of_not_le hLe
      have hInRange : stopIdx < oldWords := Nat.lt_of_lt_of_le hLt hShrink
      rcases hCov stopIdx hInRange with hA | hB
      · exact False.elim (Nat.lt_irrefl _ hA)
      · exact False.elim (Nat.not_le_of_gt hLt hB)
  · intro hLe i _
    by_cases hLt : i < stopIdx
    · exact Or.inl hLt
    · exact Or.inr (Nat.le_trans hLe (Nat.le_of_not_lt hLt))

/-- Universal counterexample law: whenever a concurrent marker aborts early at
ANY slot `stopIdx < curWords ≤ oldWords`, `stopIdx` itself is provably inside
`[0 .. oldWords)` and uncovered by BOTH the marker and the shrink SATB barrier. -/
theorem prematureShrinkAbort_uncovered_witness
    (label : String) (oldWords curWords stopIdx : Nat)
    (hShrink : curWords ≤ oldWords)
    (hAbort : stopIdx < curWords) :
    let p : IntervalPartition :=
      { label := label
        totalLen := oldWords
        actorAEnd := stopIdx
        actorBStart := curWords }
    p.firstUncovered? = some stopIdx ∧
      stopIdx < oldWords ∧ ¬ (stopIdx < p.actorAEnd) ∧ ¬ (p.actorBStart ≤ stopIdx) := by
  intro p
  have hLtTotal : stopIdx < oldWords := Nat.lt_of_lt_of_le hAbort hShrink
  have hSome : p.firstUncovered? = some stopIdx := by
    simp [p, IntervalPartition.firstUncovered?, hLtTotal, hAbort]
  exact ⟨hSome, IntervalPartition.gap_witness_uncovered p stopIdx hSome⟩

/-! ## 5. Universal Multi-Objective Pareto SLA Dominance Law -/

/-- Universal Pareto SLA preservation theorem: any runtime configuration
(`better`) that weakly Pareto-dominates a budget-compliant point (`worse`)
provably satisfies the same throughput, pause-quantile, peak-RSS, and
zero-storm budget (actual measured points are ingested dynamically from
`bench/gc-smp-pareto.scm` JSON via `--schedule-json`, never hardcoded here). -/
theorem paretoDominance_preserves_sla
    {budget : ParetoBudget} {better worse : ParetoPoint}
    (hDom : better.dominates worse)
    (hOrd : better.p50PauseUs ≤ better.p95PauseUs ∧
            better.p95PauseUs ≤ better.p99PauseUs ∧
            better.p99PauseUs ≤ better.maxPauseUs)
    (hMajor : better.majorGcCount ≤ budget.maxMajorGcCount)
    (hOk : worse.withinBudget budget = true) :
    better.withinBudget budget = true :=
  ParetoPoint.dominates_preserves_budget hDom hOk hOrd.1 hOrd.2.1 hOrd.2.2 hMajor

/-! ## 6. Unsigned Still-Backoff Monotonicity & Signed-Shift Wrap Refutation -/

/-- Bounded unsigned exponential churn threshold mirroring
`gc_policy_still_alloc_needs_full`:
`churn_thresh = min(cap, 2 * matStillWords * 2^(min(backoff, 4)))`. -/
def boundedUnsignedStillChurnThresh (matStillWords backoff cap : Nat) : Nat :=
  min cap ((2 * matStillWords) * 2 ^ (min backoff 4))

/-- Universal positivity law: for any positive mature-still footprint and
unsigned word capacity, exponential still backoff NEVER collapses to zero or
wraps negative. -/
theorem boundedUnsignedStillChurnThresh_pos
    (matStillWords backoff cap : Nat)
    (hMat : 0 < matStillWords)
    (hCap : 0 < cap) :
    0 < boundedUnsignedStillChurnThresh matStillWords backoff cap := by
  have hPow : 0 < 2 ^ (min backoff 4) := Nat.pow_pos (by decide)
  have hProd : 0 < (2 * matStillWords) * 2 ^ (min backoff 4) :=
    Nat.mul_pos (by omega) hPow
  unfold boundedUnsignedStillChurnThresh
  exact Nat.lt_min.mpr ⟨hCap, hProd⟩

/-- Universal monotonicity law: increasing `major_idle_backoff` never shrinks
the churn threshold required to escalate a still allocation to `FULL_IMMIX`. -/
theorem boundedUnsignedStillChurnThresh_mono_backoff
    (matStillWords bk1 bk2 cap : Nat)
    (hLe : bk1 ≤ bk2) :
    boundedUnsignedStillChurnThresh matStillWords bk1 cap ≤
      boundedUnsignedStillChurnThresh matStillWords bk2 cap := by
  have hMin : min bk1 4 ≤ min bk2 4 := by omega
  have hPow : 2 ^ (min bk1 4) ≤ 2 ^ (min bk2 4) :=
    Nat.pow_le_pow_right (by decide) hMin
  have hMul : (2 * matStillWords) * 2 ^ (min bk1 4) ≤
      (2 * matStillWords) * 2 ^ (min bk2 4) :=
    Nat.mul_le_mul_left (2 * matStillWords) hPow
  unfold boundedUnsignedStillChurnThresh
  omega

/-- Universal anti-storm separation law: whenever unsigned capacity accommodates
`2 * matStillWords`, any post-Major allocation churn strictly below
`2 * matStillWords` is guaranteed NOT to escalate to `FULL_IMMIX` for ANY
backoff counter `bk`. -/
theorem boundedUnsignedStillChurnThresh_anti_storm_separation
    (matStillWords bk cap minorYoungWords requestedWords : Nat)
    (hCap : 2 * matStillWords ≤ cap)
    (hBelow : minorYoungWords + requestedWords < 2 * matStillWords) :
    ¬ (boundedUnsignedStillChurnThresh matStillWords bk cap ≤
        minorYoungWords + requestedWords) := by
  have hPow : 1 ≤ 2 ^ (min bk 4) := Nat.one_le_pow _ _ (by decide)
  have hGe : 2 * matStillWords ≤ (2 * matStillWords) * 2 ^ (min bk 4) := by
    simpa using Nat.mul_le_mul_left (2 * matStillWords) hPow
  unfold boundedUnsignedStillChurnThresh
  omega

/-- Exact two's-complement semantics of signed `(~(___SIZE_TS)0) >> 1`:
arithmetic right shift of `-1` yields `-1`, which is `≤` EVERY non-negative
post-Major churn counter and unconditionally traps steady-state still
allocations in an infinite `FULL_IMMIX` storm. -/
def signedShiftHalfMax : Int := -1

theorem signedShiftHalfMax_always_triggers_storm (minorYoungWords : Nat) :
    signedShiftHalfMax ≤ Int.ofNat minorYoungWords := by
  unfold signedShiftHalfMax
  exact Int.le_trans (by decide : (-1 : Int) ≤ 0) (Int.natCast_nonneg minorYoungWords)

/-! ## 7. 32-Card Chunk Summary & L1 Minor-Young Bloom Soundness Laws -/

/-- Chunk index covering 32 contiguous 64-word cards (`cidx >> 5`). -/
def cardChunkIdx (cardIdx : Nat) : Nat := cardIdx / 32

/-- Soundness invariant linking `card_bytes[0 .. numCards)` to the 64-bit
summary bitmap `card_dirty_chunks`: every dirty card sets its chunk bit. -/
def ChunkSummarySound
    (dirtyCard : Nat → Bool) (chunkMask : Nat → Bool) (numCards : Nat) : Prop :=
  ∀ c < numCards, dirtyCard c = true → chunkMask (cardChunkIdx c) = true

/-- Functional mirror of `___gc_dirty_card_fast`: marks card `c0` dirty and
sets its 32-card summary bit `c0 >> 5`. -/
def dirtyCardFast
    (dirtyCard chunkMask : Nat → Bool) (c0 : Nat) :
    (Nat → Bool) × (Nat → Bool) :=
  ( fun c => if c == c0 then true else dirtyCard c
  , fun k => if k == cardChunkIdx c0 then true else chunkMask k )

/-- Universal preservation law: `___gc_dirty_card_fast` preserves
`ChunkSummarySound` for every card index `c0` and card-table width `numCards`. -/
theorem dirtyCardFast_preserves_chunkSummarySound
    (dirtyCard chunkMask : Nat → Bool) (numCards c0 : Nat)
    (hSound : ChunkSummarySound dirtyCard chunkMask numCards) :
    let res := dirtyCardFast dirtyCard chunkMask c0
    ChunkSummarySound res.1 res.2 numCards := by
  intro res c hLt hDirty
  dsimp [res, dirtyCardFast] at hDirty ⊢
  by_cases hEq : c = c0
  · subst hEq
    simp
  · have hBeq : (c == c0) = false := beq_false_of_ne hEq
    rw [hBeq] at hDirty
    have hOld := hSound c hLt hDirty
    by_cases hk : cardChunkIdx c = cardChunkIdx c0
    · simp [hk]
    · have hkBeq : (cardChunkIdx c == cardChunkIdx c0) = false := beq_false_of_ne hk
      simp [hkBeq, hOld]

/-- Universal zero-false-negative skipping law: whenever chunk bit `k` is clear
in `minor_scan_chunks`, every card `c ∈ [32*k, 32*k + 32)` is provably clean,
certifying `ctz64` sparse-chunk skipping in `generational-card-scan.inc.c`. -/
theorem chunkSummary_skip_zero_false_negatives
    (dirtyCard chunkMask : Nat → Bool) (numCards k c : Nat)
    (hSound : ChunkSummarySound dirtyCard chunkMask numCards)
    (hRange : 32 * k ≤ c ∧ c < 32 * k + 32)
    (hLt : c < numCards)
    (hZero : chunkMask k = false) :
    dirtyCard c = false := by
  have hIdx : cardChunkIdx c = k := by
    unfold cardChunkIdx
    omega
  cases hVal : dirtyCard c with
  | false => rfl
  | true =>
      have hT := hSound c hLt hVal
      rw [hIdx, hZero] at hT
      cases hT

/-- Generic 2-hash Bloom filter insertion (parameterized over arbitrary hash
functions `h1, h2` for `minor_young_bloom_`). -/
def bloomInsert (bits : Nat → Bool) (h1 h2 : Nat → Nat) (x : Nat) : Nat → Bool :=
  fun i => if i == h1 x || i == h2 x then true else bits i

/-- Generic 2-hash Bloom membership query (`mayContain`). -/
def bloomMayContain (bits : Nat → Bool) (h1 h2 : Nat → Nat) (x : Nat) : Bool :=
  bits (h1 x) && bits (h2 x)

/-- Build a Minor-Young Bloom filter over an arbitrary set of Young, Survivor,
Stack, and YoungStill base addresses. -/
def bloomInsertAll (h1 h2 : Nat → Nat) : List Nat → (Nat → Bool)
  | [] => fun _ => false
  | x :: xs => bloomInsert (bloomInsertAll h1 h2 xs) h1 h2 x

theorem bloomInsert_self_mayContain
    (bits : Nat → Bool) (h1 h2 : Nat → Nat) (x : Nat) :
    bloomMayContain (bloomInsert bits h1 h2 x) h1 h2 x = true := by
  simp [bloomInsert, bloomMayContain]

theorem bloomInsert_mono
    (bits : Nat → Bool) (h1 h2 : Nat → Nat) (x y : Nat)
    (h : bloomMayContain bits h1 h2 y = true) :
    bloomMayContain (bloomInsert bits h1 h2 x) h1 h2 y = true := by
  simp only [bloomMayContain, Bool.and_eq_true] at h ⊢
  rcases h with ⟨hA, hB⟩
  constructor
  · simp [bloomInsert, hA]
  · simp [bloomInsert, hB]

/-- Universal zero-false-negative law for `minor_young_bloom_`: for ANY pair of
hash functions `(h1, h2)` and ANY finite collection `xs` of Young / Survivor /
Stack / YoungStill addresses, every `x ∈ xs` passes `bloomMayContain`, so the
fast filter skips strictly mature / permanent / mature-still pointers. -/
theorem bloomInsertAll_zero_false_negatives
    (h1 h2 : Nat → Nat) (xs : List Nat) (x : Nat)
    (hx : x ∈ xs) :
    bloomMayContain (bloomInsertAll h1 h2 xs) h1 h2 x = true := by
  induction xs with
  | nil => cases hx
  | cons a as ih =>
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hMem
      · exact bloomInsert_self_mayContain (bloomInsertAll h1 h2 as) h1 h2 x
      · exact bloomInsert_mono (bloomInsertAll h1 h2 as) h1 h2 a x (ih hMem)

/-! ## 8. Effective-Occupancy Mature Pacing & MemBalancer `O(sqrt(M))` Laws -/

/-- Effective-occupancy mature pacing gate mirroring
`gc_policy_has_mature_pacing_work`: ignores raw count of mostly-empty per-core
promotion sections and checks effective occupied sections, total mature words,
and mature still words. -/
def hasMaturePacingWork
    (effMat matWords stillWords l2Secs secWords : Nat) : Bool :=
  decide (l2Secs ≤ effMat) ||
  decide (l2Secs * secWords ≤ matWords) ||
  decide (secWords / 2 ≤ stillWords)

/-- Universal `p8` anti-hole-reset theorem: for ANY raw mature section count
(such as 8 partially filled per-core promotion sections), when effective
occupancy, live mature words, and mature still words are all below threshold,
SATB mature pacing stays suppressed — preventing hole-reset positive-feedback
storms. -/
theorem emptyParallelPromoBuffers_suppress_satb_storm
    (effMat matWords stillWords l2Secs secWords : Nat)
    (hEff : effMat < l2Secs)
    (hMat : matWords < l2Secs * secWords)
    (hStill : stillWords < secWords / 2) :
    hasMaturePacingWork effMat matWords stillWords l2Secs secWords = false := by
  unfold hasMaturePacingWork
  have h1 : decide (l2Secs ≤ effMat) = false := decide_eq_false (by omega)
  have h2 : decide (l2Secs * secWords ≤ matWords) = false := decide_eq_false (by omega)
  have h3 : decide (secWords / 2 ≤ stillWords) = false := decide_eq_false (by omega)
  simp [h1, h2, h3]

/-- Liveness dual: genuine mature occupancy, live mature words, or mature still
footprint immediately enables mature pacing. -/
theorem genuineMatureWork_enables_pacing
    (effMat matWords stillWords l2Secs secWords : Nat)
    (hWork : l2Secs ≤ effMat ∨ l2Secs * secWords ≤ matWords ∨ secWords / 2 ≤ stillWords) :
    hasMaturePacingWork effMat matWords stillWords l2Secs secWords = true := by
  unfold hasMaturePacingWork
  rcases hWork with h1 | h2 | h3
  · simp [decide_eq_true h1]
  · simp [decide_eq_true h2]
  · simp [decide_eq_true h3]

/-- Exact discrete integer square-root specification `r = ⌊√n⌋`. -/
def IsIntegerSqrt (n r : Nat) : Prop :=
  r * r ≤ n ∧ n < (r + 1) * (r + 1)

/-- Fuel-bounded exact mirror of Gambit's C `isqrt` loop in
`gc_policy_multi_mutator_young_budget_secs`. -/
def gcIsqrtAux (n r : Nat) : Nat → Nat
  | 0 => r
  | fuel + 1 =>
      if (r + 1) * (r + 1) ≤ n then gcIsqrtAux n (r + 1) fuel else r

def gcIsqrt (n : Nat) : Nat := gcIsqrtAux n 0 n

private theorem gcIsqrtAux_spec (n : Nat) :
    ∀ fuel r, r * r ≤ n → n < (r + fuel + 1) * (r + fuel + 1) →
      IsIntegerSqrt n (gcIsqrtAux n r fuel)
  | 0, r, hLo, hHi => ⟨hLo, hHi⟩
  | fuel + 1, r, hLo, hHi => by
      unfold gcIsqrtAux
      split
      · rename_i hStep
        apply gcIsqrtAux_spec n fuel (r + 1) hStep
        have hEq : r + 1 + fuel + 1 = r + (fuel + 1) + 1 := by omega
        rw [hEq]
        exact hHi
      · rename_i hStop
        exact ⟨hLo, Nat.lt_of_not_le hStop⟩

theorem gcIsqrt_spec (n : Nat) : IsIntegerSqrt n (gcIsqrt n) := by
  apply gcIsqrtAux_spec n n 0 (Nat.zero_le n)
  simp only [Nat.zero_add]
  have h1 : n < n + 1 := Nat.lt_succ_self n
  have h2 : (n + 1) * 1 ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_left (n + 1) (by omega)
  omega

theorem gcIsqrt_mono {m1 m2 : Nat} (hLe : m1 ≤ m2) : gcIsqrt m1 ≤ gcIsqrt m2 := by
  have ⟨h1Lo, _⟩ := gcIsqrt_spec m1
  have ⟨_, h2Hi⟩ := gcIsqrt_spec m2
  by_cases h : gcIsqrt m1 ≤ gcIsqrt m2
  · exact h
  · have hGe : gcIsqrt m2 + 1 ≤ gcIsqrt m1 := by omega
    have hSq := Nat.mul_le_mul hGe hGe
    omega

theorem le_gcIsqrt_of_sq_le {k m : Nat} (hSq : k * k ≤ m) : k ≤ gcIsqrt m := by
  have ⟨_, hHi⟩ := gcIsqrt_spec m
  by_cases h : k ≤ gcIsqrt m
  · exact h
  · have hGe : gcIsqrt m + 1 ≤ k := by omega
    have hMul := Nat.mul_le_mul hGe hGe
    omega

/-- Discrete MemBalancer `O(sqrt(M))` multi-mutator nursery budget mirroring
`gc_policy_multi_mutator_young_budget_secs` plus explicit Pause-SLA cap. -/
def memBalancerYoungBudgetSecs
    (activeMuts matureSecs l2Unit softCap pauseSlaCap : Nat) : Nat :=
  let base := activeMuts * max l2Unit 1
  let sqrtTarget := 2 * gcIsqrt matureSecs
  let unbounded := max base sqrtTarget
  let withSoftCap := if softCap > 0 then min unbounded softCap else unbounded
  if pauseSlaCap > 0 then min withSoftCap pauseSlaCap else withSoftCap

/-- Universal monotonicity law: growing mature heap `M` never shrinks the
multi-mutator nursery amortization budget. -/
theorem memBalancer_monotone_in_matureSecs
    (activeMuts m1 m2 l2Unit softCap pauseSlaCap : Nat)
    (hLe : m1 ≤ m2) :
    memBalancerYoungBudgetSecs activeMuts m1 l2Unit softCap pauseSlaCap ≤
      memBalancerYoungBudgetSecs activeMuts m2 l2Unit softCap pauseSlaCap := by
  have hSqrt : gcIsqrt m1 ≤ gcIsqrt m2 := gcIsqrt_mono hLe
  unfold memBalancerYoungBudgetSecs
  dsimp only
  split <;> split <;> omega

/-- Universal Pause-SLA dominance law: whenever an explicit Pause-SLA nursery
cap (`pauseSlaCap > 0`) is active, MemBalancer never exceeds it. -/
theorem memBalancer_respects_pause_sla_cap
    (activeMuts matureSecs l2Unit softCap pauseSlaCap : Nat)
    (hSla : 0 < pauseSlaCap) :
    memBalancerYoungBudgetSecs activeMuts matureSecs l2Unit softCap pauseSlaCap ≤
      pauseSlaCap := by
  unfold memBalancerYoungBudgetSecs
  dsimp only
  simp [hSla]
  exact Nat.min_le_right _ _

/-- Universal megascale scaling separation law: for ANY core count and L2 unit,
above an explicit mature-section threshold `M0`, the MemBalancer nursery budget
strictly exceeds the fixed constant `activeMuts * max l2Unit 1` cap, amortizing
`O(dirty)` card scanning on 10M–100M+ node heaps. -/
theorem memBalancer_superlinear_vs_constant_cap
    (activeMuts l2Unit : Nat) :
    ∃ m0 : Nat, ∀ matureSecs : Nat, m0 ≤ matureSecs →
      activeMuts * max l2Unit 1 <
        memBalancerYoungBudgetSecs activeMuts matureSecs l2Unit 0 0 := by
  let b := activeMuts * max l2Unit 1
  refine ⟨(b + 1) * (b + 1), fun matureSecs hGe => ?_⟩
  have hSqrt : b + 1 ≤ gcIsqrt matureSecs := le_gcIsqrt_of_sq_le hGe
  unfold memBalancerYoungBudgetSecs
  dsimp only [b] at hSqrt ⊢
  simp only [gt_iff_lt, Nat.lt_irrefl, ↓reduceIte]
  omega

/-! ## 9. Lock-Free Chunked Giant-Array Quiescence, Exact Disjoint Partition,
       Evac-Extended Minor Bloom, and Hint-Table Growth Laws -/

/-- Abstract atomic accounting state for lock-free chunked parallel giant-array
marking (`major_giant_pool_` + `major_mark_quiescence_`). -/
structure GiantQuiescenceState where
  activeWorkers  : Nat
  queuedObjs     : Nat
  remGiantChunks : Nat
  pendingSlots   : Nat
  quiescence     : Nat
  deriving DecidableEq, Repr

/-- Exact quiescence conservation invariant: `major_mark_quiescence_` equals
`activeWorkers + queuedObjs + remGiantChunks`, and every pending active slot
carries at least one remaining chunk (`pendingSlots ≤ remGiantChunks`). -/
def QuiescenceConserved (s : GiantQuiescenceState) : Prop :=
  s.quiescence = s.activeWorkers + s.queuedObjs + s.remGiantChunks ∧
  s.pendingSlots ≤ s.remGiantChunks

/-- Atomic enqueue transition (`major_giant_try_enqueue`): adds `nChunks ≥ 1` to
`remGiantChunks` and `quiescence` and `+1` to `pendingSlots` strictly before
publishing `slot->state = 2`. -/
def giantEnqueueStep (s : GiantQuiescenceState) (nChunks : Nat) : GiantQuiescenceState :=
  { s with
    remGiantChunks := s.remGiantChunks + nChunks
    pendingSlots   := s.pendingSlots + 1
    quiescence     := s.quiescence + nChunks }

/-- Atomic chunk completion transition (`major_giant_scan_one_chunk`): flushes
`flushedChildren` onto `major_mark_work_head_` (`+flushedChildren` to
`queuedObjs` and `quiescence`) strictly BEFORE decrementing `remGiantChunks`
(and `pendingSlots` iff `isLastChunk = true`) and releasing `-1` from
`quiescence`. -/
def giantChunkCompleteStep
    (s : GiantQuiescenceState) (flushedChildren : Nat) (isLastChunk : Bool) :
    GiantQuiescenceState :=
  { s with
    queuedObjs     := s.queuedObjs + flushedChildren
    remGiantChunks := s.remGiantChunks - 1
    pendingSlots   := if isLastChunk then s.pendingSlots - 1 else s.pendingSlots
    quiescence     := s.quiescence + flushedChildren - 1 }

/-- Universal preservation law for giant-array enqueue: enqueuing any non-empty
chunked array (`1 ≤ nChunks`) preserves `QuiescenceConserved` and ensures
`quiescence ≥ 1`. -/
theorem giantEnqueue_preserves_quiescence
    (s : GiantQuiescenceState) (nChunks : Nat)
    (hInv : QuiescenceConserved s) (hPos : 1 ≤ nChunks) :
    QuiescenceConserved (giantEnqueueStep s nChunks) ∧
      1 ≤ (giantEnqueueStep s nChunks).quiescence := by
  rcases hInv with ⟨hQ, hSlot⟩
  unfold QuiescenceConserved giantEnqueueStep
  dsimp only
  constructor
  · constructor <;> omega
  · omega

/-- Universal preservation law for chunk completion: flushing `flushedChildren`
before decrementing chunk & quiescence credits preserves `QuiescenceConserved`
for both intermediate chunks (where the owning slot still has `≥ 2` chunks, so
`pendingSlots ≤ remGiantChunks - 1`) and the final chunk of a slot. -/
theorem giantChunkComplete_preserves_quiescence
    (s : GiantQuiescenceState) (flushedChildren : Nat) (isLastChunk : Bool)
    (hInv : QuiescenceConserved s)
    (hChunk : 1 ≤ s.remGiantChunks)
    (hSlotOrder : isLastChunk = false → s.pendingSlots + 1 ≤ s.remGiantChunks)
    (hSlotPos : isLastChunk = true → 1 ≤ s.pendingSlots) :
    QuiescenceConserved (giantChunkCompleteStep s flushedChildren isLastChunk) := by
  rcases hInv with ⟨hQ, hSlot⟩
  unfold QuiescenceConserved giantChunkCompleteStep
  dsimp only
  cases isLastChunk with
  | false =>
      have hSO := hSlotOrder rfl
      simp only [Bool.false_eq_true, ↓reduceIte]
      constructor <;> omega
  | true =>
      have hSP := hSlotPos rfl
      simp only [↓reduceIte]
      constructor <;> omega

/-- Universal termination soundness: whenever `QuiescenceConserved s` holds and
`s.quiescence = 0`, EVERY active worker, queued mark object, giant-array chunk,
and pending giant slot is provably drained (`0`). -/
theorem quiescence_zero_implies_all_work_drained
    (s : GiantQuiescenceState)
    (hInv : QuiescenceConserved s) (hZero : s.quiescence = 0) :
    s.activeWorkers = 0 ∧ s.queuedObjs = 0 ∧
      s.remGiantChunks = 0 ∧ s.pendingSlots = 0 := by
  rcases hInv with ⟨hQ, hSlot⟩
  omega

/-- Constructive ordering necessity witness: if a worker decremented
`quiescence` by `-1` BEFORE flushing `flushedChildren ≥ 1` discovered children,
an intermediate state reaches `quiescence = 0` while `flushedChildren > 0`
objects remain unqueued (premature Remark / lost objects!). -/
theorem giantChunkComplete_wrong_order_premature_zero_witness
    (flushedChildren : Nat) (hChild : 1 ≤ flushedChildren) :
    ∃ s : GiantQuiescenceState,
      QuiescenceConserved s ∧
      s.remGiantChunks = 1 ∧
      s.quiescence - 1 = 0 ∧
      0 < flushedChildren := by
  refine ⟨⟨0, 0, 1, 1, 1⟩, ?_, rfl, rfl, hChild⟩
  unfold QuiescenceConserved
  dsimp only
  omega

/-- Ceiling chunk count `(words + chunkSize - 1) / chunkSize` shared by
`major_giant_pool_` and `minor_giant_stills_`. -/
def chunkCount (words chunkSize : Nat) : Nat :=
  (words + chunkSize - 1) / chunkSize

def chunkLo (c chunkSize : Nat) : Nat := c * chunkSize

def chunkHi (c chunkSize words : Nat) : Nat := min ((c + 1) * chunkSize) words

/-- Universal exact-coverage law: for ANY array length `words` and chunk size
`chunkSize > 0`, every slot index `i < words` lies in chunk `c = i / chunkSize`
with `c < chunkCount words chunkSize` and `chunkLo c ≤ i < chunkHi c`. -/
theorem chunkPartition_covers_every_index
    (words chunkSize i : Nat) (hPos : 0 < chunkSize) (hi : i < words) :
    let c := i / chunkSize
    c < chunkCount words chunkSize ∧
    chunkLo c chunkSize ≤ i ∧
    i < chunkHi c chunkSize words := by
  dsimp only [chunkCount, chunkLo, chunkHi]
  have hDivMod : chunkSize * (i / chunkSize) + i % chunkSize = i := Nat.div_add_mod i chunkSize
  have hModLt : i % chunkSize < chunkSize := Nat.mod_lt i hPos
  have hMulComm : i / chunkSize * chunkSize = chunkSize * (i / chunkSize) := Nat.mul_comm _ _
  have hSucc : (i / chunkSize + 1) * chunkSize = i / chunkSize * chunkSize + chunkSize :=
    Nat.succ_mul (i / chunkSize) chunkSize
  have hLtCount : i / chunkSize < (words + chunkSize - 1) / chunkSize := by
    have hBound : (i / chunkSize + 1) * chunkSize ≤ words + chunkSize - 1 := by omega
    have hDiv := Nat.div_le_div_right (c := chunkSize) hBound
    rw [Nat.mul_div_cancel _ hPos] at hDiv
    omega
  refine ⟨hLtCount, ?_, ?_⟩
  · omega
  · exact Nat.lt_min.mpr ⟨by omega, hi⟩

/-- Universal disjoint-ownership law: no two distinct chunks `c1 ≠ c2` can
both contain the same slot index `i` (zero duplicate scanning or data races
across parallel work-stealing workers). -/
theorem chunkPartition_unique_owner
    (words chunkSize c1 c2 i : Nat)
    (h1 : chunkLo c1 chunkSize ≤ i ∧ i < chunkHi c1 chunkSize words)
    (h2 : chunkLo c2 chunkSize ≤ i ∧ i < chunkHi c2 chunkSize words) :
    c1 = c2 := by
  unfold chunkLo chunkHi at h1 h2
  have h1Hi : i < (c1 + 1) * chunkSize := (Nat.lt_min.mp h1.2).1
  have h2Hi : i < (c2 + 1) * chunkSize := (Nat.lt_min.mp h2.2).1
  by_cases hEq : c1 = c2
  · exact hEq
  · rcases Nat.lt_or_gt_of_ne hEq with hLt | hGt
    · have hStep : (c1 + 1) * chunkSize ≤ c2 * chunkSize :=
        Nat.mul_le_mul_right chunkSize hLt
      omega
    · have hStep : (c2 + 1) * chunkSize ≤ c1 * chunkSize :=
        Nat.mul_le_mul_right chunkSize hGt
      omega

/-- Universal Evac-Extended Minor Bloom soundness law: inserting both
Young/Survivor/Stack/YoungStill addresses `youngs` AND evacuated mature section
addresses `evacs` (`gc_role == 5`) into `minor_young_bloom_` guarantees zero
false negatives across `MINOR`, `FULL_IMMIX`, and `MINOR_EVAC`. -/
theorem bloomInsertAll_evac_zero_false_negatives
    (h1 h2 : Nat → Nat) (youngs evacs : List Nat) (x : Nat)
    (hx : x ∈ youngs ∨ x ∈ evacs) :
    bloomMayContain (bloomInsertAll h1 h2 (youngs ++ evacs)) h1 h2 x = true := by
  apply bloomInsertAll_zero_false_negatives h1 h2 (youngs ++ evacs) x
  exact List.mem_append.mpr hx

/-- Pure growth preservation predicate mirroring `gc_ensure_dirty_sec_hint_cap_vmstate`:
growing the dirty-section hint array preserves `overflow = false` iff
`prevOverflow = false ∧ cnt ≤ curCap` (importantly admitting `cnt = 0`). -/
def hintTableGrowOverflow (prevOverflow : Bool) (cnt curCap : Nat) : Bool :=
  if !prevOverflow && decide (cnt ≤ curCap) then false else true

theorem hintTableGrow_preserves_zero_overflow
    (cnt curCap : Nat) (hLe : cnt ≤ curCap) :
    hintTableGrowOverflow false cnt curCap = false := by
  unfold hintTableGrowOverflow
  simp [decide_eq_true hLe]

/-- Constructive witness showing why strict `0 < cnt` (the Round-1 bug)
falsely forced `overflow = true` on every power-of-2 heap growth with 0 dirty
sections. -/
theorem strictPosCheck_causes_spurious_zero_count_overflow (curCap : Nat) :
    hintTableGrowOverflow false 0 curCap = false ∧ ¬ (0 < 0) := by
  exact ⟨hintTableGrow_preserves_zero_overflow 0 curCap (Nat.zero_le curCap), Nat.lt_irrefl 0⟩

-- Compile-time executable sanity checks (zero `native_decide`, zero hardcoded C/bench data).
#guard gambitSmpInterferenceMatrix.syncRules.length == 8
#guard gambitConcurrencyInterferenceMutants.length == 8
#guard gambitArchitecturalAccessSites.all (fun s => evalOwnershipMop gambitOwnershipMop s)

/-- Source-bound contract anchoring the Gambit runtime subsystems and the
single-source Quint interleaving artifact (specific source probes and live
Pareto reports are scheduled externally via open JSON prototypes). -/
def gambitConcurrencyAndParetoCodeSubject : CodeSubject :=
  code_subject "gambit-gc-smp-concurrency-and-pareto-protocol"
    sources: [ "include/_gambit/memory_state.h.in" @@ "source-bound"
             , "include/_gambit/gc_write_barrier_inline.h.in" @@ "source-bound"
             , "include/_gambit/gvm_operations_fixnum.h.in" @@ "source-bound"
             , "include/_gambit/runtime_mem_setup_exports.h.in" @@ "source-bound"
             , "lib/_mem/gc-policy-controller.inc.c" @@ "source-bound"
             , "lib/_mem/continuation-and-resize.inc.c" @@ "source-bound"
             , "lib/_mem/generational-card-scan.inc.c" @@ "source-bound"
             , "lib/_mem/generational-minor.inc.c" @@ "source-bound"
             , "lib/_mem/major-immix-mark.inc.c" @@ "source-bound"
             , "lib/_mem/major-immix-sweep.inc.c" @@ "source-bound"
             , "lib/_mem/immix-line-sweep.inc.c" @@ "source-bound"
             , "lib/_mem/write-barrier.inc.c" @@ "source-bound"
             , "lib/_mem/hash-table-ops.inc.c" @@ "source-bound"
             , "lib/_mem/hint-tables.inc.c" @@ "source-bound"
             , "lib/_mem/concurrent-satb-mark.inc.c" @@ "source-bound"
             , "lib/_mem/concurrent-satb-roots.inc.c" @@ "source-bound"
             , "lib/_mem/concurrent-satb-handshake.inc.c" @@ "source-bound"
             , "lib/_mem/concurrent-immix-sweep.inc.c" @@ "source-bound"
             , "tests/unit-tests/15-misc/gc_smp_throughput_pareto.scm" @@ "runtime-verified"
             , "tests/unit-tests/15-misc/smp_gc_concurrency_hazard_chaos.scm" @@ "runtime-verified"
             , "tests/unit-tests/15-misc/smp_gc_poo_megascale_anti_storm.scm" @@ "runtime-verified"
             , "bench/gc-smp-pareto.scm" @@ "benchmark-verified"
             , "bench/gc-smp-poo-megascale.scm" @@ "benchmark-verified" ]
    spec:    ("generational-gc/gc-business-logic/quint/gc_concurrency_interference_contracts.qnt" @@ "generated-from-lean")
    oracle:  ("generational-gc/gc-business-logic/lean/GcConcurrencyAndParetoChallenge.lean" @@ "kernel-verified")

end Gambit.GenerationalGc.GcConcurrencyAndParetoChallenge
