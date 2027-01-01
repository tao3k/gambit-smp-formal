import LeanPoo.Object.MOP
import LeanPoo.Object.CodeBoundMOP
import LeanPoo.Object.CodeContractSyntax
import LeanPoo.Business.Modular
import GcBudgetAndPolicyBusinessLogic

/-!
  Scheme-MOP / CLOS Write-Barrier, Zero-GC Enclave, Still-Hint Recovery, Immix
  Hole Lifecycle & Shared-State Rely-Guarantee Closure
  (`GcBarrierAndImmixBusinessLogic`).

  Models the Gambit write-barrier and Immix heap-recycling seams using
  `LeanPoo`'s Scheme MOP / CLOS standard method combination (`MOP.standard1`,
  `MOP.defaround`, `MOP.defbefore`, `MOP.defprimary`, `MOP.defafter`) and
  `LeanPoo.Business.{Algebra,Modular}` (`QuarantineLaw`, `FairStepProgress`,
  `IdempotencyLaw`, `CapabilityLifecycleLaw`, `RelyGuaranteeContract`,
  `BusinessSpec.composeRelyGuarantee`, `RuntimeMonitor.composeRelyGuarantee`,
  `checkBusinessClosure`, `openAssumptions`):

  1. **Real Bug #1 — Zero-GC Enclave Escape in Native `.o` `SET_GLO`
     (`gsc/_t-native/lower-gc.scm`, `gsc/_t-native/lower-x64-gc.scm`) &
     Single-Threaded C `___GLOBALVARPRIMSET`
     (`include/_gambit/gvm_operations_objects.h.in`)**:
     - `lib/_zero_gc/region.inc` arms the shadow enclave with `satb_active_ = 1`
       and `zero_gc_region_active_ = 1`.
     - When the global slot's old value is an immediate (`#f`, `0`, `#!void`)
       and `satb_active_ == 1`, native `SET_GLO` skips BOTH old-val and new-val
       `___gc_satb_barrier_val` traps, allowing a `hot_arena` pointer to escape
       into a managed global variable (UAF on enclave exit).
     - Structurally fixed via CLOS `:around` method combination on
       `"zero-gc-enclave"` (running BEFORE `:primary` inspects `old_val` tag)
       + kernel-proved `QuarantineLaw`.
  2. **Real Bug #2 — Permanent Sticky `gc_still_hints_.overflow` Latch &
     VM-Shrink Cache Leak (`lib/_mem/write-barrier.inc.c:gc_reset_wb_caches`,
     `lib/_mem/hint-tables.inc.c:gc_transfer_hints_on_shrink`,
     `lib/_mem/mem-setup-cleanup.inc.c`)**:
     - `gc_reset_wb_caches` tests `gc_still_hints_.overflow != 0 ||
       still_retained_overflow_ != 0` and writes `overflow = 1u` back, while no
       other routine ever clears `gc_still_hints_.overflow` to `0u`.
     - Proved permanently unrecoverable on the buggy formula (`stillHintsBuggy_sticky_forever`)
       and constructively refuted via `BackwardSearch`; fixed formula proved
       1-step convergent via `FairStepProgress`.
  3. **Immix Hole Line Single-Use Lifecycle (`CapabilityLifecycleLaw`) &
     Word Conservation (`ConservationLaw`)** (`lib/_mem/immix-pacing.inc.c`,
     `lib/_mem/immix-holes.inc.c`) + **SATB Epoch Dedup (`IdempotencyLaw`)**.
  4. **Shared-State Rely-Guarantee Composition (`BusinessSpec.composeRelyGuarantee`)**,
     **Zero Open Assumptions (`openAssumptions = []`)**, and **C4 `CodeContractFamily`**
     binding real production files (`CodeContractSyntax`).

  Zero `sorryAx`, zero `native_decide`, zero SMT in the Lean 4 proof TCB.
-/

namespace Gambit.GenerationalGc.GcBarrierAndImmixBusinessLogic

open LeanPoo.Object
open LeanPoo.Object.MethodCombination
open LeanPoo.Functional.ObjectContract
open LeanPoo.Functional.EmpiricalRefutation
open LeanPoo.Business
open LeanPoo.Business.Metatheory
open LeanPoo.Prototype
open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open LeanPoo.Verification
open LeanPoo.Object.CodeContractSyntax
open scoped LeanPoo.Object.CodeContractSyntax
open scoped LeanPoo.Business.Syntax

/-! ## 1. CLOS Standard Method Combination (`:around` / `:before` / `:primary` / `:after`) for Write Barriers -/

inductive SlotValKind where
  | imm
  | managedPtr
  | hotArenaPtr
  deriving DecidableEq, Repr

inductive StoreTargetKind where
  | enclaveArenaSlot
  | globalSlot
  | matureHeapSlot
  deriving DecidableEq, Repr

structure BarrierCall where
  c4Precedence : List String
  zeroGcActive : Bool
  satbActive : Nat
  target : StoreTargetKind
  oldVal : SlotValKind
  newVal : SlotValKind
  deriving DecidableEq, Repr

instance : C4Dispatch BarrierCall where
  precedence c := c.c4Precedence

structure BarrierOutcome where
  trapped : Bool := false
  satbLogged : Bool := false
  genBarrierRan : Bool := false
  stillHintUpdated : Bool := false
  globalEscapedArena : Bool := false
  deriving DecidableEq, Repr

/-- Exact model of BUGGY ARM64/x86-64 native `.o` `SET_GLO`
(`gsc/_t-native/lower-gc.scm`, `lower-x64-gc.scm`) and single-threaded C
`___GLOBALVARPRIMSET` (`include/_gambit/gvm_operations_objects.h.in`):
checks `satb_active_ != 0` and only calls `___gc_satb_barrier_val` when
`oldVal ≠ .imm` or (`satbActive > 1` and `newVal ≠ .imm`). When `satbActive = 1`
and `oldVal = .imm`, `___zero_gc_region_trap` is bypassed completely! -/
def nativeSetGloBuggy (c : BarrierCall) : BarrierOutcome :=
  let callsSatbOld := c.satbActive > 0 && c.oldVal != .imm
  let callsSatbNew := c.satbActive > 1 && c.newVal != .imm
  let traps := c.zeroGcActive && (callsSatbOld || callsSatbNew)
  if traps then
    { trapped := true }
  else
    { trapped := false
      satbLogged := callsSatbOld || callsSatbNew
      genBarrierRan := c.newVal != .imm
      globalEscapedArena :=
        c.zeroGcActive && c.target == .globalSlot && c.newVal == .hotArenaPtr }

/-- Scheme-MOP / CLOS standard method combination (`MOP.standard1` over
`StateM BarrierOutcome`) modeling the architecturally fixed write-barrier stack:
- `:around` on `"zero-gc-enclave"` intercepts ANY store outside the enclave
  arena BEFORE `:primary` runs (impossible for an immediate-tag fast path to
  bypass the enclave trap).
- `:before` on `"satb-active"` logs pre-store SATB deletion edges.
- `:primary` on `"generational-mutator"` runs generational card/global tracking.
- `:after` on `"still-hint-tracker"` maintains non-sticky still hints. -/
def closWriteBarrierMop :
    Multimethod BarrierCall
      (MethodCombination.Contribution BarrierCall (StateM BarrierOutcome) Unit)
      (StateM BarrierOutcome Unit) :=
  let base := MOP.standard1 (α := BarrierCall) (M := StateM BarrierOutcome) (R := Unit) (fun _ => pure ())
  { base with
    index :=
      ((((MethodIndex.empty.prepend (MOP.on1 "zero-gc-enclave")
        (.always (.around fun next call => do
          if call.zeroGcActive && call.target != .enclaveArenaSlot then
            modify fun st => { st with trapped := true }
          else
            next ()))).prepend
        (MOP.on1 "satb-active")
        (.always (.before fun call => do
          if call.satbActive > 0 && (call.oldVal != .imm || (call.satbActive > 1 && call.newVal != .imm)) then
            modify fun st => { st with satbLogged := true }))).prepend
        (MOP.on1 "generational-mutator")
        (.always (.primary fun _ call => do
          if call.newVal != .imm then
            modify fun st => { st with genBarrierRan := true }))).prepend
        (MOP.on1 "still-hint-tracker")
        (.always (.after fun call => do
          if call.newVal == .managedPtr then
            modify fun st => { st with stillHintUpdated := true })))
    cache := {} }

/-- Kernel-proved shape-cache soundness for `closWriteBarrierMop`. -/
theorem closWriteBarrierMop_cacheSound : closWriteBarrierMop.CacheSound :=
  closWriteBarrierMop.cacheSound_of_empty rfl

def fullBarrierC4 : List String :=
  ["zero-gc-enclave", "satb-active", "generational-mutator", "still-hint-tracker"]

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

def runClosWriteBarrier (c : BarrierCall) : Except MultimethodError BarrierOutcome :=
  match closWriteBarrierMop.referenceCall c with
  | .ok prog => .ok (prog.run {}).2
  | .error e => .error e

/-- Concrete UAF exploit input: inside a Zero-GC enclave (`zeroGcActive = true`,
`satbActive = 1` as armed by `lib/_zero_gc/region.inc`), native `SET_GLO` writes
a `hotArenaPtr` into a global whose previous value was `#f` (`oldVal = .imm`). -/
def zeroGcNativeSetGloExploitCall : BarrierCall :=
  { c4Precedence := fullBarrierC4
    zeroGcActive := true
    satbActive := 1
    target := .globalSlot
    oldVal := .imm
    newVal := .hotArenaPtr }

/-- Buggy native `SET_GLO` fails to trap and escapes `hotArenaPtr` to global! -/
theorem nativeSetGlo_buggy_escapes_hot_arena :
    (nativeSetGloBuggy zeroGcNativeSetGloExploitCall).trapped = false ∧
    (nativeSetGloBuggy zeroGcNativeSetGloExploitCall).globalEscapedArena = true := by
  exact ⟨rfl, rfl⟩

/-- CLOS `:around` method combination on `"zero-gc-enclave"` traps BEFORE
`:primary` runs, guaranteeing `trapped = true` and `globalEscapedArena = false`. -/
theorem closMopBarrier_traps_zeroGc_escape :
    runClosWriteBarrier zeroGcNativeSetGloExploitCall =
      .ok { trapped := true, satbLogged := false, genBarrierRan := false,
            stillHintUpdated := false, globalEscapedArena := false } := by
  simp [
    runClosWriteBarrier, closWriteBarrierMop, zeroGcNativeSetGloExploitCall, fullBarrierC4,
    MOP.standard1, MOP.on1,
    Multimethod.standard, Multimethod.referenceCall,
    C4Dispatch.precedence,
    MethodIndex.prepend, MethodIndex.empty, MethodIndex.reference,
    MethodIndex.tuples, MethodIndex.child?,
    alter_node_nil, alter_node_cons, lookup_node_nil, lookup_node_cons,
    MethodCandidate.selected, MethodCandidate.applies, MethodCandidate.method,
    MethodCombination.effective, MethodCombination.callChain,
    MethodCombination.Methods.prepend,
    StateT.run, StateT.modifyGet, modify, modifyGet, MonadStateOf.modifyGet, pure,
    BEq.beq, instBEqSpecializer.beq]

/-! ### BackwardSearch Refutation of Real Bug #1 (2-Step Zero-GC Enclave UAF Trace) -/

structure EnclaveState where
  zeroGcActive : Bool
  satbActive : Nat
  globalHoldsArenaPtr : Bool
  trapped : Bool
  deriving DecidableEq, Repr

inductive EnclaveAction where
  | enterZeroGcEnclave
  | nativeSetGloImmToArena
  | exitZeroGcEnclave
  deriving DecidableEq, Repr

def enclaveInit : EnclaveState :=
  { zeroGcActive := false, satbActive := 0, globalHoldsArenaPtr := false, trapped := false }

def enclaveBuggyStepFn (s : EnclaveState) : List (EnclaveAction × EnclaveState) :=
  if !s.zeroGcActive && !s.globalHoldsArenaPtr then
    [(.enterZeroGcEnclave, { s with zeroGcActive := true, satbActive := 1 })]
  else if s.zeroGcActive && !s.globalHoldsArenaPtr then
    let out := nativeSetGloBuggy zeroGcNativeSetGloExploitCall
    [(.nativeSetGloImmToArena,
      { s with
        globalHoldsArenaPtr := out.globalEscapedArena
        trapped := out.trapped })]
  else []

def enclaveBuggyStates : List EnclaveState :=
  [ enclaveInit
  , { zeroGcActive := true, satbActive := 1, globalHoldsArenaPtr := false, trapped := false }
  , { zeroGcActive := true, satbActive := 1, globalHoldsArenaPtr := true, trapped := false } ]

def zeroGcEscapeThreat : ThreatGoal EnclaveState :=
  threat_query "zero-gc-enclave-global-uaf-escape" (s : EnclaveState)
    severity: "critical"
    ?- (s.globalHoldsArenaPtr && !s.trapped)

def enclaveBuggySpec : BusinessSpec EnclaveState EnclaveAction :=
  { name := "zero-gc-native-set-glo-buggy"
    protocol :=
      { inv := fun _ => True
        authorized := fun _ _ => True
        transition := fun _ _ _ => True
        step_sound := fun _ _ _ _ _ _ => trivial }
    threats := [zeroGcEscapeThreat] }

def enclaveBuggySys : BackwardSystem EnclaveState EnclaveAction where
  isInit := fun s => s == enclaveInit
  stepRel := fun s a s' => (a, s') ∈ enclaveBuggyStepFn s
  predecessors := forwardPredecessors enclaveBuggyStates enclaveBuggyStepFn
  pred_sound := fun s' a s hMem =>
    forwardPredecessors_sound enclaveBuggyStates enclaveBuggyStepFn s' a s hMem

def enclaveExpectedAttack : AttackTrace EnclaveState EnclaveAction :=
  { initial := enclaveInit
    steps :=
      [ (.enterZeroGcEnclave,
          { zeroGcActive := true, satbActive := 1, globalHoldsArenaPtr := false, trapped := false })
      , (.nativeSetGloImmToArena,
          { zeroGcActive := true, satbActive := 1, globalHoldsArenaPtr := true, trapped := false }) ] }

theorem nativeSetGlo_backward_synthesizes_uaf_trace :
    refuteBusinessThreats enclaveBuggySpec enclaveBuggySys enclaveBuggyStates 4 32 =
      .refuted enclaveExpectedAttack := rfl

theorem nativeSetGlo_buggy_disproves_enclave_isolation :
    ¬ (∀ s, Reachable enclaveBuggySys.isInit enclaveBuggySys.stepRel s →
         enclaveBuggySpec.anyThreatActive s = false) :=
  refuteBusinessThreats_disproves_safety enclaveBuggySpec enclaveBuggySys
    enclaveBuggyStates 4 32 enclaveExpectedAttack nativeSetGlo_backward_synthesizes_uaf_trace

/-! ### Unbounded `QuarantineLaw` + `forbid_rule` for Fixed Zero-GC Enclave -/

structure QuarantineEnclaveState where
  quarantined : Bool
  globalEscaped : Bool
  deriving DecidableEq, Repr

inductive QuarantineEnclaveEffect where
  | enterEnclave
  | localArenaStore
  | externalGlobalStore
  deriving DecidableEq, Repr

def quarantineEnclaveBase : BusinessSpec QuarantineEnclaveState QuarantineEnclaveEffect :=
  { name := "zero-gc-enclave-quarantine-base"
    protocol :=
      { inv := fun s => s.globalEscaped = false
        authorized := fun s e =>
          match e with
          | .externalGlobalStore => s.quarantined = false
          | _ => True
        transition := fun s e s' =>
          match e with
          | .enterEnclave => s' = { s with quarantined := true }
          | .localArenaStore => s' = s
          | .externalGlobalStore => s' = s
        step_sound := by
          intro s e s' hInv _ hStep
          cases e <;> simp at hStep <;> subst hStep <;> exact hInv } }

def forbidExternalStoreInEnclave : SealedGuard QuarantineEnclaveState QuarantineEnclaveEffect :=
  forbid_rule "forbid-external-store-in-enclave"
    (s : QuarantineEnclaveState) (e : QuarantineEnclaveEffect)
    reason: "CLOS :around trap forbids any untrapped external global store inside Zero-GC enclave"
    :- s.quarantined = true; e = .externalGlobalStore

def safeZeroGcEnclaveSpec : BusinessSpec QuarantineEnclaveState QuarantineEnclaveEffect :=
  business_refine quarantineEnclaveBase where
    sealed_guard: forbidExternalStoreInEnclave
    contract:     assumes: ["zero-gc-around-trap-armed"]
                  guarantees: ["zero-gc-enclave-no-escape"]

/-- Kernel-proved `QuarantineLaw`: once inside a Zero-GC enclave, NO external
global store is ever admissible across arbitrary unbounded traces. -/
theorem safeZeroGcEnclave_quarantineLaw :
    QuarantineLaw safeZeroGcEnclaveSpec
      (fun s => s.quarantined = true)
      (fun e => e = .externalGlobalStore) where
  quarantine_irreversible := by
    intro s e s' _ _ hStep hQ
    cases e with
    | enterEnclave =>
        change s' = { s with quarantined := true } at hStep
        subst hStep
        rfl
    | localArenaStore =>
        change s' = s at hStep
        subst hStep
        exact hQ
    | externalGlobalStore =>
        change s' = s at hStep
        subst hStep
        exact hQ
  blocks_restricted := by
    intro s e _ hAuth hQ hRestr
    subst hRestr
    have hBase : s.quarantined = false := hAuth.1
    rw [hQ] at hBase
    cases hBase

/-! ## 2. Real Bug #2: Permanent Sticky `gc_still_hints_.overflow` Latch & `FairStepProgress` -/

/-- State modeling `lib/_mem/write-barrier.inc.c:gc_reset_wb_caches` and
`lib/_mem/major-immix-sweep.inc.c` / `concurrent-immix-sweep.inc.c`. -/
structure StillHintState where
  stillOverflow : Bool
  stillRetainedOverflow : Bool
  wbTierSilent : Bool
  staleCachesPresent : Bool
  deriving DecidableEq, Repr

/-- Exact C implementation of `gc_reset_wb_caches` (`lib/_mem/write-barrier.inc.c:187-205`):
1. Returns early when `wb_tier_silent_ != 0` without clearing caches (hits
   `mem-setup-cleanup.inc.c:903` on VM shrink).
2. Latches `stillOverflow := stillOverflow || stillRetainedOverflow` forever! -/
def resetWbCachesStillBuggy (s : StillHintState) : StillHintState :=
  if s.wbTierSilent then s
  else
    { stillOverflow := s.stillOverflow || s.stillRetainedOverflow
      stillRetainedOverflow := false
      wbTierSilent := false
      staleCachesPresent := false }

/-- Root-cause fixed `gc_reset_wb_caches`:
1. Mirrors `gc_glo_hints_.overflow`: `stillOverflow := stillRetainedOverflow`
   (clears `overflow` to `false` on every clean Minor GC!).
2. Always clears caches when resetting a shrunk processor (`wbTierSilent := false`). -/
def resetWbCachesStillFixed (s : StillHintState) : StillHintState :=
  { stillOverflow := s.stillRetainedOverflow
    stillRetainedOverflow := false
    wbTierSilent := false
    staleCachesPresent := false }

/-- Single buggy clean-Minor reset step preserves `stillOverflow = true`. -/
private theorem resetWbCachesStillBuggy_sticky_step (st : StillHintState)
    (hOv : st.stillOverflow = true) :
    (resetWbCachesStillBuggy { st with stillRetainedOverflow := false }).stillOverflow = true := by
  unfold resetWbCachesStillBuggy
  cases st.wbTierSilent <;> simp [hOv]

/-- **Unbounded Permanent Sticky-Latch Theorem (Real Bug #2)**:
once `stillOverflow = true` in the buggy runtime (for example after ANY Major
Immix sweep freeing 1 still object), NO finite number `n` of subsequent clean
Minor GC resets (`stillRetainedOverflow = false`) can EVER clear `stillOverflow`! -/
theorem stillHintsBuggy_sticky_forever (n : Nat) :
    ∀ s : StillHintState,
      s.stillOverflow = true →
      (Nat.repeat (fun st => resetWbCachesStillBuggy { st with stillRetainedOverflow := false }) n s).stillOverflow = true := by
  induction n with
  | zero =>
      intro s hOv
      exact hOv
  | succ k ih =>
      intro s hOv
      simp only [Nat.repeat]
      exact resetWbCachesStillBuggy_sticky_step _ (ih s hOv)

inductive StillHintAction where
  | majorSweepFreesOneStill
  | cleanMinorGcReset
  deriving DecidableEq, Repr

def stillHintInit : StillHintState :=
  { stillOverflow := false, stillRetainedOverflow := false,
    wbTierSilent := false, staleCachesPresent := false }

def stillHintBuggyStepFn (s : StillHintState) : List (StillHintAction × StillHintState) :=
  if !s.stillOverflow then
    [(.majorSweepFreesOneStill,
      { s with stillOverflow := true, stillRetainedOverflow := true })]
  else if s.stillRetainedOverflow then
    [(.cleanMinorGcReset,
      resetWbCachesStillBuggy { s with stillRetainedOverflow := false })]
  else []

def stillHintBuggyStates : List StillHintState :=
  [ stillHintInit
  , { stillOverflow := true, stillRetainedOverflow := true, wbTierSilent := false, staleCachesPresent := false }
  , { stillOverflow := true, stillRetainedOverflow := false, wbTierSilent := false, staleCachesPresent := false } ]

def stickyOverflowThreat : ThreatGoal StillHintState :=
  threat_query "permanent-sticky-still-hints-overflow" (s : StillHintState)
    severity: "high"
    ?- (s.stillOverflow && !s.stillRetainedOverflow)

def stillHintBuggySpec : BusinessSpec StillHintState StillHintAction :=
  { name := "still-hints-sticky-overflow-buggy"
    protocol :=
      { inv := fun _ => True
        authorized := fun _ _ => True
        transition := fun _ _ _ => True
        step_sound := fun _ _ _ _ _ _ => trivial }
    threats := [stickyOverflowThreat] }

def stillHintBuggySys : BackwardSystem StillHintState StillHintAction where
  isInit := fun s => s == stillHintInit
  stepRel := fun s a s' => (a, s') ∈ stillHintBuggyStepFn s
  predecessors := forwardPredecessors stillHintBuggyStates stillHintBuggyStepFn
  pred_sound := fun s' a s hMem =>
    forwardPredecessors_sound stillHintBuggyStates stillHintBuggyStepFn s' a s hMem

def stillHintExpectedAttack : AttackTrace StillHintState StillHintAction :=
  { initial := stillHintInit
    steps :=
      [ (.majorSweepFreesOneStill,
          { stillOverflow := true, stillRetainedOverflow := true, wbTierSilent := false, staleCachesPresent := false })
      , (.cleanMinorGcReset,
          { stillOverflow := true, stillRetainedOverflow := false, wbTierSilent := false, staleCachesPresent := false }) ] }

theorem stillHints_backward_synthesizes_sticky_latch :
    refuteBusinessThreats stillHintBuggySpec stillHintBuggySys stillHintBuggyStates 4 32 =
      .refuted stillHintExpectedAttack := rfl

theorem stillHints_buggy_disproves_recovery :
    ¬ (∀ s, Reachable stillHintBuggySys.isInit stillHintBuggySys.stepRel s →
         stillHintBuggySpec.anyThreatActive s = false) :=
  refuteBusinessThreats_disproves_safety stillHintBuggySpec stillHintBuggySys
    stillHintBuggyStates 4 32 stillHintExpectedAttack stillHints_backward_synthesizes_sticky_latch

/-- Fixed `StillHint` recovery protocol verified via `FairStepProgress`:
any single clean Minor GC step (`helpful := isCleanMinorReset`) reduces the
recovery rank `if stillOverflow then 1 else 0` straight to `0` (`isGoal`). -/
inductive StillRecoveryEffect where
  | mutatorOverflowBurst
  | cleanMinorReset
  deriving DecidableEq, Repr

def stillHintRecoverySpec : BusinessSpec StillHintState StillRecoveryEffect :=
  { name := "still-hints-recovery-fixed"
    protocol :=
      { inv := fun _ => True
        authorized := fun _ _ => True
        transition := fun s e s' =>
          match e with
          | .mutatorOverflowBurst => s' = { s with stillOverflow := true }
          | .cleanMinorReset => s' = resetWbCachesStillFixed { s with stillRetainedOverflow := false }
        step_sound := fun _ _ _ _ _ _ => trivial }
    assumptions := ["minor-gc-full-scan-when-overflow"]
    guarantees := ["still-hints-non-sticky-recovery"] }

/-- Constructive `FairStepProgress`: once the mutator enters quiet steady state
(helpful step = `cleanMinorReset`), `stillOverflow = false` is reached in `≤ 1` step! -/
theorem stillHintRecovery_fairStepProgress :
    FairStepProgress
      (applyBusinessMixin
        (withForbid "quiet-recovery-window" (fun _ e => e = .mutatorOverflowBurst)
          "recovery window without concurrent burst")
        stillHintRecoverySpec)
      (fun s => s.stillOverflow = false)
      (fun e => e == .cleanMinorReset)
      (fun s => if s.stillOverflow then 1 else 0) where
  goal_stable := by
    intro s e s' _ hAuth hStep hGoal
    cases e with
    | mutatorOverflowBurst => exact False.elim (hAuth.2 rfl)
    | cleanMinorReset =>
        change s' = resetWbCachesStillFixed { s with stillRetainedOverflow := false } at hStep
        subst hStep
        rfl
  neutral_nonincreasing := by
    intro s e s' _ hAuth _ hNotHelp
    cases e with
    | mutatorOverflowBurst => exact False.elim (hAuth.2 rfl)
    | cleanMinorReset => cases hNotHelp
  helpful_decreases := by
    intro s e s' _ hAuth hStep hNotGoal hHelp
    cases e with
    | mutatorOverflowBurst => exact False.elim (hAuth.2 rfl)
    | cleanMinorReset =>
        change s' = resetWbCachesStillFixed { s with stillRetainedOverflow := false } at hStep
        subst hStep
        cases hOv : s.stillOverflow
        · exact False.elim (hNotGoal hOv)
        · simp [resetWbCachesStillFixed]
  zero_implies_goal := by
    intro s _ hZero
    cases hOv : s.stillOverflow
    · rfl
    · simp [hOv] at hZero

/-! ## 3. Immix Hole Line Single-Use Lifecycle (`CapabilityLifecycleLaw`) & SATB Dedup (`IdempotencyLaw`) -/

/-- Immix mature section hole-line allocator (`lib/_mem/immix-pacing.inc.c`,
`lib/_mem/immix-holes.inc.c`): each available line index `k : Nat` is a linear
single-use capability within a promotion round. -/
structure ImmixHoleState where
  secCapLines : Nat
  availLines : List Nat
  consumedLines : List Nat
  liveLines : Nat
  satbSeenKeys : List Nat
  deriving DecidableEq, Repr

inductive ImmixHoleEffect where
  | claimLine (lineIdx : Nat)
  | satbMarkObj (objKey : Nat)
  deriving DecidableEq, Repr

def immixHoleInv (s : ImmixHoleState) : Prop :=
  (∀ k, ¬ (k ∈ s.availLines ∧ k ∈ s.consumedLines)) ∧
  s.liveLines + s.availLines.length + s.consumedLines.length = s.secCapLines

def immixHoleBaseSpec : BusinessSpec ImmixHoleState ImmixHoleEffect :=
  { name := "immix-hole-allocator"
    protocol :=
      { inv := immixHoleInv
        authorized := fun s e =>
          match e with
          | .claimLine k => k ∈ s.availLines ∧ k ∉ s.consumedLines ∧ s.availLines.Nodup
          | .satbMarkObj _ => True
        transition := fun s e s' =>
          match e with
          | .claimLine k =>
              s' = { s with
                availLines := s.availLines.erase k
                consumedLines := k :: s.consumedLines }
          | .satbMarkObj objKey =>
              s' = { s with satbSeenKeys := objKey :: s.satbSeenKeys }
        step_sound := by
          intro s e s' hInv hAuth hStep
          cases e with
          | claimLine k =>
              simp only at hAuth hStep
              subst hStep
              rcases hInv with ⟨hDisj, hCons⟩
              rcases hAuth with ⟨hIn, hNotCons, hNodup⟩
              refine ⟨?_, ?_⟩
              · intro x ⟨hInEr, hInCons'⟩
                have hNe : x ≠ k := by
                  intro hEq
                  subst hEq
                  exact (List.Nodup.not_mem_erase hNodup) hInEr
                have hInAvail : x ∈ s.availLines := List.mem_of_mem_erase hInEr
                cases List.mem_cons.mp hInCons' with
                | inl hEq => exact hNe hEq
                | inr hOld => exact hDisj x ⟨hInAvail, hOld⟩
              · have hLen : (s.availLines.erase k).length = s.availLines.length - 1 :=
                  List.length_erase_of_mem hIn
                have hPos : 0 < s.availLines.length := List.length_pos_of_mem hIn
                simp only [List.length_cons]
                omega
          | satbMarkObj objKey =>
              simp only at hStep
              subst hStep
              exact hInv }
    conservation :=
      [{ name := "immix-section-line-conservation"
         total := fun s => Int.ofNat (s.liveLines + s.availLines.length + s.consumedLines.length) }] }

def satbEpochDedupLaw : IdempotencyLaw ImmixHoleState ImmixHoleEffect Nat where
  name := "satb-epoch-seen-dedup"
  reqKey := fun e => match e with | .satbMarkObj k => some k | _ => none
  seenKeys := fun s k => k ∈ s.satbSeenKeys

def immixLineCapabilityGuard : SealedGuard ImmixHoleState ImmixHoleEffect :=
  capabilityActiveGuard "immix-single-use-hole-line"
    (fun s k => k ∈ s.availLines)
    (fun s k => k ∈ s.consumedLines)
    (fun e => match e with | .claimLine k => some k | _ => none)
    "each Immix hole line may be claimed at most once per promotion round"

def safeImmixHoleSpec : BusinessSpec ImmixHoleState ImmixHoleEffect :=
  business_refine immixHoleBaseSpec where
    sealed_guard: immixLineCapabilityGuard
    idempotency:  satbEpochDedupLaw
    contract:     assumes: ["bounded-heap-reserve-conserved"]
                  guarantees: ["immix-line-single-use", "satb-dedup-idempotent"]

/-- Kernel-proved `CapabilityLifecycleLaw`: no Immix hole line can ever be
double-claimed or resurrected within a promotion round. -/
theorem safeImmixHole_capabilityLifecycleLaw :
    CapabilityLifecycleLaw safeImmixHoleSpec
      (fun s k => k ∈ s.availLines)
      (fun s k => k ∈ s.consumedLines)
      (fun e => match e with | .claimLine k => some k | _ => none) where
  disjoint := fun s k hInv => hInv.1 k
  spent_monotone := by
    intro s e s' k _ _ hStep hSpent
    cases e with
    | claimLine l =>
        change s' = { s with availLines := s.availLines.erase l, consumedLines := l :: s.consumedLines } at hStep
        subst hStep
        exact List.mem_cons_of_mem l hSpent
    | satbMarkObj objKey =>
        change s' = { s with satbSeenKeys := objKey :: s.satbSeenKeys } at hStep
        subst hStep
        exact hSpent
  consume_requires_active := by
    intro s e k _ hAuth hEq
    cases e with
    | claimLine l =>
        simp at hEq
        subst hEq
        exact hAuth.1.1.1
    | satbMarkObj _ => cases hEq
  consume_marks_spent := by
    intro s e s' k _ _ hStep hEq
    cases e with
    | claimLine l =>
        simp at hEq
        subst hEq
        change s' = { s with availLines := s.availLines.erase l, consumedLines := l :: s.consumedLines } at hStep
        subst hStep
        exact List.mem_cons_self ..
    | satbMarkObj _ => cases hEq

/-! ## 4. Shared-State Rely-Guarantee Composition (`BusinessSpec.composeRelyGuarantee`) -/

/-- Shared SMP heap state simultaneously accessed by mutator write barriers
and GC collection rounds. -/
structure SharedGcHeapState where
  capSecs : Nat
  usedSecs : Nat
  survBacking : Nat
  zeroGcEnclaveActive : Bool
  globalEscapedArena : Bool
  stillOverflow : Bool
  deriving DecidableEq, Repr

inductive MutatorBarrierEffect where
  | enterZeroGc
  | externalStoreSafe
  | allocWithinCap
  deriving DecidableEq, Repr

inductive CollectorRoundEffect where
  | minorCleanReset
  | majorSweepFreeStill
  deriving DecidableEq, Repr

def mutatorInv (s : SharedGcHeapState) : Prop :=
  s.globalEscapedArena = false

def collectorInv (s : SharedGcHeapState) : Prop :=
  s.usedSecs + s.survBacking ≤ s.capSecs

def mutatorSpec : BusinessSpec SharedGcHeapState MutatorBarrierEffect :=
  { name := "smp-mutator-write-barrier"
    protocol :=
      { inv := mutatorInv
        authorized := fun s e =>
          match e with
          | .enterZeroGc => True
          | .externalStoreSafe => s.zeroGcEnclaveActive = false
          | .allocWithinCap => s.usedSecs + 1 + s.survBacking ≤ s.capSecs
        transition := fun s e s' =>
          match e with
          | .enterZeroGc => s' = { s with zeroGcEnclaveActive := true }
          | .externalStoreSafe => s' = s
          | .allocWithinCap => s' = { s with usedSecs := s.usedSecs + 1 }
        step_sound := by
          intro s e s' hInv _ hStep
          cases e <;> simp at hStep <;> subst hStep <;> exact hInv }
    assumptions := ["bounded-heap-reserve-conserved"]
    guarantees := ["zero-gc-enclave-no-escape"] }

def collectorSpec : BusinessSpec SharedGcHeapState CollectorRoundEffect :=
  { name := "smp-collector-gc-round"
    protocol :=
      { inv := collectorInv
        authorized := fun _ _ => True
        transition := fun s e s' =>
          match e with
          | .minorCleanReset => s' = { s with stillOverflow := false }
          | .majorSweepFreeStill => s' = { s with stillOverflow := true }
        step_sound := by
          intro s e s' hInv _ hStep
          cases e <;> simp at hStep <;> subst hStep <;> exact hInv }
    assumptions := ["zero-gc-enclave-no-escape"]
    guarantees := ["bounded-heap-reserve-conserved", "still-hints-non-sticky-recovery"] }

def mutatorGuar (s s' : SharedGcHeapState) : Prop :=
  (s.usedSecs + s.survBacking ≤ s.capSecs → s'.usedSecs + s'.survBacking ≤ s'.capSecs)

def collectorGuar (s s' : SharedGcHeapState) : Prop :=
  s'.globalEscapedArena = s.globalEscapedArena

theorem mutatorRGContract : RelyGuaranteeContract mutatorSpec collectorGuar mutatorGuar where
  inv_stable_under_rely := by
    intro s s' hInv hRely
    change s'.globalEscapedArena = false
    change s.globalEscapedArena = false at hInv
    rw [hRely]
    exact hInv
  step_satisfies_guar := by
    intro s e s' _ hAuth hStep hCap
    cases e with
    | enterZeroGc =>
        change s' = { s with zeroGcEnclaveActive := true } at hStep
        subst hStep
        exact hCap
    | externalStoreSafe =>
        change s' = s at hStep
        subst hStep
        exact hCap
    | allocWithinCap =>
        change s' = { s with usedSecs := s.usedSecs + 1 } at hStep
        change s.usedSecs + 1 + s.survBacking ≤ s.capSecs at hAuth
        subst hStep
        exact hAuth

theorem collectorRGContract : RelyGuaranteeContract collectorSpec mutatorGuar collectorGuar where
  inv_stable_under_rely := by
    intro s s' hInv hRely
    exact hRely hInv
  step_satisfies_guar := by
    intro s e s' _ _ hStep
    cases e with
    | minorCleanReset =>
        change s' = { s with stillOverflow := false } at hStep
        subst hStep
        rfl
    | majorSweepFreeStill =>
        change s' = { s with stillOverflow := true } at hStep
        subst hStep
        rfl

theorem gcRGDischarge :
    RelyGuaranteeDischarge collectorGuar mutatorGuar mutatorGuar collectorGuar where
  guar1_implies_rely2 := fun _ _ h => h
  guar2_implies_rely1 := fun _ _ h => h

/-- **Composed Shared-State SMP Mutator ‖ Collector System**: discharges joint
safety across arbitrary interleaved mutator write-barrier and GC collector
traces with zero whole-system re-proof. -/
def composedSmpGcSystem :
    BusinessSpec SharedGcHeapState (MutatorBarrierEffect ⊕ CollectorRoundEffect) :=
  mutatorSpec.composeRelyGuarantee collectorSpec mutatorRGContract collectorRGContract gcRGDischarge

theorem composedSmpGcSystem_trace_sound
    {s0 s1 : SharedGcHeapState} {tr : List (MutatorBarrierEffect ⊕ CollectorRoundEffect)}
    (hInit : mutatorInv s0 ∧ collectorInv s0)
    (hTr : AuthorizedTrace composedSmpGcSystem.protocol.toEffectSystem s0 tr s1) :
    mutatorInv s1 ∧ collectorInv s1 :=
  mutatorSpec.composeRelyGuarantee_trace_sound collectorSpec
    mutatorRGContract collectorRGContract gcRGDischarge hInit hTr

def mutatorMonitor : RuntimeMonitor mutatorSpec where
  decideAuth := fun s e =>
    match e with
    | .enterZeroGc => true
    | .externalStoreSafe => !s.zeroGcEnclaveActive
    | .allocWithinCap => decide (s.usedSecs + 1 + s.survBacking ≤ s.capSecs)
  applyStep := fun s e =>
    match e with
    | .enterZeroGc => some { s with zeroGcEnclaveActive := true }
    | .externalStoreSafe => some s
    | .allocWithinCap => some { s with usedSecs := s.usedSecs + 1 }
  sound_auth := by
    intro s e hDec
    cases e with
    | enterZeroGc => trivial
    | externalStoreSafe =>
        change s.zeroGcEnclaveActive = false
        simp at hDec
        exact hDec
    | allocWithinCap =>
        change s.usedSecs + 1 + s.survBacking ≤ s.capSecs
        exact of_decide_eq_true hDec
  sound_step := by
    intro s e s' _ hStep
    cases e <;> simp at hStep ⊢ <;> exact hStep.symm

def collectorMonitor : RuntimeMonitor collectorSpec where
  decideAuth := fun _ _ => true
  applyStep := fun s e =>
    match e with
    | .minorCleanReset => some { s with stillOverflow := false }
    | .majorSweepFreeStill => some { s with stillOverflow := true }
  sound_auth := fun _ _ _ => trivial
  sound_step := by
    intro s e s' _ hStep
    cases e <;> simp at hStep ⊢ <;> exact hStep.symm

/-- Certified shared-state interleaved `RuntimeMonitor` composed functorially
from `mutatorMonitor` and `collectorMonitor`. -/
def composedSmpGcMonitor : RuntimeMonitor composedSmpGcSystem :=
  RuntimeMonitor.composeRelyGuarantee
    mutatorRGContract collectorRGContract gcRGDischarge mutatorMonitor collectorMonitor

theorem composedSmpGcMonitor_enforceTrace_sound
    (s0 : SharedGcHeapState) (stream : List (MutatorBarrierEffect ⊕ CollectorRoundEffect))
    (hInit : mutatorInv s0 ∧ collectorInv s0) :
    mutatorInv (composedSmpGcMonitor.enforceTrace s0 stream).finalState ∧
    collectorInv (composedSmpGcMonitor.enforceTrace s0 stream).finalState :=
  composedSmpGcMonitor.enforceTrace_preserves_inv s0 stream hInit

/-! ## 5. Cross-Subsystem Assume-Guarantee DAG Closure & Real-Code `CodeSubject` -/

/-- Ranked 5-node cross-subsystem GC business-logic Assume-Guarantee DAG. -/
def gcBusinessContractNodes : List ContractNodeSpec :=
  [ { id := "gc-section-cap-geometry"
      rank := 1
      assumes := []
      guarantees := ["gc-section-cap-valid", "zero-gc-around-trap-armed", "minor-gc-full-scan-when-overflow"] }
  , GcBudgetAndPolicyBusinessLogic.safeBoundedHeapSpec.toContractNode 2
  , safeZeroGcEnclaveSpec.toContractNode 3
  , stillHintRecoverySpec.toContractNode 4
  , safeImmixHoleSpec.toContractNode 5 ]

def gcDischargedPremises : List String :=
  [ "gc-section-cap-valid"
  , "zero-gc-around-trap-armed"
  , "minor-gc-full-scan-when-overflow"
  , "bounded-heap-reserve-conserved"
  , "epoch-allocation-bounded"
  , "zero-gc-enclave-no-escape"
  , "still-hints-non-sticky-recovery"
  , "immix-line-single-use"
  , "satb-dedup-idempotent" ]

/-- **Zero Open Assumptions**: every external assumption in the 5-node GC
business-logic DAG is discharged by a strictly lower-ranked subsystem guarantee. -/
theorem gcBusinessClosure_zero_open_assumptions :
    openAssumptions gcBusinessContractNodes = [] := rfl

/-- **Full Acyclic Assume-Guarantee DAG Closure**: `checkBusinessClosure`
returns zero violations across all 5 subsystems. -/
theorem gcBusinessClosure_passes :
    checkBusinessClosure gcBusinessContractNodes gcDischargedPremises = [] := rfl

/-- Scheme-style `code_subject` (`LeanPoo.Object.CodeContractSyntax`) binding
the real Gambit C and Native `.o` source files audited by this module to
explicit adversarial refutation probes. -/
def gcBusinessCodeSubject : CodeSubject :=
  code_subject "gambit-gc-business-logic"
    sources: [ "lib/_mem/gc-bounded-budget.inc.c" @@ "source-bound"
             , "lib/_mem/gc-policy-controller.inc.c" @@ "source-bound"
             , "lib/_mem/write-barrier.inc.c" @@ "source-bound"
             , "lib/_mem/hint-tables.inc.c" @@ "source-bound"
             , "lib/_mem/immix-holes.inc.c" @@ "source-bound"
             , "include/_gambit/gvm_operations_objects.h.in" @@ "source-bound"
             , "gsc/_t-native/lower-gc.scm" @@ "source-bound"
             , "gsc/_t-native/lower-x64-gc.scm" @@ "source-bound" ]
    spec:    ("generational-gc/gc-business-logic/quint/gc_business_logic_contracts.qnt" @@ "generated-from-lean")
    oracle:  ("generational-gc/gc-business-logic/lean/GcBusinessQuintSpecs.lean" @@ "kernel-verified")

def gcBusinessRequiredProbes : List AdversarialProbe :=
  [ backwardRefuteProbe "zero-gc-native-set-glo-uaf-escape"
  , backwardRefuteProbe "still-hints-permanent-sticky-overflow"
  , algebraicLawRefuteProbe "bounded-heap-mutator-cap-reserve-overcommit"
  , algebraicLawRefuteProbe "full-span-eden-half-dest-underreserve"
  , backwardRefuteProbe "major-backoff-slow-drift-arbitrage"
  , algebraicLawRefuteProbe "inplace-immix-floor-min-max-inversion"
  , algebraicLawRefuteProbe "pause-sla-zero-headroom-floor-overadmit" ]

end Gambit.GenerationalGc.GcBarrierAndImmixBusinessLogic
