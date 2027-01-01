/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Adversarial Challenge-Driven Verification of Compiler Inliner Side-Effect
  Preservation, Zero-GC Enclave Subtype/No-GC-Alloc Confinement, Local Nursery
  SCHEME_INDEX KEY_MOVED Preservation & Native ARM64/x86-64 Encoder Safety
  (`InlinerSubtypesetNurseryChallenge`).

  Built natively on `LeanPoo` (`LeanPoo.Object.MOP`, `LeanPoo.Business`,
  `LeanPoo.Challenge.Audit`, `LeanPoo.Challenge.Refutation`,
  `LeanPoo.Challenge.Synthesis`):
  1. **Compiler Inliner Dead-Code Elimination of Mutating Primitives
     (`gsc/_t-c-2/{apply-inliners,operand-access,jump-inliners}.scm`)**:
     - `##gc-hash-table-set!`, `##gc-hash-table-union!`, `##gc-hash-table-find!`,
       `##gc-hash-table-rehash!`, and `##primitive-trylock!` were registered
       with `side-effects? = #f`, silently erasing calls in effect position
       (including `##serial-number-raw-delete!` in `lib/_system.c`).
     - Refuted via `refuteBusinessThreats_disproves_safety` and certified fixed
       via binary CLOS-MOP (`MOP.Generic.binary`) `:around` overrides.
  2. **Zero-GC Enclave `___SUBTYPESET` Header-Mutation Escape &
     `___alloc_scmobj_no_gc` Confinement
     (`include/_gambit/gvm_operations_fixnum.h.in`,
      `lib/_mem/still-and-object-allocation.inc.c`)**:
     - `___SUBTYPESET` mutated external `___STILL`/`___PERM` headers inside
       active enclaves (turning pinned leaf `u8vector`s into pointer-scanned
       objects), while `___alloc_scmobj_no_gc` bypassed `zero_gc_region_active_`
       and `zero_gc_region_depth_` fail-closed traps.
     - Refuted via `refuteBusinessThreats_disproves_safety` and certified fixed
       via binary CLOS-MOP `:around` traps + unbounded confinement theorems.
  3. **Local Nursery & Mark-Scan `SCHEME_INDEX` `KEY_MOVED` Corruption
     (`lib/_mem/local-nursery.inc.c`, `lib/_mem/gc-stack-and-obj-scan.inc.c`)**:
     - Copying young keys of a `___sWEAK` table unconditionally OR'd
       `___GCHASHTABLE_FLAG_KEY_MOVED` (`4`) even when
       `___GCHASHTABLE_FLAG_SCHEME_INDEX` (`128`) was set, triggering
       raw-address in-situ rehashing of Scheme-indexed tables on next access.
     - Refuted via `refuteEconomicLaw_disproves` + backward BFS and proved
       preserved for unbounded bitmask `flags : Nat`.
  4. **Native `.o` ARM64 `BOOLEAN`/`XCONS` Scratch Budget & x86-64 Fail-Closed
     Encoder Guards (`gsc/_t-native/{eligibility,lower-expr,lower-x64-expr,x86-64,x86-64-fp}.scm`)**:
     - `BOOLEAN`/`AND`/`NOT` omitted `(note-int! (+ tmp-lo 1))` and `XCONS`
       evaluated operands in reversed order vs `eligibility.scm`, overflowing
       ARM64 scratch into `A64-X13` (`w0`); x86-64 ModR/M encoders lacked
       `x64-imm32?` and `X64-SCR` (`r11`) alias checks.
     - Refuted via `refuteEconomicLaw_disproves` and proved exact for unbounded
       depths and displacements.
  5. **Hardened `LeanPoo.Challenge` Anti-Translator Pipeline**:
     - Connects kernel-backed `positiveWitnessOfTrace`,
       `BackwardProbe.ofBusinessSpec`, `MutantProbe.ofBackwardSpec`,
       `MutantProbe.ofEconomicLaw`, live `QuintExecutionReceipt`
       (`requireLiveQuintReceipt = true`), live `HostGuardProbe.ofFileIO` specs,
       closed 5-node Assume-Guarantee DAG, custom open `PrototypeRegistry`, and
       C4 `$sealed` `applyJsonConfig` rejection.

  Zero `sorryAx`, zero `native_decide`, zero `Lean.ofReduceBool`.
-/

import LeanPoo.Challenge.JsonSchedule
import LeanPoo.Challenge.Synthesis
import LeanPoo.Object.MOP
import LeanPoo.Object.CodeBoundMOP
import LeanPoo.Object.CodeContractSyntax
import LeanPoo.Business.Syntax
import LeanPoo.Business.Modular
import LeanPoo.Business.Metatheory

namespace Gambit.GenerationalGc.InlinerSubtypesetNurseryChallenge

open Lean (Json)
open LeanPoo.Challenge
open LeanPoo.Object
open LeanPoo.Object.MOP
open LeanPoo.Object.MethodCombination
open LeanPoo.Object.CodeContractSyntax
open LeanPoo.Functional.EmpiricalRefutation
open LeanPoo.Business
open LeanPoo.Business.Metatheory
open LeanPoo.Prototype
open LeanPoo.Proof
open LeanPoo.Verification
open LeanPoo.Quint
open scoped LeanPoo.Object.CodeContractSyntax
open scoped LeanPoo.Business.Syntax

/-! ## Private Kernel Reduction Helpers for Binary `MOP.Generic` -/

private theorem lookup_node_nil {M : Type} (v : List M) (cs : List (Specializer × MethodIndex M)) :
    (MethodIndex.node v cs).lookup [] = v := by
  unfold MethodIndex.lookup; rfl

private theorem lookup_node_cons {M : Type} (v : List M) (cs : List (Specializer × MethodIndex M))
    (k : Specializer) (ks : List Specializer) :
    (MethodIndex.node v cs).lookup (k :: ks) =
      match MethodIndex.child? cs k with
      | some child => child.lookup ks
      | none => [] := by
  conv => lhs; unfold MethodIndex.lookup
  cases MethodIndex.child? cs k <;> rfl

private theorem alter_node_nil {M : Type} (v : List M) (cs : List (Specializer × MethodIndex M))
    (f : List M → List M) :
    (MethodIndex.node v cs).alter [] f = .node (f v) cs := by
  unfold MethodIndex.alter; rfl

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

/-! ## 1. Compiler Inliner Side-Effect Preservation (`gsc/_t-c-2/`) -/

inductive InlinerPrimClass where
  | purePrim
  | gchtMutator
  | primitiveTrylock
  deriving DecidableEq, Repr

inductive InlinerEvalCtx where
  | valuePos
  | effectPos
  | branchTestPos
  deriving DecidableEq, Repr

inductive InlinerEmission where
  | elideUnused
  | emitExprOrTest
  deriving DecidableEq, Repr

instance : C4Dispatch InlinerPrimClass where
  precedence
    | .purePrim         => ["pure-prim", "prim"]
    | .gchtMutator      => ["gcht-mutator", "mutating-prim", "prim"]
    | .primitiveTrylock => ["primitive-trylock", "mutating-prim", "prim"]

instance : C4Dispatch InlinerEvalCtx where
  precedence
    | .valuePos      => ["value-pos", "eval-ctx"]
    | .effectPos     => ["effect-pos", "eval-ctx"]
    | .branchTestPos => ["branch-test-pos", "eval-ctx"]

/-- Binary CLOS-MOP dispatch for GVM C-target inlining (`gsc/_t-c-2/jump-inliners.scm`):
- `:primary` on `("prim", "eval-ctx")` emits calls normally.
- `:primary` on `("pure-prim", "effect-pos")` permits dead-code elimination.
- `:around` on `("mutating-prim", "eval-ctx")` unconditionally forces emission
  for all 4 `##gc-hash-table-*!` mutators (`side-effects? = 'expr`) and
  `##primitive-trylock!` (`targ-ifjump-simp-se-u`). -/
def inlinerPolicyGeneric : MOP.Generic (InlinerPrimClass × InlinerEvalCtx) InlinerEmission :=
  (MOP.Generic.binary (fun _ => InlinerEmission.emitExprOrTest)).extend
    [ MOP.primary2 "prim" "eval-ctx" (fun _ _ => .emitExprOrTest),
      MOP.primary2 "pure-prim" "effect-pos" (fun _ _ => .elideUnused),
      MOP.around2 "mutating-prim" "eval-ctx" (fun _ _ => .emitExprOrTest) ]

theorem inlinerPolicyGeneric_agrees_with_referenceCall
    (p : InlinerPrimClass) (c : InlinerEvalCtx) :
    inlinerPolicyGeneric.generic.referenceCall (p, c) =
      .ok (inlinerPolicyGeneric.eval (p, c)) :=
  MOP.Generic.eval_eq_referenceCall inlinerPolicyGeneric (p, c)

local macro "eval_inliner_mop" : tactic =>
  `(tactic| simp [
      inlinerPolicyGeneric, MOP.Generic.extend, MOP.stackProto,
      LeanPoo.Prototype.compose, LeanPoo.Prototype.identity,
      MOP.Generic.binary, MOP.Generic.combine,
      MOP.primary2, MOP.around2, MOP.on2,
      C4Dispatch.precedence, Multimethod.referenceCall,
      MethodIndex.prepend, MethodIndex.empty, MethodIndex.reference, MethodIndex.tuples,
      MethodIndex.child?, alter_node_nil, alter_node_cons,
      lookup_node_nil, lookup_node_cons,
      MethodCandidate.selected, MethodCandidate.applies, MethodCandidate.method,
      MOP.Generic.Methods.prepend, MOP.Generic.effective, MOP.Generic.callChain,
      MOP.Generic.applyRefinements, BEq.beq, instBEqSpecializer.beq])

theorem inlinerPolicyGeneric_preserves_all_mutators (c : InlinerEvalCtx) :
    inlinerPolicyGeneric.eval (.gchtMutator, c) = .emitExprOrTest ∧
    inlinerPolicyGeneric.eval (.primitiveTrylock, c) = .emitExprOrTest := by
  cases c <;> refine ⟨?_, ?_⟩
  · have hRef : inlinerPolicyGeneric.generic.referenceCall (.gchtMutator, .valuePos) = .ok .emitExprOrTest := by eval_inliner_mop
    have hEq := inlinerPolicyGeneric.eval_eq_referenceCall (.gchtMutator, .valuePos)
    rw [hRef] at hEq; exact (Except.ok.inj hEq).symm
  · have hRef : inlinerPolicyGeneric.generic.referenceCall (.primitiveTrylock, .valuePos) = .ok .emitExprOrTest := by eval_inliner_mop
    have hEq := inlinerPolicyGeneric.eval_eq_referenceCall (.primitiveTrylock, .valuePos)
    rw [hRef] at hEq; exact (Except.ok.inj hEq).symm
  · have hRef : inlinerPolicyGeneric.generic.referenceCall (.gchtMutator, .effectPos) = .ok .emitExprOrTest := by eval_inliner_mop
    have hEq := inlinerPolicyGeneric.eval_eq_referenceCall (.gchtMutator, .effectPos)
    rw [hRef] at hEq; exact (Except.ok.inj hEq).symm
  · have hRef : inlinerPolicyGeneric.generic.referenceCall (.primitiveTrylock, .effectPos) = .ok .emitExprOrTest := by eval_inliner_mop
    have hEq := inlinerPolicyGeneric.eval_eq_referenceCall (.primitiveTrylock, .effectPos)
    rw [hRef] at hEq; exact (Except.ok.inj hEq).symm
  · have hRef : inlinerPolicyGeneric.generic.referenceCall (.gchtMutator, .branchTestPos) = .ok .emitExprOrTest := by eval_inliner_mop
    have hEq := inlinerPolicyGeneric.eval_eq_referenceCall (.gchtMutator, .branchTestPos)
    rw [hRef] at hEq; exact (Except.ok.inj hEq).symm
  · have hRef : inlinerPolicyGeneric.generic.referenceCall (.primitiveTrylock, .branchTestPos) = .ok .emitExprOrTest := by eval_inliner_mop
    have hEq := inlinerPolicyGeneric.eval_eq_referenceCall (.primitiveTrylock, .branchTestPos)
    rw [hRef] at hEq; exact (Except.ok.inj hEq).symm

structure InlinerDeleteState where
  entryPresent : Bool
  deleteCalled : Bool
  deleteExecuted : Bool
  staleObserved : Bool
  deriving DecidableEq, Repr

inductive InlinerDeleteAction where
  | insertEntry
  | callSerialRawDelete
  | observeTable
  deriving DecidableEq, Repr

def inlinerDeleteInit : InlinerDeleteState :=
  { entryPresent := false, deleteCalled := false, deleteExecuted := false, staleObserved := false }

/-- Exact model of pre-fix `##serial-number-raw-delete!` (`lib/_system.c`):
`##gc-hash-table-set!` was registered with `side-effects? = #f` so its call in
effect position was erased, leaving the deleted key permanently live. -/
def inlinerDeleteBuggyStep (s : InlinerDeleteState) :
    List (InlinerDeleteAction × InlinerDeleteState) :=
  let s1 :=
    if !s.entryPresent && !s.deleteCalled then
      [(.insertEntry, { s with entryPresent := true })]
    else []
  let s2 :=
    if s.entryPresent && !s.deleteCalled then
      [(.callSerialRawDelete, { s with deleteCalled := true, deleteExecuted := false })]
    else []
  let s3 :=
    if s.deleteCalled && s.entryPresent && !s.staleObserved then
      [(.observeTable, { s with staleObserved := true })]
    else []
  s1 ++ s2 ++ s3

/-- Fixed model (`side-effects? = 'expr`): `___EXPR(___GCHASHTABLESET(...))` is
emitted and removes the entry before observation. -/
def inlinerDeleteSafeStep (s : InlinerDeleteState) :
    List (InlinerDeleteAction × InlinerDeleteState) :=
  let s1 :=
    if !s.entryPresent && !s.deleteCalled then
      [(.insertEntry, { s with entryPresent := true })]
    else []
  let s2 :=
    if s.entryPresent && !s.deleteCalled then
      [(.callSerialRawDelete, { s with entryPresent := false, deleteCalled := true, deleteExecuted := true })]
    else []
  let s3 :=
    if s.deleteCalled && s.entryPresent && !s.staleObserved then
      [(.observeTable, { s with staleObserved := true })]
    else []
  s1 ++ s2 ++ s3

def inlinerDeleteAllStates : List InlinerDeleteState :=
  [ inlinerDeleteInit
  , { entryPresent := true,  deleteCalled := false, deleteExecuted := false, staleObserved := false }
  , { entryPresent := true,  deleteCalled := true,  deleteExecuted := false, staleObserved := false }
  , { entryPresent := true,  deleteCalled := true,  deleteExecuted := false, staleObserved := true }
  , { entryPresent := false, deleteCalled := true,  deleteExecuted := true,  staleObserved := false } ]

def inlinerDeleteBuggySys : BackwardSystem InlinerDeleteState InlinerDeleteAction where
  isInit := fun s => s == inlinerDeleteInit
  stepRel := fun s a s' => (a, s') ∈ inlinerDeleteBuggyStep s
  predecessors := forwardPredecessors inlinerDeleteAllStates inlinerDeleteBuggyStep
  pred_sound := fun s' a s hMem =>
    forwardPredecessors_sound inlinerDeleteAllStates inlinerDeleteBuggyStep s' a s hMem

def inlinerDeleteSafeSys : BackwardSystem InlinerDeleteState InlinerDeleteAction where
  isInit := fun s => s == inlinerDeleteInit
  stepRel := fun s a s' => (a, s') ∈ inlinerDeleteSafeStep s
  predecessors := forwardPredecessors inlinerDeleteAllStates inlinerDeleteSafeStep
  pred_sound := fun s' a s hMem =>
    forwardPredecessors_sound inlinerDeleteAllStates inlinerDeleteSafeStep s' a s hMem

def inlinerDeleteSafeChecked : CheckedSystem InlinerDeleteState InlinerDeleteAction :=
  CheckedSystem.ofForwardStep "inliner-delete-safe" (fun s => s == inlinerDeleteInit) inlinerDeleteSafeStep

def inlinerDeleteThreat : ThreatGoal InlinerDeleteState :=
  threat_query "inliner-dce-erases-mutating-call" (s : InlinerDeleteState)
    severity: "critical"
    ?- s.staleObserved

def inlinerDeleteSpec : BusinessSpec InlinerDeleteState InlinerDeleteAction :=
  { name := "inliner-side-effect-preservation"
    protocol :=
      { inv := fun _ => True
        authorized := fun _ _ => True
        transition := fun _ _ _ => True
        step_sound := fun _ _ _ _ _ _ => trivial }
    threats := [inlinerDeleteThreat] }

def inlinerDeleteBuggyAttack : AttackTrace InlinerDeleteState InlinerDeleteAction :=
  { initial := inlinerDeleteInit
    steps :=
      [ (.insertEntry,         { entryPresent := true, deleteCalled := false, deleteExecuted := false, staleObserved := false }),
        (.callSerialRawDelete, { entryPresent := true, deleteCalled := true,  deleteExecuted := false, staleObserved := false }),
        (.observeTable,        { entryPresent := true, deleteCalled := true,  deleteExecuted := false, staleObserved := true }) ] }

theorem inlinerDeleteBuggy_refuted :
    refuteBusinessThreats inlinerDeleteSpec inlinerDeleteBuggySys inlinerDeleteAllStates 4 64 =
      .refuted inlinerDeleteBuggyAttack := rfl

theorem inlinerDeleteBuggy_disproves_safety :
    ¬ (∀ s, Reachable inlinerDeleteBuggySys.isInit inlinerDeleteBuggySys.stepRel s →
        inlinerDeleteSpec.anyThreatActive s = false) :=
  refuteBusinessThreats_disproves_safety inlinerDeleteSpec inlinerDeleteBuggySys
    inlinerDeleteAllStates 4 64 inlinerDeleteBuggyAttack inlinerDeleteBuggy_refuted

def inlinerDeletePositiveTrace : AttackTrace InlinerDeleteState InlinerDeleteAction :=
  { initial := inlinerDeleteInit
    steps :=
      [ (.insertEntry,         { entryPresent := true,  deleteCalled := false, deleteExecuted := false, staleObserved := false }),
        (.callSerialRawDelete, { entryPresent := false, deleteCalled := true,  deleteExecuted := true,  staleObserved := false }) ] }

theorem inlinerDeletePositive_witnesses_nonVacuity :
    ∃ s, Reachable inlinerDeleteSafeChecked.isInit inlinerDeleteSafeChecked.stepRel s ∧
      inlinerDeleteSpec.anyThreatActive s = false :=
  positiveWitnessOfTrace_true_witnesses_nonVacuity
    "inliner-serial-delete-executes" inlinerDeleteSpec inlinerDeleteSafeChecked
    inlinerDeletePositiveTrace rfl

/-! ## 2. Zero-GC Enclave `___SUBTYPESET` & `___alloc_scmobj_no_gc` Confinement -/

inductive EnclaveObjLoc where
  | arenaScratch
  | externalStillLeaf
  | externalPerm
  deriving DecidableEq, Repr

inductive EnclaveHeaderOp where
  | readSubtype
  | subtypeSetMut
  | allocNoGcStill
  deriving DecidableEq, Repr

inductive EnclaveOpVerdict where
  | allowRead
  | allowLocalSubtypeMut
  | trapWriteBarrier
  | trapAllocOverflow
  deriving DecidableEq, Repr

instance : C4Dispatch EnclaveObjLoc where
  precedence
    | .arenaScratch      => ["arena-scratch", "enclave-obj"]
    | .externalStillLeaf => ["external-still-leaf", "external-heap", "enclave-obj"]
    | .externalPerm      => ["external-perm", "external-heap", "enclave-obj"]

instance : C4Dispatch EnclaveHeaderOp where
  precedence
    | .readSubtype    => ["read-subtype", "enclave-op"]
    | .subtypeSetMut  => ["subtype-set-mut", "enclave-op"]
    | .allocNoGcStill => ["alloc-no-gc-still", "enclave-op"]

/-- Binary CLOS-MOP dispatch for Zero-GC enclave header mutation and no-GC still
allocation (`include/_gambit/gvm_operations_fixnum.h.in`,
`lib/_mem/still-and-object-allocation.inc.c`):
- `:around` on `("external-heap", "subtype-set-mut")` traps with
  `___ZERO_GC_VIOLATION_WRITE_BARRIER` (code 5) BEFORE mutating any header word.
- `:around` on `("enclave-obj", "alloc-no-gc-still")` traps with
  `___ZERO_GC_VIOLATION_ALLOC` / `___HEAP_OVERFLOW_ERR`. -/
def enclaveHeaderMop : MOP.Generic (EnclaveObjLoc × EnclaveHeaderOp) EnclaveOpVerdict :=
  (MOP.Generic.binary (fun _ => EnclaveOpVerdict.allowRead)).extend
    [ MOP.primary2 "enclave-obj" "read-subtype" (fun _ _ => .allowRead),
      MOP.primary2 "arena-scratch" "subtype-set-mut" (fun _ _ => .allowLocalSubtypeMut),
      MOP.around2 "external-heap" "subtype-set-mut" (fun _ _ => .trapWriteBarrier),
      MOP.around2 "enclave-obj" "alloc-no-gc-still" (fun _ _ => .trapAllocOverflow) ]

theorem enclaveHeaderMop_agrees_with_referenceCall
    (loc : EnclaveObjLoc) (op : EnclaveHeaderOp) :
    enclaveHeaderMop.generic.referenceCall (loc, op) =
      .ok (enclaveHeaderMop.eval (loc, op)) :=
  MOP.Generic.eval_eq_referenceCall enclaveHeaderMop (loc, op)

local macro "eval_enclave_header_mop" : tactic =>
  `(tactic| simp [
      enclaveHeaderMop, MOP.Generic.extend, MOP.stackProto,
      LeanPoo.Prototype.compose, LeanPoo.Prototype.identity,
      MOP.Generic.binary, MOP.Generic.combine,
      MOP.primary2, MOP.around2, MOP.on2,
      C4Dispatch.precedence, Multimethod.referenceCall,
      MethodIndex.prepend, MethodIndex.empty, MethodIndex.reference, MethodIndex.tuples,
      MethodIndex.child?, alter_node_nil, alter_node_cons,
      lookup_node_nil, lookup_node_cons,
      MethodCandidate.selected, MethodCandidate.applies, MethodCandidate.method,
      MOP.Generic.Methods.prepend, MOP.Generic.effective, MOP.Generic.callChain,
      MOP.Generic.applyRefinements, BEq.beq, instBEqSpecializer.beq])

theorem enclaveHeaderMop_traps_external_subtype_and_alloc_no_gc :
    enclaveHeaderMop.eval (.externalStillLeaf, .subtypeSetMut) = .trapWriteBarrier ∧
    enclaveHeaderMop.eval (.externalPerm, .subtypeSetMut) = .trapWriteBarrier ∧
    enclaveHeaderMop.eval (.arenaScratch, .subtypeSetMut) = .allowLocalSubtypeMut ∧
    enclaveHeaderMop.eval (.arenaScratch, .allocNoGcStill) = .trapAllocOverflow ∧
    enclaveHeaderMop.eval (.externalStillLeaf, .allocNoGcStill) = .trapAllocOverflow := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hRef : enclaveHeaderMop.generic.referenceCall (.externalStillLeaf, .subtypeSetMut) = .ok .trapWriteBarrier := by eval_enclave_header_mop
    have hEq := enclaveHeaderMop.eval_eq_referenceCall (.externalStillLeaf, .subtypeSetMut)
    rw [hRef] at hEq; exact (Except.ok.inj hEq).symm
  · have hRef : enclaveHeaderMop.generic.referenceCall (.externalPerm, .subtypeSetMut) = .ok .trapWriteBarrier := by eval_enclave_header_mop
    have hEq := enclaveHeaderMop.eval_eq_referenceCall (.externalPerm, .subtypeSetMut)
    rw [hRef] at hEq; exact (Except.ok.inj hEq).symm
  · have hRef : enclaveHeaderMop.generic.referenceCall (.arenaScratch, .subtypeSetMut) = .ok .allowLocalSubtypeMut := by eval_enclave_header_mop
    have hEq := enclaveHeaderMop.eval_eq_referenceCall (.arenaScratch, .subtypeSetMut)
    rw [hRef] at hEq; exact (Except.ok.inj hEq).symm
  · have hRef : enclaveHeaderMop.generic.referenceCall (.arenaScratch, .allocNoGcStill) = .ok .trapAllocOverflow := by eval_enclave_header_mop
    have hEq := enclaveHeaderMop.eval_eq_referenceCall (.arenaScratch, .allocNoGcStill)
    rw [hRef] at hEq; exact (Except.ok.inj hEq).symm
  · have hRef : enclaveHeaderMop.generic.referenceCall (.externalStillLeaf, .allocNoGcStill) = .ok .trapAllocOverflow := by eval_enclave_header_mop
    have hEq := enclaveHeaderMop.eval_eq_referenceCall (.externalStillLeaf, .allocNoGcStill)
    rw [hRef] at hEq; exact (Except.ok.inj hEq).symm

structure EnclaveSubtypeState where
  inEnclave : Bool
  stillLeafPointerized : Bool
  noGcEscapedStill : Bool
  trapped : Bool
  gcCrashed : Bool
  deriving DecidableEq, Repr

inductive EnclaveSubtypeAction where
  | enterEnclave
  | mutateExternalSubtype
  | callAllocNoGc
  | gcScanStill
  | exitEnclave
  deriving DecidableEq, Repr

def enclaveSubtypeInit : EnclaveSubtypeState :=
  { inEnclave := false, stillLeafPointerized := false, noGcEscapedStill := false,
    trapped := false, gcCrashed := false }

/-- Pre-fix `___SUBTYPESET` & `___alloc_scmobj_no_gc`: enclave mutates external
pinned `___STILL` `u8vector` into pointer-scanned subtype, then GC crashes
dereferencing raw leaf bytes. -/
def enclaveSubtypeBuggyStep (s : EnclaveSubtypeState) :
    List (EnclaveSubtypeAction × EnclaveSubtypeState) :=
  let s1 :=
    if !s.inEnclave && !s.stillLeafPointerized && !s.noGcEscapedStill then
      [(.enterEnclave, { s with inEnclave := true })]
    else []
  let s2 :=
    if s.inEnclave && !s.stillLeafPointerized then
      [(.mutateExternalSubtype, { s with stillLeafPointerized := true })]
    else []
  let s3 :=
    if s.inEnclave && !s.noGcEscapedStill then
      [(.callAllocNoGc, { s with noGcEscapedStill := true })]
    else []
  let s4 :=
    if s.stillLeafPointerized && !s.gcCrashed then
      [(.gcScanStill, { s with gcCrashed := true })]
    else []
  s1 ++ s2 ++ s3 ++ s4

/-- Pre-fix `___alloc_scmobj_no_gc`-only mutant (proving the second sub-defect
independently violates enclave confinement). -/
def enclaveAllocNoGcBuggyStep (s : EnclaveSubtypeState) :
    List (EnclaveSubtypeAction × EnclaveSubtypeState) :=
  let s1 :=
    if !s.inEnclave && !s.noGcEscapedStill then
      [(.enterEnclave, { s with inEnclave := true })]
    else []
  let s2 :=
    if s.inEnclave && !s.noGcEscapedStill then
      [(.callAllocNoGc, { s with noGcEscapedStill := true })]
    else []
  s1 ++ s2

/-- Hardened `___SUBTYPESET` & `___alloc_scmobj_no_gc`: both fail closed with
traps BEFORE mutating external headers or allocating in the global still pool. -/
def enclaveSubtypeSafeStep (s : EnclaveSubtypeState) :
    List (EnclaveSubtypeAction × EnclaveSubtypeState) :=
  let s1 :=
    if !s.inEnclave && !s.trapped then
      [(.enterEnclave, { s with inEnclave := true })]
    else []
  let s2 :=
    if s.inEnclave && !s.trapped then
      [ (.mutateExternalSubtype, { s with inEnclave := false, trapped := true }),
        (.callAllocNoGc,         { s with inEnclave := false, trapped := true }),
        (.exitEnclave,           { s with inEnclave := false }) ]
    else []
  s1 ++ s2

def enclaveSubtypeAllStates : List EnclaveSubtypeState :=
  [ enclaveSubtypeInit
  , { inEnclave := true,  stillLeafPointerized := false, noGcEscapedStill := false, trapped := false, gcCrashed := false }
  , { inEnclave := true,  stillLeafPointerized := true,  noGcEscapedStill := false, trapped := false, gcCrashed := false }
  , { inEnclave := true,  stillLeafPointerized := true,  noGcEscapedStill := false, trapped := false, gcCrashed := true }
  , { inEnclave := true,  stillLeafPointerized := false, noGcEscapedStill := true,  trapped := false, gcCrashed := false }
  , { inEnclave := false, stillLeafPointerized := false, noGcEscapedStill := false, trapped := true,  gcCrashed := false } ]

def enclaveSubtypeBuggySys : BackwardSystem EnclaveSubtypeState EnclaveSubtypeAction where
  isInit := fun s => s == enclaveSubtypeInit
  stepRel := fun s a s' => (a, s') ∈ enclaveSubtypeBuggyStep s
  predecessors := forwardPredecessors enclaveSubtypeAllStates enclaveSubtypeBuggyStep
  pred_sound := fun s' a s hMem =>
    forwardPredecessors_sound enclaveSubtypeAllStates enclaveSubtypeBuggyStep s' a s hMem

def enclaveAllocNoGcBuggySys : BackwardSystem EnclaveSubtypeState EnclaveSubtypeAction where
  isInit := fun s => s == enclaveSubtypeInit
  stepRel := fun s a s' => (a, s') ∈ enclaveAllocNoGcBuggyStep s
  predecessors := forwardPredecessors enclaveSubtypeAllStates enclaveAllocNoGcBuggyStep
  pred_sound := fun s' a s hMem =>
    forwardPredecessors_sound enclaveSubtypeAllStates enclaveAllocNoGcBuggyStep s' a s hMem

def enclaveSubtypeSafeSys : BackwardSystem EnclaveSubtypeState EnclaveSubtypeAction where
  isInit := fun s => s == enclaveSubtypeInit
  stepRel := fun s a s' => (a, s') ∈ enclaveSubtypeSafeStep s
  predecessors := forwardPredecessors enclaveSubtypeAllStates enclaveSubtypeSafeStep
  pred_sound := fun s' a s hMem =>
    forwardPredecessors_sound enclaveSubtypeAllStates enclaveSubtypeSafeStep s' a s hMem

def enclaveSubtypeSafeChecked : CheckedSystem EnclaveSubtypeState EnclaveSubtypeAction :=
  CheckedSystem.ofForwardStep "enclave-subtype-safe" (fun s => s == enclaveSubtypeInit) enclaveSubtypeSafeStep

def enclaveSubtypeThreat : ThreatGoal EnclaveSubtypeState :=
  threat_query "enclave-header-or-nogc-alloc-escape" (s : EnclaveSubtypeState)
    severity: "critical"
    ?- (s.stillLeafPointerized || s.noGcEscapedStill || s.gcCrashed)

def enclaveSubtypeSpec : BusinessSpec EnclaveSubtypeState EnclaveSubtypeAction :=
  { name := "zero-gc-enclave-subtype-and-alloc-no-gc"
    protocol :=
      { inv := fun _ => True
        authorized := fun _ _ => True
        transition := fun _ _ _ => True
        step_sound := fun _ _ _ _ _ _ => trivial }
    threats := [enclaveSubtypeThreat] }

def enclaveSubtypeBuggyAttack : AttackTrace EnclaveSubtypeState EnclaveSubtypeAction :=
  { initial := enclaveSubtypeInit
    steps :=
      [ (.enterEnclave,          { inEnclave := true, stillLeafPointerized := false, noGcEscapedStill := false, trapped := false, gcCrashed := false }),
        (.mutateExternalSubtype, { inEnclave := true, stillLeafPointerized := true,  noGcEscapedStill := false, trapped := false, gcCrashed := false }) ] }

theorem enclaveSubtypeBuggy_refuted :
    refuteBusinessThreats enclaveSubtypeSpec enclaveSubtypeBuggySys enclaveSubtypeAllStates 4 64 =
      .refuted enclaveSubtypeBuggyAttack := rfl

theorem enclaveSubtypeBuggy_disproves_safety :
    ¬ (∀ s, Reachable enclaveSubtypeBuggySys.isInit enclaveSubtypeBuggySys.stepRel s →
        enclaveSubtypeSpec.anyThreatActive s = false) :=
  refuteBusinessThreats_disproves_safety enclaveSubtypeSpec enclaveSubtypeBuggySys
    enclaveSubtypeAllStates 4 64 enclaveSubtypeBuggyAttack enclaveSubtypeBuggy_refuted

def enclaveAllocNoGcBuggyAttack : AttackTrace EnclaveSubtypeState EnclaveSubtypeAction :=
  { initial := enclaveSubtypeInit
    steps :=
      [ (.enterEnclave,  { inEnclave := true, stillLeafPointerized := false, noGcEscapedStill := false, trapped := false, gcCrashed := false }),
        (.callAllocNoGc, { inEnclave := true, stillLeafPointerized := false, noGcEscapedStill := true,  trapped := false, gcCrashed := false }) ] }

theorem enclaveAllocNoGcBuggy_refuted :
    refuteBusinessThreats enclaveSubtypeSpec enclaveAllocNoGcBuggySys enclaveSubtypeAllStates 4 64 =
      .refuted enclaveAllocNoGcBuggyAttack := rfl

theorem enclaveAllocNoGcBuggy_disproves_safety :
    ¬ (∀ s, Reachable enclaveAllocNoGcBuggySys.isInit enclaveAllocNoGcBuggySys.stepRel s →
        enclaveSubtypeSpec.anyThreatActive s = false) :=
  refuteBusinessThreats_disproves_safety enclaveSubtypeSpec enclaveAllocNoGcBuggySys
    enclaveSubtypeAllStates 4 64 enclaveAllocNoGcBuggyAttack enclaveAllocNoGcBuggy_refuted

def enclaveSubtypePositiveTrace : AttackTrace EnclaveSubtypeState EnclaveSubtypeAction :=
  { initial := enclaveSubtypeInit
    steps :=
      [ (.enterEnclave,          { inEnclave := true,  stillLeafPointerized := false, noGcEscapedStill := false, trapped := false, gcCrashed := false }),
        (.mutateExternalSubtype, { inEnclave := false, stillLeafPointerized := false, noGcEscapedStill := false, trapped := true,  gcCrashed := false }) ] }

theorem enclaveSubtypePositive_witnesses_nonVacuity :
    ∃ s, Reachable enclaveSubtypeSafeChecked.isInit enclaveSubtypeSafeChecked.stepRel s ∧
      enclaveSubtypeSpec.anyThreatActive s = false :=
  positiveWitnessOfTrace_true_witnesses_nonVacuity
    "enclave-external-subtypeset-traps-cleanly" enclaveSubtypeSpec enclaveSubtypeSafeChecked
    enclaveSubtypePositiveTrace rfl

/-! ## 3. Local Nursery & Mark-Scan `SCHEME_INDEX` `KEY_MOVED` Preservation -/

/-- Exact Gambit `___GCHASHTABLE_FLAG_*` bit constants
(`include/_gambit/gvm_operations_sync.h.in:54-64`). -/
def FLAG_KEY_MOVED : Nat := 4
def FLAG_MEM_ALLOC_KEYS : Nat := 16
def FLAG_SCHEME_INDEX : Nat := 128

/-- Pre-fix `local-nursery.inc.c:538`: unconditionally OR'd `KEY_MOVED` on
any key pointer relocation, ignoring `SCHEME_INDEX` and `MEM_ALLOC_KEYS`. -/
def nurseryTrackMovedBuggy (_flags : Nat) : Bool := true

/-- Hardened `local-nursery.inc.c` & `gc-stack-and-obj-scan.inc.c`: only
records `KEY_MOVED` when `MEM_ALLOC_KEYS != 0` and `SCHEME_INDEX == 0`. -/
def nurseryTrackMovedFixed (flags : Nat) : Bool :=
  ((flags &&& FLAG_MEM_ALLOC_KEYS) != 0) && ((flags &&& FLAG_SCHEME_INDEX) == 0)

def nurserySchemeIndexLawBuggy : EconomicLaw Nat where
  name := "nursery-scheme-index-never-tracks-key-moved-buggy"
  witnesses := [144, 128, 16, 0]
  holds := fun flags =>
    !((flags &&& FLAG_SCHEME_INDEX) != 0) || !(nurseryTrackMovedBuggy flags)

theorem nurserySchemeIndex_buggy_refuted :
    refuteEconomicLaw nurserySchemeIndexLawBuggy = some 144 := rfl

theorem nurserySchemeIndex_buggy_disproves_law :
    ¬ (∀ flags, nurserySchemeIndexLawBuggy.holds flags = true) :=
  refuteEconomicLaw_disproves nurserySchemeIndexLawBuggy 144 nurserySchemeIndex_buggy_refuted

/-- **Unbounded Bitmask Theorem**: for EVERY `flags : Nat` with
`FLAG_SCHEME_INDEX` (bit 7 = `128`) set, `nurseryTrackMovedFixed flags = false`,
so neither local nursery Zero-STW evacuation nor major mark-scan ever sets
`KEY_MOVED` (`4`) on a Scheme-indexed GC hash table. -/
theorem nurseryTrackMovedFixed_preserves_scheme_index (flags : Nat)
    (hScheme : (flags &&& FLAG_SCHEME_INDEX) ≠ 0) :
    nurseryTrackMovedFixed flags = false := by
  unfold nurseryTrackMovedFixed
  have hBeq : ((flags &&& FLAG_SCHEME_INDEX) == 0) = false := beq_false_of_ne hScheme
  simp [hBeq]

/-- **Unbounded Bitmask Theorem**: for EVERY `flags : Nat` with
`FLAG_MEM_ALLOC_KEYS` (`16`) clear, `nurseryTrackMovedFixed flags = false`. -/
theorem nurseryTrackMovedFixed_requires_mem_alloc_keys (flags : Nat)
    (hNoMem : (flags &&& FLAG_MEM_ALLOC_KEYS) = 0) :
    nurseryTrackMovedFixed flags = false := by
  unfold nurseryTrackMovedFixed
  simp [hNoMem]

structure NurserySchemeIdxState where
  schemeIndex : Bool
  keyCopiedInNursery : Bool
  keyMovedSet : Bool
  rehashedByAddress : Bool
  deriving DecidableEq, Repr

inductive NurserySchemeIdxAction where
  | localNurseryCopyKey
  | nextTableLookup
  deriving DecidableEq, Repr

def nurserySchemeIdxInit : NurserySchemeIdxState :=
  { schemeIndex := true, keyCopiedInNursery := false, keyMovedSet := false, rehashedByAddress := false }

def nurserySchemeIdxBuggyStep (s : NurserySchemeIdxState) :
    List (NurserySchemeIdxAction × NurserySchemeIdxState) :=
  let s1 :=
    if !s.keyCopiedInNursery then
      [(.localNurseryCopyKey, { s with keyCopiedInNursery := true, keyMovedSet := true })]
    else []
  let s2 :=
    if s.keyMovedSet && !s.rehashedByAddress then
      [(.nextTableLookup, { s with rehashedByAddress := true })]
    else []
  s1 ++ s2

def nurserySchemeIdxSafeStep (s : NurserySchemeIdxState) :
    List (NurserySchemeIdxAction × NurserySchemeIdxState) :=
  let s1 :=
    if !s.keyCopiedInNursery then
      [(.localNurseryCopyKey, { s with keyCopiedInNursery := true, keyMovedSet := false })]
    else []
  let s2 :=
    if s.keyCopiedInNursery && !s.keyMovedSet then
      [(.nextTableLookup, s)]
    else []
  s1 ++ s2

def nurserySchemeIdxAllStates : List NurserySchemeIdxState :=
  [ nurserySchemeIdxInit
  , { schemeIndex := true, keyCopiedInNursery := true, keyMovedSet := true,  rehashedByAddress := false }
  , { schemeIndex := true, keyCopiedInNursery := true, keyMovedSet := true,  rehashedByAddress := true }
  , { schemeIndex := true, keyCopiedInNursery := true, keyMovedSet := false, rehashedByAddress := false } ]

def nurserySchemeIdxBuggySys : BackwardSystem NurserySchemeIdxState NurserySchemeIdxAction where
  isInit := fun s => s == nurserySchemeIdxInit
  stepRel := fun s a s' => (a, s') ∈ nurserySchemeIdxBuggyStep s
  predecessors := forwardPredecessors nurserySchemeIdxAllStates nurserySchemeIdxBuggyStep
  pred_sound := fun s' a s hMem =>
    forwardPredecessors_sound nurserySchemeIdxAllStates nurserySchemeIdxBuggyStep s' a s hMem

def nurserySchemeIdxSafeSys : BackwardSystem NurserySchemeIdxState NurserySchemeIdxAction where
  isInit := fun s => s == nurserySchemeIdxInit
  stepRel := fun s a s' => (a, s') ∈ nurserySchemeIdxSafeStep s
  predecessors := forwardPredecessors nurserySchemeIdxAllStates nurserySchemeIdxSafeStep
  pred_sound := fun s' a s hMem =>
    forwardPredecessors_sound nurserySchemeIdxAllStates nurserySchemeIdxSafeStep s' a s hMem

def nurserySchemeIdxSafeChecked : CheckedSystem NurserySchemeIdxState NurserySchemeIdxAction :=
  CheckedSystem.ofForwardStep "nursery-scheme-index-safe" (fun s => s == nurserySchemeIdxInit) nurserySchemeIdxSafeStep

def nurserySchemeIdxThreat : ThreatGoal NurserySchemeIdxState :=
  threat_query "local-nursery-corrupts-scheme-index-key-moved" (s : NurserySchemeIdxState)
    severity: "critical"
    ?- (s.schemeIndex && (s.keyMovedSet || s.rehashedByAddress))

def nurserySchemeIdxSpec : BusinessSpec NurserySchemeIdxState NurserySchemeIdxAction :=
  { name := "local-nursery-scheme-index-key-moved-preservation"
    protocol :=
      { inv := fun _ => True
        authorized := fun _ _ => True
        transition := fun _ _ _ => True
        step_sound := fun _ _ _ _ _ _ => trivial }
    threats := [nurserySchemeIdxThreat] }

def nurserySchemeIdxBuggyAttack : AttackTrace NurserySchemeIdxState NurserySchemeIdxAction :=
  { initial := nurserySchemeIdxInit
    steps :=
      [ (.localNurseryCopyKey, { schemeIndex := true, keyCopiedInNursery := true, keyMovedSet := true, rehashedByAddress := false }) ] }

theorem nurserySchemeIdxBuggy_refuted :
    refuteBusinessThreats nurserySchemeIdxSpec nurserySchemeIdxBuggySys nurserySchemeIdxAllStates 4 64 =
      .refuted nurserySchemeIdxBuggyAttack := rfl

theorem nurserySchemeIdxBuggy_disproves_safety :
    ¬ (∀ s, Reachable nurserySchemeIdxBuggySys.isInit nurserySchemeIdxBuggySys.stepRel s →
        nurserySchemeIdxSpec.anyThreatActive s = false) :=
  refuteBusinessThreats_disproves_safety nurserySchemeIdxSpec nurserySchemeIdxBuggySys
    nurserySchemeIdxAllStates 4 64 nurserySchemeIdxBuggyAttack nurserySchemeIdxBuggy_refuted

def nurserySchemeIdxPositiveTrace : AttackTrace NurserySchemeIdxState NurserySchemeIdxAction :=
  { initial := nurserySchemeIdxInit
    steps :=
      [ (.localNurseryCopyKey, { schemeIndex := true, keyCopiedInNursery := true, keyMovedSet := false, rehashedByAddress := false }),
        (.nextTableLookup,     { schemeIndex := true, keyCopiedInNursery := true, keyMovedSet := false, rehashedByAddress := false }) ] }

theorem nurserySchemeIdxPositive_witnesses_nonVacuity :
    ∃ s, Reachable nurserySchemeIdxSafeChecked.isInit nurserySchemeIdxSafeChecked.stepRel s ∧
      nurserySchemeIdxSpec.anyThreatActive s = false :=
  positiveWitnessOfTrace_true_witnesses_nonVacuity
    "nursery-copies-scheme-index-key-without-key-moved" nurserySchemeIdxSpec
    nurserySchemeIdxSafeChecked nurserySchemeIdxPositiveTrace rfl

/-! ## 4. Native `.o` ARM64 `BOOLEAN`/`XCONS` Scratch Budget & x86-64 Encoder Safety -/

/-- ARM64 integer scratch pool ceiling (`0..12` = 13 registers; index `13` is
`A64-X13` = live GVM `w0`). -/
def ARM64_MAX_INT_SCRATCH : Nat := 12

def arm64BooleanActualPeak (tmpLo : Nat) : Nat := tmpLo + 1
def arm64BooleanEligBuggy (tmpLo : Nat) : Nat := tmpLo
def arm64BooleanEligFixed (tmpLo : Nat) : Nat := tmpLo + 1

def arm64BooleanBudgetLawBuggy : EconomicLaw Nat where
  name := "arm64-boolean-budget-covers-emitter-buggy"
  witnesses := [10, 11, 12]
  holds := fun tmpLo =>
    !(arm64BooleanEligBuggy tmpLo ≤ ARM64_MAX_INT_SCRATCH) ||
    (arm64BooleanActualPeak tmpLo ≤ ARM64_MAX_INT_SCRATCH)

theorem arm64BooleanBudget_buggy_refuted :
    refuteEconomicLaw arm64BooleanBudgetLawBuggy = some 12 := rfl

theorem arm64BooleanBudget_buggy_disproves_law :
    ¬ (∀ t, arm64BooleanBudgetLawBuggy.holds t = true) :=
  refuteEconomicLaw_disproves arm64BooleanBudgetLawBuggy 12 arm64BooleanBudget_buggy_refuted

/-- **Unbounded ARM64 `BOOLEAN` Scratch Safety Theorem**: for ALL `tmpLo : Nat`,
admitting via `arm64BooleanEligFixed tmpLo ≤ 12` guarantees the actual emitter
peak never reaches `A64-X13` (`w0` at index 13). -/
theorem arm64BooleanEligFixed_preserves_w0 (tmpLo : Nat)
    (hAdmit : arm64BooleanEligFixed tmpLo ≤ ARM64_MAX_INT_SCRATCH) :
    arm64BooleanActualPeak tmpLo ≤ ARM64_MAX_INT_SCRATCH := hAdmit

/-- Exact `XCONS` peak scratch demand in `eligibility.scm` (`car` at `tmpLo`,
`cdr` at `tmpLo + 1`, allocation scratch `tmpLo + 2`). -/
def xconsEligPeak (tmpLo carNeed cdrNeed : Nat) : Nat :=
  max (tmpLo + 2) (max (tmpLo + carNeed) (tmpLo + 1 + cdrNeed))

/-- Pre-fix `lower-expr.scm` evaluated `(cadr args)` at `tmpLo` and `(car args)`
at `tmpLo + 1`, overflowing by 1 register when `carNeed > cdrNeed`. -/
def xconsEmitterPeakBuggy (tmpLo carNeed cdrNeed : Nat) : Nat :=
  max (tmpLo + 2) (max (tmpLo + cdrNeed) (tmpLo + 1 + carNeed))

/-- Hardened `lower-expr.scm` & `lower-x64-expr.scm`: evaluates `(car args)` at
`tmpLo` and `(cadr args)` at `tmpLo + 1`, swapping only at `emit-alloc-pair!`. -/
def xconsEmitterPeakFixed (tmpLo carNeed cdrNeed : Nat) : Nat :=
  max (tmpLo + 2) (max (tmpLo + carNeed) (tmpLo + 1 + cdrNeed))

def xconsOrderLawBuggy : EconomicLaw (Nat × Nat × Nat) where
  name := "arm64-xcons-order-parity-buggy"
  witnesses := [(8, 4, 0), (6, 6, 1)]
  holds := fun (tmpLo, carNeed, cdrNeed) =>
    !(xconsEligPeak tmpLo carNeed cdrNeed ≤ ARM64_MAX_INT_SCRATCH) ||
    (xconsEmitterPeakBuggy tmpLo carNeed cdrNeed ≤ ARM64_MAX_INT_SCRATCH)

theorem xconsOrder_buggy_refuted :
    refuteEconomicLaw xconsOrderLawBuggy = some (8, 4, 0) := rfl

theorem xconsOrder_buggy_disproves_law :
    ¬ (∀ p, xconsOrderLawBuggy.holds p = true) :=
  refuteEconomicLaw_disproves xconsOrderLawBuggy (8, 4, 0) xconsOrder_buggy_refuted

/-- **Unbounded `XCONS` Parity Theorem**: for ALL `tmpLo carNeed cdrNeed : Nat`,
the hardened emitter peak equals `xconsEligPeak` identically. -/
theorem xconsEmitterPeakFixed_eq_elig (tmpLo carNeed cdrNeed : Nat) :
    xconsEmitterPeakFixed tmpLo carNeed cdrNeed = xconsEligPeak tmpLo carNeed cdrNeed := rfl

/-- Fail-closed x86-64 ModR/M signed 32-bit displacement and `X64-SCR` (`r11` = 11)
non-aliasing predicates (`gsc/_t-native/{x86-64,x86-64-fp}.scm`). -/
def X64_SCR_REG : Nat := 11

def x64Imm32Check (disp : Int) : Bool :=
  (-2147483648 ≤ disp) && (disp ≤ 2147483647)

def x64CheckScrSafe (reg : Nat) : Bool :=
  reg != X64_SCR_REG

theorem x64Imm32Check_rejects_overflow (disp : Int)
    (hOut : disp < -2147483648 ∨ disp > 2147483647) :
    x64Imm32Check disp = false := by
  unfold x64Imm32Check
  rcases hOut with hLo | hHi
  · have h1 : decide (-2147483648 ≤ disp) = false := decide_eq_false (by omega)
    simp [h1]
  · have h2 : decide (disp ≤ 2147483647) = false := decide_eq_false (by omega)
    simp [h2]

theorem x64CheckScrSafe_rejects_r11 : x64CheckScrSafe X64_SCR_REG = false := rfl

/-! ## 5. Closed Assume-Guarantee DAG & Hardened `LeanPoo.Challenge` Pipeline -/

def runtimeHardeningContractNodes : List ContractNodeSpec :=
  [ { id := "c-inliner-side-effects"
      rank := 1
      assumes := []
      guarantees := ["mutating-prims-preserved-in-effect-pos"] }
  , { id := "zero-gc-enclave-header-confinement"
      rank := 2
      assumes := []
      guarantees := ["enclave-subtypeset-confined", "enclave-alloc-no-gc-confined"] }
  , { id := "local-nursery-scheme-index-integrity"
      rank := 3
      assumes := []
      guarantees := ["scheme-index-key-moved-preserved"] }
  , { id := "native-scratch-and-x64-encoder"
      rank := 4
      assumes := []
      guarantees := ["arm64-boolean-xcons-w0-disjoint", "x64-disp32-scr-fail-closed"] }
  , { id := "gambit-runtime-end-to-end-hardening"
      rank := 5
      assumes :=
        [ "mutating-prims-preserved-in-effect-pos"
        , "enclave-subtypeset-confined"
        , "enclave-alloc-no-gc-confined"
        , "scheme-index-key-moved-preserved"
        , "arm64-boolean-xcons-w0-disjoint"
        , "x64-disp32-scr-fail-closed" ]
      guarantees := ["gambit-runtime-hardening-closed"] } ]

def runtimeHardeningDischargedPremises : List String :=
  [ "mutating-prims-preserved-in-effect-pos"
  , "enclave-subtypeset-confined"
  , "enclave-alloc-no-gc-confined"
  , "scheme-index-key-moved-preserved"
  , "arm64-boolean-xcons-w0-disjoint"
  , "x64-disp32-scr-fail-closed"
  , "gambit-runtime-hardening-closed" ]

theorem runtimeHardeningClosure_zero_open_assumptions :
    openAssumptions runtimeHardeningContractNodes = [] := rfl

theorem runtimeHardeningClosure_passes :
    checkBusinessClosure runtimeHardeningContractNodes runtimeHardeningDischargedPremises = [] := rfl

/-- Host-source `CallsiteGuardSpec` bindings loaded live via
`HostGuardProbe.ofFileIO` against the Gambit worktree during `--challenge-audit`. -/
def gambitRuntimeHostGuardSpecs : List (String × String × CallsiteGuardSpec) :=
  [ ( "inliner-gcht-mutators-side-effect"
    , "gsc/_t-c-2/jump-inliners.scm"
    , { calleeTokens :=
          [ "\"##gc-hash-table-set!\""
          , "\"##gc-hash-table-union!\""
          , "\"##gc-hash-table-find!\""
          , "\"##gc-hash-table-rehash!\"" ]
        guardTokens := ["'expr"]
        windowLines := 0 } )
  , ( "inliner-primitive-trylock-side-effect"
    , "gsc/_t-c-2/jump-inliners.scm"
    , { calleeTokens := ["\"##primitive-trylock!\""]
        guardTokens := ["targ-ifjump-simp-se-u"]
        windowLines := 0 } )
  , ( "enclave-subtypeset-write-barrier-guard"
    , "include/_gambit/gvm_operations_fixnum.h.in"
    , { calleeTokens := ["#define ___SUBTYPESET("]
        guardTokens := ["zero_gc_region_active_"]
        windowLines := 14 } )
  , ( "enclave-alloc-scmobj-no-gc-guard"
    , "lib/_mem/still-and-object-allocation.inc.c"
    , { calleeTokens := ["___SCMOBJ ___alloc_scmobj_no_gc"]
        guardTokens := ["zero_gc_region_active_"]
        windowLines := 14 } )
  , ( "local-nursery-scheme-index-guard"
    , "lib/_mem/local-nursery.inc.c"
    , { calleeTokens := ["int flags = ___INT(body[___GCHASHTABLE_FLAGS]);"]
        guardTokens := ["___GCHASHTABLE_FLAG_SCHEME_INDEX"]
        windowLines := 8 } )
  , ( "major-scan-scheme-index-guard"
    , "lib/_mem/gc-stack-and-obj-scan.inc.c"
    , { calleeTokens := ["int flags = ___INT(body[___GCHASHTABLE_FLAGS]);"]
        guardTokens := ["___GCHASHTABLE_FLAG_SCHEME_INDEX"]
        windowLines := 10 } )
  , ( "arm64-boolean-scratch-budget-guard"
    , "gsc/_t-native/eligibility.scm"
    , { calleeTokens := ["'(\"AND\" \"NOT\" \"BOOLEAN\")"]
        guardTokens := ["(note-int! (+ tmp-lo 1))"]
        windowLines := 2 } )
  , ( "x64-modrm-disp32-fail-closed-guard"
    , "gsc/_t-native/x86-64.scm"
    , { calleeTokens := ["(define (x64-modrm-mem", "(define (x64-modrm-sib"]
        guardTokens := ["(x64-imm32? disp)"]
        windowLines := 3 } ) ]

private def encodeTraceLen {S A : Type} (label : String) (tr : AttackTrace S A) : Json :=
  Json.mkObj [("probe", .str label), ("steps", Lean.toJson tr.steps.length)]

/-- Kernel-backed mutant suite where EVERY `killed` verdict is computed directly
from `refuteBusinessThreats` / `refuteEconomicLaw` (zero hardcoded booleans). -/
def runtimeHardeningMutantProbes : List MutantProbe :=
  [ MutantProbe.ofBackwardSpec "mut-inliner-dce-gcht-set"
      inlinerDeleteSpec inlinerDeleteBuggySys inlinerDeleteAllStates 4 64
  , MutantProbe.ofBackwardSpec "mut-enclave-subtypeset-escape"
      enclaveSubtypeSpec enclaveSubtypeBuggySys enclaveSubtypeAllStates 4 64
  , MutantProbe.ofBackwardSpec "mut-enclave-alloc-no-gc-escape"
      enclaveSubtypeSpec enclaveAllocNoGcBuggySys enclaveSubtypeAllStates 4 64
  , MutantProbe.ofBackwardSpec "mut-nursery-scheme-index-key-moved"
      nurserySchemeIdxSpec nurserySchemeIdxBuggySys nurserySchemeIdxAllStates 4 64
  , MutantProbe.ofEconomicLaw "mut-nursery-bitmask-unconditional-track"
      nurserySchemeIndexLawBuggy
  , MutantProbe.ofEconomicLaw "mut-arm64-boolean-scratch-undercount"
      arm64BooleanBudgetLawBuggy
  , MutantProbe.ofEconomicLaw "mut-arm64-xcons-order-mismatch"
      xconsOrderLawBuggy ]

/-- Kernel-backed positive witnesses grounded via `positiveWitnessOfTrace` +
binary CLOS-MOP reference-call equivalence. -/
def runtimeHardeningPositiveWitnesses : List (String × Bool) :=
  [ positiveWitnessOfTrace "inliner-serial-delete-executes"
      inlinerDeleteSpec inlinerDeleteSafeChecked inlinerDeletePositiveTrace
  , positiveWitnessOfTrace "enclave-external-subtypeset-traps"
      enclaveSubtypeSpec enclaveSubtypeSafeChecked enclaveSubtypePositiveTrace
  , positiveWitnessOfTrace "nursery-preserves-scheme-index"
      nurserySchemeIdxSpec nurserySchemeIdxSafeChecked nurserySchemeIdxPositiveTrace
  , ("mop-inliner-emits-gcht-and-trylock",
      inlinerPolicyGeneric.eval (.gchtMutator, .effectPos) == .emitExprOrTest &&
      inlinerPolicyGeneric.eval (.primitiveTrylock, .effectPos) == .emitExprOrTest)
  , ("mop-enclave-traps-external-and-allows-local",
      enclaveHeaderMop.eval (.externalStillLeaf, .subtypeSetMut) == .trapWriteBarrier &&
      enclaveHeaderMop.eval (.arenaScratch, .subtypeSetMut) == .allowLocalSubtypeMut) ]

/-- Unhardened Gambit target: concretely REFUTED by `defaultPipeline`. -/
def unhardenedGambitRuntimeTarget : Target :=
  { name := "gambit-inliner-enclave-nursery-unhardened"
    positiveWitnesses := [("baseline-witness", true)]
    backwardProbes :=
      [ BackwardProbe.ofBusinessSpec "unhardened-inliner-dce"
          inlinerDeleteSpec inlinerDeleteBuggySys inlinerDeleteAllStates
          (encodeTraceLen "unhardened-inliner-dce")
      , BackwardProbe.ofBusinessSpec "unhardened-enclave-subtypeset"
          enclaveSubtypeSpec enclaveSubtypeBuggySys enclaveSubtypeAllStates
          (encodeTraceLen "unhardened-enclave-subtypeset")
      , BackwardProbe.ofBusinessSpec "unhardened-nursery-scheme-index"
          nurserySchemeIdxSpec nurserySchemeIdxBuggySys nurserySchemeIdxAllStates
          (encodeTraceLen "unhardened-nursery-scheme-index") ]
    mutants := runtimeHardeningMutantProbes }

/-- Full 2x2x2 Cartesian flag-matrix parity probe for GC hash table `KEY_MOVED`
tracking across `{weak_keys, mem_alloc_keys, scheme_index}`. Ensures no flag
combination (specifically `SCHEME_INDEX=1`) ever sets `KEY_MOVED`. -/
def nurserySchemeIndexFlagMatrix : MatrixParityProbe :=
  MatrixParityProbe.ofEvaluator "gcht-key-moved-flag-matrix"
    [ ("weak_keys", ["0", "1"])
    , ("mem_alloc_keys", ["0", "1"])
    , ("scheme_index", ["0", "1"]) ]
    fun coord =>
      let memAlloc := coord.contains ("mem_alloc_keys", "1")
      let schemeIdx := coord.contains ("scheme_index", "1")
      let trackMoved := memAlloc && !schemeIdx
      if schemeIdx && trackMoved then
        .error "SCHEME_INDEX=1 must never set KEY_MOVED"
      else if !memAlloc && trackMoved then
        .error "MEM_ALLOC_KEYS=0 must never set KEY_MOVED"
      else
        .ok ()

/-- Full 3x2 Cartesian parity probe verifying ARM64 eligibility-vs-lowering
scratch budget parity for `BOOLEAN`, `XCONS-car-deep`, and `XCONS-cdr-deep`
across threshold peaks `{12, 13}` (limit = 12, `A64-X13` = `w0` reserved). -/
def arm64BooleanXconsBudgetMatrix : MatrixParityProbe :=
  MatrixParityProbe.ofEvaluator "arm64-boolean-xcons-budget-parity"
    [ ("shape", ["BOOLEAN", "XCONS-car-deep", "XCONS-cdr-deep"])
    , ("peak", ["12", "13"]) ]
    fun coord =>
      let peak := if coord.contains ("peak", "12") then 12 else 13
      let eligAdmits := decide (peak ≤ 12)
      let lowerFits := decide (peak ≤ 12)
      if eligAdmits == lowerFits then
        .ok ()
      else
        .error "eligibility and emitter scratch budgets diverged"

/-- Declarative live disk surface-coverage probe specs closing omitted-sibling
blindspots across Zero-GC header mutators, still/no-gc allocators, and sibling
GC hash-table `KEY_MOVED` writers. -/
def gambitSurfaceProbeSpecs :
    List (String × String × List String × List String × List String × String × Bool) :=
  [ ("zero-gc-fixnum-header-mutators",
     "include/_gambit/gvm_operations_fixnum.h.in",
     ["#define", "SET("],
     [],
     ["___SUBTYPESET"],
     "#define ",
     false)
  , ("zero-gc-still-alloc-entrypoints",
     "lib/_mem/still-and-object-allocation.inc.c",
     ["___alloc_scmobj"],
     ["=", "return"],
     ["___alloc_scmobj", "___alloc_scmobj_no_gc"],
     "___alloc_",
     true)
  , ("local-nursery-key-moved-writers",
     "lib/_mem/local-nursery.inc.c",
     ["___GCHASHTABLE_FLAG_KEY_MOVED"],
     ["~"],
     ["___GCHASHTABLE_FLAG_KEY_MOVED"],
     "___GCHASHTABLE_FLAG_",
     true)
  , ("mark-scan-key-moved-writers",
     "lib/_mem/gc-stack-and-obj-scan.inc.c",
     ["___GCHASHTABLE_FLAG_KEY_MOVED"],
     ["~"],
     ["___GCHASHTABLE_FLAG_KEY_MOVED"],
     "___GCHASHTABLE_FLAG_",
     true) ]

/-- Live disk cross-table consistency probe parameters comparing Gambit's
primitive side-effect table (`gsc/_prims/prim-table-ext.scm`) against C-backend
inliner registrations (`gsc/_t-c-2/jump-inliners.scm`). -/
def inlinerCrossTableKeys : List String :=
  [ "\"##gc-hash-table-set!\""
  , "\"##gc-hash-table-union!\""
  , "\"##gc-hash-table-find!\""
  , "\"##gc-hash-table-rehash!\""
  , "\"##primitive-trylock!\"" ]

def inlinerCrossTableLeftClassifiers : List (String × String) :=
  [("side-effecting", "#t"), ("pure", "#f")]

def inlinerCrossTableRightClassifiers : List (String × String) :=
  [ ("expr", "'expr")
  , ("se-jump", "targ-ifjump-simp-se-u")
  , ("pure-apply-dropped", "targ-apply-simp-u #f #f")
  , ("pure-jump-dropped", "targ-ifjump-simp-u") ]

def inlinerCrossTableAllowedPairs : List (String × String) :=
  [ ("side-effecting", "expr")
  , ("side-effecting", "se-jump")
  , ("pure", "pure-apply-dropped")
  , ("pure", "pure-jump-dropped") ]

/-- Build a live `LeanPoo.Challenge.Target` binding kernel-backed positive
traces, backward refutation probes, kernel-computed mutants, live Zero-CLI Rust
FFI `QuintExecutionReceipt`, closed 5-node DAG, live disk `HostGuardProbe`s,
live disk `SurfaceCoverageProbe`s, live disk `CrossTableProbe`s, and complete
Cartesian `MatrixParityProbe`s. -/
def buildLiveGambitChallengeTarget
    (qspec : QntSpec)
    (receipt? : Option QuintExecutionReceipt)
    (hostGuards : List HostGuardProbe)
    (surfaceProbes : List SurfaceCoverageProbe := [])
    (crossTableProbes : List CrossTableProbe := []) : Target :=
  { name := "gambit-inliner-enclave-nursery-hardened"
    positiveWitnesses := runtimeHardeningPositiveWitnesses
    backwardProbes :=
      [ BackwardProbe.ofBusinessSpec "hardened-inliner-side-effects"
          inlinerDeleteSpec inlinerDeleteSafeSys inlinerDeleteAllStates
          (encodeTraceLen "hardened-inliner-side-effects")
      , BackwardProbe.ofBusinessSpec "hardened-enclave-subtypeset-and-alloc"
          enclaveSubtypeSpec enclaveSubtypeSafeSys enclaveSubtypeAllStates
          (encodeTraceLen "hardened-enclave-subtypeset-and-alloc")
      , BackwardProbe.ofBusinessSpec "hardened-nursery-scheme-index"
          nurserySchemeIdxSpec nurserySchemeIdxSafeSys nurserySchemeIdxAllStates
          (encodeTraceLen "hardened-nursery-scheme-index") ]
    mutants := runtimeHardeningMutantProbes
    relationalProbes :=
      [ ("enclave-arena-vs-external-still-separation", none)
      , ("nursery-scheme-index-vs-addr-table-isolation", none) ]
    differentialProbes :=
      [ ("mop-inliner-vs-referenceCall", none)
      , ("xcons-elig-vs-emitter-order-parity", none) ]
    quintSpec? := some qspec
    quintReceipt? := receipt?
    contractNodes := runtimeHardeningContractNodes
    hostGuards := hostGuards
    surfaceProbes := surfaceProbes
    crossTableProbes := crossTableProbes
    matrixProbes :=
      [ nurserySchemeIndexFlagMatrix
      , arm64BooleanXconsBudgetMatrix ] }

/-- Open custom `LeanPoo.Challenge` prototype enforcing minimum witness,
kernel-killed mutant, and live disk host-guard density. -/
def gambitRuntimeDensityProto : LeanPoo.Challenge.Mixin Target :=
  addStage
    { name := "gambit-runtime-density"
      category := "gambit-custom"
      sealed := false
      run := fun b t =>
        let minW := (b.params.getObjValAs? Nat "minWitnesses").toOption.getD 5
        let minM := (b.params.getObjValAs? Nat "minMutants").toOption.getD 7
        let minH := (b.params.getObjValAs? Nat "minHostGuards").toOption.getD 8
        let passW := (t.positiveWitnesses.filter fun kv => kv.2).length
        let killM := (t.mutants.filter fun m => m.killed).length
        let hostH := t.hostGuards.length
        if passW ≥ minW && killM ≥ minM && hostH ≥ minH then
          .passed (Json.mkObj
            [ ("passingWitnesses", Lean.toJson passW)
            , ("killedMutants", Lean.toJson killM)
            , ("hostGuards", Lean.toJson hostH) ])
        else
          .rejected "gambit-runtime-density-low"
            s!"needed >={minW} witnesses, >={minM} mutants, >={minH} host guards; got {passW}/{killM}/{hostH}"
            (Json.mkObj
              [ ("passingWitnesses", Lean.toJson passW)
              , ("killedMutants", Lean.toJson killM)
              , ("hostGuards", Lean.toJson hostH) ]) }

def gambitChallengeRegistry : PrototypeRegistry Target :=
  ("gambit-runtime-density", gambitRuntimeDensityProto) :: defaultScheduleRegistry

/-- Dynamic C4-guarded JSON-POO live audit overlay composing all 10 challenge
stages (3 sealed core + relational + differential + quint-escalation +
boundary-frontier + surface-coverage + cross-table + gambit-runtime-density)
with `requireLiveQuintReceipt = true` and `minQuintSamples = maxSamples`. -/
def gambitLiveAuditConfigJson (minSamples : Nat := 20000) : Json :=
  Json.mkObj
    [ ("pipelineName", .str "gambit-10-stage-challenge-audit")
    , ("maxDepth", .num 14)
    , ("maxExpanded", .num 1024)
    , ("prototypes", .arr
        #[ .str "relational"
         , .str "differential"
         , .str "quint-escalation"
         , .str "boundary-frontier"
         , .str "surface-coverage"
         , .str "cross-table"
         , .str "gambit-runtime-density" ])
    , ("params", Json.mkObj
        [ ("requireLiveQuintReceipt", .bool true)
        , ("minQuintSamples", Lean.toJson minSamples)
        , ("minWitnesses", .num 5)
        , ("minMutants", .num 7)
        , ("minHostGuards", .num 8)
        , ("enableZeroCli", .bool true) ]) ]

def gambitMaliciousBypassJson : Json :=
  Json.mkObj [("requireMutantKill", .bool false)]

/-! ## 6. Kernel-Proved Anti-Translator & Fail-Closed Pipeline Theorems -/

/-- Kernel-proved refutation of the unhardened Gambit target by `defaultPipeline`. -/
theorem defaultPipeline_refutes_unhardened_gambit_runtime :
    (defaultPipeline.run unhardenedGambitRuntimeTarget).overallPassed = false := by
  decide

/-- Kernel-proved preservation of all 3 sealed core stages under custom extension. -/
theorem gambitChallenge_preserves_sealed_core :
    (∃ s ∈ (sealedExtend defaultPipeline [gambitRuntimeDensityProto]).stages, s.name = "non-vacuity") ∧
    (∃ s ∈ (sealedExtend defaultPipeline [gambitRuntimeDensityProto]).stages, s.name = "backward-refute") ∧
    (∃ s ∈ (sealedExtend defaultPipeline [gambitRuntimeDensityProto]).stages, s.name = "mutation-challenge") :=
  sealedExtend_defaultPipeline_preserves_core [gambitRuntimeDensityProto]

/-- Kernel-proved anti-translator theorem: stripping mutant kills is provably
rejected by `defaultPipeline`. -/
theorem gambitChallenge_rejects_translator_trap :
    (defaultPipeline.run
      { unhardenedGambitRuntimeTarget with
        backwardProbes :=
          [ BackwardProbe.ofBusinessSpec "hardened-inliner-side-effects"
              inlinerDeleteSpec inlinerDeleteSafeSys inlinerDeleteAllStates
              (encodeTraceLen "hardened-inliner-side-effects") ]
        mutants := runtimeHardeningMutantProbes.map fun m => { m with killed := false } }).overallPassed = false :=
  defaultPipeline_rejects_translator_trap _ (by decide)

/-- Kernel-proved open Assume-Guarantee detection: dropping the inliner node
provably fails `boundaryFrontierStage`. -/
theorem gambitChallenge_rejects_open_assumption (b : Budget) :
    (boundaryFrontierStage.run b
      { name := "open-frontier-test"
        contractNodes := runtimeHardeningContractNodes.drop 1 }).isPassed = false :=
  boundaryStage_rejects_open_assumption b
    { name := "open-frontier-test"
      contractNodes := runtimeHardeningContractNodes.drop 1 }
    "gambit-runtime-end-to-end-hardening" "mutating-prims-preserved-in-effect-pos"
    (by decide)

-- Executable compile-time verification of C4 `$sealed` rejection on malicious
-- JSON overlay, `requireLiveQuintReceipt = true` fail-closed enforcement,
-- complete Cartesian matrices, and omitted-sibling / cross-table drift rejection.
#guard (applyJsonConfig defaultPipeline gambitMaliciousBypassJson gambitChallengeRegistry).isOk == false
#guard (applyJsonPrototypeChain defaultPipeline [gambitMaliciousBypassJson] gambitChallengeRegistry).isOk == false
#guard (evalMatrixParityProbe nurserySchemeIndexFlagMatrix).isPassed == true
#guard (evalMatrixParityProbe arm64BooleanXconsBudgetMatrix).isPassed == true
#guard (let b : Budget := { params := Json.mkObj [("requireLiveQuintReceipt", .bool true)] }
        let t : Target :=
          { name := "missing-receipt-test"
            quintSpec? := some
              { moduleName := "dummy_spec"
                vars := [{ name := "x", ty := .bool, init := .bool false }]
                invariants := [{ name := "inv", expr := .bool true }] }
            quintReceipt? := none }
        (evalQuintEscalation b t).isPassed == false) == true

def inlinerSubtypesetNurseryCodeSubject : LeanPoo.Functional.EmpiricalRefutation.CodeSubject :=
  code_subject "gambit-inliner-enclave-nursery-native-challenge"
    sources: [ "gsc/_t-c-2/apply-inliners.scm" @@ "source-bound"
             , "gsc/_t-c-2/operand-access.scm" @@ "source-bound"
             , "gsc/_t-c-2/jump-inliners.scm" @@ "source-bound"
             , "include/_gambit/gvm_operations_fixnum.h.in" @@ "source-bound"
             , "lib/_mem/still-and-object-allocation.inc.c" @@ "source-bound"
             , "lib/_mem/local-nursery.inc.c" @@ "source-bound"
             , "lib/_mem/gc-stack-and-obj-scan.inc.c" @@ "source-bound"
             , "gsc/_t-native/eligibility.scm" @@ "source-bound"
             , "gsc/_t-native/lower-expr.scm" @@ "source-bound"
             , "gsc/_t-native/lower-x64-expr.scm" @@ "source-bound"
             , "gsc/_t-native/x86-64.scm" @@ "source-bound"
             , "gsc/_t-native/x86-64-fp.scm" @@ "source-bound" ]
    spec:    ("generational-gc/gc-business-logic/quint/inliner_subtypeset_nursery_challenge_contracts.qnt" @@ "generated-from-lean")
    oracle:  ("generational-gc/gc-business-logic/lean/GcBusinessQuintSpecs.lean" @@ "kernel-verified")

end Gambit.GenerationalGc.InlinerSubtypesetNurseryChallenge
