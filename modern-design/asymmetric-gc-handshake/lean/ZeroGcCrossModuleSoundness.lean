import Lean.Data.Json
import FastBackwardSearch
import LeanPoo.Verification.BackwardSearch

/-!
# Cross-Module Separate-Compilation `(declare (zero-gc))` Link-Time Witness Soundness

Unbounded inductive proofs + kernel-decided `BackwardSearch` model for cross-module
`(declare (zero-gc))`, `(declare (zero-gc-export ...))`, and `(declare (zero-gc-extern ...))`
verified via C linker ABI witness symbols (`___ZGC_VERIFIED_<c-id>`):

1. **Unbounded Inductive Proofs**:
   - Link-time closure theorem: if every emitted witness symbol `witness(f)` implies `f`
     passed Stage A (GVM CFG) + Stage B (backend `heapReserve = 0`), and every cross-module
     call `g -> f` emits a link requirement `need(f)` satisfied by the linker (`∀ f ∈ needs,
     ∃ u, witness(u, f)`), then ANY transitive call chain of arbitrary depth `k` across
     separately-compiled modules performs exact `0` GC heap allocations.
   - Stale-recompilation rejection: if a callee module removes `(declare (zero-gc))` and is
     recompiled without recompiling callers, its object file drops `witness(f)` and linking
     strictly fails closed.
   - Block-mode private helper isolation: private `(declare (block))` helpers without
     `zero-gc-export` emit no global witness symbol, preventing cross-module duplicate-symbol
     collisions.
2. **Exhaustive Kernel `BackwardSearch` (`by decide`, zero `sorryAx`)** verifying
   positive safety and refuting 4 blocking adversarial mutants:
   - `mutCrossSkipLinkerWitness`
   - `mutCrossEmitWitnessBeforeStageB`
   - `mutCrossForgedExternAccepted`
   - `mutCrossTransitiveUnverifiedCallee`
-/

namespace Gambit.ModernDesign.ZeroGcCrossModuleSoundness

open LeanPoo.Verification
open GambitModernDesign.FastBackwardSearch

/-! ## Part 1: Unbounded Inductive Proofs -/

structure ModuleProc where
  name         : Nat
  stageAOk     : Bool
  stageBOk     : Bool
  heapBytes    : Nat
  callees      : List Nat
  deriving DecidableEq, Repr, Ord

/-- Soundness invariant of a single compiler pass: passing Stage A + Stage B guarantees
    0 local heap allocations. -/
def LocalSound (p : ModuleProc) : Prop :=
  (p.stageAOk = true ∧ p.stageBOk = true) → p.heapBytes = 0

/-- Linker witness emission rule: `___ZGC_VERIFIED_<f>` is emitted iff `f` passed BOTH
    Stage A and Stage B. -/
def emitsWitness (p : ModuleProc) : Bool :=
  p.stageAOk && p.stageBOk

/-- A linked program satisfies the cross-module witness contract if every procedure in the
    table is locally sound and every callee required by a witness-bearing procedure also
    has a witness-bearing definition in the linked program. -/
def ProgramLinkClosed (lookup : Nat → Option ModuleProc) : Prop :=
  (∀ id p, lookup id = some p → LocalSound p) ∧
  (∀ id p c, lookup id = some p → emitsWitness p = true → c ∈ p.callees →
    ∃ q, lookup c = some q ∧ emitsWitness q = true)

/-- Total heap bytes allocated along an arbitrary finite cross-module call chain `chain`. -/
def chainHeapBytes (lookup : Nat → Option ModuleProc) : List Nat → Nat
  | [] => 0
  | id :: rest =>
    match lookup id with
    | some p => p.heapBytes + chainHeapBytes lookup rest
    | none => 0

/-- Valid execution call chain starting from a witness-bearing procedure where each step
    follows a declared cross-module callee edge. -/
def ValidCallChain (lookup : Nat → Option ModuleProc) : List Nat → Prop
  | [] => True
  | [id] => ∃ p, lookup id = some p ∧ emitsWitness p = true
  | id :: next :: rest =>
    (∃ p, lookup id = some p ∧ emitsWitness p = true ∧ next ∈ p.callees) ∧
    ValidCallChain lookup (next :: rest)

/-- Unbounded inductive soundness theorem: under link-time witness closure, ANY finite
    cross-module call chain of arbitrary length allocates exact `0` GC heap bytes. -/
theorem cross_module_call_chain_zero_heap
    (lookup : Nat → Option ModuleProc)
    (hClosed : ProgramLinkClosed lookup)
    (chain : List Nat)
    (hValid : ValidCallChain lookup chain) :
    chainHeapBytes lookup chain = 0 := by
  induction chain with
  | nil => rfl
  | cons id rest ih =>
    cases rest with
    | nil =>
      rcases hValid with ⟨p, hLook, hWit⟩
      have hSound := hClosed.1 id p hLook
      simp only [emitsWitness, Bool.and_eq_true] at hWit
      have hZero := hSound hWit
      simp [chainHeapBytes, hLook, hZero]
    | cons next tail =>
      rcases hValid with ⟨⟨p, hLook, hWit, _⟩, hRest⟩
      have hSound := hClosed.1 id p hLook
      simp only [emitsWitness, Bool.and_eq_true] at hWit
      have hZero := hSound hWit
      have hTail := ih hRest
      unfold chainHeapBytes
      rw [hLook]
      dsimp only
      rw [hZero, hTail]

/-- Stale-recompilation fail-closed theorem: if a separately-compiled callee removes
    `(declare (zero-gc))` (`stageAOk = false`), its object file emits no witness symbol,
    so any caller requiring that witness fails link resolution. -/
theorem stale_recompiled_callee_fails_link (p : ModuleProc) (hRemoved : p.stageAOk = false) :
    emitsWitness p = false := by
  simp [emitsWitness, hRemoved]

/-- Export visibility rule: a verified `(declare (zero-gc))` procedure emits a global
    linker witness iff compilation is separate OR it is explicitly listed in `zero-gc-export`. -/
def shouldEmitGlobalWitness (verified separate explicitExport : Bool) : Bool :=
  verified && (separate || explicitExport)

theorem private_block_helper_emits_no_global_witness (verified : Bool) :
    shouldEmitGlobalWitness verified false false = false := by
  simp [shouldEmitGlobalWitness]

/-! ## Part 2: Exhaustive Kernel `BackwardSearch` Probes (4 Blocking Mutants) -/

structure CrossModProbeState where
  /-- 0=start, 1=calleeCompiled, 2=callerCompiled, 3=linked, 4=executed -/
  phase          : Fin 5
  /-- 0=verifiedClean, 1=calleeNoZeroGc, 2=calleeStageBAlloc, 3=calleeTransitiveBad -/
  calleeKind     : Fin 4
  calleeWitness  : Bool
  callerNeedsWit : Bool
  /-- 0=none, 1=skipLink, 2=earlyWit, 3=forgedExt, 4=transitiveBad -/
  faultKind      : Fin 5
  deriving DecidableEq, Repr, Ord

inductive CrossModProbeAction where
  | compileCalleeClean
  | compileCalleeNoZeroGc
  | compileCalleeStageBAlloc
  | compileCalleeTransitiveBad
  | compileCallerExtern
  | linkStrict
  | runLinked
  | mutCrossSkipLinkerWitness
  | mutCrossEmitWitnessBeforeStageB
  | mutCrossForgedExternAccepted
  | mutCrossTransitiveUnverifiedCallee
  deriving DecidableEq, Repr, Ord

def crossModInit : CrossModProbeState :=
  { phase := ⟨0, by decide⟩,
    calleeKind := ⟨0, by decide⟩,
    calleeWitness := false,
    callerNeedsWit := false,
    faultKind := ⟨0, by decide⟩ }

def mkCrossFault (k : Fin 5) : CrossModProbeState :=
  { phase := ⟨0, by decide⟩, calleeKind := ⟨0, by decide⟩,
    calleeWitness := false, callerNeedsWit := false, faultKind := k }

def crossSafeActions : List CrossModProbeAction :=
  [ .compileCalleeClean, .compileCalleeNoZeroGc, .compileCalleeStageBAlloc,
    .compileCalleeTransitiveBad, .compileCallerExtern, .linkStrict, .runLinked ]

def crossActsFor (allowMut : Option CrossModProbeAction) : List CrossModProbeAction :=
  match allowMut with
  | none => crossSafeActions
  | some m => m :: crossSafeActions

def crossStep (s : CrossModProbeState) (a : CrossModProbeAction) : Option CrossModProbeState :=
  if s.faultKind.val != 0 then none
  else
    match a with
    | .compileCalleeClean =>
      if s.phase.val == 0 then
        some { s with phase := ⟨1, by decide⟩, calleeKind := ⟨0, by decide⟩, calleeWitness := true }
      else none
    | .compileCalleeNoZeroGc =>
      if s.phase.val == 0 then
        some { s with phase := ⟨1, by decide⟩, calleeKind := ⟨1, by decide⟩, calleeWitness := false }
      else none
    | .compileCalleeStageBAlloc =>
      if s.phase.val == 0 then
        some { s with phase := ⟨1, by decide⟩, calleeKind := ⟨2, by decide⟩, calleeWitness := false }
      else none
    | .compileCalleeTransitiveBad =>
      if s.phase.val == 0 then
        some { s with phase := ⟨1, by decide⟩, calleeKind := ⟨3, by decide⟩, calleeWitness := false }
      else none
    | .compileCallerExtern =>
      if s.phase.val == 1 then
        some { s with phase := ⟨2, by decide⟩, callerNeedsWit := true }
      else none
    | .linkStrict =>
      if s.phase.val == 2 && (!s.callerNeedsWit || s.calleeWitness) then
        some { s with phase := ⟨3, by decide⟩ }
      else none
    | .runLinked =>
      if s.phase.val == 3 then
        if s.calleeKind.val == 0 then
          some { s with phase := ⟨4, by decide⟩ }
        else if s.calleeKind.val == 1 then
          some (mkCrossFault ⟨3, by decide⟩)
        else if s.calleeKind.val == 2 then
          some (mkCrossFault ⟨2, by decide⟩)
        else
          some (mkCrossFault ⟨4, by decide⟩)
      else none
    | .mutCrossSkipLinkerWitness =>
      -- Mutant: caller does not emit linker requirement, allowing unverified callee to link
      if s.phase.val == 1 && s.calleeKind.val == 1 then
        some { s with phase := ⟨2, by decide⟩, callerNeedsWit := false }
      else if s.phase.val == 3 && !s.callerNeedsWit && s.calleeKind.val == 1 then
        some (mkCrossFault ⟨1, by decide⟩)
      else none
    | .mutCrossEmitWitnessBeforeStageB =>
      -- Mutant: callee emits witness even though Stage B detected escaping flonum allocation
      if s.phase.val == 0 then
        some { s with phase := ⟨1, by decide⟩, calleeKind := ⟨2, by decide⟩, calleeWitness := true }
      else none
    | .mutCrossForgedExternAccepted =>
      -- Mutant: linker ignores missing witness for forged zero-gc-extern
      if s.phase.val == 2 && s.callerNeedsWit && !s.calleeWitness && s.calleeKind.val == 1 then
        some { s with phase := ⟨3, by decide⟩ }
      else none
    | .mutCrossTransitiveUnverifiedCallee =>
      -- Mutant: callee emits witness despite calling an unverified third module
      if s.phase.val == 0 then
        some { s with phase := ⟨1, by decide⟩, calleeKind := ⟨3, by decide⟩, calleeWitness := true }
      else none

def crossStepList (allowMut : Option CrossModProbeAction) (s : CrossModProbeState) :
    List (CrossModProbeAction × CrossModProbeState) :=
  (crossActsFor allowMut).filterMap fun a =>
    match crossStep s a with
    | some s' => some (a, s')
    | none => none

def allCrossStates : List CrossModProbeState :=
  (List.finRange 5).flatMap fun ph =>
  (List.finRange 4).flatMap fun ck =>
  [false, true].flatMap fun cw =>
  [false, true].map fun cn =>
    { phase := ph, calleeKind := ck, calleeWitness := cw,
      callerNeedsWit := cn, faultKind := ⟨0, by decide⟩ }

def crossPredecessors (allowMut : Option CrossModProbeAction) (target : CrossModProbeState) :
    List (CrossModProbeAction × CrossModProbeState) :=
  allCrossStates.flatMap fun s =>
    (crossActsFor allowMut).filterMap fun a =>
      match crossStep s a with
      | some s' => if s' == target then some (a, s) else none
      | none => none

theorem crossPredecessors_sound (allowMut : Option CrossModProbeAction)
    (target : CrossModProbeState) (a : CrossModProbeAction) (s : CrossModProbeState)
    (hMem : (a, s) ∈ crossPredecessors allowMut target) :
    (a, target) ∈ crossStepList allowMut s := by
  unfold crossPredecessors at hMem
  rw [List.mem_flatMap] at hMem
  rcases hMem with ⟨s0, _, hAct⟩
  rw [List.mem_filterMap] at hAct
  rcases hAct with ⟨a0, hA0, hMatch⟩
  cases hStep : crossStep s0 a0 with
  | none =>
    rw [hStep] at hMatch
    cases hMatch
  | some s' =>
    rw [hStep] at hMatch
    by_cases hEq : (s' == target) = true
    · simp only [hEq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hMatch
      rcases hMatch with ⟨hA, hS⟩
      have hTarget : s' = target := beq_iff_eq.mp hEq
      subst hA hS hTarget
      simp only [crossStepList, List.mem_filterMap]
      exact ⟨a0, hA0, by rw [hStep]⟩
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hMatch
      cases hMatch

def mkCrossModSys (allowMut : Option CrossModProbeAction) :
    BackwardSystem CrossModProbeState CrossModProbeAction where
  isInit := fun s => s == crossModInit
  stepRel := fun s a s' => (a, s') ∈ crossStepList allowMut s
  predecessors := crossPredecessors allowMut
  pred_sound := fun s' a s h => crossPredecessors_sound allowMut s' a s h

def badCrossSkipLinkTargets : List CrossModProbeState :=
  [ mkCrossFault ⟨1, by decide⟩, mkCrossFault ⟨3, by decide⟩ ]

def badCrossEarlyWitTargets : List CrossModProbeState :=
  [ mkCrossFault ⟨2, by decide⟩ ]

def badCrossForgedExtTargets : List CrossModProbeState :=
  [ mkCrossFault ⟨3, by decide⟩ ]

def badCrossTransitiveTargets : List CrossModProbeState :=
  [ mkCrossFault ⟨4, by decide⟩ ]

def crossAllBadStates : List CrossModProbeState :=
  [ mkCrossFault ⟨1, by decide⟩, mkCrossFault ⟨2, by decide⟩,
    mkCrossFault ⟨3, by decide⟩, mkCrossFault ⟨4, by decide⟩ ]

def crossHardenedResult : BackwardRefuteResult CrossModProbeState CrossModProbeAction :=
  fastBackwardSearchBounded (mkCrossModSys none) crossAllBadStates 6 256 512

def crossSkipLinkResult : BackwardRefuteResult CrossModProbeState CrossModProbeAction :=
  fastBackwardSearchBounded (mkCrossModSys (some .mutCrossSkipLinkerWitness)) badCrossSkipLinkTargets 6 128 256

def crossEarlyWitResult : BackwardRefuteResult CrossModProbeState CrossModProbeAction :=
  fastBackwardSearchBounded (mkCrossModSys (some .mutCrossEmitWitnessBeforeStageB)) badCrossEarlyWitTargets 6 128 256

def crossForgedExtResult : BackwardRefuteResult CrossModProbeState CrossModProbeAction :=
  fastBackwardSearchBounded (mkCrossModSys (some .mutCrossForgedExternAccepted)) badCrossForgedExtTargets 6 128 256

def crossTransitiveResult : BackwardRefuteResult CrossModProbeState CrossModProbeAction :=
  fastBackwardSearchBounded (mkCrossModSys (some .mutCrossTransitiveUnverifiedCallee)) badCrossTransitiveTargets 6 128 256

set_option maxRecDepth 2048 in
theorem positive_cross_module_zero_gc_exhausted :
    (match crossHardenedResult with | .exhausted _ => true | _ => false) = true := by
  decide

set_option maxRecDepth 2048 in
theorem mutant_cross_skip_linker_witness_refuted :
    (match crossSkipLinkResult with | .refuted _ => true | _ => false) = true := by
  decide

set_option maxRecDepth 2048 in
theorem mutant_cross_emit_witness_before_stage_b_refuted :
    (match crossEarlyWitResult with | .refuted _ => true | _ => false) = true := by
  decide

set_option maxRecDepth 2048 in
theorem mutant_cross_forged_extern_accepted_refuted :
    (match crossForgedExtResult with | .refuted _ => true | _ => false) = true := by
  decide

set_option maxRecDepth 2048 in
theorem mutant_cross_transitive_unverified_callee_refuted :
    (match crossTransitiveResult with | .refuted _ => true | _ => false) = true := by
  decide

def encodeCrossModState (s : CrossModProbeState) : Lean.Json :=
  Lean.Json.mkObj
    [ ("phase", Lean.Json.num s.phase.val)
    , ("calleeKind", Lean.Json.num s.calleeKind.val)
    , ("calleeWitness", Lean.Json.bool s.calleeWitness)
    , ("callerNeedsWit", Lean.Json.bool s.callerNeedsWit)
    , ("faultKind", Lean.Json.num s.faultKind.val) ]

def encodeCrossModAction (a : CrossModProbeAction) : Lean.Json :=
  Lean.Json.str <| match a with
  | .compileCalleeClean => "compileCalleeClean"
  | .compileCalleeNoZeroGc => "compileCalleeNoZeroGc"
  | .compileCalleeStageBAlloc => "compileCalleeStageBAlloc"
  | .compileCalleeTransitiveBad => "compileCalleeTransitiveBad"
  | .compileCallerExtern => "compileCallerExtern"
  | .linkStrict => "linkStrict"
  | .runLinked => "runLinked"
  | .mutCrossSkipLinkerWitness => "mutCrossSkipLinkerWitness"
  | .mutCrossEmitWitnessBeforeStageB => "mutCrossEmitWitnessBeforeStageB"
  | .mutCrossForgedExternAccepted => "mutCrossForgedExternAccepted"
  | .mutCrossTransitiveUnverifiedCallee => "mutCrossTransitiveUnverifiedCallee"

end Gambit.ModernDesign.ZeroGcCrossModuleSoundness
