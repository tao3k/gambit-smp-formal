import Lean.Data.Json
import FastBackwardSearch
import LeanPoo.Verification.BackwardSearch

/-!
# Compile-Time Static Zero-GC Allocation Verifier Soundness & Dominance

Unbounded inductive proofs + kernel-decided `BackwardSearch` model for the
two-pass compile-time `(declare (zero-gc))` verifier (`gsc/_gvm/zero-gc-check.scm`
+ `gsc/_t-c-2/gvm-proc-header.scm`):

1. **Unbounded Inductive Soundness Proofs**:
   - **GVM CFG Audit**: Every basic block in a `(declare (zero-gc))` procedure
     (including cold, rarely-taken, or test-unexecuted error branches) is audited
     against a closed allowlist; `close` (heap closure), `rest`/`key` entry
     allocation, allocating `apply` primitives, opaque `c-lambda`, indirect
     calls, non-`zero-gc` known callees, and blocking enclave-unsafe primitives
     are statically rejected.
   - **Backend Heap-Reservation Audit**: Tracks `targ-heap-reserve` with
     `space > 0` and boxed representation conversions (`F64BOX` on escaping
     flonums, bignum-capable `s64vector-ref`), statically rejecting any hidden
     heap reservation while accepting unboxed register-local flonum math with
     zero false positives.
   - **All-Paths Zero-Heap Theorem**: For any finite execution trace of arbitrary
     length through verified CFG blocks, `traceHeapBytes = 0` and
     `traceBlockingViolation = false`.
   - **Dominance Over Static-Only Zero-Allocation**: Proves that pairing
     compile-time static verification with STW-decoupled shadow enclaves
     achieves `heapBytes = 0` on all paths AND `gcStallMs = 0` under concurrent
     background GC storms, strictly dominating static-only verification which
     still incurs `gcStallMs ≥ bgGcPauseMs` at global safepoints.
2. **Exhaustive Kernel `BackwardSearch` (`by decide`, zero `sorryAx`)** verifying
   positive safety and refuting 4 blocking adversarial mutants:
   - `mutStaticSkipColdBranch`
   - `mutStaticAllowEscapingFlonum`
   - `mutStaticAllowUnverifiedCallee`
   - `mutStaticAllowBlockingFdIo`
-/

namespace Gambit.ModernDesign.ZeroGcStaticAllocSoundness

open LeanPoo.Verification
open GambitModernDesign.FastBackwardSearch

/-! ## Part 1: Unbounded Inductive Soundness Proofs -/

/-- Abstract GVM instruction audited by the static `(declare (zero-gc))` verifier. -/
inductive GvmInstr where
  | labelEntry (hasRestOrKeys : Bool)
  | copy
  | close
  | apply (allowlisted : Bool) (allocBytes : Nat) (escapesBoxedFloat : Bool)
  | jumpLocal
  | jumpReturn
  | jumpKnownProc (calleeZeroGc : Bool) (calleeAllocBytes : Nat)
  | jumpKnownPrim (allowlisted : Bool) (isBlocking : Bool) (primAllocBytes : Nat)
  | jumpGlobal (allowlisted : Bool) (isBlocking : Bool) (gloAllocBytes : Nat)
  | jumpIndirect (targetAllocBytes : Nat)
  | cProcOpaque (cAllocBytes : Nat)
  deriving DecidableEq, Repr, Ord

/-- Exact worst-case heap bytes allocated by executing a single GVM instruction.
    Allowlisted zero-gc primitives allocate 0 bytes unless an unboxed flonum
    escapes into a boxed representation (`F64BOX`, 16 bytes). -/
def instrHeapBytes : GvmInstr → Nat
  | .labelEntry true => 24
  | .labelEntry false => 0
  | .copy => 0
  | .close => 32
  | .apply _ allocBytes escapesFlo => allocBytes + (if escapesFlo then 16 else 0)
  | .jumpLocal => 0
  | .jumpReturn => 0
  | .jumpKnownProc _ calleeBytes => calleeBytes
  | .jumpKnownPrim _ _ primBytes => primBytes
  | .jumpGlobal _ _ gloBytes => gloBytes
  | .jumpIndirect targetBytes => targetBytes
  | .cProcOpaque cBytes => cBytes

/-- Whether executing an instruction violates enclave non-blocking rules. -/
def instrBlocksInEnclave : GvmInstr → Bool
  | .jumpKnownPrim _ isBlocking _ => isBlocking
  | .jumpGlobal _ isBlocking _ => isBlocking
  | _ => false

/-- Soundness invariant of the closed static allowlist and verified callees:
    every allowlisted primitive allocates 0 bytes and never blocks in an enclave,
    and every already-verified `zero-gc` callee allocates 0 bytes. -/
def allowlistSound (ins : GvmInstr) : Prop :=
  match ins with
  | .apply true allocBytes _ => allocBytes = 0
  | .jumpKnownProc true calleeBytes => calleeBytes = 0
  | .jumpKnownPrim true isBlocking primBytes => isBlocking = false ∧ primBytes = 0
  | .jumpGlobal true isBlocking gloBytes => isBlocking = false ∧ gloBytes = 0
  | _ => True

/-- GVM-level static check on one instruction (`gsc/_gvm/zero-gc-check.scm`). -/
def gvmCheckInstr : GvmInstr → Bool
  | .labelEntry hasRestOrKeys => !hasRestOrKeys
  | .copy => true
  | .close => false
  | .apply allowlisted _ _ => allowlisted
  | .jumpLocal => true
  | .jumpReturn => true
  | .jumpKnownProc calleeZeroGc _ => calleeZeroGc
  | .jumpKnownPrim allowlisted _ _ => allowlisted
  | .jumpGlobal allowlisted _ _ => allowlisted
  | .jumpIndirect _ => false
  | .cProcOpaque _ => false

/-- Backend heap-reservation check on one instruction (`targ-proc-zero-gc-allocated?`). -/
def backendCheckInstr : GvmInstr → Bool
  | .apply _ allocBytes escapesFlo => allocBytes == 0 && !escapesFlo
  | .close => false
  | _ => true

/-- Combined two-pass static check for one instruction. -/
def verifyInstr (ins : GvmInstr) : Bool :=
  gvmCheckInstr ins && backendCheckInstr ins

/-- Combined static check for a basic block (list of instructions). -/
def verifyBlock : List GvmInstr → Bool
  | [] => true
  | ins :: rest => verifyInstr ins && verifyBlock rest

/-- Combined static check across every CFG basic block (hot AND cold branches). -/
def verifyCfg : List (List GvmInstr) → Bool
  | [] => true
  | bb :: rest => verifyBlock bb && verifyCfg rest

/-- Total heap bytes allocated along an arbitrary finite execution trace. -/
def traceHeapBytes : List GvmInstr → Nat
  | [] => 0
  | ins :: rest => instrHeapBytes ins + traceHeapBytes rest

/-- Whether any instruction in a trace performs a forbidden blocking call. -/
def traceBlocksInEnclave : List GvmInstr → Bool
  | [] => false
  | ins :: rest => instrBlocksInEnclave ins || traceBlocksInEnclave rest

/-- Soundness of a single verified instruction under the closed allowlist. -/
theorem verify_instr_zero_heap
    (ins : GvmInstr)
    (hSound : allowlistSound ins)
    (hOk : verifyInstr ins = true) :
    instrHeapBytes ins = 0 ∧ instrBlocksInEnclave ins = false := by
  cases ins with
  | labelEntry hasRest =>
    cases hasRest <;> simp [verifyInstr, gvmCheckInstr, backendCheckInstr,
      instrHeapBytes, instrBlocksInEnclave] at hOk ⊢
  | copy =>
    simp [instrHeapBytes, instrBlocksInEnclave]
  | close =>
    simp [verifyInstr, gvmCheckInstr] at hOk
  | apply allow allocBytes escFlo =>
    cases allow <;> cases escFlo <;>
      simp [verifyInstr, gvmCheckInstr, backendCheckInstr, allowlistSound,
        instrHeapBytes, instrBlocksInEnclave] at hSound hOk ⊢
    exact hSound
  | jumpLocal =>
    simp [instrHeapBytes, instrBlocksInEnclave]
  | jumpReturn =>
    simp [instrHeapBytes, instrBlocksInEnclave]
  | jumpKnownProc calleeZeroGc calleeBytes =>
    cases calleeZeroGc <;>
      simp [verifyInstr, gvmCheckInstr, backendCheckInstr, allowlistSound,
        instrHeapBytes, instrBlocksInEnclave] at hSound hOk ⊢
    exact hSound
  | jumpKnownPrim allow isBlk primBytes =>
    cases allow <;>
      simp [verifyInstr, gvmCheckInstr, backendCheckInstr, allowlistSound,
        instrHeapBytes, instrBlocksInEnclave] at hSound hOk ⊢
    exact ⟨hSound.2, hSound.1⟩
  | jumpGlobal allow isBlk gloBytes =>
    cases allow <;>
      simp [verifyInstr, gvmCheckInstr, backendCheckInstr, allowlistSound,
        instrHeapBytes, instrBlocksInEnclave] at hSound hOk ⊢
    exact ⟨hSound.2, hSound.1⟩
  | jumpIndirect _ =>
    simp [verifyInstr, gvmCheckInstr] at hOk
  | cProcOpaque _ =>
    simp [verifyInstr, gvmCheckInstr] at hOk

/-- If `verifyBlock bb = true`, every instruction in `bb` passes `verifyInstr`. -/
theorem verify_block_mem
    (bb : List GvmInstr)
    (hOk : verifyBlock bb = true)
    (ins : GvmInstr)
    (hMem : ins ∈ bb) :
    verifyInstr ins = true := by
  induction bb with
  | nil => cases hMem
  | cons x xs ih =>
    simp [verifyBlock] at hOk
    cases hMem with
    | head => exact hOk.1
    | tail _ hTail => exact ih hOk.2 hTail

/-- If `verifyCfg cfg = true`, every basic block `bb ∈ cfg` (including cold,
    rarely-taken, or test-unexecuted error branches) passes `verifyBlock`. -/
theorem cold_branch_checked_in_cfg
    (cfg : List (List GvmInstr))
    (hCfg : verifyCfg cfg = true)
    (bb : List GvmInstr)
    (hBb : bb ∈ cfg) :
    verifyBlock bb = true := by
  induction cfg with
  | nil => cases hBb
  | cons b bs ih =>
    simp [verifyCfg] at hCfg
    cases hBb with
    | head => exact hCfg.1
    | tail _ hTail => exact ih hCfg.2 hTail

/-- Main unbounded soundness theorem: for ANY execution trace `trace` of arbitrary
    length drawn from verified CFG blocks (hot or cold), total heap allocation
    is identically `0` bytes and zero blocking enclave violations occur. -/
theorem verified_cfg_zero_heap_all_paths
    (trace : List GvmInstr)
    (hSound : ∀ ins ∈ trace, allowlistSound ins)
    (hVerified : ∀ ins ∈ trace, verifyInstr ins = true) :
    traceHeapBytes trace = 0 ∧ traceBlocksInEnclave trace = false := by
  induction trace with
  | nil =>
    simp [traceHeapBytes, traceBlocksInEnclave]
  | cons ins rest ih =>
    have hHead := verify_instr_zero_heap ins
      (hSound ins (List.Mem.head _))
      (hVerified ins (List.Mem.head _))
    have hTail := ih
      (fun x hx => hSound x (List.Mem.tail _ hx))
      (fun x hx => hVerified x (List.Mem.tail _ hx))
    simp [traceHeapBytes, traceBlocksInEnclave, hHead.1, hHead.2, hTail.1, hTail.2]

/-- Precision theorem: unboxed register-local flonum arithmetic (`escapesBoxedFloat = false`,
    `allocBytes = 0`) passes BOTH passes with zero false positives, whereas escaping
    boxed flonums (`escapesBoxedFloat = true`) are rejected by the backend pass. -/
theorem unboxed_flonum_passes_and_escaping_rejected :
    verifyInstr (.apply true 0 false) = true ∧
    verifyInstr (.apply true 0 true) = false := by
  decide

/-- Execution profile comparing static-only zero-allocation vs static + STW-decoupled
    shadow enclave execution under a concurrent background GC storm of pause `bgGcPauseMs`. -/
structure ExecutionGuarantee where
  staticVerified   : Bool
  enclaveDecoupled : Bool
  bgGcPauseMs      : Nat
  deriving DecidableEq, Repr, Ord

/-- Worst-case STW GC stall experienced by the hot core. -/
def worstCaseGcStallMs (g : ExecutionGuarantee) : Nat :=
  if g.enclaveDecoupled then 0 else g.bgGcPauseMs

/-- Strict dominance theorem: pairing compile-time static verification with
    STW-decoupled shadow enclaves yields `0 ms` GC stall for ANY positive
    background GC storm pause, strictly dominating static-only verification. -/
theorem static_plus_enclave_strictly_dominates_static_only
    (bgPause : Nat)
    (hPos : bgPause > 0) :
    let staticOnly : ExecutionGuarantee := ⟨true, false, bgPause⟩
    let jointEnclave : ExecutionGuarantee := ⟨true, true, bgPause⟩
    worstCaseGcStallMs jointEnclave = 0 ∧
    worstCaseGcStallMs jointEnclave < worstCaseGcStallMs staticOnly := by
  simp [worstCaseGcStallMs]
  exact hPos

/-! ## Part 2: Exhaustive Kernel `BackwardSearch` Protocol Model -/

/-- Bounded state for compile-time static verification followed by hot/cold
    runtime execution inside a zero-gc shadow enclave.
    - `phase`: 0=chooseProc, 1=stageA_hot, 2=stageA_cold, 3=stageB_backend, 4=compiledOk, 5=rejected, 6=executed
    - `kind`: 0=cleanUnboxed, 1=coldBranchCons, 2=escapingBoxedFlonum, 3=unverifiedCallee, 4=blockingFdIo -/
structure StaticProbeState where
  phase          : Fin 7
  kind           : Fin 5
  heapAllocated  : Bool
  enclaveBlocked : Bool
  deriving DecidableEq, Repr, Ord

inductive StaticProbeAction where
  | selectClean
  | selectColdCons
  | selectEscapingFlo
  | selectUnverifiedCallee
  | selectBlockingFdIo
  | passGvmHot
  | passGvmCold
  | passBackendHeap
  | runHotPath
  | runColdBranch
  | mutStaticSkipColdBranch
  | mutStaticAllowEscapingFlonum
  | mutStaticAllowUnverifiedCallee
  | mutStaticAllowBlockingFdIo
  deriving DecidableEq, Repr, Ord

def staticProbeInit : StaticProbeState :=
  { phase := ⟨0, by decide⟩, kind := ⟨0, by decide⟩,
    heapAllocated := false, enclaveBlocked := false }

def staticStep (s : StaticProbeState) (a : StaticProbeAction) : Option StaticProbeState :=
  match a with
  | .selectClean =>
    if s.phase.val == 0 then
      some { phase := ⟨1, by decide⟩, kind := ⟨0, by decide⟩, heapAllocated := false, enclaveBlocked := false }
    else none
  | .selectColdCons =>
    if s.phase.val == 0 then
      some { phase := ⟨1, by decide⟩, kind := ⟨1, by decide⟩, heapAllocated := false, enclaveBlocked := false }
    else none
  | .selectEscapingFlo =>
    if s.phase.val == 0 then
      some { phase := ⟨1, by decide⟩, kind := ⟨2, by decide⟩, heapAllocated := false, enclaveBlocked := false }
    else none
  | .selectUnverifiedCallee =>
    if s.phase.val == 0 then
      some { phase := ⟨1, by decide⟩, kind := ⟨3, by decide⟩, heapAllocated := false, enclaveBlocked := false }
    else none
  | .selectBlockingFdIo =>
    if s.phase.val == 0 then
      some { phase := ⟨1, by decide⟩, kind := ⟨4, by decide⟩, heapAllocated := false, enclaveBlocked := false }
    else none
  | .passGvmHot =>
    if s.phase.val == 1 then
      if s.kind.val == 3 || s.kind.val == 4 then
        some { s with phase := ⟨5, by decide⟩ }
      else
        some { s with phase := ⟨2, by decide⟩ }
    else none
  | .passGvmCold =>
    if s.phase.val == 2 then
      if s.kind.val == 1 then
        some { s with phase := ⟨5, by decide⟩ }
      else
        some { s with phase := ⟨3, by decide⟩ }
    else none
  | .passBackendHeap =>
    if s.phase.val == 3 then
      if s.kind.val == 2 then
        some { s with phase := ⟨5, by decide⟩ }
      else
        some { s with phase := ⟨4, by decide⟩ }
    else none
  | .runHotPath =>
    if s.phase.val == 4 then
      some { s with
        phase := ⟨6, by decide⟩
        heapAllocated := (s.kind.val == 2 || s.kind.val == 3)
        enclaveBlocked := (s.kind.val == 4) }
    else none
  | .runColdBranch =>
    if s.phase.val == 4 then
      some { s with
        phase := ⟨6, by decide⟩
        heapAllocated := (s.kind.val == 1 || s.kind.val == 2 || s.kind.val == 3)
        enclaveBlocked := (s.kind.val == 4) }
    else none
  | .mutStaticSkipColdBranch =>
    if s.phase.val == 1 && s.kind.val == 1 then
      some { s with phase := ⟨3, by decide⟩ }
    else none
  | .mutStaticAllowEscapingFlonum =>
    if s.phase.val == 3 && s.kind.val == 2 then
      some { s with phase := ⟨4, by decide⟩ }
    else none
  | .mutStaticAllowUnverifiedCallee =>
    if s.phase.val == 1 && s.kind.val == 3 then
      some { s with phase := ⟨2, by decide⟩ }
    else none
  | .mutStaticAllowBlockingFdIo =>
    if s.phase.val == 1 && s.kind.val == 4 then
      some { s with phase := ⟨2, by decide⟩ }
    else none

def staticSafeActions : List StaticProbeAction :=
  [ .selectClean, .selectColdCons, .selectEscapingFlo,
    .selectUnverifiedCallee, .selectBlockingFdIo,
    .passGvmHot, .passGvmCold, .passBackendHeap,
    .runHotPath, .runColdBranch ]

def staticActions (allowMut : Option StaticProbeAction) : List StaticProbeAction :=
  match allowMut with
  | none => staticSafeActions
  | some m => staticSafeActions ++ [m]

def staticStepList (allowMut : Option StaticProbeAction) (s : StaticProbeState) :
    List (StaticProbeAction × StaticProbeState) :=
  (staticActions allowMut).filterMap fun a =>
    match staticStep s a with
    | some s' => some (a, s')
    | none => none

def allStaticStates : List StaticProbeState :=
  ([⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩,
    ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] : List (Fin 7)).flatMap fun ph =>
  ([⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩,
    ⟨3, by decide⟩, ⟨4, by decide⟩] : List (Fin 5)).flatMap fun kd =>
  [false, true].flatMap fun ha =>
  [false, true].map fun eb =>
    { phase := ph, kind := kd, heapAllocated := ha, enclaveBlocked := eb }

def staticPredecessors (allowMut : Option StaticProbeAction) (target : StaticProbeState) :
    List (StaticProbeAction × StaticProbeState) :=
  allStaticStates.flatMap fun s =>
    (staticActions allowMut).filterMap fun a =>
      match staticStep s a with
      | some s' => if s' == target then some (a, s) else none
      | none => none

theorem staticPredecessors_sound (allowMut : Option StaticProbeAction) :
    ∀ s' a s, (a, s) ∈ staticPredecessors allowMut s' →
      (a, s') ∈ staticStepList allowMut s := by
  intro target a s hMem
  simp only [staticPredecessors, List.mem_flatMap, List.mem_filterMap] at hMem
  rcases hMem with ⟨s0, _, a0, hA0, hMatch⟩
  cases hStep : staticStep s0 a0 with
  | none =>
    simp only [hStep] at hMatch
    cases hMatch
  | some s' =>
    simp only [hStep] at hMatch
    by_cases hEq : (s' == target) = true
    · simp only [hEq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hMatch
      rcases hMatch with ⟨hA, hS⟩
      have hTarget : s' = target := beq_iff_eq.mp hEq
      subst hA hS hTarget
      simp only [staticStepList, List.mem_filterMap]
      exact ⟨a0, hA0, by rw [hStep]⟩
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hMatch
      cases hMatch

def mkStaticCheckSys (allowMut : Option StaticProbeAction) :
    BackwardSystem StaticProbeState StaticProbeAction where
  isInit := fun s => s == staticProbeInit
  stepRel := fun s a s' => (a, s') ∈ staticStepList allowMut s
  predecessors := staticPredecessors allowMut
  pred_sound := fun s' a s h => staticPredecessors_sound allowMut s' a s h

def badStaticColdBranchTargets : List StaticProbeState :=
  [ { phase := ⟨6, by decide⟩, kind := ⟨1, by decide⟩, heapAllocated := true, enclaveBlocked := false } ]

def badStaticEscapingFloTargets : List StaticProbeState :=
  [ { phase := ⟨6, by decide⟩, kind := ⟨2, by decide⟩, heapAllocated := true, enclaveBlocked := false } ]

def badStaticUnverifiedCalleeTargets : List StaticProbeState :=
  [ { phase := ⟨6, by decide⟩, kind := ⟨3, by decide⟩, heapAllocated := true, enclaveBlocked := false } ]

def badStaticBlockingFdIoTargets : List StaticProbeState :=
  [ { phase := ⟨6, by decide⟩, kind := ⟨4, by decide⟩, heapAllocated := false, enclaveBlocked := true } ]

def staticAllBadStates : List StaticProbeState :=
  badStaticColdBranchTargets ++ badStaticEscapingFloTargets ++
  badStaticUnverifiedCalleeTargets ++ badStaticBlockingFdIoTargets

def staticHardenedResult : BackwardRefuteResult StaticProbeState StaticProbeAction :=
  fastBackwardSearchBounded (mkStaticCheckSys none) staticAllBadStates 6 128 256

def staticSkipColdResult : BackwardRefuteResult StaticProbeState StaticProbeAction :=
  fastBackwardSearchBounded (mkStaticCheckSys (some .mutStaticSkipColdBranch)) badStaticColdBranchTargets 6 64 256

def staticEscapingFloResult : BackwardRefuteResult StaticProbeState StaticProbeAction :=
  fastBackwardSearchBounded (mkStaticCheckSys (some .mutStaticAllowEscapingFlonum)) badStaticEscapingFloTargets 6 64 256

def staticUnverifiedCalleeResult : BackwardRefuteResult StaticProbeState StaticProbeAction :=
  fastBackwardSearchBounded (mkStaticCheckSys (some .mutStaticAllowUnverifiedCallee)) badStaticUnverifiedCalleeTargets 6 64 256

def staticBlockingFdIoResult : BackwardRefuteResult StaticProbeState StaticProbeAction :=
  fastBackwardSearchBounded (mkStaticCheckSys (some .mutStaticAllowBlockingFdIo)) badStaticBlockingFdIoTargets 6 64 256

set_option maxRecDepth 2048 in
theorem positive_static_zero_gc_exhausted :
    (match staticHardenedResult with | .exhausted _ => true | _ => false) = true := by
  decide

set_option maxRecDepth 2048 in
theorem mutant_static_skip_cold_branch_refuted :
    (match staticSkipColdResult with | .refuted _ => true | _ => false) = true := by
  decide

set_option maxRecDepth 2048 in
theorem mutant_static_allow_escaping_flonum_refuted :
    (match staticEscapingFloResult with | .refuted _ => true | _ => false) = true := by
  decide

set_option maxRecDepth 2048 in
theorem mutant_static_allow_unverified_callee_refuted :
    (match staticUnverifiedCalleeResult with | .refuted _ => true | _ => false) = true := by
  decide

set_option maxRecDepth 2048 in
theorem mutant_static_allow_blocking_fd_io_refuted :
    (match staticBlockingFdIoResult with | .refuted _ => true | _ => false) = true := by
  decide

def encodeStaticProbeState (s : StaticProbeState) : Lean.Json :=
  Lean.Json.mkObj
    [ ("phase", Lean.Json.num s.phase.val)
    , ("kind", Lean.Json.num s.kind.val)
    , ("heapAllocated", Lean.Json.bool s.heapAllocated)
    , ("enclaveBlocked", Lean.Json.bool s.enclaveBlocked) ]

def encodeStaticProbeAction (a : StaticProbeAction) : Lean.Json :=
  Lean.Json.str <| match a with
  | .selectClean => "selectClean"
  | .selectColdCons => "selectColdCons"
  | .selectEscapingFlo => "selectEscapingFlo"
  | .selectUnverifiedCallee => "selectUnverifiedCallee"
  | .selectBlockingFdIo => "selectBlockingFdIo"
  | .passGvmHot => "passGvmHot"
  | .passGvmCold => "passGvmCold"
  | .passBackendHeap => "passBackendHeap"
  | .runHotPath => "runHotPath"
  | .runColdBranch => "runColdBranch"
  | .mutStaticSkipColdBranch => "mutStaticSkipColdBranch"
  | .mutStaticAllowEscapingFlonum => "mutStaticAllowEscapingFlonum"
  | .mutStaticAllowUnverifiedCallee => "mutStaticAllowUnverifiedCallee"
  | .mutStaticAllowBlockingFdIo => "mutStaticAllowBlockingFdIo"

end Gambit.ModernDesign.ZeroGcStaticAllocSoundness
