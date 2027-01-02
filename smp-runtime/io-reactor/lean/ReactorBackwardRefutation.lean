import LeanPoo.Verification.BackwardSearch
import LeanPoo.Verification.AdversarialSearch

/-!
  Kernel-Verified Backward Refutation & Adversarial Corner Synthesis for the
Persistent Evented I/O Reactor (`lib/_os_io/select-reactor.inc`,
  `lib/_os_io/generic-devices.inc`, `lib/_os_io/device-groups.inc`).

  Uses `LeanPoo.Verification.BackwardSearch` (`0 sorryAx`, `0 native_decide`)
  across two orthogonal kernel-verified `BackwardSystem`s:
  1. **FD-Generation Custody & `always_ready` System** (`FdCustodyState`):
Safe protocol: direct backward BFS from all `staleReadyBug`
       targets returns `.exhausted` (0 counterexamples).
     - `mutantDropGenCheck`: constructively refuted via
       `backwardSearch_refutes_invariant` with shortest concrete `AttackTrace`
       (`openRegFile -> selectOnce -> closeFd -> openBlockingPipe -> selectOnce`).
     - `mutantDropCloseGenBump`: constructively refuted on half-close reuse via
       `backwardSearch_refutes_invariant` with shortest concrete `AttackTrace`.
     - Legal adversarial corner: synthesizes concrete forward `AttackTrace`
       reaching post-EOF regular-file close -> blocking-pipe FD reuse with clean
       `alwaysReady = false`.
  2. **Post-`fork()` Reactor `owner_pid` Reset System** (`ForkReactorState`):
Safe protocol: exhaustive backward BFS via
       `BackwardSystem.ofForwardStep` returns `.exhausted` (0 counterexamples).
     - `mutantDropForkPidReset`: constructively refuted via
       `backwardSearch_refutes_invariant` with shortest concrete `AttackTrace`
       (`forkChild -> selectOnce`).
     - Legal adversarial corner: synthesizes concrete forward `AttackTrace`
       reaching post-fork clean reactor reopen (`ownerPidIsChild = true`,
       `slotCached = false`).
-/

namespace GambitProduction.IoReactor.BackwardRefutation

open LeanPoo.Verification
open LeanPoo.Functional.EmpiricalRefutation

/-! ## Part 1: FD-Generation Custody & `always_ready` Backward Search -/

inductive FdKind where
  | closed
  | regFile
  | blockingPipe
  deriving DecidableEq, Repr

structure CustodyPolicy where
  checkGenOnSelect : Bool := true
  bumpGenOnClose   : Bool := true
  deriving DecidableEq, Repr

structure FdCustodyState where
  fdKind        : FdKind
  devGen        : Fin 3   -- 0 = initial, 1..2 = monotonic generations
  regGen        : Fin 3   -- cached generation in reactor fd_slot
  alwaysReady   : Bool    -- cached S_ISREG / EPERM always_ready flag
  staleReadyBug : Bool    -- blockingPipe wrongly marked immediately ready!
  deriving DecidableEq, Repr

inductive CustodyAction where
  | openRegFile
  | openBlockingPipe
  | closeFd
  | halfCloseSwitch
  | selectOnce
  deriving DecidableEq, Repr

def custodySafe (s : FdCustodyState) : Prop :=
  s.staleReadyBug = false

def custodyInit : FdCustodyState :=
  { fdKind := .closed, devGen := 0, regGen := 0, alwaysReady := false, staleReadyBug := false }

def isCustodyInit (s : FdCustodyState) : Bool :=
  s == custodyInit

private def bump3 (g : Fin 3) : Fin 3 :=
  match g.val with
  | 0 => ⟨1, by decide⟩
  | 1 => ⟨2, by decide⟩
  | _ => ⟨2, by decide⟩

def custodyStep (pol : CustodyPolicy) (allowHalfClose : Bool) (s : FdCustodyState) :
    List (CustodyAction × FdCustodyState) :=
  let openReg :=
    if s.fdKind == .closed && s.devGen.val < 2 then
      [(.openRegFile, { s with fdKind := .regFile, devGen := bump3 s.devGen })]
    else []
  let openPipe :=
    if s.fdKind == .closed && s.devGen.val < 2 then
      [(.openBlockingPipe, { s with fdKind := .blockingPipe, devGen := bump3 s.devGen })]
    else []
  let doClose :=
    if s.fdKind != .closed then
      [(.closeFd, { s with fdKind := .closed })]
    else []
  let doHalfClose :=
    if allowHalfClose && s.fdKind == .regFile && s.devGen.val < 2 then
      let g' := if pol.bumpGenOnClose then bump3 s.devGen else s.devGen
      [(.halfCloseSwitch, { s with fdKind := .blockingPipe, devGen := g' })]
    else []
  let doSelect :=
    if s.fdKind == .closed then []
    else
      let sameGen :=
        if pol.checkGenOnSelect then s.regGen.val != 0 && s.regGen == s.devGen
        else s.regGen.val != 0
      let s' :=
        if sameGen && s.alwaysReady then
          { s with staleReadyBug := s.staleReadyBug || (s.fdKind == .blockingPipe) }
        else
          match s.fdKind with
          | .regFile      => { s with regGen := s.devGen, alwaysReady := true }
          | .blockingPipe => { s with regGen := s.devGen, alwaysReady := false }
          | .closed       => s
      [(.selectOnce, s')]
  openReg ++ openPipe ++ doClose ++ doHalfClose ++ doSelect

/-- Direct O(1)-candidate reverse transition generator filtered against
    `custodyStep`, so soundness is automatic AND kernel BFS runs in milliseconds. -/
private def prevGenList (g : Fin 3) : List (Fin 3) :=
  match g.val with
  | 1 => [⟨0, by decide⟩]
  | 2 => [⟨1, by decide⟩]
  | _ => []

private def custodyCandidatePreds (s' : FdCustodyState) : List FdCustodyState :=
  let fromOpen :=
    if s'.fdKind != .closed then
      (prevGenList s'.devGen).map fun pg => { s' with fdKind := .closed, devGen := pg }
    else []
  let fromClose :=
    if s'.fdKind == .closed then
      [{ s' with fdKind := .regFile }, { s' with fdKind := .blockingPipe }]
    else []
  let fromHalf :=
    if s'.fdKind == .blockingPipe then
      ({ s' with fdKind := .regFile }) ::
        (prevGenList s'.devGen).map fun pg => { s' with fdKind := .regFile, devGen := pg }
    else []
  let fromSelect :=
    if s'.fdKind != .closed then
      let gens : List (Fin 3) := [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩]
      let bools : List Bool := [false, true]
      gens.flatMap fun rg =>
      bools.flatMap fun ar =>
      bools.map fun sb =>
        { s' with regGen := rg, alwaysReady := ar, staleReadyBug := sb }
    else []
  fromOpen ++ fromClose ++ fromHalf ++ fromSelect

def custodyPredecessors (pol : CustodyPolicy) (allowHalfClose : Bool)
    (target : FdCustodyState) : List (CustodyAction × FdCustodyState) :=
  (custodyCandidatePreds target).flatMap fun s =>
    (custodyStep pol allowHalfClose s).filterMap fun (a, next) =>
      if next == target then some (a, s) else none

theorem custodyPredecessors_sound (pol : CustodyPolicy) (allowHalfClose : Bool)
    (target : FdCustodyState) (a : CustodyAction) (s : FdCustodyState)
    (hMem : (a, s) ∈ custodyPredecessors pol allowHalfClose target) :
    (a, target) ∈ custodyStep pol allowHalfClose s := by
  unfold custodyPredecessors at hMem
  rw [List.mem_flatMap] at hMem
  rcases hMem with ⟨s0, _, hFilt⟩
  rw [List.mem_filterMap] at hFilt
  rcases hFilt with ⟨⟨a0, next⟩, hStep, hEq⟩
  dsimp only at hEq
  split at hEq
  · rename_i hBeq
    have hTarget : next = target := beq_iff_eq.mp hBeq
    injection hEq with hPair
    injection hPair with hA hS
    subst hA hS hTarget
    exact hStep
  · cases hEq

def mkCustodySys (pol : CustodyPolicy) (allowHalfClose : Bool) :
    BackwardSystem FdCustodyState CustodyAction where
  isInit := isCustodyInit
  stepRel := fun s a s' => (a, s') ∈ custodyStep pol allowHalfClose s
  predecessors := custodyPredecessors pol allowHalfClose
  pred_sound := fun s' a s h => custodyPredecessors_sound pol allowHalfClose s' a s h

/-- Exact triggering bad states where `selectOnce` flips `staleReadyBug` to `true`. -/
def custodyBadStates : List FdCustodyState :=
  let gens : List (Fin 3) := [⟨1, by decide⟩, ⟨2, by decide⟩]
  gens.flatMap fun dg =>
  gens.map fun rg =>
    { fdKind := .blockingPipe, devGen := dg, regGen := rg,
      alwaysReady := true, staleReadyBug := true }

theorem custodyBadStates_violate_safe : ∀ s ∈ custodyBadStates, ¬ custodySafe s := by
  intro s hs hSafe
  unfold custodyBadStates at hs
  simp only [List.mem_flatMap, List.mem_map] at hs
  rcases hs with ⟨_, _, _, _, rfl⟩
  unfold custodySafe at hSafe
  cases hSafe

def safeCustodySys : BackwardSystem FdCustodyState CustodyAction :=
  mkCustodySys {} true

def mutantDropGenSys : BackwardSystem FdCustodyState CustodyAction :=
  mkCustodySys { checkGenOnSelect := false } false

def mutantDropCloseBumpSys : BackwardSystem FdCustodyState CustodyAction :=
  mkCustodySys { bumpGenOnClose := false } true

def safeCustodySearch : BackwardRefuteResult FdCustodyState CustodyAction :=
  backwardSearch safeCustodySys custodyBadStates 6 64 256

def mutantDropGenSearch : BackwardRefuteResult FdCustodyState CustodyAction :=
  backwardSearch mutantDropGenSys custodyBadStates 6 64 256

def mutantDropCloseBumpSearch : BackwardRefuteResult FdCustodyState CustodyAction :=
  backwardSearch mutantDropCloseBumpSys custodyBadStates 5 64 256

theorem safe_custody_backward_exhausted :
    safeCustodySearch.isRefuted = false := by
  decide

theorem safe_custody_not_budget_exceeded :
    (safeCustodySearch.toProbeObservation "safe" "d" false).satisfied "d" = true := by
  decide

theorem mutant_drop_gen_check_refuted :
    ∃ tr, mutantDropGenSearch = .refuted tr ∧
      ¬ (∀ s, Reachable mutantDropGenSys.isInit mutantDropGenSys.stepRel s → custodySafe s) := by
  cases h : mutantDropGenSearch with
  | refuted tr =>
      exact ⟨tr, rfl, backwardSearch_refutes_invariant mutantDropGenSys custodyBadStates custodySafe
        6 64 256 tr custodyBadStates_violate_safe h⟩
  | exhausted _ =>
      have : mutantDropGenSearch.isRefuted = true := by decide
      simp [h, BackwardRefuteResult.isRefuted] at this
  | budgetExceeded _ =>
      have : mutantDropGenSearch.isRefuted = true := by decide
      simp [h, BackwardRefuteResult.isRefuted] at this

theorem mutant_drop_close_bump_refuted :
    ∃ tr, mutantDropCloseBumpSearch = .refuted tr ∧
      ¬ (∀ s, Reachable mutantDropCloseBumpSys.isInit mutantDropCloseBumpSys.stepRel s → custodySafe s) := by
  cases h : mutantDropCloseBumpSearch with
  | refuted tr =>
      exact ⟨tr, rfl, backwardSearch_refutes_invariant mutantDropCloseBumpSys custodyBadStates custodySafe
        5 64 256 tr custodyBadStates_violate_safe h⟩
  | exhausted _ =>
      have : mutantDropCloseBumpSearch.isRefuted = true := by decide
      simp [h, BackwardRefuteResult.isRefuted] at this
  | budgetExceeded _ =>
      have : mutantDropCloseBumpSearch.isRefuted = true := by decide
      simp [h, BackwardRefuteResult.isRefuted] at this

/-- Hard legal corner: blocking pipe cleanly registered at generation 2 with
    `alwaysReady = false` after reusing an FD previously marked `alwaysReady`. -/
def custodyLegalCornerStates : List FdCustodyState :=
  [{ fdKind := .blockingPipe, devGen := ⟨2, by decide⟩, regGen := ⟨2, by decide⟩,
     alwaysReady := false, staleReadyBug := false }]

def custodyLegalCornerSearch : BackwardRefuteResult FdCustodyState CustodyAction :=
  backwardSearch safeCustodySys custodyLegalCornerStates 6 64 256

theorem custody_legal_corner_reachable :
    custodyLegalCornerSearch.isRefuted = true := by
  decide

/-! ## Part 2: Post-`fork()` Reactor `owner_pid` Reset Backward Search -/

structure ForkReactorState where
  slotCached        : Bool
  inChildProcess    : Bool
  ownerPidIsChild   : Bool
  staleForkReuseBug : Bool
  deriving DecidableEq, Repr

inductive ForkAction where
  | registerFd
  | forkChild
  | selectOnce
  deriving DecidableEq, Repr

def forkSafe (s : ForkReactorState) : Prop :=
  s.staleForkReuseBug = false

def forkInit : ForkReactorState :=
  { slotCached := false, inChildProcess := false, ownerPidIsChild := false, staleForkReuseBug := false }

def isForkInit (s : ForkReactorState) : Bool :=
  s == forkInit

def forkStep (resetOnForkPid : Bool) (s : ForkReactorState) :
    List (ForkAction × ForkReactorState) :=
  let doReg :=
    if !s.slotCached then [(.registerFd, { s with slotCached := true })] else []
  let doFork :=
    if !s.inChildProcess then [(.forkChild, { s with inChildProcess := true })] else []
  let doSelect :=
    if s.inChildProcess && !s.ownerPidIsChild then
      if resetOnForkPid then
        [(.selectOnce, { s with ownerPidIsChild := true, slotCached := false })]
      else
        [(.selectOnce, { s with staleForkReuseBug := true })]
    else
      [(.selectOnce, s)]
  doReg ++ doFork ++ doSelect

/-- Complete finite universe of `ForkReactorState` (2^4 = 16 states). -/
def allForkStates : List ForkReactorState :=
  let bools : List Bool := [false, true]
  bools.flatMap fun sc =>
  bools.flatMap fun ic =>
  bools.flatMap fun op =>
  bools.map fun fb =>
    { slotCached := sc, inChildProcess := ic, ownerPidIsChild := op, staleForkReuseBug := fb }

def forkBadStates : List ForkReactorState :=
  allForkStates.filter fun s => s.staleForkReuseBug

theorem forkBadStates_violate_safe : ∀ s ∈ forkBadStates, ¬ forkSafe s := by
  intro s hs hSafe
  unfold forkBadStates at hs
  rw [List.mem_filter] at hs
  unfold forkSafe at hSafe
  simp [hSafe] at hs

def safeForkSys : BackwardSystem ForkReactorState ForkAction :=
  BackwardSystem.ofForwardStep isForkInit allForkStates (forkStep true)

def mutantDropForkSys : BackwardSystem ForkReactorState ForkAction :=
  BackwardSystem.ofForwardStep isForkInit allForkStates (forkStep false)

def safeForkSearch : BackwardRefuteResult ForkReactorState ForkAction :=
  backwardSearch safeForkSys forkBadStates 5 32 128

def mutantDropForkSearch : BackwardRefuteResult ForkReactorState ForkAction :=
  backwardSearch mutantDropForkSys forkBadStates 5 32 128

theorem safe_fork_backward_exhausted :
    safeForkSearch.isRefuted = false := by
  decide

theorem mutant_drop_fork_pid_reset_refuted :
    ∃ tr, mutantDropForkSearch = .refuted tr ∧
      ¬ (∀ s, Reachable mutantDropForkSys.isInit mutantDropForkSys.stepRel s → forkSafe s) := by
  cases h : mutantDropForkSearch with
  | refuted tr =>
      exact ⟨tr, rfl, backwardSearch_refutes_invariant mutantDropForkSys forkBadStates forkSafe
        5 32 128 tr forkBadStates_violate_safe h⟩
  | exhausted _ =>
      have : mutantDropForkSearch.isRefuted = true := by decide
      simp [h, BackwardRefuteResult.isRefuted] at this
  | budgetExceeded _ =>
      have : mutantDropForkSearch.isRefuted = true := by decide
      simp [h, BackwardRefuteResult.isRefuted] at this

def forkLegalCornerStates : List ForkReactorState :=
  [{ slotCached := false, inChildProcess := true, ownerPidIsChild := true, staleForkReuseBug := false }]

def forkLegalCornerSearch : BackwardRefuteResult ForkReactorState ForkAction :=
  backwardSearch safeForkSys forkLegalCornerStates 5 32 128

theorem fork_legal_corner_reachable :
    forkLegalCornerSearch.isRefuted = true := by
  decide

/-! ## Part 3: Unified `epoll` + `kqueue` Concurrent FD-Recycle Custody (`FdRecycleState`) -/

inductive KernelFdOwner where
  | free
  | devA
  | devBRecycled
  deriving DecidableEq, Repr

structure FdRecyclePolicy where
  checkStep1CloseGen : Bool := true
  recheckStep2DevGen : Bool := true
  deriving DecidableEq, Repr

structure FdRecycleState where
  fdOwner                : KernelFdOwner
  devAGen                : Fin 3
  fdCloseGen             : Bool
  regActive              : Bool
  regCloseGen            : Bool
  wantActive             : Bool
  wantGen                : Fin 3
  touchedRecycledFdFault : Bool
  deriving DecidableEq, Repr

inductive FdRecycleAction where
  | openDevA
  | selectSnapshot
  | endRound
  | closeDevA
  | acceptRecyclesFd
  | step1IdleDel
  | step2AddMod
  deriving DecidableEq, Repr

def fdRecycleSafe (s : FdRecycleState) : Prop :=
  s.touchedRecycledFdFault = false

def fdRecycleInit : FdRecycleState :=
  { fdOwner := .free, devAGen := 0, fdCloseGen := false,
    regActive := false, regCloseGen := false, wantActive := false, wantGen := 0,
    touchedRecycledFdFault := false }

def isFdRecycleInit (s : FdRecycleState) : Bool :=
  s == fdRecycleInit

def fdRecycleStep (pol : FdRecyclePolicy) (s : FdRecycleState) :
    List (FdRecycleAction × FdRecycleState) :=
  let aOpen :=
    if s.fdOwner == .free && s.devAGen.val == 0 then
      [(.openDevA, { s with fdOwner := .devA, devAGen := ⟨1, by decide⟩ })]
    else []
  let aSnap :=
    if s.fdOwner == .devA && !s.wantActive then
      [(.selectSnapshot, { s with wantActive := true, wantGen := s.devAGen })]
    else []
  let aEnd :=
    if s.wantActive then
      [(.endRound, { s with wantActive := false, wantGen := 0 })]
    else []
  let aClose :=
    if s.fdOwner == .devA && s.devAGen.val == 1 && !s.fdCloseGen then
      [(.closeDevA, { s with fdOwner := .free, devAGen := ⟨2, by decide⟩,
                             fdCloseGen := true })]
    else []
  let aAccept :=
    if s.fdOwner == .free && s.fdCloseGen then
      [(.acceptRecyclesFd, { s with fdOwner := .devBRecycled })]
    else []
  let aStep1 :=
    if !s.wantActive && s.regActive then
      let callCtl := if pol.checkStep1CloseGen then s.fdCloseGen == s.regCloseGen else true
      let fault := s.touchedRecycledFdFault || (callCtl && s.fdOwner == .devBRecycled)
      [(.step1IdleDel, { s with regActive := false, regCloseGen := false,
                                touchedRecycledFdFault := fault })]
    else []
  let aStep2 :=
    if s.wantActive then
      let skipStale := pol.recheckStep2DevGen && (s.devAGen != s.wantGen)
      if skipStale then
        [(.step2AddMod, { s with regActive := false, regCloseGen := false })]
      else
        let fault := s.touchedRecycledFdFault || (s.fdOwner == .devBRecycled)
        [(.step2AddMod, { s with regActive := true, regCloseGen := s.fdCloseGen,
                                 touchedRecycledFdFault := fault })]
    else []
  aOpen ++ aSnap ++ aEnd ++ aClose ++ aAccept ++ aStep1 ++ aStep2

private def recycleCandidatePreds (s' : FdRecycleState) : List FdRecycleState :=
  let bools : List Bool := [false, true]
  let fromOpen :=
    if s'.fdOwner == .devA && s'.devAGen.val == 1 then
      [{ s' with fdOwner := .free, devAGen := ⟨0, by decide⟩ }]
    else []
  let fromSnap :=
    if s'.wantActive && s'.fdOwner == .devA then
      [{ s' with wantActive := false, wantGen := ⟨0, by decide⟩ }]
    else []
  let fromEnd :=
    if !s'.wantActive && s'.wantGen.val == 0 then
      [{ s' with wantActive := true, wantGen := ⟨1, by decide⟩ }]
    else []
  let fromClose :=
    if s'.fdOwner == .free && s'.devAGen.val == 2 && s'.fdCloseGen then
      [{ s' with fdOwner := .devA, devAGen := ⟨1, by decide⟩, fdCloseGen := false }]
    else []
  let fromAccept :=
    if s'.fdOwner == .devBRecycled && s'.fdCloseGen then
      [{ s' with fdOwner := .free }]
    else []
  let fromStep1 :=
    if !s'.wantActive && !s'.regActive && !s'.regCloseGen then
      bools.map fun rcg =>
        { s' with regActive := true, regCloseGen := rcg, touchedRecycledFdFault := false }
    else []
  let fromStep2 :=
    if s'.wantActive then
      [{ s' with regActive := false, regCloseGen := false, touchedRecycledFdFault := false }]
    else []
  fromOpen ++ fromSnap ++ fromEnd ++ fromClose ++ fromAccept ++ fromStep1 ++ fromStep2

def fdRecyclePredecessors (pol : FdRecyclePolicy) (target : FdRecycleState) :
    List (FdRecycleAction × FdRecycleState) :=
  (recycleCandidatePreds target).flatMap fun s =>
    (fdRecycleStep pol s).filterMap fun (a, next) =>
      if next == target then some (a, s) else none

theorem fdRecyclePredecessors_sound (pol : FdRecyclePolicy)
    (target : FdRecycleState) (a : FdRecycleAction) (s : FdRecycleState)
    (hMem : (a, s) ∈ fdRecyclePredecessors pol target) :
    (a, target) ∈ fdRecycleStep pol s := by
  unfold fdRecyclePredecessors at hMem
  rw [List.mem_flatMap] at hMem
  rcases hMem with ⟨s0, _, hFilt⟩
  rw [List.mem_filterMap] at hFilt
  rcases hFilt with ⟨⟨a0, next⟩, hStep, hEq⟩
  dsimp only at hEq
  split at hEq
  · rename_i hBeq
    have hTarget : next = target := beq_iff_eq.mp hBeq
    injection hEq with hPair
    injection hPair with hA hS
    subst hA hS hTarget
    exact hStep
  · cases hEq

def mkFdRecycleSys (pol : FdRecyclePolicy) :
    BackwardSystem FdRecycleState FdRecycleAction where
  isInit := isFdRecycleInit
  stepRel := fun s a s' => (a, s') ∈ fdRecycleStep pol s
  predecessors := fdRecyclePredecessors pol
  pred_sound := fun s' a s h => fdRecyclePredecessors_sound pol s' a s h

def fdRecycleBadStates : List FdRecycleState :=
  [ { fdOwner := .devBRecycled, devAGen := ⟨2, by decide⟩, fdCloseGen := true,
      regActive := false, regCloseGen := false, wantActive := false, wantGen := ⟨0, by decide⟩,
      touchedRecycledFdFault := true }
  , { fdOwner := .devBRecycled, devAGen := ⟨2, by decide⟩, fdCloseGen := true,
      regActive := true, regCloseGen := true, wantActive := true, wantGen := ⟨1, by decide⟩,
      touchedRecycledFdFault := true }
  ]

theorem fdRecycleBadStates_violate_safe : ∀ s ∈ fdRecycleBadStates, ¬ fdRecycleSafe s := by
  intro s hs hSafe
  simp only [fdRecycleBadStates, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> (unfold fdRecycleSafe at hSafe; cases hSafe)

def safeFdRecycleSys : BackwardSystem FdRecycleState FdRecycleAction :=
  mkFdRecycleSys {}

def mutantDropStep1CloseGenSys : BackwardSystem FdRecycleState FdRecycleAction :=
  mkFdRecycleSys { checkStep1CloseGen := false }

def mutantDropStep2DevGenSys : BackwardSystem FdRecycleState FdRecycleAction :=
  mkFdRecycleSys { recheckStep2DevGen := false }

def safeFdRecycleSearch : BackwardRefuteResult FdRecycleState FdRecycleAction :=
  backwardSearch safeFdRecycleSys fdRecycleBadStates 8 64 256

def mutantDropStep1CloseGenSearch : BackwardRefuteResult FdRecycleState FdRecycleAction :=
  backwardSearch mutantDropStep1CloseGenSys fdRecycleBadStates 8 64 256

def mutantDropStep2DevGenSearch : BackwardRefuteResult FdRecycleState FdRecycleAction :=
  backwardSearch mutantDropStep2DevGenSys fdRecycleBadStates 8 64 256

theorem safe_fd_recycle_backward_exhausted :
    safeFdRecycleSearch.isRefuted = false := by
  decide

theorem mutant_drop_step1_close_gen_refuted :
    ∃ tr, mutantDropStep1CloseGenSearch = .refuted tr ∧
      ¬ (∀ s, Reachable mutantDropStep1CloseGenSys.isInit mutantDropStep1CloseGenSys.stepRel s → fdRecycleSafe s) := by
  cases h : mutantDropStep1CloseGenSearch with
  | refuted tr =>
      exact ⟨tr, rfl, backwardSearch_refutes_invariant mutantDropStep1CloseGenSys fdRecycleBadStates fdRecycleSafe
        8 64 256 tr fdRecycleBadStates_violate_safe h⟩
  | exhausted _ =>
      have : mutantDropStep1CloseGenSearch.isRefuted = true := by decide
      simp [h, BackwardRefuteResult.isRefuted] at this
  | budgetExceeded _ =>
      have : mutantDropStep1CloseGenSearch.isRefuted = true := by decide
      simp [h, BackwardRefuteResult.isRefuted] at this

theorem mutant_drop_step2_dev_gen_refuted :
    ∃ tr, mutantDropStep2DevGenSearch = .refuted tr ∧
      ¬ (∀ s, Reachable mutantDropStep2DevGenSys.isInit mutantDropStep2DevGenSys.stepRel s → fdRecycleSafe s) := by
  cases h : mutantDropStep2DevGenSearch with
  | refuted tr =>
      exact ⟨tr, rfl, backwardSearch_refutes_invariant mutantDropStep2DevGenSys fdRecycleBadStates fdRecycleSafe
        8 64 256 tr fdRecycleBadStates_violate_safe h⟩
  | exhausted _ =>
      have : mutantDropStep2DevGenSearch.isRefuted = true := by decide
      simp [h, BackwardRefuteResult.isRefuted] at this
  | budgetExceeded _ =>
      have : mutantDropStep2DevGenSearch.isRefuted = true := by decide
      simp [h, BackwardRefuteResult.isRefuted] at this

/-! ## Part 4: First-Class LeanPoo `ProbeObservation` Exports -/

def reactorBackwardProbes (targetDigest : String) : List ProbeObservation :=
  [ safeCustodySearch.toProbeObservation "reactor_backward_custody_safe" targetDigest false
  , safeForkSearch.toProbeObservation "reactor_backward_fork_safe" targetDigest false
  , safeFdRecycleSearch.toProbeObservation "reactor_backward_fd_recycle_safe" targetDigest false
  , mutantDropGenSearch.toProbeObservation "reactor_backward_kill_drop_gen_check" targetDigest true
  , mutantDropCloseBumpSearch.toProbeObservation "reactor_backward_kill_drop_close_bump" targetDigest true
  , mutantDropForkSearch.toProbeObservation "reactor_backward_kill_drop_fork_reset" targetDigest true
  , mutantDropStep1CloseGenSearch.toProbeObservation "reactor_backward_kill_drop_step1_close_gen" targetDigest true
  , mutantDropStep2DevGenSearch.toProbeObservation "reactor_backward_kill_drop_step2_dev_gen" targetDigest true
  , custodyLegalCornerSearch.toProbeObservation "reactor_backward_reach_custody_corner" targetDigest true
  , forkLegalCornerSearch.toProbeObservation "reactor_backward_reach_fork_corner" targetDigest true
  ]

theorem reactorBackwardProbes_all_satisfied :
    (reactorBackwardProbes "bundle:modern-io-reactor-v1").all
      (fun o => o.satisfied "bundle:modern-io-reactor-v1") = true := by
  decide

end GambitProduction.IoReactor.BackwardRefutation
