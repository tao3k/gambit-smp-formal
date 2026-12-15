import LeanPoo.Verification.BackwardSearch

/-!
  Kernel-Verified Backward Refutation & Adversarial Corner Synthesis for the
  Commit 9 (B2) Transactional VM Registry & Resize Lifecycle
  (`lib/_setup/vm-registry.inc`, `lib/_setup/global-state-and-vm.inc`,
   `lib/_setup/interrupts-and-sync.inc`, `lib/_setup/pstate-vmstate-setup.inc`).

  Uses `LeanPoo.Verification.BackwardSearch` (`0 sorryAx`, `0 native_decide`)
  across two orthogonal kernel-verified `BackwardSystem`s:
  1. **Per-VM `member_gate` Dekker Interrupt & Shrink Exclusion System** (`MemberGateState`):
     - Safe protocol (Commit 9): direct backward BFS from all `uafBug || lostIntrBug`
       targets returns `.exhausted` (0 counterexamples).
     - `mutantDropMemberGateClose`: constructively refuted via
       `backwardSearch_refutes_invariant` with shortest concrete `AttackTrace`.
     - `mutantDropDekkerFlush`: constructively refuted via
       `backwardSearch_refutes_invariant` with shortest concrete `AttackTrace`.
     - Legal adversarial corner: synthesizes concrete forward `AttackTrace` where
       an interrupt arrives while `member_gate` is closed during shrink, parks in
       `pending_interrupts`, and is flushed cleanly upon reopen (`uafBug = false`,
       `lostIntrBug = false`, `intrDelivered = true`).
  2. **Transactional Grow Rollback & Parked Child Launch System** (`GrowTxState`):
     - Safe protocol (Commit 9): direct backward BFS from all `illegalRunBug || leakedSlotBug`
       targets returns `.exhausted` (0 counterexamples).
     - `mutantDropLaunchPark`: constructively refuted via
       `backwardSearch_refutes_invariant` with shortest concrete `AttackTrace`.
     - `mutantDropRollbackCleanup`: constructively refuted via
       `backwardSearch_refutes_invariant` with shortest concrete `AttackTrace`.
     - Legal adversarial corner: synthesizes concrete forward `AttackTrace`
       hitting `thread_create` failure mid-grow -> `LAUNCH_ABORT` -> join ->
       clean pstate rollback back to `IDLE`.
-/

namespace GambitModern.VmRegistryResize.BackwardRefutation

open LeanPoo.Verification
open LeanPoo.Functional.EmpiricalRefutation

/-! ## Part 1: Per-VM `member_gate` Shrink Exclusion & Dekker Interrupt Flush -/

structure MemberGatePolicy where
  closeGateOnShrink : Bool := true
  flushOnReopen     : Bool := true
  deriving DecidableEq, Repr

structure MemberGateState where
  gateClosed    : Bool
  readerActive  : Bool
  slotAlive     : Bool
  intrRaised    : Bool
  intrPending   : Bool
  intrDelivered : Bool
  reopened      : Bool
  uafBug        : Bool
  lostIntrBug   : Bool
  deriving DecidableEq, Repr

inductive MemberGateAction where
  | readerBegin
  | readerDeliver
  | readerEnd
  | raiseWhenClosed
  | shrinkCloseGate
  | shrinkRetireSlot
  | shrinkReopenGate
  | observeQuiescent
  deriving DecidableEq, Repr

def memberGateSafe (s : MemberGateState) : Prop :=
  s.uafBug = false ∧ s.lostIntrBug = false

def memberGateInit : MemberGateState :=
  { gateClosed := false
  , readerActive := false
  , slotAlive := true
  , intrRaised := false
  , intrPending := false
  , intrDelivered := false
  , reopened := false
  , uafBug := false
  , lostIntrBug := false }

def isMemberGateInit (s : MemberGateState) : Bool :=
  s == memberGateInit

def memberGateStep (pol : MemberGatePolicy) (s : MemberGateState) :
    List (MemberGateAction × MemberGateState) :=
  let rBegin :=
    if !s.gateClosed && !s.readerActive && !s.reopened && !s.intrRaised then
      [(.readerBegin, { s with readerActive := true, intrRaised := true })]
    else []
  let rDeliver :=
    if s.readerActive && !s.intrDelivered then
      [(.readerDeliver,
        { s with
          intrDelivered := true
          uafBug := s.uafBug || !s.slotAlive })]
    else []
  let rEnd :=
    if s.readerActive && s.intrDelivered then
      [(.readerEnd, { s with readerActive := false })]
    else []
  let rClosed :=
    if s.gateClosed && !s.intrRaised then
      [(.raiseWhenClosed, { s with intrRaised := true, intrPending := true })]
    else []
  let sClose :=
    if !s.gateClosed && s.slotAlive && !s.reopened then
      if pol.closeGateOnShrink then
        if !s.readerActive then
          [(.shrinkCloseGate, { s with gateClosed := true })]
        else []
      else
        []
    else []
  let sRetire :=
    if s.slotAlive && (if pol.closeGateOnShrink then s.gateClosed && !s.readerActive else true) then
      [(.shrinkRetireSlot, { s with slotAlive := false })]
    else []
  let sReopen :=
    if !s.slotAlive && !s.reopened && (if pol.closeGateOnShrink then s.gateClosed else true) then
      if pol.flushOnReopen then
        [(.shrinkReopenGate,
          { s with
            gateClosed := false
            reopened := true
            intrPending := false
            intrDelivered := s.intrDelivered || s.intrPending })]
      else
        [(.shrinkReopenGate, { s with gateClosed := false, reopened := true })]
    else []
  let sCheck :=
    if s.reopened && !s.readerActive && s.intrRaised && !s.intrDelivered && !s.lostIntrBug then
      [(.observeQuiescent, { s with lostIntrBug := true })]
    else []
  rBegin ++ rDeliver ++ rEnd ++ rClosed ++ sClose ++ sRetire ++ sReopen ++ sCheck

private def allBools : List Bool := [false, true]

/-- Targeted single-action inverse candidates for `MemberGateState` (O(1) per node). -/
def memberGateCandidatePreds (t : MemberGateState) : List MemberGateState :=
  let cCheck :=
    if t.lostIntrBug then [{ t with lostIntrBug := false }] else []
  let cReopen :=
    if t.reopened && !t.gateClosed then
      [ { t with gateClosed := true, reopened := false }
      , { t with gateClosed := true, reopened := false, intrPending := true, intrDelivered := false }
      , { t with gateClosed := false, reopened := false }
      ]
    else []
  let cRetire :=
    if !t.slotAlive then [{ t with slotAlive := true }] else []
  let cClose :=
    if t.gateClosed then [{ t with gateClosed := false }] else []
  let cRaiseClosed :=
    if t.intrPending && t.intrRaised then
      [{ t with intrRaised := false, intrPending := false }]
    else []
  let cReaderEnd :=
    if !t.readerActive && t.intrDelivered then
      [{ t with readerActive := true }]
    else []
  let cReaderDeliver :=
    if t.readerActive && t.intrDelivered then
      [{ t with intrDelivered := false, uafBug := false }]
    else []
  let cReaderBegin :=
    if t.readerActive && t.intrRaised then
      [{ t with readerActive := false, intrRaised := false }]
    else []
  cCheck ++ cReopen ++ cRetire ++ cClose ++ cRaiseClosed ++ cReaderEnd ++ cReaderDeliver ++ cReaderBegin

def memberGatePredecessors (pol : MemberGatePolicy) (target : MemberGateState) :
    List (MemberGateAction × MemberGateState) :=
  (memberGateCandidatePreds target).flatMap fun s =>
    (memberGateStep pol s).filterMap fun (a, next) =>
      if next == target then some (a, s) else none

theorem memberGatePredecessors_sound (pol : MemberGatePolicy)
    (target : MemberGateState) (a : MemberGateAction) (s : MemberGateState)
    (hMem : (a, s) ∈ memberGatePredecessors pol target) :
    (a, target) ∈ memberGateStep pol s := by
  unfold memberGatePredecessors at hMem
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

def mkMemberGateSys (pol : MemberGatePolicy) :
    BackwardSystem MemberGateState MemberGateAction where
  isInit := isMemberGateInit
  stepRel := fun s a s' => (a, s') ∈ memberGateStep pol s
  predecessors := memberGatePredecessors pol
  pred_sound := fun s' a s h => memberGatePredecessors_sound pol s' a s h

/-- Exact triggering bad states where `readerDeliver` trips `uafBug` or
    `observeQuiescent` trips `lostIntrBug`. -/
def memberGateBadStates : List MemberGateState :=
  let uafBad :=
    allBools.flatMap fun gc =>
    allBools.map fun ro =>
      { gateClosed := gc, readerActive := true, slotAlive := false,
        intrRaised := true, intrPending := false, intrDelivered := true,
        reopened := ro, uafBug := true, lostIntrBug := false }
  let lostBad :=
    allBools.map fun ip =>
      { gateClosed := false, readerActive := false, slotAlive := false,
        intrRaised := true, intrPending := ip, intrDelivered := false,
        reopened := true, uafBug := false, lostIntrBug := true }
  uafBad ++ lostBad

theorem memberGateBadStates_violate_safe :
    ∀ s ∈ memberGateBadStates, ¬ memberGateSafe s := by
  intro s hs hSafe
  unfold memberGateBadStates at hs
  rw [List.mem_append] at hs
  rcases hs with hUaf | hLost
  · simp only [List.mem_flatMap, List.mem_map] at hUaf
    rcases hUaf with ⟨_, _, _, _, rfl⟩
    have := hSafe.1
    cases this
  · simp only [List.mem_map] at hLost
    rcases hLost with ⟨_, _, rfl⟩
    have := hSafe.2
    cases this

def safeMemberSys : BackwardSystem MemberGateState MemberGateAction :=
  mkMemberGateSys { closeGateOnShrink := true, flushOnReopen := true }

def mutantDropMemberGateCloseSys : BackwardSystem MemberGateState MemberGateAction :=
  mkMemberGateSys { closeGateOnShrink := false, flushOnReopen := true }

def mutantDropDekkerFlushSys : BackwardSystem MemberGateState MemberGateAction :=
  mkMemberGateSys { closeGateOnShrink := true, flushOnReopen := false }

def safeMemberSearch : BackwardRefuteResult MemberGateState MemberGateAction :=
  backwardSearch safeMemberSys memberGateBadStates 8 64 256

def dropMemberGateCloseSearch : BackwardRefuteResult MemberGateState MemberGateAction :=
  backwardSearch mutantDropMemberGateCloseSys memberGateBadStates 8 64 256

def dropDekkerFlushSearch : BackwardRefuteResult MemberGateState MemberGateAction :=
  backwardSearch mutantDropDekkerFlushSys memberGateBadStates 8 64 256

theorem safe_member_gate_backward_exhausted :
    safeMemberSearch.isRefuted = false := by
  decide

theorem safe_member_gate_not_budget_exceeded :
    (safeMemberSearch.toProbeObservation "safe" "d" false).satisfied "d" = true := by
  decide

theorem mutant_drop_member_gate_close_refuted :
    ∃ tr, dropMemberGateCloseSearch = .refuted tr ∧
      ¬ (∀ s, Reachable mutantDropMemberGateCloseSys.isInit mutantDropMemberGateCloseSys.stepRel s →
              memberGateSafe s) := by
  cases h : dropMemberGateCloseSearch with
  | refuted tr =>
      exact ⟨tr, rfl, backwardSearch_refutes_invariant mutantDropMemberGateCloseSys
        memberGateBadStates memberGateSafe 8 64 256 tr memberGateBadStates_violate_safe h⟩
  | exhausted _ =>
      have : dropMemberGateCloseSearch.isRefuted = true := by decide
      simp [h, BackwardRefuteResult.isRefuted] at this
  | budgetExceeded _ =>
      have : dropMemberGateCloseSearch.isRefuted = true := by decide
      simp [h, BackwardRefuteResult.isRefuted] at this

theorem mutant_drop_dekker_flush_refuted :
    ∃ tr, dropDekkerFlushSearch = .refuted tr ∧
      ¬ (∀ s, Reachable mutantDropDekkerFlushSys.isInit mutantDropDekkerFlushSys.stepRel s →
              memberGateSafe s) := by
  cases h : dropDekkerFlushSearch with
  | refuted tr =>
      exact ⟨tr, rfl, backwardSearch_refutes_invariant mutantDropDekkerFlushSys
        memberGateBadStates memberGateSafe 8 64 256 tr memberGateBadStates_violate_safe h⟩
  | exhausted _ =>
      have : dropDekkerFlushSearch.isRefuted = true := by decide
      simp [h, BackwardRefuteResult.isRefuted] at this
  | budgetExceeded _ =>
      have : dropDekkerFlushSearch.isRefuted = true := by decide
      simp [h, BackwardRefuteResult.isRefuted] at this

/-- Legal adversarial corner: interrupt arrives during closed shrink window,
    parks in `pending_interrupts`, and is flushed cleanly upon reopen. -/
def legalShrinkDekkerCornerStates : List MemberGateState :=
  [{ gateClosed := false
   , readerActive := false
   , slotAlive := false
   , intrRaised := true
   , intrPending := false
   , intrDelivered := true
   , reopened := true
   , uafBug := false
   , lostIntrBug := false }]

def legalShrinkDekkerCornerSearch : BackwardRefuteResult MemberGateState MemberGateAction :=
  backwardSearch safeMemberSys legalShrinkDekkerCornerStates 8 64 256

theorem legal_shrink_dekker_corner_reachable :
    legalShrinkDekkerCornerSearch.isRefuted = true := by
  decide

/-! ## Part 2: Transactional Grow Rollback & Parked Child Launch Gate -/

inductive LaunchState where
  | parked
  | run
  | abort
  deriving DecidableEq, Repr

inductive GrowPhase where
  | idle
  | preparing
  | aborted
  | committed
  deriving DecidableEq, Repr

structure GrowTxPolicy where
  parkChildBeforeCommit : Bool := true
  cleanupOnRollback     : Bool := true
  deriving DecidableEq, Repr

structure GrowTxState where
  phase          : GrowPhase
  pstateInit     : Bool
  threadCreated  : Bool
  threadExited   : Bool
  launchState    : LaunchState
  enteredRunLoop : Bool
  illegalRunBug  : Bool
  leakedSlotBug  : Bool
  deriving DecidableEq, Repr

inductive GrowTxAction where
  | beginGrow
  | initPstate
  | createChildThread
  | childTryEnterRun
  | childExitOnAbort
  | failAndRollback
  | joinAndCleanup
  | commitAndRelease
  deriving DecidableEq, Repr

def growTxSafe (s : GrowTxState) : Prop :=
  s.illegalRunBug = false ∧ s.leakedSlotBug = false

def growTxInit : GrowTxState :=
  { phase := .idle
  , pstateInit := false
  , threadCreated := false
  , threadExited := false
  , launchState := .parked
  , enteredRunLoop := false
  , illegalRunBug := false
  , leakedSlotBug := false }

def isGrowTxInit (s : GrowTxState) : Bool :=
  s == growTxInit

def growTxStep (pol : GrowTxPolicy) (s : GrowTxState) :
    List (GrowTxAction × GrowTxState) :=
  let bGrow :=
    if s.phase == .idle && !s.pstateInit && s.launchState == .parked then
      [(.beginGrow, { s with phase := .preparing })]
    else []
  let iPstate :=
    if s.phase == .preparing && !s.pstateInit then
      [(.initPstate, { s with pstateInit := true })]
    else []
  let cThread :=
    if s.phase == .preparing && s.pstateInit && !s.threadCreated then
      [(.createChildThread, { s with threadCreated := true })]
    else []
  let childRun :=
    if s.threadCreated && !s.threadExited && !s.enteredRunLoop &&
       (if pol.parkChildBeforeCommit then s.launchState == .run else true) then
      [(.childTryEnterRun,
        { s with
          enteredRunLoop := true
          illegalRunBug := s.illegalRunBug || (s.phase != .committed) })]
    else []
  let childAbort :=
    if s.threadCreated && !s.threadExited && s.launchState == .abort then
      [(.childExitOnAbort, { s with threadExited := true })]
    else []
  let doAbort :=
    if s.phase == .preparing && s.threadCreated then
      [(.failAndRollback, { s with phase := .aborted, launchState := .abort })]
    else []
  let doJoinClean :=
    if s.phase == .aborted && s.threadExited then
      if pol.cleanupOnRollback then
        [(.joinAndCleanup,
          { s with
            phase := .idle
            pstateInit := false
            threadCreated := false
            threadExited := false })]
      else
        [(.joinAndCleanup,
          { s with
            phase := .idle
            threadCreated := false
            threadExited := false
            leakedSlotBug := s.leakedSlotBug || s.pstateInit })]
    else []
  let doCommit :=
    if s.phase == .preparing && s.threadCreated then
      [(.commitAndRelease, { s with phase := .committed, launchState := .run })]
    else []
  bGrow ++ iPstate ++ cThread ++ childRun ++ childAbort ++ doAbort ++ doJoinClean ++ doCommit

private def allLaunches : List LaunchState := [.parked, .run, .abort]

/-- Targeted single-action inverse candidates for `GrowTxState` (O(1) per node). -/
def growTxCandidatePreds (t : GrowTxState) : List GrowTxState :=
  let cBegin :=
    if t.phase == .preparing && !t.pstateInit && t.launchState == .parked then
      [{ t with phase := .idle }]
    else []
  let cInit :=
    if t.phase == .preparing && t.pstateInit && !t.threadCreated then
      [{ t with pstateInit := false }]
    else []
  let cCreate :=
    if t.phase == .preparing && t.threadCreated then
      [{ t with threadCreated := false }]
    else []
  let cChildRun :=
    if t.enteredRunLoop then
      [{ t with enteredRunLoop := false, illegalRunBug := false }]
    else []
  let cChildAbort :=
    if t.threadExited then
      [{ t with threadExited := false }]
    else []
  let cFail :=
    if t.phase == .aborted && t.launchState == .abort then
      [{ t with phase := .preparing, launchState := .parked }]
    else []
  let cJoin :=
    if t.phase == .idle && !t.threadCreated && !t.threadExited then
      [ { t with phase := .aborted, pstateInit := true, threadCreated := true,
                 threadExited := true, leakedSlotBug := false } ]
    else []
  let cCommit :=
    if t.phase == .committed && t.launchState == .run then
      [{ t with phase := .preparing, launchState := .parked }]
    else []
  cBegin ++ cInit ++ cCreate ++ cChildRun ++ cChildAbort ++ cFail ++ cJoin ++ cCommit

def growTxPredecessors (pol : GrowTxPolicy) (target : GrowTxState) :
    List (GrowTxAction × GrowTxState) :=
  (growTxCandidatePreds target).flatMap fun s =>
    (growTxStep pol s).filterMap fun (a, next) =>
      if next == target then some (a, s) else none

theorem growTxPredecessors_sound (pol : GrowTxPolicy)
    (target : GrowTxState) (a : GrowTxAction) (s : GrowTxState)
    (hMem : (a, s) ∈ growTxPredecessors pol target) :
    (a, target) ∈ growTxStep pol s := by
  unfold growTxPredecessors at hMem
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

def mkGrowTxSys (pol : GrowTxPolicy) :
    BackwardSystem GrowTxState GrowTxAction where
  isInit := isGrowTxInit
  stepRel := fun s a s' => (a, s') ∈ growTxStep pol s
  predecessors := growTxPredecessors pol
  pred_sound := fun s' a s h => growTxPredecessors_sound pol s' a s h

/-- Exact triggering bad states where `childTryEnterRun` trips `illegalRunBug`
    or `joinAndCleanup` trips `leakedSlotBug`. -/
def growTxBadStates : List GrowTxState :=
  let runBad :=
    [GrowPhase.preparing, GrowPhase.aborted].flatMap fun ph =>
    allLaunches.map fun ls =>
      { phase := ph, pstateInit := true, threadCreated := true, threadExited := false,
        launchState := ls, enteredRunLoop := true, illegalRunBug := true, leakedSlotBug := false }
  let leakBad :=
    [{ phase := .idle, pstateInit := true, threadCreated := false, threadExited := false,
       launchState := .abort, enteredRunLoop := false, illegalRunBug := false, leakedSlotBug := true }]
  runBad ++ leakBad

theorem growTxBadStates_violate_safe :
    ∀ s ∈ growTxBadStates, ¬ growTxSafe s := by
  intro s hs hSafe
  unfold growTxBadStates at hs
  rw [List.mem_append] at hs
  rcases hs with hRun | hLeak
  · simp only [List.mem_flatMap, List.mem_map] at hRun
    rcases hRun with ⟨_, _, _, _, rfl⟩
    have := hSafe.1
    cases this
  · simp only [List.mem_singleton] at hLeak
    subst hLeak
    have := hSafe.2
    cases this

def safeGrowSys : BackwardSystem GrowTxState GrowTxAction :=
  mkGrowTxSys { parkChildBeforeCommit := true, cleanupOnRollback := true }

def mutantDropLaunchParkSys : BackwardSystem GrowTxState GrowTxAction :=
  mkGrowTxSys { parkChildBeforeCommit := false, cleanupOnRollback := true }

def mutantDropRollbackCleanupSys : BackwardSystem GrowTxState GrowTxAction :=
  mkGrowTxSys { parkChildBeforeCommit := true, cleanupOnRollback := false }

def safeGrowSearch : BackwardRefuteResult GrowTxState GrowTxAction :=
  backwardSearch safeGrowSys growTxBadStates 8 64 256

def dropLaunchParkSearch : BackwardRefuteResult GrowTxState GrowTxAction :=
  backwardSearch mutantDropLaunchParkSys growTxBadStates 8 64 256

def dropRollbackCleanupSearch : BackwardRefuteResult GrowTxState GrowTxAction :=
  backwardSearch mutantDropRollbackCleanupSys growTxBadStates 8 64 256

theorem safe_grow_tx_backward_exhausted :
    safeGrowSearch.isRefuted = false := by
  decide

theorem safe_grow_tx_not_budget_exceeded :
    (safeGrowSearch.toProbeObservation "safe" "d" false).satisfied "d" = true := by
  decide

theorem mutant_drop_launch_park_refuted :
    ∃ tr, dropLaunchParkSearch = .refuted tr ∧
      ¬ (∀ s, Reachable mutantDropLaunchParkSys.isInit mutantDropLaunchParkSys.stepRel s →
              growTxSafe s) := by
  cases h : dropLaunchParkSearch with
  | refuted tr =>
      exact ⟨tr, rfl, backwardSearch_refutes_invariant mutantDropLaunchParkSys
        growTxBadStates growTxSafe 8 64 256 tr growTxBadStates_violate_safe h⟩
  | exhausted _ =>
      have : dropLaunchParkSearch.isRefuted = true := by decide
      simp [h, BackwardRefuteResult.isRefuted] at this
  | budgetExceeded _ =>
      have : dropLaunchParkSearch.isRefuted = true := by decide
      simp [h, BackwardRefuteResult.isRefuted] at this

theorem mutant_drop_rollback_cleanup_refuted :
    ∃ tr, dropRollbackCleanupSearch = .refuted tr ∧
      ¬ (∀ s, Reachable mutantDropRollbackCleanupSys.isInit mutantDropRollbackCleanupSys.stepRel s →
              growTxSafe s) := by
  cases h : dropRollbackCleanupSearch with
  | refuted tr =>
      exact ⟨tr, rfl, backwardSearch_refutes_invariant mutantDropRollbackCleanupSys
        growTxBadStates growTxSafe 8 64 256 tr growTxBadStates_violate_safe h⟩
  | exhausted _ =>
      have : dropRollbackCleanupSearch.isRefuted = true := by decide
      simp [h, BackwardRefuteResult.isRefuted] at this
  | budgetExceeded _ =>
      have : dropRollbackCleanupSearch.isRefuted = true := by decide
      simp [h, BackwardRefuteResult.isRefuted] at this

/-- Legal adversarial corner: grow fails mid-prepare, aborts parked child,
    joins, and cleans up back to `IDLE` with zero leaked pstates and zero run entry. -/
def legalGrowRollbackCornerStates : List GrowTxState :=
  [{ phase := .idle
   , pstateInit := false
   , threadCreated := false
   , threadExited := false
   , launchState := .abort
   , enteredRunLoop := false
   , illegalRunBug := false
   , leakedSlotBug := false }]

def legalGrowRollbackCornerSearch : BackwardRefuteResult GrowTxState GrowTxAction :=
  backwardSearch safeGrowSys legalGrowRollbackCornerStates 8 64 256

theorem legal_grow_rollback_corner_reachable :
    legalGrowRollbackCornerSearch.isRefuted = true := by
  decide

/-! ## Part 3: Multi-VM Concurrent Teardown & Signal Registry (`MultiVmRegState`) -/

structure MultiVmRegPolicy where
  drainRegistryReaders : Bool := true
  deriving DecidableEq, Repr

structure MultiVmRegState where
  vm1Linked       : Bool
  vm1Alive        : Bool
  regWriterClosed : Bool
  readerActive    : Bool
  signalPending   : Bool
  vm0Signaled     : Bool
  uafDestroyedVm  : Bool
  deriving DecidableEq, Repr

inductive MultiVmRegAction where
  | readerBegin
  | readerDeliverEnd
  | signalParkClosed
  | vm1CloseRegistry
  | vm1UnlinkDestroyReopen
  deriving DecidableEq, Repr

def multiVmRegSafe (s : MultiVmRegState) : Prop :=
  s.uafDestroyedVm = false

def multiVmRegInit : MultiVmRegState :=
  { vm1Linked := true, vm1Alive := true, regWriterClosed := false,
    readerActive := false, signalPending := false, vm0Signaled := false,
    uafDestroyedVm := false }

def isMultiVmRegInit (s : MultiVmRegState) : Bool :=
  s == multiVmRegInit

def multiVmRegStep (pol : MultiVmRegPolicy) (s : MultiVmRegState) :
    List (MultiVmRegAction × MultiVmRegState) :=
  let aBegin :=
    if !s.readerActive && !s.regWriterClosed then
      [(.readerBegin, { s with readerActive := true })]
    else []
  let aDeliver :=
    if s.readerActive then
      let uaf := s.uafDestroyedVm || (s.vm1Linked && !s.vm1Alive)
      [(.readerDeliverEnd, { s with readerActive := false, vm0Signaled := true,
                                    uafDestroyedVm := uaf })]
    else []
  let aPark :=
    if s.regWriterClosed && !s.signalPending then
      [(.signalParkClosed, { s with signalPending := true })]
    else []
  let aClose :=
    if s.vm1Alive && !s.regWriterClosed then
      if pol.drainRegistryReaders then
        [(.vm1CloseRegistry, { s with regWriterClosed := true })]
      else []
    else []
  let aDestroy :=
    if s.vm1Alive then
      if pol.drainRegistryReaders then
        if s.regWriterClosed && !s.readerActive then
          [(.vm1UnlinkDestroyReopen,
            { s with vm1Linked := false, vm1Alive := false, regWriterClosed := false,
                     vm0Signaled := s.vm0Signaled || s.signalPending, signalPending := false })]
        else []
      else
        [(.vm1UnlinkDestroyReopen, { s with vm1Alive := false })]
    else []
  aBegin ++ aDeliver ++ aPark ++ aClose ++ aDestroy

private def multiVmRegCandidatePreds (s' : MultiVmRegState) : List MultiVmRegState :=
  let fromBegin :=
    if s'.readerActive && !s'.regWriterClosed then
      [{ s' with readerActive := false }]
    else []
  let fromDeliver :=
    if !s'.readerActive && s'.vm0Signaled then
      [ { s' with readerActive := true, vm0Signaled := false, uafDestroyedVm := false }
      , { s' with readerActive := true, vm0Signaled := true, uafDestroyedVm := false } ]
    else []
  let fromPark :=
    if s'.regWriterClosed && s'.signalPending then
      [{ s' with signalPending := false }]
    else []
  let fromClose :=
    if s'.vm1Alive && s'.regWriterClosed then
      [{ s' with regWriterClosed := false }]
    else []
  let fromDestroy :=
    if !s'.vm1Alive then
      [ { s' with vm1Linked := true, vm1Alive := true, regWriterClosed := true, signalPending := false }
      , { s' with vm1Linked := true, vm1Alive := true, regWriterClosed := true, signalPending := true, vm0Signaled := false }
      , { s' with vm1Alive := true } ]
    else []
  fromBegin ++ fromDeliver ++ fromPark ++ fromClose ++ fromDestroy

def multiVmRegPredecessors (pol : MultiVmRegPolicy) (target : MultiVmRegState) :
    List (MultiVmRegAction × MultiVmRegState) :=
  (multiVmRegCandidatePreds target).flatMap fun s =>
    (multiVmRegStep pol s).filterMap fun (a, next) =>
      if next == target then some (a, s) else none

theorem multiVmRegPredecessors_sound (pol : MultiVmRegPolicy)
    (target : MultiVmRegState) (a : MultiVmRegAction) (s : MultiVmRegState)
    (hMem : (a, s) ∈ multiVmRegPredecessors pol target) :
    (a, target) ∈ multiVmRegStep pol s := by
  unfold multiVmRegPredecessors at hMem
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

def mkMultiVmRegSys (pol : MultiVmRegPolicy) :
    BackwardSystem MultiVmRegState MultiVmRegAction where
  isInit := isMultiVmRegInit
  stepRel := fun s a s' => (a, s') ∈ multiVmRegStep pol s
  predecessors := multiVmRegPredecessors pol
  pred_sound := fun s' a s h => multiVmRegPredecessors_sound pol s' a s h

def multiVmRegBadStates : List MultiVmRegState :=
  [ { vm1Linked := true, vm1Alive := false, regWriterClosed := false,
      readerActive := false, signalPending := false, vm0Signaled := true,
      uafDestroyedVm := true } ]

theorem multiVmRegBadStates_violate_safe : ∀ s ∈ multiVmRegBadStates, ¬ multiVmRegSafe s := by
  intro s hs hSafe
  simp only [multiVmRegBadStates, List.mem_cons, List.not_mem_nil, or_false] at hs
  subst hs
  unfold multiVmRegSafe at hSafe
  cases hSafe

def safeMultiVmRegSys : BackwardSystem MultiVmRegState MultiVmRegAction :=
  mkMultiVmRegSys {}

def mutantDropRegDrainSys : BackwardSystem MultiVmRegState MultiVmRegAction :=
  mkMultiVmRegSys { drainRegistryReaders := false }

def safeMultiVmRegSearch : BackwardRefuteResult MultiVmRegState MultiVmRegAction :=
  backwardSearch safeMultiVmRegSys multiVmRegBadStates 6 64 256

def mutantDropRegDrainSearch : BackwardRefuteResult MultiVmRegState MultiVmRegAction :=
  backwardSearch mutantDropRegDrainSys multiVmRegBadStates 6 64 256

theorem safe_multivm_reg_backward_exhausted :
    safeMultiVmRegSearch.isRefuted = false := by
  decide

theorem mutant_drop_reg_drain_refuted :
    ∃ tr, mutantDropRegDrainSearch = .refuted tr ∧
      ¬ (∀ s, Reachable mutantDropRegDrainSys.isInit mutantDropRegDrainSys.stepRel s → multiVmRegSafe s) := by
  cases h : mutantDropRegDrainSearch with
  | refuted tr =>
      exact ⟨tr, rfl, backwardSearch_refutes_invariant mutantDropRegDrainSys multiVmRegBadStates multiVmRegSafe
        6 64 256 tr multiVmRegBadStates_violate_safe h⟩
  | exhausted _ =>
      have : mutantDropRegDrainSearch.isRefuted = true := by decide
      simp [h, BackwardRefuteResult.isRefuted] at this
  | budgetExceeded _ =>
      have : mutantDropRegDrainSearch.isRefuted = true := by decide
      simp [h, BackwardRefuteResult.isRefuted] at this

/-! ## Part 4: First-Class LeanPoo `ProbeObservation` Exports -/

def vmRegistryBackwardProbes (targetDigest : String) : List ProbeObservation :=
  [ safeMemberSearch.toProbeObservation "vm_registry_backward_member_gate_safe" targetDigest false
  , safeGrowSearch.toProbeObservation "vm_registry_backward_grow_tx_safe" targetDigest false
  , safeMultiVmRegSearch.toProbeObservation "vm_registry_backward_multivm_signal_safe" targetDigest false
  , dropMemberGateCloseSearch.toProbeObservation "vm_registry_backward_kill_drop_member_gate_close" targetDigest true
  , dropDekkerFlushSearch.toProbeObservation "vm_registry_backward_kill_drop_dekker_flush" targetDigest true
  , dropLaunchParkSearch.toProbeObservation "vm_registry_backward_kill_drop_launch_park" targetDigest true
  , dropRollbackCleanupSearch.toProbeObservation "vm_registry_backward_kill_drop_rollback_cleanup" targetDigest true
  , mutantDropRegDrainSearch.toProbeObservation "vm_registry_backward_kill_drop_reg_drain" targetDigest true
  , legalShrinkDekkerCornerSearch.toProbeObservation "vm_registry_backward_reach_shrink_dekker_corner" targetDigest true
  , legalGrowRollbackCornerSearch.toProbeObservation "vm_registry_backward_reach_grow_rollback_corner" targetDigest true
  ]

theorem vmRegistryBackwardProbes_all_satisfied :
    (vmRegistryBackwardProbes "bundle:modern-c9-vm-registry-v1").all
      (fun o => o.satisfied "bundle:modern-c9-vm-registry-v1") = true := by
  decide

end GambitModern.VmRegistryResize.BackwardRefutation
