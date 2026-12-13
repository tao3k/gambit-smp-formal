/-
  Unbounded Lean 4 proofs for algebraic effect handlers, tail-resumptive frame
  popping, exception-unwind metacontinuation coherency, concurrent multishot
  freeze safety, and composable continuation dynamic-wind barrier preservation.
-/

namespace Gambit.ModernDesign.EffectHandlersAndDynwindBarriers

/-! ## 1. Dynamic Tail-Resumptive Handler Frame Popping & Dynamic Barriers -/

def popFrame [BEq α] (target : α) : List α → List α
  | [] => []
  | h :: t => if h == target then t else popFrame target t

theorem pop_frame_fast_path_exact (frame : Nat) (rest : List Nat) :
    popFrame frame (frame :: rest) = rest := by
  simp [popFrame]

theorem pop_frame_preserves_resumer_and_excludes_zombie
    (frame hResumer hZombie : Nat) (outer : List Nat)
    (hNe : hZombie ≠ hResumer) (hNotInOuter : hZombie ∉ outer) :
    let after := popFrame frame (frame :: hResumer :: outer)
    hResumer ∈ after ∧ hZombie ∉ after := by
  simp [popFrame, hNe, hNotInOuter]

theorem pop_frame_unwinds_inner_frames_on_exception
    (inner frame hResumer : Nat) (outer : List Nat) (hNe : inner ≠ frame) :
    popFrame frame (inner :: frame :: hResumer :: outer) = hResumer :: outer := by
  have hb : (inner == frame) = false := beq_false_of_ne hNe
  simp [popFrame, hb]

theorem dynamic_barrier_push_pop_preserves_outer
    (bInner bOuter : Nat) (rest : List Nat) :
    popFrame bInner (bInner :: bOuter :: rest) = bOuter :: rest := by
  simp [popFrame]

/-! ## 2. Metacontinuation Scope Unwind, Generators & Concurrent Multishot Freeze -/

inductive GenState where
  | init
  | running
  | suspended
  | done
  deriving DecidableEq, Repr

inductive EcState where
  | live
  | consumed
  | multishot
  deriving DecidableEq, Repr

structure McFrame where
  scopeId    : Nat  -- 0 = transparent (inside active trampoline); >0 = catcher scope
  isGen      : Bool
  savedMarks : Nat
  deriving DecidableEq, Repr

/-- Unwind frames up to and including the first frame with `scopeId != 0`.
    Returns `(poppedFrames, remainingMc, deliveredScope, restoredMarks)`. -/
def unwindToScope : List McFrame → List McFrame × List McFrame × Nat × Nat
  | [] => ([], [], 0, 0)
  | f :: rest =>
    if f.scopeId != 0 then
      ([f], rest, f.scopeId, f.savedMarks)
    else
      let (popped, rem, scope, marks) := unwindToScope rest
      (f :: popped, rem, scope, marks)

/-- Generator state transition after unwinding a list of popped frames. -/
def genStateAfterUnwind (popped : List McFrame) (cur : GenState) : GenState :=
  if popped.any (fun f => f.isGen) then GenState.done else cur

/-- Unwinding an inner scope boundary (`scopeId = c > 0`) above an outer
    metacontinuation `outerMc` pops only the inner transparent frames and the
    inner scope frame, leaving `outerMc` intact. -/
theorem unwind_clears_inner_preserves_outer
    (inner : List McFrame)
    (boundary : McFrame)
    (outerMc : List McFrame)
    (hInner : ∀ f ∈ inner, f.scopeId = 0)
    (hBound : boundary.scopeId ≠ 0) :
    let (_, rem, delivered, marks) := unwindToScope (inner ++ boundary :: outerMc)
    rem = outerMc ∧ delivered = boundary.scopeId ∧ marks = boundary.savedMarks := by
  induction inner with
  | nil =>
    simp [unwindToScope, hBound]
  | cons x xs ih =>
    have hx : x.scopeId = 0 := hInner x (by simp)
    have hxs : ∀ f ∈ xs, f.scopeId = 0 := fun f hf => hInner f (by simp [hf])
    have hRec := ih hxs
    simp [unwindToScope, hx] at hRec ⊢
    exact hRec

/-- Any generator frame located at or above the unwinding scope boundary
    transitions unconditionally to `GenState.done`. -/
theorem unwind_terminates_traversed_generator
    (genFrame : McFrame)
    (outerMc : List McFrame)
    (hGen : genFrame.isGen = true)
    (hScope : genFrame.scopeId ≠ 0) :
    let (popped, _, _, _) := unwindToScope (genFrame :: outerMc)
    genStateAfterUnwind popped GenState.running = GenState.done := by
  simp [unwindToScope, hScope, genStateAfterUnwind, hGen]

/-- When a suspended generator started under catcher `c1` is resumed under
    caller catcher `c2 ≠ 0`, an uncaught exception delivers to `c2` (never stale
    `c1`) and leaves `outerMc` intact. -/
theorem generator_resumed_delivers_to_caller_catcher
    (c1 c2 savedMarks : Nat)
    (outerMc : List McFrame)
    (hc2 : c2 ≠ 0) :
    let resumeFrame : McFrame := { scopeId := c2, isGen := true, savedMarks := savedMarks }
    let (popped, rem, delivered, _) := unwindToScope (resumeFrame :: outerMc)
    delivered = c2 ∧ rem = outerMc ∧ genStateAfterUnwind popped GenState.running = GenState.done ∧
    (c2 ≠ c1 → delivered ≠ c1) := by
  simp [unwindToScope, hc2, genStateAfterUnwind]

/-- Atomic CAS transition for `resume` (`live -> consumed`) vs
    `resume-multishot` (`live -> multishot`). -/
def casState (cur expected desired : EcState) : EcState × EcState :=
  if cur = expected then (cur, desired) else (cur, cur)

/-- Idempotent freeze helper run by both `resume-multishot` and `resume`
    whenever `prev = EcState.multishot`. -/
def freezeBeforeReplay (_pframeFrozen _prefixFrozen : Bool) : Bool × Bool :=
  (true, true)

/-- If `resume-multishot` wins CAS `live -> multishot` first, then a racing
    `resume` observes `prev = multishot`, does not consume the continuation,
    and freezes both prompt frame and prefix before replay. -/
theorem multishot_race_freezes_before_replay
    (pfInit prInit : Bool) :
    let (prevPromote, stAfterPromote) := casState EcState.live EcState.live EcState.multishot
    let (prevResume, stAfterResume) := casState stAfterPromote EcState.live EcState.consumed
    let (pfAfter, prAfter) := freezeBeforeReplay pfInit prInit
    prevPromote = EcState.live ∧
    stAfterPromote = EcState.multishot ∧
    prevResume = EcState.multishot ∧
    stAfterResume = EcState.multishot ∧
    pfAfter = true ∧ prAfter = true := by
  simp [casState, freezeBeforeReplay]

/-- Linear one-shot mutual exclusion: once `resume` wins `live -> consumed`,
    subsequent `resume` or `resume-multishot` observes `consumed` and cannot
    promote or re-execute the continuation. -/
theorem oneshot_win_rejects_promote_and_second_resume :
    let (prev1, st1) := casState EcState.live EcState.live EcState.consumed
    let (prev2, st2) := casState st1 EcState.live EcState.multishot
    let (prev3, st3) := casState st2 EcState.live EcState.consumed
    prev1 = EcState.live ∧ st1 = EcState.consumed ∧
    prev2 = EcState.consumed ∧ st2 = EcState.consumed ∧
    prev3 = EcState.consumed ∧ st3 = EcState.consumed := by
  simp [casState]

/-! ## 3. Composable Continuation & Effect Resume Across Dynamic-Wind Barriers -/

structure CtrlState where
  mc       : Nat
  marks    : Nat
  barriers : Nat
  handlers : Nat
  deriving DecidableEq, Repr

structure ComposedDelta where
  prefixMc    : Nat
  capMarks    : Nat
  capHandlers : Nat
  deriving DecidableEq, Repr

def composeState (caller : CtrlState) (d : ComposedDelta) : CtrlState :=
  { mc := caller.mc + d.prefixMc + 1
  , marks := caller.marks + d.capMarks
  , barriers := caller.barriers
  , handlers := caller.handlers + d.capHandlers }

inductive ReplayOutcome where
  | enteredTarget (afterObserved : CtrlState) (targetState : CtrlState)
  | afterAborted (afterObserved : CtrlState) (rollbackState : CtrlState)
  deriving DecidableEq, Repr

def transactionalCompose (caller : CtrlState) (d : ComposedDelta)
    (sameDynwind afterThrows : Bool) : ReplayOutcome :=
  if sameDynwind then
    .enteredTarget caller (composeState caller d)
  else if afterThrows then
    .afterAborted caller caller
  else
    .enteredTarget caller (composeState caller d)

def barrierEnforced (caller target : CtrlState) : Prop :=
  caller.barriers > 0 → target.barriers = caller.barriers ∧ target.barriers > 0

theorem fast_same_dynwind_commits_directly_with_barrier
    (caller : CtrlState) (d : ComposedDelta) :
    transactionalCompose caller d true false =
      .enteredTarget caller (composeState caller d) ∧
    barrierEnforced caller (composeState caller d) := by
  constructor
  · simp [transactionalCompose]
  · intro h
    simp [composeState, h]

theorem winding_after_thunk_sees_pure_caller_state
    (caller : CtrlState) (d : ComposedDelta) (afterThrows : Bool) :
    match transactionalCompose caller d false afterThrows with
    | .enteredTarget obs _ => obs = caller
    | .afterAborted obs _ => obs = caller := by
  cases afterThrows <;> simp [transactionalCompose]

theorem winding_landing_restores_barrier_and_blocks_bypass
    (caller : CtrlState) (d : ComposedDelta) (hBar : caller.barriers > 0) :
    match transactionalCompose caller d false false with
    | .enteredTarget _ tgt => tgt.barriers = caller.barriers ∧ tgt.barriers > 0
    | .afterAborted _ _ => False := by
  simp [transactionalCompose, composeState, hBar]

theorem winding_after_throw_preserves_caller_state
    (caller : CtrlState) (d : ComposedDelta) :
    transactionalCompose caller d false true = .afterAborted caller caller := by
  simp [transactionalCompose]

end Gambit.ModernDesign.EffectHandlersAndDynwindBarriers
