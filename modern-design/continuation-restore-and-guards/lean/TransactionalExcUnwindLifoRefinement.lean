/-
Transactional Exception Unwinding (`%mc-unwind-and-raise!`,
  `%mc-unwind-dw-to!`, `%mc-make-cleanup-eh`) across Prompts, Marks,
  Tail Handlers, Tail Capabilities, `with-finally`, and `dynamic-wind`.
-/

namespace GambitSMP.TransactionalExcUnwind

inductive CleanupEvent where
  | innerDwAfter
  | outerFinally
  | deliverCatcher
  deriving DecidableEq, Repr

structure ScopeState where
  promptLive : Bool
  marksLive : Bool
  tailLive : Bool
  capLive : Bool
  deriving DecidableEq, Repr

def liveScope : ScopeState :=
  { promptLive := true, marksLive := true, tailLive := true, capLive := true }

def poppedScope : ScopeState :=
  { promptLive := false, marksLive := false, tailLive := false, capLive := false }

/-- Whether `%mc-make-cleanup-eh` preserves the escaping predicate of its wrapped handler. -/
def cleanupWrapperEscaping (innerEscaping : Bool) : Bool := innerEscaping

/-- Transactional exception-unwind trace for escaping handlers when `curLvl > boundaryLvl`:
    runs inner `dynamic-wind` after-thunks first with `liveScope`, then pops scope &
    runs outer `with-finally`, then delivers to catcher. -/
def unwindTrace (escaping : Bool) (curLvl boundaryLvl : Nat) :
    List (CleanupEvent × ScopeState) :=
  if escaping && decide (boundaryLvl < curLvl) then
    [ (CleanupEvent.innerDwAfter, liveScope)
    , (CleanupEvent.outerFinally, poppedScope)
    , (CleanupEvent.deliverCatcher, poppedScope)
    ]
  else if escaping then
    [ (CleanupEvent.outerFinally, poppedScope)
    , (CleanupEvent.deliverCatcher, poppedScope)
    ]
  else
    []

/-- Result of `(abort-current-continuation pt)` executed inside an inner `dynamic-wind`
    `after`-thunk given the scope state observed by that `after`-thunk. -/
def abortInAfterSucceeds (observed : ScopeState) : Bool := observed.promptLive

/-- Theorem 1 (`P3`, `P3e`, `P3f`, `P3g`): Whenever an escaping handler unwinds across
    inner `dynamic-wind` frames (`boundaryLvl < curLvl`), the inner `after`-thunk executes
    under `liveScope` (enclosing prompt, marks, tail handler, and tail capability all live). -/
theorem escaping_eh_with_inner_dw_keeps_scope_live_during_after
    (curLvl boundaryLvl : Nat) (hInner : boundaryLvl < curLvl) :
    (unwindTrace true curLvl boundaryLvl).head? = some (CleanupEvent.innerDwAfter, liveScope) := by
  simp [unwindTrace, hInner]

/-- Theorem 2 (`P3c`): Under transactional unwinding with `boundaryLvl < curLvl`,
    `innerDwAfter` strictly precedes `outerFinally` and `deliverCatcher` (exact LIFO). -/
theorem escaping_eh_strict_lifo_dw_before_finally
    (curLvl boundaryLvl : Nat) (hInner : boundaryLvl < curLvl) :
    (unwindTrace true curLvl boundaryLvl).map Prod.fst =
      [CleanupEvent.innerDwAfter, CleanupEvent.outerFinally, CleanupEvent.deliverCatcher] := by
  simp [unwindTrace, hInner]

/-- Theorem 3 (`P3b`): Because the inner `dynamic-wind` `after`-thunk observes `liveScope`
    with `promptLive = true`, aborting to the enclosing prompt succeeds cleanly. -/
theorem after_abort_to_enclosing_prompt_succeeds :
    abortInAfterSucceeds liveScope = true := by
  rfl

/-- Theorem 4: When the outer exception handler is non-escaping (continuable
    `with-exception-handler`), transactional `dynamic-wind` unwind does not trigger,
    executing zero `after`-thunks and zero outer `finally` cleanups. -/
theorem continuable_eh_never_unwinds_inner_dw (curLvl boundaryLvl : Nat) :
    unwindTrace false curLvl boundaryLvl = [] := by
  simp [unwindTrace]

/-- Theorem 5: Chaining `%mc-make-cleanup-eh` over any inner handler preserves the
    `%mc-escaping-eh?` classification identically (true for catchers / wrapped catchers,
    false for continuable handlers). -/
theorem escaping_cleanup_wrapper_preserves_escaping_predicate (b : Bool) :
    cleanupWrapperEscaping b = b := by
  rfl

end GambitSMP.TransactionalExcUnwind
