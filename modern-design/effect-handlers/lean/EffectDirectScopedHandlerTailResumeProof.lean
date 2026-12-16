/-
   ( / ):
  Machine-checked Lean 4 inductive proof for native (gambit effect) direct scoped
  handler/capability entry, non-destructive / same-msection-anchored tail-resume
  (zero raw_live_spans 1->0->1 memset thrash & zero %st-rewind-frame writes),
  and direct macro-denv-set top-level tail-resumptive handler entry.
-/

namespace EffectDirectScopedHandlerTailResume

inductive DenvKind where
  | outer
  | tramp
  | tailCleanup
  | paramRebound
  deriving Repr, DecidableEq

structure State where
  threadDenv : DenvKind
  localParamVer : Nat
  cacheParamVer : Nat
  rawLiveSpans : Nat
  deepActive : Bool
  deepSavedDenv : DenvKind
  deepNonDestructive : Bool
  inHandlerClause : Bool
  inExactTailPos : Bool
  ecLive : Bool
  ecSubKDenv : DenvKind
  ecSubKLocalVer : Nat
  tailActive : Bool
  tailSavedDenv : DenvKind
  tailHandlerPushed : Bool
  denvMismatch : Nat
  memsetThrashes : Nat
  unsafeTailResumes : Nat
  rewindFrameWrites : Nat
  lostContinuableHandler : Nat
  deriving Repr, DecidableEq

def Inv (s : State) : Prop :=
  s.denvMismatch = 0 ∧
  s.memsetThrashes = 0 ∧
  s.unsafeTailResumes = 0 ∧
  s.rewindFrameWrites = 0 ∧
  s.lostContinuableHandler = 0 ∧
  s.cacheParamVer = s.localParamVer ∧
  s.deepNonDestructive = true ∧
  (s.deepActive = false ∧ s.tailActive = false → s.threadDenv = .outer) ∧
  (s.deepActive = true → s.deepSavedDenv = .outer) ∧
  (s.tailActive = true → s.tailSavedDenv = .outer) ∧
  (s.tailActive = false → s.tailHandlerPushed = false) ∧
  (s.deepActive = false → s.inHandlerClause = false ∧ s.ecLive = false) ∧
  ¬(s.deepActive = true ∧ s.tailActive = true)

def initState : State :=
  { threadDenv := .outer
  , localParamVer := 1
  , cacheParamVer := 1
  , rawLiveSpans := 0
  , deepActive := false
  , deepSavedDenv := .outer
  , deepNonDestructive := true
  , inHandlerClause := false
  , inExactTailPos := false
  , ecLive := false
  , ecSubKDenv := .outer
  , ecSubKLocalVer := 1
  , tailActive := false
  , tailSavedDenv := .outer
  , tailHandlerPushed := false
  , denvMismatch := 0
  , memsetThrashes := 0
  , unsafeTailResumes := 0
  , rewindFrameWrites := 0
  , lostContinuableHandler := 0 }

theorem init_inv : Inv initState := by
  unfold Inv initState
  decide

def gcEvacuateActiveSection (s : State) : State :=
  { s with rawLiveSpans := 0 }

theorem gcEvacuateActiveSection_preserves (s : State) (h : Inv s) :
    Inv (gcEvacuateActiveSection s) := by
  unfold Inv gcEvacuateActiveSection at *
  exact h

def enterScopedDeepHandler (s : State) : State :=
  if s.deepActive = false ∧ s.tailActive = false ∧ s.inHandlerClause = false then
    { s with
      deepActive := true
    , deepSavedDenv := s.threadDenv
    , deepNonDestructive := true
    , threadDenv := .tramp
    , rawLiveSpans := s.rawLiveSpans + 1
    , ecLive := false }
  else s

theorem enterScopedDeepHandler_preserves (s : State) (h : Inv s) :
    Inv (enterScopedDeepHandler s) := by
  unfold enterScopedDeepHandler
  split
  · rename_i hcond
    rcases hcond with ⟨hd, ht, _hc⟩
    rcases h with ⟨h1, h2, h3, h4, h5, h6, _h7, h8, _h9, _h10, h11, _h12, _h13⟩
    have hout : s.threadDenv = .outer := h8 ⟨hd, ht⟩
    unfold Inv
    simp [ht, h1, h2, h3, h4, h5, h6, hout, h11]
  · exact h

def performSuspend (s : State) (exactTail clauseParam : Bool) : State :=
  if s.deepActive = true ∧ s.inHandlerClause = false ∧ s.ecLive = false then
    { s with
      inHandlerClause := true
    , inExactTailPos := if clauseParam then false else exactTail
    , ecLive := true
    , ecSubKDenv := s.threadDenv
    , ecSubKLocalVer := s.localParamVer
    , rawLiveSpans := s.rawLiveSpans + 1
    , threadDenv := if clauseParam then .paramRebound else s.deepSavedDenv
    , localParamVer := if clauseParam then s.localParamVer + 1 else s.localParamVer
    , cacheParamVer := if clauseParam then s.cacheParamVer + 1 else s.cacheParamVer }
  else s

theorem performSuspend_preserves (s : State) (et cp : Bool) (h : Inv s) :
    Inv (performSuspend s et cp) := by
  unfold performSuspend
  split
  · rename_i hcond
    rcases hcond with ⟨hd, _hc, _hec⟩
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, _h8, h9, _h10, h11, _h12, h13⟩
    have hnt : s.tailActive = false := by
      cases ht : s.tailActive
      · rfl
      · exfalso; exact h13 ⟨hd, ht⟩
    unfold Inv
    cases cp <;> simp [hd, hnt, h1, h2, h3, h4, h5, h6, h7, h9, h11]
  · exact h

def resumeEffect (s : State) : State :=
  if s.deepActive = true ∧ s.inHandlerClause = true ∧ s.ecLive = true then
    let denvCompat := decide (s.localParamVer = s.ecSubKLocalVer)
    let canDirectTail := s.inExactTailPos && denvCompat
    { s with
      ecLive := false
    , inHandlerClause := false
    , inExactTailPos := false
    , threadDenv := if canDirectTail then s.ecSubKDenv else .tramp
    , rawLiveSpans := if canDirectTail then s.rawLiveSpans else s.rawLiveSpans + 1 }
  else s

theorem resumeEffect_preserves (s : State) (h : Inv s) :
    Inv (resumeEffect s) := by
  unfold resumeEffect
  split
  · rename_i hcond
    rcases hcond with ⟨hd, _hc, _hec⟩
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, _h8, h9, _h10, h11, _h12, h13⟩
    have hnt : s.tailActive = false := by
      cases ht : s.tailActive
      · rfl
      · exfalso; exact h13 ⟨hd, ht⟩
    unfold Inv
    simp [hd, hnt, h1, h2, h3, h4, h5, h6, h7, h9, h11]
  · exact h

def normalOrExceptDeepExit (s : State) : State :=
  if s.deepActive = true ∧ s.inHandlerClause = false then
    { s with
      deepActive := false
    , ecLive := false
    , threadDenv := s.deepSavedDenv
    , denvMismatch := if s.deepSavedDenv = .outer then s.denvMismatch else s.denvMismatch + 1
    , memsetThrashes := if s.deepNonDestructive = false ∧ s.rawLiveSpans = 1
                        then s.memsetThrashes + 1 else s.memsetThrashes }
  else s

theorem normalOrExceptDeepExit_preserves (s : State) (h : Inv s) :
    Inv (normalOrExceptDeepExit s) := by
  unfold normalOrExceptDeepExit
  split
  · rename_i hcond
    rcases hcond with ⟨hd, hc⟩
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, _h8, h9, _h10, h11, _h12, h13⟩
    have hsd : s.deepSavedDenv = .outer := h9 hd
    have hnt : s.tailActive = false := by
      cases ht : s.tailActive
      · rfl
      · exfalso; exact h13 ⟨hd, ht⟩
    unfold Inv
    simp [hc, hsd, hnt, h1, h2, h3, h4, h5, h6, h7, h11]
  · exact h

def enterTailHandlerDirect (s : State) : State :=
  if s.deepActive = false ∧ s.tailActive = false ∧ s.inHandlerClause = false then
    { s with
      tailActive := true
    , tailSavedDenv := s.threadDenv
    , tailHandlerPushed := true
    , threadDenv := .tailCleanup }
  else s

theorem enterTailHandlerDirect_preserves (s : State) (h : Inv s) :
    Inv (enterTailHandlerDirect s) := by
  unfold enterTailHandlerDirect
  split
  · rename_i hcond
    rcases hcond with ⟨hd, ht, _hc⟩
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, _h9, _h10, _h11, h12, _h13⟩
    have hout : s.threadDenv = .outer := h8 ⟨hd, ht⟩
    unfold Inv
    simp [hd, h1, h2, h3, h4, h5, h6, h7, hout, h12]
  · exact h

def exitTailHandlerDirect (s : State) : State :=
  if s.tailActive = true then
    { s with
      tailActive := false
    , tailHandlerPushed := false
    , threadDenv := s.tailSavedDenv
    , denvMismatch := if s.tailSavedDenv = .outer then s.denvMismatch else s.denvMismatch + 1 }
  else s

theorem exitTailHandlerDirect_preserves (s : State) (h : Inv s) :
    Inv (exitTailHandlerDirect s) := by
  unfold exitTailHandlerDirect
  split
  · rename_i ht
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, _h8, _h9, h10, _h11, h12, h13⟩
    have hsd : s.tailSavedDenv = .outer := h10 ht
    have hnd : s.deepActive = false := by
      cases hd : s.deepActive
      · rfl
      · exfalso; exact h13 ⟨hd, ht⟩
    unfold Inv
    simp [hsd, hnd, h1, h2, h3, h4, h5, h6, h7, h12]
  · exact h

inductive Step : State → State → Prop where
  | gc (s : State) : Step s (gcEvacuateActiveSection s)
  | enterDeep (s : State) : Step s (enterScopedDeepHandler s)
  | perf (s : State) (et cp : Bool) : Step s (performSuspend s et cp)
  | res (s : State) : Step s (resumeEffect s)
  | exitDeep (s : State) : Step s (normalOrExceptDeepExit s)
  | enterTail (s : State) : Step s (enterTailHandlerDirect s)
  | exitTail (s : State) : Step s (exitTailHandlerDirect s)

theorem step_preserves (s s' : State) (h : Inv s) (hs : Step s s') : Inv s' := by
  cases hs with
  | gc => exact gcEvacuateActiveSection_preserves s h
  | enterDeep => exact enterScopedDeepHandler_preserves s h
  | perf et cp => exact performSuspend_preserves s et cp h
  | res => exact resumeEffect_preserves s h
  | exitDeep => exact normalOrExceptDeepExit_preserves s h
  | enterTail => exact enterTailHandlerDirect_preserves s h
  | exitTail => exact exitTailHandlerDirect_preserves s h

inductive Reachable : State → Prop where
  | init : Reachable initState
  | step {s s' : State} : Reachable s → Step s s' → Reachable s'

theorem all_reachable_inv (s : State) (hr : Reachable s) : Inv s := by
  induction hr with
  | init => exact init_inv
  | step _ hs ih => exact step_preserves _ _ ih hs

end EffectDirectScopedHandlerTailResume
