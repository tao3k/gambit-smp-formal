/-
   ( / ):
  Machine-checked Lean 4 inductive proof for native (srfi 226) direct scoped
  prompt entry, Fast-Path-A-only in-place rewind (unfrozen prompts & one-shot
  underflows), parameter-cache coherence without ##dynamic-env-bind, and
  non-destructive I4 single-pass call/1cc invocation.
  Note: The final Fiber runtime landing restricts destructive reclaim strictly to
  (not h) frames and takes the proven non-destructive ##continuation-return
  branch on SRFI-226 prompts/underflows to avoid raw_live_spans 1->0->1 memset.
-/

namespace Srfi226ScopedPromptDenvInplaceRewind

inductive HandlerKind where
  | defaultPrompt
  | oneshotUnderflow
  | frozen
  deriving Repr, DecidableEq

inductive CellState where
  | none
  | live
  | consumed
  | promoted
  deriving Repr, DecidableEq

structure State where
  stackBreak : Nat
  satbActive : Bool
  threadDenv : Nat -- 0 = outer old-denv, 1 = prompt tdenv (same local)
  localParamVer : Nat
  cacheParamVer : Nat
  promptActive : Bool
  promptHandler : HandlerKind
  promptTop : Nat
  promptBreakAtCap : Nat
  promptSavedDenv : Nat
  innerCapturedBelow : Bool
  cellState : CellState
  cellTargetActive : Bool
  aliasedReclaims : Nat
  denvMismatch : Nat
  burnedCellOnError : Nat
  deriving Repr, DecidableEq

def Inv (s : State) : Prop :=
  s.aliasedReclaims = 0 ∧
  s.denvMismatch = 0 ∧
  s.burnedCellOnError = 0 ∧
  s.cacheParamVer = s.localParamVer ∧
  (s.promptActive = false → s.threadDenv = 0) ∧
  (s.promptActive = true → s.promptSavedDenv = 0) ∧
  (s.promptActive = true ∧ s.innerCapturedBelow = true → s.stackBreak < s.promptBreakAtCap) ∧
  (s.promptActive = true ∧ s.innerCapturedBelow = false → s.stackBreak ≤ s.promptBreakAtCap)

def initState : State :=
  { stackBreak := 1000
  , satbActive := false
  , threadDenv := 0
  , localParamVer := 1
  , cacheParamVer := 1
  , promptActive := false
  , promptHandler := .frozen
  , promptTop := 0
  , promptBreakAtCap := 0
  , promptSavedDenv := 0
  , innerCapturedBelow := false
  , cellState := .none
  , cellTargetActive := false
  , aliasedReclaims := 0
  , denvMismatch := 0
  , burnedCellOnError := 0 }

theorem init_inv : Inv initState := by
  unfold Inv initState
  decide

def enterDirectScopedPrompt (s : State) (isUnderflow : Bool) : State :=
  if s.promptActive = false ∧ s.stackBreak ≥ 20 then
    { s with
      promptActive := true
    , promptHandler := if isUnderflow then .oneshotUnderflow else .defaultPrompt
    , promptTop := s.stackBreak
    , promptBreakAtCap := s.stackBreak - 10
    , stackBreak := s.stackBreak - 10
    , promptSavedDenv := s.threadDenv
    , innerCapturedBelow := false
    , threadDenv := if isUnderflow then s.threadDenv else 1
    , cellTargetActive := true }
  else s

theorem enterDirectScopedPrompt_preserves (s : State) (uf : Bool) (h : Inv s) :
    Inv (enterDirectScopedPrompt s uf) := by
  rcases h with ⟨hA, hD, hB, hC, hTD, hSD, hIn, hNoIn⟩
  unfold enterDirectScopedPrompt
  split
  · rename_i hCond
    have hPA : s.promptActive = false := hCond.1
    have hZ : s.threadDenv = 0 := hTD hPA
    dsimp [Inv]
    refine ⟨hA, hD, hB, hC, ?_, ?_, ?_, ?_⟩
    · intro hF; cases hF
    · intro _; exact hZ
    · intro ⟨_, hF⟩; cases hF
    · intro _; omega
  · exact ⟨hA, hD, hB, hC, hTD, hSD, hIn, hNoIn⟩

def innerCapture (s : State) (targetsPrompt : Bool) (isOneShot : Bool) : State :=
  if s.promptActive = true ∧ s.stackBreak ≥ 10 then
    { s with
      promptHandler := if targetsPrompt then .frozen else s.promptHandler
    , stackBreak := s.stackBreak - 10
    , innerCapturedBelow := true
    , cellState := if targetsPrompt then (if isOneShot then .live else .promoted) else s.cellState }
  else s

theorem innerCapture_preserves (s : State) (tp os : Bool) (h : Inv s) :
    Inv (innerCapture s tp os) := by
  rcases h with ⟨hA, hD, hB, hC, hTD, hSD, hIn, hNoIn⟩
  unfold innerCapture
  split
  · rename_i hCond
    have hPA : s.promptActive = true := hCond.1
    have hSB : s.stackBreak ≥ 10 := hCond.2
    have hLe : s.stackBreak ≤ s.promptBreakAtCap := by
      cases hIC : s.innerCapturedBelow with
      | false => exact hNoIn ⟨hPA, hIC⟩
      | true => have hLt := hIn ⟨hPA, hIC⟩; omega
    dsimp [Inv]
    refine ⟨hA, hD, hB, hC, ?_, ?_, ?_, ?_⟩
    · intro hF; rw [hPA] at hF; cases hF
    · intro _; exact hSD hPA
    · intro _; omega
    · intro ⟨_, hF⟩; cases hF
  · exact ⟨hA, hD, hB, hC, hTD, hSD, hIn, hNoIn⟩

def isUnfrozen (hk : HandlerKind) : Bool :=
  match hk with
  | .defaultPrompt => true
  | .oneshotUnderflow => true
  | .frozen => false

def promptReturn (s : State) (reclaimAccepts : Bool) : State :=
  if s.promptActive = true then
    let fastPathA := isUnfrozen s.promptHandler && !s.satbActive && (s.stackBreak == s.promptBreakAtCap)
    { s with
      promptActive := false
    , threadDenv := s.promptSavedDenv
    , denvMismatch := if s.promptSavedDenv == 0 then s.denvMismatch else s.denvMismatch + 1
    , aliasedReclaims := if fastPathA && reclaimAccepts && s.innerCapturedBelow then s.aliasedReclaims + 1 else s.aliasedReclaims
    , stackBreak := if fastPathA && reclaimAccepts then s.promptTop else s.stackBreak
    , innerCapturedBelow := false
    , cellTargetActive := false }
  else s

/-- Key Theorem: Fast-Path-A-only guard (`stackBreak == promptBreakAtCap`) makes
    aliased reclamation mathematically impossible even when an unrelated inner
    prompt or raw `call/cc` left the outer prompt unfrozen. -/
theorem promptReturn_preserves (s : State) (acc : Bool) (h : Inv s) :
    Inv (promptReturn s acc) := by
  rcases h with ⟨hA, hD, hB, hC, hTD, hSD, hIn, hNoIn⟩
  unfold promptReturn
  split
  · rename_i hPA
    have hZ : s.promptSavedDenv = 0 := hSD hPA
    have hNoAlias : (isUnfrozen s.promptHandler && !s.satbActive && (s.stackBreak == s.promptBreakAtCap) && acc && s.innerCapturedBelow) = false := by
      cases hIC : s.innerCapturedBelow with
      | false => simp
      | true =>
        have hLt : s.stackBreak < s.promptBreakAtCap := hIn ⟨hPA, hIC⟩
        have hNe : (s.stackBreak == s.promptBreakAtCap) = false := by
          simp only [beq_eq_false_iff_ne]
          omega
        simp [hNe]
    dsimp [Inv]
    refine ⟨?_, ?_, hB, hC, ?_, ?_, ?_, ?_⟩
    · simp [hNoAlias, hA]
    · simp [hZ, hD]
    · intro _; exact hZ
    · intro hF; cases hF
    · intro ⟨hF, _⟩; cases hF
    · intro ⟨hF, _⟩; cases hF
  · exact ⟨hA, hD, hB, hC, hTD, hSD, hIn, hNoIn⟩

def singlePassCall1ccInvoke (s : State) : State :=
  if s.cellState == .live then
    if s.cellTargetActive then
      { s with cellState := .consumed }
    else
      s
  else s

theorem singlePassCall1ccInvoke_preserves (s : State) (h : Inv s) :
    Inv (singlePassCall1ccInvoke s) := by
  rcases h with ⟨hA, hD, hB, hC, hTD, hSD, hIn, hNoIn⟩
  unfold singlePassCall1ccInvoke
  split
  · split
    · dsimp [Inv]; exact ⟨hA, hD, hB, hC, hTD, hSD, hIn, hNoIn⟩
    · exact ⟨hA, hD, hB, hC, hTD, hSD, hIn, hNoIn⟩
  · exact ⟨hA, hD, hB, hC, hTD, hSD, hIn, hNoIn⟩

end Srfi226ScopedPromptDenvInplaceRewind
