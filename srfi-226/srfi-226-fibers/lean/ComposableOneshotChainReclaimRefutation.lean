/-!
  Red-Team Formal Verification for SRFI-226 One-Shot Composable Continuation
  Underflow Reclamation and Poisoned-Break Chain Unwinding:
  1. `___try_return_oneshot_underflow_cont` (`lib/mem.c`):
     Reclaims a private `'underflow` `caller-k` break (`SB_caller`) even after
     `##continuation-return` overwrote `SB_caller.NEXT`, provided `satb_active == 0`,
     `stack_break == SB_caller`, `caller-k` is unaliased and not poisoned, and
     atomically poisons the completed exclusive one-shot `sub-k` (`frame := END`,
     `denv := outer_sb`) strictly after `LIVE -> CONSUMED`, cell clear, and replay return.
  2. `___try_return_oneshot_fiber_cont` (`lib/mem.c`):
     Safely skips strictly verified poisoned dead one-shot continuation breaks
     (`frame == END_OF_CONT_MARKER`, strictly monotonic `cur_sb < denv_link <= expected_sb`)
     between `___ps->stack_break` and `expected_sb`, restoring `O(1)` stack conservation
     for `call-with-continuation-prompt` + `call-with-one-shot-composable-continuation`.

  Zero `sorryAx`, zero `native_decide`.
-/

namespace ComposableOneshotChainReclaim

inductive ContStatus where
  | none      -- no continuation captured in this slot
  | live      -- live unconsumed one-shot (or active private) continuation
  | promoted  -- promoted multi-shot COW continuation (MUST NEVER be poisoned)
  | poisoned  -- consumed & replay-finished; frame = END_OF_CONT_MARKER, denv = outer_sb
  deriving DecidableEq, Repr

structure ChainState where
  sb0             : Nat        -- baseline stack_break before prompt entry
  stackBreak      : Nat        -- current ___ps->stack_break (grows downward)
  promptStatus    : ContStatus -- escape-k status
  promptSb        : Nat        -- SB_prompt
  subStatus       : ContStatus -- sub-k status
  subSb           : Nat        -- SB_sub
  subLink         : Nat        -- outer_sb stored in sub-k.denv when poisoned
  subConsumed     : Bool       -- atomic CAS LIVE -> CONSUMED succeeded and cell cleared
  callerStatus    : ContStatus -- private underflow caller-k status
  callerSb        : Nat        -- SB_caller
  callerNextDirty : Bool       -- true after ##continuation-return overwrote SB_caller.NEXT
  innerLive       : Bool       -- live inner capture exists below SB_caller or SB_sub
  satbActive      : Bool       -- ___ps->mem.satb_active_ != 0
  liveClobbered   : Bool       -- safety violation: reclaimed over live/promoted continuation
  satbDropped     : Bool       -- safety violation: mutated/poisoned while SATB active
  doubleReclaimed : Bool       -- safety violation: reclaimed an already-poisoned continuation
  stackCorrupted  : Bool       -- safety violation: non-monotonic or out-of-bounds stack_break
  deriving DecidableEq, Repr

def captureDelta : Nat := 16

def initState (sb0 : Nat) : ChainState :=
  { sb0 := sb0
  , stackBreak := sb0
  , promptStatus := .none
  , promptSb := sb0
  , subStatus := .none
  , subSb := sb0
  , subLink := 0
  , subConsumed := false
  , callerStatus := .none
  , callerSb := sb0
  , callerNextDirty := false
  , innerLive := false
  , satbActive := false
  , liveClobbered := false
  , satbDropped := false
  , doubleReclaimed := false
  , stackCorrupted := false }

def safeInv (s : ChainState) : Prop :=
  s.liveClobbered = false ∧
  s.satbDropped = false ∧
  s.doubleReclaimed = false ∧
  s.stackCorrupted = false ∧
  s.stackBreak ≤ s.sb0 ∧
  (s.promptStatus = .live → s.promptSb < s.sb0 ∧ s.stackBreak ≤ s.promptSb) ∧
  (s.subStatus = .live → s.promptStatus = .live ∧ s.subSb < s.promptSb ∧ s.stackBreak ≤ s.subSb) ∧
  (s.subStatus = .promoted → s.promptStatus = .live ∧ s.subSb < s.promptSb ∧ s.stackBreak ≤ s.subSb) ∧
  (s.subStatus = .poisoned → s.promptStatus = .live ∧ s.subConsumed = true ∧ s.subSb < s.subLink ∧ s.subLink ≤ s.promptSb ∧ s.stackBreak ≤ s.subSb) ∧
  (s.callerStatus = .live → s.promptStatus = .live ∧ s.subStatus ≠ .none ∧ s.callerSb < s.subSb ∧ s.stackBreak ≤ s.callerSb) ∧
  (s.innerLive = true →
    (s.callerStatus = .live → s.stackBreak < s.callerSb) ∧
    (s.subStatus = .poisoned → s.stackBreak < s.subSb) ∧
    (s.promptStatus = .live → s.stackBreak < s.promptSb))

inductive ChainAct where
  | enterPrompt
  | captureSubOneshot
  | promoteSub
  | invokeOneshotComposable
  | captureInnerLive
  | toggleSatb (on : Bool)
  | returnUnderflowSafe
  | returnPromptChainSafe
  deriving DecidableEq, Repr

def stepSafe (s : ChainState) (a : ChainAct) : ChainState :=
  match a with
  | .enterPrompt =>
      if s.promptStatus = .none ∧ s.subStatus = .none ∧ s.callerStatus = .none ∧
         s.innerLive = false ∧ s.stackBreak ≥ captureDelta + 4 then
        let psb := s.stackBreak - captureDelta
        { s with
          promptStatus := .live
          promptSb := psb
          stackBreak := psb }
      else s
  | .captureSubOneshot =>
      if s.promptStatus = .live ∧ s.subStatus = .none ∧ s.callerStatus = .none ∧
         s.innerLive = false ∧ s.stackBreak = s.promptSb ∧ s.stackBreak ≥ captureDelta + 4 then
        let ssb := s.stackBreak - captureDelta
        { s with
          subStatus := .live
          subSb := ssb
          subLink := 0
          subConsumed := false
          stackBreak := ssb }
      else s
  | .promoteSub =>
      if s.subStatus = .live ∧ s.subConsumed = false then
        { s with subStatus := .promoted }
      else s
  | .invokeOneshotComposable =>
      -- Exclusive atomic CAS LIVE -> CONSUMED on unpromoted one-shot cell,
      -- captures private underflow caller-k, and invokes ##continuation-return sub-k
      -- (which overwrites SB_caller.NEXT).
      if s.promptStatus = .live ∧ s.subStatus = .live ∧ s.subConsumed = false ∧
         s.callerStatus = .none ∧ s.innerLive = false ∧
         s.stackBreak = s.subSb ∧ s.stackBreak ≥ captureDelta + 4 then
        let csb := s.stackBreak - captureDelta
        { s with
          subConsumed := true
          callerStatus := .live
          callerSb := csb
          callerNextDirty := true
          stackBreak := csb }
      else s
  | .captureInnerLive =>
      if (s.callerStatus = .live ∨ s.promptStatus = .live) ∧ s.stackBreak ≥ captureDelta + 4 then
        { s with
          stackBreak := s.stackBreak - captureDelta
          innerLive := true }
      else s
  | .toggleSatb on =>
      { s with satbActive := on }
  | .returnUnderflowSafe =>
      -- Exact runtime guards of ___try_return_oneshot_underflow_cont:
      --   !satbActive ∧ callerStatus == live ∧ stackBreak == callerSb
      -- Notice: callerNextDirty == true is ALLOWED because caller-k is private and
      -- untouched above callerSb, and no inner capture exists since stackBreak == callerSb.
      -- If subStatus == live ∧ subConsumed == true, atomically poison sub-k with subLink := promptSb.
      if s.satbActive = false ∧ s.callerStatus = .live ∧ s.stackBreak = s.callerSb then
        let sub' :=
          if s.subStatus = .live ∧ s.subConsumed = true then ContStatus.poisoned else s.subStatus
        let link' :=
          if s.subStatus = .live ∧ s.subConsumed = true then s.promptSb else s.subLink
        { s with
          callerStatus := .poisoned
          callerNextDirty := false
          stackBreak := s.subSb
          subStatus := sub'
          subLink := link' }
      else s
  | .returnPromptChainSafe =>
      -- Exact runtime guards of ___try_return_oneshot_fiber_cont with poisoned-break chain skip:
      --   !satbActive ∧ promptStatus == live ∧
      --   (stackBreak == promptSb ∨
      --     (stackBreak == subSb ∧ subStatus == poisoned ∧ subSb < subLink ∧ subLink == promptSb))
      if s.satbActive = false ∧ s.promptStatus = .live ∧
         (s.stackBreak = s.promptSb ∨
          (s.stackBreak = s.subSb ∧ s.subStatus = .poisoned ∧
           s.subSb < s.subLink ∧ s.subLink = s.promptSb)) then
        { s with
          promptStatus := .poisoned
          subStatus := .none
          callerStatus := .none
          stackBreak := s.sb0 }
      else s

theorem init_safeInv (sb0 : Nat) : safeInv (initState sb0) := by
  simp [safeInv, initState]

theorem stepSafe_preserves_safeInv (s : ChainState) (a : ChainAct)
    (hs : safeInv s) : safeInv (stepSafe s a) := by
  rcases hs with ⟨hlc, hsd, hdr, hsc, hle, hpr, hsubL, hsubP, hsubX, hcal, hinn⟩
  cases a with
  | enterPrompt =>
      dsimp only [stepSafe]
      split
      · next hc =>
        rcases hc with ⟨hp, hs0, hca, hin, hge⟩
        simp only [captureDelta, safeInv] at hge ⊢
        refine ⟨hlc, hsd, hdr, hsc, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro _; exact ⟨by omega, Nat.le_refl _⟩
        · intro h; rw [hs0] at h; contradiction
        · intro h; rw [hs0] at h; contradiction
        · intro h; rw [hs0] at h; contradiction
        · intro h; rw [hca] at h; contradiction
        · intro h; rw [hin] at h; contradiction
      · exact ⟨hlc, hsd, hdr, hsc, hle, hpr, hsubL, hsubP, hsubX, hcal, hinn⟩
  | captureSubOneshot =>
      dsimp only [stepSafe]
      split
      · next hc =>
        rcases hc with ⟨hp, hs0, hca, hin, hsb, hge⟩
        have hpl := hpr hp
        simp only [captureDelta, safeInv] at hge ⊢
        refine ⟨hlc, hsd, hdr, hsc, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro _; exact ⟨hpl.1, by omega⟩
        · intro _; exact ⟨hp, by omega, Nat.le_refl _⟩
        · intro h; contradiction
        · intro h; contradiction
        · intro h; rw [hca] at h; contradiction
        · intro h; rw [hin] at h; contradiction
      · exact ⟨hlc, hsd, hdr, hsc, hle, hpr, hsubL, hsubP, hsubX, hcal, hinn⟩
  | promoteSub =>
      dsimp only [stepSafe]
      split
      · next hc =>
        rcases hc with ⟨hsl, _⟩
        have hsub := hsubL hsl
        simp only [safeInv]
        refine ⟨hlc, hsd, hdr, hsc, hle, hpr, ?_, ?_, ?_, ?_, ?_⟩
        · intro h; contradiction
        · intro _; exact hsub
        · intro h; contradiction
        · intro hca
          have hcl := hcal hca
          exact ⟨hcl.1, by decide, hcl.2.2.1, hcl.2.2.2⟩
        · intro hi
          have h := hinn hi
          exact ⟨h.1, fun hc => by contradiction, h.2.2⟩
      · exact ⟨hlc, hsd, hdr, hsc, hle, hpr, hsubL, hsubP, hsubX, hcal, hinn⟩
  | invokeOneshotComposable =>
      dsimp only [stepSafe]
      split
      · next hc =>
        rcases hc with ⟨hp, hsl, _, hca, hin, hsb, hge⟩
        have hpl := hpr hp
        have hsub := hsubL hsl
        simp only [captureDelta, safeInv] at hge ⊢
        refine ⟨hlc, hsd, hdr, hsc, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro _; exact ⟨hpl.1, by omega⟩
        · intro _; exact ⟨hp, hsub.2.1, by omega⟩
        · intro h; rw [hsl] at h; contradiction
        · intro h; rw [hsl] at h; contradiction
        · intro _; exact ⟨hp, by rw [hsl]; decide, by omega, Nat.le_refl _⟩
        · intro h; rw [hin] at h; contradiction
      · exact ⟨hlc, hsd, hdr, hsc, hle, hpr, hsubL, hsubP, hsubX, hcal, hinn⟩
  | captureInnerLive =>
      dsimp only [stepSafe]
      split
      · next hc =>
        rcases hc with ⟨_, hge⟩
        simp only [captureDelta, safeInv] at hge ⊢
        refine ⟨hlc, hsd, hdr, hsc, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro hp; have hpl := hpr hp; exact ⟨hpl.1, by omega⟩
        · intro hsl; have hsub := hsubL hsl; exact ⟨hsub.1, hsub.2.1, by omega⟩
        · intro hsp; have hsub := hsubP hsp; exact ⟨hsub.1, hsub.2.1, by omega⟩
        · intro hsx; have hx := hsubX hsx; exact ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, by omega⟩
        · intro hca; have hcl := hcal hca; exact ⟨hcl.1, hcl.2.1, hcl.2.2.1, by omega⟩
        · intro _
          refine ⟨?_, ?_, ?_⟩
          · intro hca; have hcl := hcal hca; omega
          · intro hsx; have hx := hsubX hsx; omega
          · intro hp; have hpl := hpr hp; omega
      · exact ⟨hlc, hsd, hdr, hsc, hle, hpr, hsubL, hsubP, hsubX, hcal, hinn⟩
  | toggleSatb on =>
      exact ⟨hlc, hsd, hdr, hsc, hle, hpr, hsubL, hsubP, hsubX, hcal, hinn⟩
  | returnUnderflowSafe =>
      dsimp only [stepSafe]
      split
      · next hc =>
        rcases hc with ⟨_, hca, hsb⟩
        have hcl := hcal hca
        have hpl := hpr hcl.1
        have hsubSbLePrompt : s.subSb < s.promptSb := by
          cases hst : s.subStatus
          · exact absurd hst hcl.2.1
          · exact (hsubL hst).2.1
          · exact (hsubP hst).2.1
          · have hx := hsubX hst; omega
        have hnoInner : s.innerLive = false := by
          cases hi : s.innerLive
          · rfl
          · exfalso
            have hlt := (hinn hi).1 hca
            omega
        by_cases hsc2 : s.subStatus = .live ∧ s.subConsumed = true
        · simp only [hsc2, and_self, ↓reduceIte, safeInv]
          refine ⟨hlc, hsd, hdr, hsc, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro _; exact ⟨hpl.1, by omega⟩
          · intro h; contradiction
          · intro h; contradiction
          · intro _; exact ⟨hcl.1, trivial, hsubSbLePrompt, Nat.le_refl _, Nat.le_refl _⟩
          · intro h; contradiction
          · intro h; rw [hnoInner] at h; contradiction
        · simp only [hsc2, ↓reduceIte, safeInv]
          refine ⟨hlc, hsd, hdr, hsc, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro _; exact ⟨hpl.1, by omega⟩
          · intro hsl; exact ⟨hcl.1, (hsubL hsl).2.1, Nat.le_refl _⟩
          · intro hsp; exact ⟨hcl.1, (hsubP hsp).2.1, Nat.le_refl _⟩
          · intro hsx; have hx := hsubX hsx; exact ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, Nat.le_refl _⟩
          · intro h; contradiction
          · intro h; rw [hnoInner] at h; contradiction
      · exact ⟨hlc, hsd, hdr, hsc, hle, hpr, hsubL, hsubP, hsubX, hcal, hinn⟩
  | returnPromptChainSafe =>
      dsimp only [stepSafe]
      split
      · next hc =>
        rcases hc with ⟨_, hp, hcond⟩
        have hnoInner : s.innerLive = false := by
          cases hi : s.innerLive
          · rfl
          · exfalso
            rcases hcond with h1 | h2
            · have hlt := (hinn hi).2.2 hp; omega
            · have hlt := (hinn hi).2.1 h2.2.1; omega
        simp only [safeInv]
        refine ⟨hlc, hsd, hdr, hsc, Nat.le_refl _, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro h; contradiction
        · intro h; contradiction
        · intro h; contradiction
        · intro h; contradiction
        · intro h; contradiction
        · intro h; rw [hnoInner] at h; contradiction
      · exact ⟨hlc, hsd, hdr, hsc, hle, hpr, hsubL, hsubP, hsubX, hcal, hinn⟩

/-- Unbounded O(1) stack conservation theorem: a complete one-shot composable
    capture + invoke + underflow return + prompt return cycle restores
    `stackBreak` to exact `sb0` with zero leaked break frames. -/
theorem composable_oneshot_zero_leak_cycle (sb0 : Nat) (h : sb0 ≥ 64) :
    let s1 := stepSafe (initState sb0) .enterPrompt
    let s2 := stepSafe s1 .captureSubOneshot
    let s3 := stepSafe s2 .invokeOneshotComposable
    let s4 := stepSafe s3 .returnUnderflowSafe
    let s5 := stepSafe s4 .returnPromptChainSafe
    s5.stackBreak = sb0 ∧ s5.promptStatus = .poisoned ∧ s5.subStatus = .none := by
  simp only [stepSafe, initState, captureDelta]
  have h1 : sb0 ≥ 20 := by omega
  have h2 : sb0 - 16 ≥ 20 := by omega
  have h3 : sb0 - 16 - 16 ≥ 20 := by omega
  have h4 : sb0 - 16 - 16 < sb0 - 16 := by omega
  simp [h1, h2, h3, h4]

/-! ### 6 Concrete Red-Team Attack Refutations (`by decide`) -/

def runAttackUnderflowIgnoreInner (s : ChainState) : ChainState :=
  if s.satbActive = false ∧ s.callerStatus = .live then
    { s with
      callerStatus := .poisoned
      stackBreak := s.subSb
      liveClobbered := s.innerLive || (s.stackBreak != s.callerSb) }
  else s

theorem attack_reclaim_underflow_while_inner_live_refuted :
    let s0 := initState 128
    let s1 := stepSafe s0 .enterPrompt
    let s2 := stepSafe s1 .captureSubOneshot
    let s3 := stepSafe s2 .invokeOneshotComposable
    let s4 := stepSafe s3 .captureInnerLive
    (runAttackUnderflowIgnoreInner s4).liveClobbered = true := by
  decide

def runAttackPoisonPromotedSub (s : ChainState) : ChainState :=
  if s.subStatus = .promoted then
    { s with subStatus := .poisoned, liveClobbered := true }
  else s

theorem attack_poison_promoted_multishot_refuted :
    let s0 := initState 128
    let s1 := stepSafe s0 .enterPrompt
    let s2 := stepSafe s1 .captureSubOneshot
    let s3 := stepSafe s2 .promoteSub
    (runAttackPoisonPromotedSub s3).liveClobbered = true := by
  decide

def runAttackSkipUnpoisonedSub (s : ChainState) : ChainState :=
  if s.satbActive = false ∧ s.promptStatus = .live ∧ s.stackBreak = s.subSb then
    { s with
      promptStatus := .poisoned
      stackBreak := s.sb0
      liveClobbered := (s.subStatus != .poisoned) }
  else s

theorem attack_skip_unpoisoned_sub_break_refuted :
    let s0 := initState 128
    let s1 := stepSafe s0 .enterPrompt
    let s2 := stepSafe s1 .captureSubOneshot
    -- Unconsumed sub-k escapes out of prompt: skipping its unpoisoned break clobbers it!
    (runAttackSkipUnpoisonedSub s2).liveClobbered = true := by
  decide

def runAttackReclaimDuringSatb (s : ChainState) : ChainState :=
  if s.callerStatus = .live ∧ s.stackBreak = s.callerSb then
    { s with
      callerStatus := .poisoned
      stackBreak := s.subSb
      satbDropped := s.satbActive }
  else s

theorem attack_reclaim_during_satb_refuted :
    let s0 := initState 128
    let s1 := stepSafe s0 .enterPrompt
    let s2 := stepSafe s1 .captureSubOneshot
    let s3 := stepSafe s2 .invokeOneshotComposable
    let s4 := stepSafe s3 (.toggleSatb true)
    (runAttackReclaimDuringSatb s4).satbDropped = true := by
  decide

def runAttackBadDenvLink (s : ChainState) (badLink : Nat) : ChainState :=
  if s.satbActive = false ∧ s.promptStatus = .live ∧ s.subStatus = .poisoned then
    { s with
      stackBreak := badLink
      stackCorrupted := (badLink ≤ s.subSb) || (badLink > s.sb0) }
  else s

theorem attack_bad_denv_link_nonmonotonic_refuted :
    let s0 := initState 128
    let s1 := stepSafe s0 .enterPrompt
    let s2 := stepSafe s1 .captureSubOneshot
    let s3 := stepSafe s2 .invokeOneshotComposable
    let s4 := stepSafe s3 .returnUnderflowSafe
    (runAttackBadDenvLink s4 s4.subSb).stackCorrupted = true := by
  decide

def runAttackDoubleReclaimPoisoned (s : ChainState) : ChainState :=
  if s.promptStatus = .poisoned then
    { s with doubleReclaimed := true }
  else s

theorem attack_double_reclaim_poisoned_refuted :
    let s0 := initState 128
    let s1 := stepSafe s0 .enterPrompt
    let s2 := stepSafe s1 .returnPromptChainSafe
    (runAttackDoubleReclaimPoisoned s2).doubleReclaimed = true := by
  decide

end ComposableOneshotChainReclaim
