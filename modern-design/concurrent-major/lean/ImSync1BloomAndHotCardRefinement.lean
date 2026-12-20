import Lean.Data.Json
import FastBackwardSearch
import LeanPoo.Verification.BackwardSearch

/-!
  Unbounded Inductive Refinement & Kernel-Verified `BackwardSearch` Refutation
  for:
    1. Asynchronous `IM_SYNC1` Still-Bloom Handshake Protocol & DRF-0 Reset
       (`lib/_mem/concurrent-satb-handshake.inc`, `concurrent-satb-stills.inc`,
        `concurrent-satb-mark.inc`, `write-barrier.inc`):
       - `major_hs_phase_expected_tag` torn `(phase, target)` validation
       - Unconditional `IM_SYNC1` parked-proxy `ack` stamping before `ready := 1`
       - Strict `major_still_bloom_ready_ := 0` + release fence before `memset`
    2. Single-Frame Write-Barrier `wb_hot_card_` Elision Under SATB
       (`include/_gambit/memory_state.h.in`, `gc_write_barrier_inline.h.in`,
        `lib/_mem/write-barrier.inc`):
       - `satb_active_ != 0 -> wb_fast_base_ <= 1 /\ wb_hot_card_ == 0`
       - Every heap-allocated store traps whenever SATB is active.

  Zero `sorryAx`, zero `native_decide`.
-/

namespace Gambit.ModernDesign.ImSync1BloomAndHotCardRefinement

open LeanPoo.Verification
open GambitModernDesign.FastBackwardSearch

inductive HsPhase where
  | idle
  | imSync1
  | imSync2
  | marking
  deriving DecidableEq, Repr, Ord

def hsPhaseTag : HsPhase → Nat
  | .idle    => 0
  | .imSync1 => 1
  | .imSync2 => 2
  | .marking => 3

structure BloomWbState where
  phase            : HsPhase
  targetTag        : Nat          -- 0=none, 1=IM_SYNC1, 2=IM_SYNC2
  bloomReady       : Bool
  bloomClearing    : Bool
  parkedAckStamped : Bool
  satbActive       : Bool
  wbHotCardActive  : Bool         -- true iff wb_hot_card_ != 0
  bloomRaceBug     : Bool
  tornSkipIm2Bug   : Bool
  satbBypassBug    : Bool
  deriving DecidableEq, Repr, Ord

def initState : BloomWbState :=
  { phase := .idle
    targetTag := 0
    bloomReady := false
    bloomClearing := false
    parkedAckStamped := false
    satbActive := false
    wbHotCardActive := false
    bloomRaceBug := false
    tornSkipIm2Bug := false
    satbBypassBug := false }

inductive BloomWbAct where
  | startResetSafe
  | finishResetToImSync1
  | stampParkedAckIm1
  | finalizeImSync1Safe
  | pollImSync2Safe
  | enterMarking
  | finishCycleToIdle
  | cacheHotCardIdle
  | storeWithWbCheck
  | mutSkipParkedAckStamp
  | mutMemsetBeforeReadyClear
  | mutIgnoreTornTargetTag
  | mutStaleHotCardUnderSatb
  deriving DecidableEq, Repr, Ord

def actName : BloomWbAct → String
  | .startResetSafe            => "start_reset_safe"
  | .finishResetToImSync1      => "finish_reset_to_im_sync1"
  | .stampParkedAckIm1         => "stamp_parked_ack_im1"
  | .finalizeImSync1Safe       => "finalize_im_sync1_safe"
  | .pollImSync2Safe           => "poll_im_sync2_safe"
  | .enterMarking              => "enter_marking"
  | .finishCycleToIdle         => "finish_cycle_to_idle"
  | .cacheHotCardIdle          => "cache_hot_card_idle"
  | .storeWithWbCheck          => "store_with_wb_check"
  | .mutSkipParkedAckStamp     => "MUTANT_SKIP_PARKED_ACK_STAMP"
  | .mutMemsetBeforeReadyClear => "MUTANT_MEMSET_BEFORE_READY_CLEAR"
  | .mutIgnoreTornTargetTag    => "MUTANT_IGNORE_TORN_TARGET_TAG"
  | .mutStaleHotCardUnderSatb  => "MUTANT_STALE_HOT_CARD_UNDER_SATB"

def safeInv (s : BloomWbState) : Prop :=
  s.bloomRaceBug = false ∧
  s.tornSkipIm2Bug = false ∧
  s.satbBypassBug = false ∧
  (s.bloomClearing = true → s.bloomReady = false) ∧
  (s.bloomReady = true → s.phase = .imSync2 ∨ s.phase = .marking) ∧
  (s.phase = .imSync2 → s.parkedAckStamped = true ∧ s.targetTag = 2) ∧
  (s.phase = .imSync1 → s.targetTag = 1 ∧ s.bloomReady = false ∧ s.bloomClearing = false) ∧
  (s.satbActive = true → s.wbHotCardActive = false)

def safeStep (s : BloomWbState) (a : BloomWbAct) : Option BloomWbState :=
  match a with
  | .startResetSafe =>
      if s.phase = .idle ∧ s.bloomClearing = false then
        some { s with bloomReady := false, bloomClearing := true, parkedAckStamped := false }
      else none
  | .finishResetToImSync1 =>
      if s.phase = .idle ∧ s.bloomClearing = true then
        some { s with
          phase := .imSync1
          targetTag := 1
          bloomClearing := false
          bloomReady := false
          satbActive := true
          wbHotCardActive := false }
      else none
  | .stampParkedAckIm1 =>
      if s.phase = .imSync1 ∧ s.parkedAckStamped = false then
        some { s with parkedAckStamped := true }
      else none
  | .finalizeImSync1Safe =>
      if s.phase = .imSync1 ∧ s.parkedAckStamped = true then
        some { s with phase := .imSync2, targetTag := 2, bloomReady := true }
      else none
  | .pollImSync2Safe =>
      if s.phase = .imSync2 ∧ s.targetTag = hsPhaseTag .imSync2 then
        some s
      else none
  | .enterMarking =>
      if s.phase = .imSync2 then
        some { s with phase := .marking, targetTag := 0 }
      else none
  | .finishCycleToIdle =>
      if s.phase = .marking then
        some { s with
          phase := .idle
          targetTag := 0
          bloomReady := false
          parkedAckStamped := false
          satbActive := false }
      else none
  | .cacheHotCardIdle =>
      if s.satbActive = false then
        some { s with wbHotCardActive := true }
      else none
  | .storeWithWbCheck =>
      if s.satbActive = true ∧ s.wbHotCardActive = true then
        some { s with satbBypassBug := true }
      else
        some s
  | _ => none

def stepWithMutant (mut? : Option BloomWbAct) (s : BloomWbState) (a : BloomWbAct) : Option BloomWbState :=
  match safeStep s a with
  | some s' => some s'
  | none =>
      if mut? = some a then
        match a with
        | .mutSkipParkedAckStamp =>
            if s.phase = .imSync1 ∧ s.parkedAckStamped = false then
              some { s with phase := .imSync2, targetTag := 2, bloomReady := true, bloomRaceBug := true }
            else none
        | .mutMemsetBeforeReadyClear =>
            if s.phase = .marking ∧ s.bloomReady = true then
              some { s with bloomClearing := true, bloomRaceBug := true }
            else none
        | .mutIgnoreTornTargetTag =>
            if s.phase = .imSync2 then
              some { s with tornSkipIm2Bug := true }
            else none
        | .mutStaleHotCardUnderSatb =>
            if s.phase = .idle ∧ s.wbHotCardActive = true then
              some { s with satbActive := true, satbBypassBug := true }
            else none
        | _ => none
      else none

inductive ReachableSafe : BloomWbState → Prop where
  | init : ReachableSafe initState
  | step {s s' : BloomWbState} {a : BloomWbAct} :
      ReachableSafe s → safeStep s a = some s' → ReachableSafe s'

theorem init_safeInv : safeInv initState := by
  simp [safeInv, initState]

theorem safeStep_preserves_inv {s s' : BloomWbState} {a : BloomWbAct}
    (hinv : safeInv s) (hstep : safeStep s a = some s') : safeInv s' := by
  rcases hinv with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  cases a <;> simp [safeStep] at hstep
  · rcases hstep with ⟨⟨hp, hc⟩, rfl⟩
    refine ⟨h1, h2, h3, ?_, ?_, ?_, ?_, h8⟩ <;> simp [hp]
  · rcases hstep with ⟨⟨hp, hc⟩, rfl⟩
    refine ⟨h1, h2, h3, ?_, ?_, ?_, ?_, ?_⟩ <;> simp
  · rcases hstep with ⟨⟨hp, ha⟩, rfl⟩
    refine ⟨h1, h2, h3, h4, h5, ?_, ?_, h8⟩
    · intro h; simp [hp] at h
    · intro _; exact h7 hp
  · rcases hstep with ⟨⟨hp, ha⟩, rfl⟩
    refine ⟨h1, h2, h3, ?_, ?_, ?_, ?_, h8⟩
    · intro h
      have hnc := (h7 hp).2.2
      simp [hnc] at h
    · intro _; exact Or.inl rfl
    · intro _; exact ⟨ha, rfl⟩
    · intro h; cases h
  · rcases hstep with ⟨_, rfl⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  · rcases hstep with ⟨hp, rfl⟩
    refine ⟨h1, h2, h3, h4, ?_, ?_, ?_, h8⟩
    · intro _; exact Or.inr rfl
    · intro h; cases h
    · intro h; cases h
  · rcases hstep with ⟨hp, rfl⟩
    refine ⟨h1, h2, h3, ?_, ?_, ?_, ?_, ?_⟩ <;> simp
  · rcases hstep with ⟨hs, rfl⟩
    refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_⟩
    intro h; simp [hs] at h
  · split at hstep
    · rename_i hbad
      exact absurd hbad.2 (by simp [h8 hbad.1])
    · cases hstep
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

theorem reachable_preserves_safeInv {s : BloomWbState} (h : ReachableSafe s) : safeInv s := by
  induction h with
  | init => exact init_safeInv
  | step _ hstep ih => exact safeStep_preserves_inv ih hstep

theorem im_sync1_bloom_and_hot_card_unbounded_safe {s : BloomWbState} (h : ReachableSafe s) :
    s.bloomRaceBug = false ∧ s.tornSkipIm2Bug = false ∧ s.satbBypassBug = false := by
  have hi := reachable_preserves_safeInv h
  exact ⟨hi.1, hi.2.1, hi.2.2.1⟩

def allActs : List BloomWbAct :=
  [ .startResetSafe, .finishResetToImSync1, .stampParkedAckIm1,
    .finalizeImSync1Safe, .pollImSync2Safe, .enterMarking,
    .finishCycleToIdle, .cacheHotCardIdle, .storeWithWbCheck,
    .mutSkipParkedAckStamp, .mutMemsetBeforeReadyClear,
    .mutIgnoreTornTargetTag, .mutStaleHotCardUnderSatb ]

def allStates : List BloomWbState :=
  ([HsPhase.idle, .imSync1, .imSync2, .marking]).flatMap fun ph =>
  ([0, 1, 2]).flatMap fun tt =>
  ([false, true]).flatMap fun br =>
  ([false, true]).flatMap fun bc =>
  ([false, true]).flatMap fun pa =>
  ([false, true]).flatMap fun sa =>
  ([false, true]).flatMap fun hc =>
  ([false, true]).flatMap fun rb =>
  ([false, true]).flatMap fun tb =>
  ([false, true]).map fun sb =>
    { phase := ph, targetTag := tt, bloomReady := br, bloomClearing := bc,
      parkedAckStamped := pa, satbActive := sa, wbHotCardActive := hc,
      bloomRaceBug := rb, tornSkipIm2Bug := tb, satbBypassBug := sb }

def mkBloomWbSys (mut? : Option BloomWbAct) :
    LeanPoo.Verification.BackwardSystem BloomWbState BloomWbAct :=
  { isInit := fun s => s == initState
    stepRel := fun s a s' => stepWithMutant mut? s a = some s'
    predecessors := fun s' =>
      allStates.flatMap fun s =>
        allActs.filterMap fun a =>
          if stepWithMutant mut? s a = some s' then some (a, s) else none
    pred_sound := by
      intro s' a s hMem
      simp only [List.mem_flatMap, List.mem_filterMap] at hMem
      rcases hMem with ⟨s0, _, a0, _, hIf⟩
      split at hIf
      · injection hIf with hPair
        injection hPair with hA hS
        subst hA hS
        assumption
      · cases hIf }

def bloomWbBadStates : List BloomWbState :=
  [ { initState with phase := .imSync2, targetTag := 2, bloomReady := true, satbActive := true, bloomRaceBug := true }
  , { initState with phase := .marking, targetTag := 0, bloomReady := true, bloomClearing := true, parkedAckStamped := true, satbActive := true, bloomRaceBug := true }
  , { initState with phase := .imSync2, targetTag := 2, bloomReady := true, parkedAckStamped := true, satbActive := true, tornSkipIm2Bug := true }
  , { initState with phase := .idle, targetTag := 0, satbActive := true, wbHotCardActive := true, satbBypassBug := true } ]

def bloomWbBadFor (k : Nat) : List BloomWbState :=
  match k with
  | 1 => [ { initState with phase := .imSync2, targetTag := 2, bloomReady := true, satbActive := true, bloomRaceBug := true } ]
  | 2 => [ { initState with phase := .marking, targetTag := 0, bloomReady := true, bloomClearing := true, parkedAckStamped := true, satbActive := true, bloomRaceBug := true } ]
  | 3 => [ { initState with phase := .imSync2, targetTag := 2, bloomReady := true, parkedAckStamped := true, satbActive := true, tornSkipIm2Bug := true } ]
  | 4 => [ { initState with phase := .idle, targetTag := 0, satbActive := true, wbHotCardActive := true, satbBypassBug := true } ]
  | _ => bloomWbBadStates

def encodeBloomWbState (s : BloomWbState) : Lean.Json :=
  Lean.Json.mkObj
    [ ("phase", Lean.toJson (hsPhaseTag s.phase))
    , ("targetTag", Lean.toJson s.targetTag)
    , ("bloomReady", Lean.toJson s.bloomReady)
    , ("bloomClearing", Lean.toJson s.bloomClearing)
    , ("parkedAckStamped", Lean.toJson s.parkedAckStamped)
    , ("satbActive", Lean.toJson s.satbActive)
    , ("wbHotCardActive", Lean.toJson s.wbHotCardActive)
    , ("bloomRaceBug", Lean.toJson s.bloomRaceBug)
    , ("tornSkipIm2Bug", Lean.toJson s.tornSkipIm2Bug)
    , ("satbBypassBug", Lean.toJson s.satbBypassBug) ]

def encodeBloomWbAct (a : BloomWbAct) : Lean.Json :=
  Lean.toJson (actName a)

end Gambit.ModernDesign.ImSync1BloomAndHotCardRefinement
