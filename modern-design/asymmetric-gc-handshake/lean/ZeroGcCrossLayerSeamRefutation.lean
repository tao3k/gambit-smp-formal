import LeanPoo.Verification.AdversarialSearch
import FastBackwardSearch

/-!
  Cross-Layer Zero-GC Seams (`seam8`–`seam10`) with kernel-verified
  `BackwardSearch` refutation (`0 sorryAx`, `0 native_decide`).

  Closes three model-to-code fidelity seams:
  - `seam8`: Host Enclave (`##with-zero-gc-region`) <-> `zero-gc-sig` native C99 ABI
    (`___ZGC_FN_*`) direct bridge (prohibits falling back to boxed GVM entry).
  - `seam9`: `##with-zero-gc-frame` lexical scratch scope <-> Tier 2 `zgc_bare_arena_t`
    static arena lowering (`n > 64` MUST use arena bump + `hp` restore, never raw stack).
  - `seam10`: External SHM `(base_ptr, byte_len)` <-> `lib/_zero_gc/` lock-free attach
    custody (alignment, bounds, magic/ABI version handshake, active pin before detach).
-/

namespace Gambit.ModernDesign.ZeroGcCrossLayerSeamRefutation

open LeanPoo.Verification
open GambitModernDesign.FastBackwardSearch

/-! ### Generic Finite-State Predecessor Soundness Helper -/

private def finiteStepList {S A : Type} (acts : List A) (stepFn : S → A → Option S) (s : S) :
    List (A × S) :=
  acts.filterMap fun a =>
    match stepFn s a with
    | some s' => some (a, s')
    | none => none

private def finitePredecessors {S A : Type} [BEq S]
    (space : List S) (acts : List A) (stepFn : S → A → Option S) (target : S) :
    List (A × S) :=
  space.flatMap fun s =>
    acts.filterMap fun a =>
      match stepFn s a with
      | some s' => if s' == target then some (a, s) else none
      | none => none

private theorem finitePredecessors_sound {S A : Type} [DecidableEq S]
    (space : List S) (acts : List A) (stepFn : S → A → Option S)
    (target : S) (a : A) (s : S)
    (hMem : (a, s) ∈ finitePredecessors space acts stepFn target) :
    (a, target) ∈ finiteStepList acts stepFn s := by
  unfold finitePredecessors at hMem
  rw [List.mem_flatMap] at hMem
  rcases hMem with ⟨s0, _, hAct⟩
  rw [List.mem_filterMap] at hAct
  rcases hAct with ⟨a0, hA0, hMatch⟩
  cases hStep : stepFn s0 a0 with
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
      simp only [finiteStepList, List.mem_filterMap]
      exact ⟨a0, hA0, by rw [hStep]⟩
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hMatch
      cases hMatch

private def mkFiniteBackwardSys {S A : Type} [DecidableEq S]
    (initState : S) (space : List S) (acts : List A) (stepFn : S → A → Option S) :
    BackwardSystem S A where
  isInit := fun s => s == initState
  stepRel := fun s a s' => (a, s') ∈ finiteStepList acts stepFn s
  predecessors := finitePredecessors space acts stepFn
  pred_sound := fun s' a s h => finitePredecessors_sound space acts stepFn s' a s h

/-! ### Seam 8: Enclave <-> Native C99 `zero-gc-sig` Bridge -/

structure EnclaveAbiSeamState where
  inEnclave : Bool
  usedBridge : Bool
  faultKind : Fin 3 -- 0=ok, 1=boxedFallback, 2=safepointOrUnpinned
  deriving DecidableEq, Repr, Ord

inductive EnclaveAbiSeamAct where
  | enterEnclave
  | callZeroGcSigBridged
  | exitEnclave
  | mutFallbackBoxedGvm
  | mutSkipStillVecCheck
  deriving DecidableEq, Repr, Ord

def enclaveAbiInit : EnclaveAbiSeamState :=
  { inEnclave := false, usedBridge := false, faultKind := ⟨0, by decide⟩ }

def mkSeam8Fault (k : Fin 3) : EnclaveAbiSeamState :=
  { inEnclave := false, usedBridge := false, faultKind := k }

def seam8SafeActs : List EnclaveAbiSeamAct :=
  [.enterEnclave, .callZeroGcSigBridged, .exitEnclave]

def seam8ActsFor (mut? : Option EnclaveAbiSeamAct) : List EnclaveAbiSeamAct :=
  match mut? with | none => seam8SafeActs | some m => m :: seam8SafeActs

def enclaveAbiStep (s : EnclaveAbiSeamState) (a : EnclaveAbiSeamAct) : Option EnclaveAbiSeamState :=
  if s.faultKind.val != 0 then none
  else match a with
  | .enterEnclave =>
      if !s.inEnclave then some { s with inEnclave := true, usedBridge := false } else none
  | .callZeroGcSigBridged =>
      if s.inEnclave then some { s with usedBridge := true } else none
  | .exitEnclave =>
      if s.inEnclave then some { s with inEnclave := false } else none
  | .mutFallbackBoxedGvm =>
      if s.inEnclave then some (mkSeam8Fault ⟨1, by decide⟩) else none
  | .mutSkipStillVecCheck =>
      if s.inEnclave then some (mkSeam8Fault ⟨2, by decide⟩) else none

def enclaveAbiSpace : List EnclaveAbiSeamState :=
  [false, true].flatMap fun e => [false, true].map fun u =>
    { inEnclave := e, usedBridge := u, faultKind := ⟨0, by decide⟩ }

def mkSeam8Sys (mut? : Option EnclaveAbiSeamAct) :
    BackwardSystem EnclaveAbiSeamState EnclaveAbiSeamAct :=
  mkFiniteBackwardSys enclaveAbiInit enclaveAbiSpace (seam8ActsFor mut?) enclaveAbiStep

def seam8BadStates : List EnclaveAbiSeamState :=
  [mkSeam8Fault ⟨1, by decide⟩, mkSeam8Fault ⟨2, by decide⟩]

theorem seam8_hardened_exhausted :
    (match fastBackwardSearchBounded (mkSeam8Sys none) seam8BadStates 6 64 128 with
     | .exhausted _ => true | _ => false) = true := by decide

theorem seam8_mutant_fallback_boxed_refuted :
    (match fastBackwardSearchBounded (mkSeam8Sys (some .mutFallbackBoxedGvm)) seam8BadStates 6 64 128 with
     | .refuted _ => true | _ => false) = true := by decide

theorem seam8_mutant_skip_still_vec_refuted :
    (match fastBackwardSearchBounded (mkSeam8Sys (some .mutSkipStillVecCheck)) seam8BadStates 6 64 128 with
     | .refuted _ => true | _ => false) = true := by decide

def encodeSeam8State (s : EnclaveAbiSeamState) : Lean.Json :=
  Lean.Json.mkObj
    [ ("inEnclave", Lean.Json.bool s.inEnclave)
    , ("usedBridge", Lean.Json.bool s.usedBridge)
    , ("faultKind", Lean.Json.num s.faultKind.val) ]

def encodeSeam8Act (a : EnclaveAbiSeamAct) : Lean.Json :=
  Lean.Json.str <| match a with
  | .enterEnclave => "enterEnclave"
  | .callZeroGcSigBridged => "callZeroGcSigBridged"
  | .exitEnclave => "exitEnclave"
  | .mutFallbackBoxedGvm => "mutFallbackBoxedGvm"
  | .mutSkipStillVecCheck => "mutSkipStillVecCheck"

/-! ### Seam 9: `##with-zero-gc-frame` <-> Tier 2 Static Arena Custody -/

structure ScratchArenaSeamState where
  frameDepth : Fin 2
  arenaHp    : Fin 4
  savedHp    : Fin 4
  faultKind  : Fin 3 -- 0=ok, 1=tier2StackOverflow, 2=arenaLeak
  deriving DecidableEq, Repr, Ord

inductive ScratchArenaSeamAct where
  | enterFrame
  | allocTier1Sroa
  | allocTier2Arena
  | exitFrameRestoreHp
  | mutTier2ToRawStack
  | mutExitSkipHpRestore
  deriving DecidableEq, Repr, Ord

def scratchArenaInit : ScratchArenaSeamState :=
  { frameDepth := ⟨0, by decide⟩, arenaHp := ⟨0, by decide⟩,
    savedHp := ⟨0, by decide⟩, faultKind := ⟨0, by decide⟩ }

def mkSeam9Fault (k : Fin 3) : ScratchArenaSeamState :=
  { frameDepth := ⟨0, by decide⟩, arenaHp := ⟨0, by decide⟩,
    savedHp := ⟨0, by decide⟩, faultKind := k }

def seam9SafeActs : List ScratchArenaSeamAct :=
  [.enterFrame, .allocTier1Sroa, .allocTier2Arena, .exitFrameRestoreHp]

def seam9ActsFor (mut? : Option ScratchArenaSeamAct) : List ScratchArenaSeamAct :=
  match mut? with | none => seam9SafeActs | some m => m :: seam9SafeActs

def scratchArenaStep (s : ScratchArenaSeamState) (a : ScratchArenaSeamAct) :
    Option ScratchArenaSeamState :=
  if s.faultKind.val != 0 then none
  else match a with
  | .enterFrame =>
      if s.frameDepth.val == 0 then
        some { s with frameDepth := ⟨1, by decide⟩, savedHp := s.arenaHp }
      else none
  | .allocTier1Sroa =>
      if s.frameDepth.val == 1 then some s else none
  | .allocTier2Arena =>
      if h : s.frameDepth.val == 1 ∧ s.arenaHp.val < 3 then
        some { s with arenaHp := ⟨s.arenaHp.val + 1, by omega⟩ }
      else none
  | .exitFrameRestoreHp =>
      if s.frameDepth.val == 1 then
        some { s with frameDepth := ⟨0, by decide⟩, arenaHp := s.savedHp }
      else none
  | .mutTier2ToRawStack =>
      if s.frameDepth.val == 1 then some (mkSeam9Fault ⟨1, by decide⟩) else none
  | .mutExitSkipHpRestore =>
      if s.frameDepth.val == 1 && s.arenaHp.val > s.savedHp.val then
        some (mkSeam9Fault ⟨2, by decide⟩)
      else none

def scratchArenaSpace : List ScratchArenaSeamState :=
  (List.finRange 2).flatMap fun d =>
  (List.finRange 4).flatMap fun hp =>
  (List.finRange 4).map fun shp =>
    { frameDepth := d, arenaHp := hp, savedHp := shp, faultKind := ⟨0, by decide⟩ }

def mkSeam9Sys (mut? : Option ScratchArenaSeamAct) :
    BackwardSystem ScratchArenaSeamState ScratchArenaSeamAct :=
  mkFiniteBackwardSys scratchArenaInit scratchArenaSpace (seam9ActsFor mut?) scratchArenaStep

def seam9BadStates : List ScratchArenaSeamState :=
  [mkSeam9Fault ⟨1, by decide⟩, mkSeam9Fault ⟨2, by decide⟩]

theorem seam9_hardened_exhausted :
    (match fastBackwardSearchBounded (mkSeam9Sys none) seam9BadStates 6 64 128 with
     | .exhausted _ => true | _ => false) = true := by decide

theorem seam9_mutant_tier2_raw_stack_refuted :
    (match fastBackwardSearchBounded (mkSeam9Sys (some .mutTier2ToRawStack)) seam9BadStates 6 64 128 with
     | .refuted _ => true | _ => false) = true := by decide

theorem seam9_mutant_skip_hp_restore_refuted :
    (match fastBackwardSearchBounded (mkSeam9Sys (some .mutExitSkipHpRestore)) seam9BadStates 6 64 128 with
     | .refuted _ => true | _ => false) = true := by decide

def encodeSeam9State (s : ScratchArenaSeamState) : Lean.Json :=
  Lean.Json.mkObj
    [ ("frameDepth", Lean.Json.num s.frameDepth.val)
    , ("arenaHp", Lean.Json.num s.arenaHp.val)
    , ("savedHp", Lean.Json.num s.savedHp.val)
    , ("faultKind", Lean.Json.num s.faultKind.val) ]

def encodeSeam9Act (a : ScratchArenaSeamAct) : Lean.Json :=
  Lean.Json.str <| match a with
  | .enterFrame => "enterFrame"
  | .allocTier1Sroa => "allocTier1Sroa"
  | .allocTier2Arena => "allocTier2Arena"
  | .exitFrameRestoreHp => "exitFrameRestoreHp"
  | .mutTier2ToRawStack => "mutTier2ToRawStack"
  | .mutExitSkipHpRestore => "mutExitSkipHpRestore"

/-! ### Seam 10: External SHM `(base_ptr, byte_len)` <-> Zero-GC Attach Custody -/

structure ShmAttachSeamState where
  mapped     : Bool
  magicReady : Bool
  attached   : Bool
  activePins : Fin 3
  faultKind  : Fin 4 -- 0=ok, 1=oobOrAlign, 2=uafDetach, 3=staleMagic
  deriving DecidableEq, Repr, Ord

inductive ShmAttachSeamAct where
  | mapAndInitShm
  | attachValidated
  | pinOp
  | unpinOp
  | detachClean
  | mutAttachSkipBoundsAlign
  | mutDetachWhilePinned
  | mutAttachBeforeMagicRelease
  deriving DecidableEq, Repr, Ord

def shmAttachSeamInit : ShmAttachSeamState :=
  { mapped := false, magicReady := false, attached := false,
    activePins := ⟨0, by decide⟩, faultKind := ⟨0, by decide⟩ }

def mkSeam10Fault (k : Fin 4) : ShmAttachSeamState :=
  { mapped := false, magicReady := false, attached := false,
    activePins := ⟨0, by decide⟩, faultKind := k }

def seam10SafeActs : List ShmAttachSeamAct :=
  [.mapAndInitShm, .attachValidated, .pinOp, .unpinOp, .detachClean]

def seam10ActsFor (mut? : Option ShmAttachSeamAct) : List ShmAttachSeamAct :=
  match mut? with | none => seam10SafeActs | some m => m :: seam10SafeActs

def shmAttachSeamStep (s : ShmAttachSeamState) (a : ShmAttachSeamAct) :
    Option ShmAttachSeamState :=
  if s.faultKind.val != 0 then none
  else match a with
  | .mapAndInitShm =>
      if !s.mapped then some { s with mapped := true, magicReady := true } else none
  | .attachValidated =>
      if s.mapped && s.magicReady && !s.attached then some { s with attached := true } else none
  | .pinOp =>
      if h : s.attached ∧ s.activePins.val < 2 then
        some { s with activePins := ⟨s.activePins.val + 1, by omega⟩ }
      else none
  | .unpinOp =>
      if h : s.attached ∧ s.activePins.val > 0 then
        some { s with activePins := ⟨s.activePins.val - 1, by omega⟩ }
      else none
  | .detachClean =>
      if s.attached && s.activePins.val == 0 then some { s with attached := false } else none
  | .mutAttachSkipBoundsAlign =>
      if !s.attached then some (mkSeam10Fault ⟨1, by decide⟩) else none
  | .mutDetachWhilePinned =>
      if s.attached && s.activePins.val > 0 then some (mkSeam10Fault ⟨2, by decide⟩) else none
  | .mutAttachBeforeMagicRelease =>
      if !s.magicReady && !s.attached then some (mkSeam10Fault ⟨3, by decide⟩) else none

def shmAttachSeamSpace : List ShmAttachSeamState :=
  [false, true].flatMap fun m =>
  [false, true].flatMap fun mr =>
  [false, true].flatMap fun att =>
  (List.finRange 3).map fun p =>
    { mapped := m, magicReady := mr, attached := att, activePins := p, faultKind := ⟨0, by decide⟩ }

def mkSeam10Sys (mut? : Option ShmAttachSeamAct) :
    BackwardSystem ShmAttachSeamState ShmAttachSeamAct :=
  mkFiniteBackwardSys shmAttachSeamInit shmAttachSeamSpace (seam10ActsFor mut?) shmAttachSeamStep

def seam10BadStates : List ShmAttachSeamState :=
  [mkSeam10Fault ⟨1, by decide⟩, mkSeam10Fault ⟨2, by decide⟩, mkSeam10Fault ⟨3, by decide⟩]

theorem seam10_hardened_exhausted :
    (match fastBackwardSearchBounded (mkSeam10Sys none) seam10BadStates 6 64 128 with
     | .exhausted _ => true | _ => false) = true := by decide

theorem seam10_mutant_skip_bounds_align_refuted :
    (match fastBackwardSearchBounded (mkSeam10Sys (some .mutAttachSkipBoundsAlign)) seam10BadStates 6 64 128 with
     | .refuted _ => true | _ => false) = true := by decide

theorem seam10_mutant_detach_while_pinned_refuted :
    (match fastBackwardSearchBounded (mkSeam10Sys (some .mutDetachWhilePinned)) seam10BadStates 6 64 128 with
     | .refuted _ => true | _ => false) = true := by decide

theorem seam10_mutant_before_magic_refuted :
    (match fastBackwardSearchBounded (mkSeam10Sys (some .mutAttachBeforeMagicRelease)) seam10BadStates 6 64 128 with
     | .refuted _ => true | _ => false) = true := by decide

def encodeSeam10State (s : ShmAttachSeamState) : Lean.Json :=
  Lean.Json.mkObj
    [ ("mapped", Lean.Json.bool s.mapped)
    , ("magicReady", Lean.Json.bool s.magicReady)
    , ("attached", Lean.Json.bool s.attached)
    , ("activePins", Lean.Json.num s.activePins.val)
    , ("faultKind", Lean.Json.num s.faultKind.val) ]

def encodeSeam10Act (a : ShmAttachSeamAct) : Lean.Json :=
  Lean.Json.str <| match a with
  | .mapAndInitShm => "mapAndInitShm"
  | .attachValidated => "attachValidated"
  | .pinOp => "pinOp"
  | .unpinOp => "unpinOp"
  | .detachClean => "detachClean"
  | .mutAttachSkipBoundsAlign => "mutAttachSkipBoundsAlign"
  | .mutDetachWhilePinned => "mutDetachWhilePinned"
  | .mutAttachBeforeMagicRelease => "mutAttachBeforeMagicRelease"

end Gambit.ModernDesign.ZeroGcCrossLayerSeamRefutation
