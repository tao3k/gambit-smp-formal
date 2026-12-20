import Lean.Data.Json
import FastBackwardSearch
import LeanPoo.Verification.BackwardSearch

/-!
  Machine-Checked Refinement & Kernel-Verified `BackwardSearch` Refutation for
  Core-Private Zero-Global-STW Eager Escape Promotion & `NoSharedToLocal`
  (`Gambit.ModernDesign.EagerEscapePromotionRefinement`).

  Grounded in Doligez & Leroy (POPL '93), Domani-Kolodner-Petrank (ISMM '00),
  Marlow & Peyton Jones (ISMM '11), and Westrick et al. (MaPLe, PLDI '20).

  Provides two complementary kernel-verified proofs (0 `sorryAx`, 0 `native_decide`):
    1. **Unbounded Inductive Safety Proof**: Proves that every reachable trace of
       the hardened eager-escape protocol preserves `NoSharedToLocal`, single
       canonical identity (`NoSplitBrain`), release-before-publish visibility,
       and active-SATB tri-color safety across unbounded allocation/escape cycles.
    2. **Exhaustive `BackwardSearch` + Concrete Shortest `AttackTrace` Synthesis**:
       Proves 0 reachable fault states under the hardened protocol (`by decide`)
       and synthesizes concrete shortest attack traces for 3 real mutants:
         - `badPartialCopySplitBrain` (copies to PLAB without updating local alias)
         - `badBlackToWhiteSatb` (promotes BLACK during SATB without shading child)
         - `badLocalGcAfterFallback` (runs local GC after global-STW escape latch)
-/

namespace Gambit.ModernDesign.EagerEscapePromotionRefinement

open LeanPoo.Verification
open GambitModernDesign.FastBackwardSearch

inductive ObjLoc where
  | none
  | localNursery
  | maturePlab
  | matureGlobal
  deriving DecidableEq, Repr, Ord

def objLocTag : ObjLoc → String
  | .none         => "none"
  | .localNursery => "localNursery"
  | .maturePlab   => "maturePlab"
  | .matureGlobal => "matureGlobal"

structure EscapeState where
  objLoc               : ObjLoc
  localAliasLoc        : ObjLoc
  sharedSlotLoc        : ObjLoc
  fieldsPublished      : Bool
  localYoungEscaped    : Bool
  satbActive           : Bool
  hasWhiteMatureChild  : Bool
  promotedBlack        : Bool
  whiteChildShadedGrey : Bool
  splitBrainBug        : Bool
  satbLostChildBug     : Bool
  danglingLocalGcBug   : Bool
  deriving DecidableEq, Repr, Ord

def escapeInit : EscapeState :=
  { objLoc := .none
    localAliasLoc := .none
    sharedSlotLoc := .none
    fieldsPublished := false
    localYoungEscaped := false
    satbActive := false
    hasWhiteMatureChild := false
    promotedBlack := false
    whiteChildShadedGrey := false
    splitBrainBug := false
    satbLostChildBug := false
    danglingLocalGcBug := false }

inductive EscapeAct where
  | startSatb
  | allocLocal
  | allocLocalWithWhiteChild
  | eagerEscapePromoteSafe
  | escapeFallbackToStwSafe
  | localMinorGcSafe
  | globalStwMinorGcSafe
  | badPartialCopySplitBrain
  | badBlackToWhiteSatb
  | badLocalGcAfterFallback
  deriving DecidableEq, Repr, Ord

def escapeActTag : EscapeAct → String
  | .startSatb                => "startSatb"
  | .allocLocal               => "allocLocal"
  | .allocLocalWithWhiteChild => "allocLocalWithWhiteChild"
  | .eagerEscapePromoteSafe   => "eagerEscapePromoteSafe"
  | .escapeFallbackToStwSafe  => "escapeFallbackToStwSafe"
  | .localMinorGcSafe         => "localMinorGcSafe"
  | .globalStwMinorGcSafe     => "globalStwMinorGcSafe"
  | .badPartialCopySplitBrain => "badPartialCopySplitBrain"
  | .badBlackToWhiteSatb      => "badBlackToWhiteSatb"
  | .badLocalGcAfterFallback  => "badLocalGcAfterFallback"

def encodeEscapeState (s : EscapeState) : Lean.Json :=
  Lean.Json.mkObj
    [ ("objLoc", Lean.toJson (objLocTag s.objLoc)),
      ("localAliasLoc", Lean.toJson (objLocTag s.localAliasLoc)),
      ("sharedSlotLoc", Lean.toJson (objLocTag s.sharedSlotLoc)),
      ("fieldsPublished", Lean.toJson s.fieldsPublished),
      ("localYoungEscaped", Lean.toJson s.localYoungEscaped),
      ("satbActive", Lean.toJson s.satbActive),
      ("hasWhiteMatureChild", Lean.toJson s.hasWhiteMatureChild),
      ("promotedBlack", Lean.toJson s.promotedBlack),
      ("whiteChildShadedGrey", Lean.toJson s.whiteChildShadedGrey),
      ("splitBrainBug", Lean.toJson s.splitBrainBug),
      ("satbLostChildBug", Lean.toJson s.satbLostChildBug),
      ("danglingLocalGcBug", Lean.toJson s.danglingLocalGcBug) ]

def encodeEscapeAct (a : EscapeAct) : Lean.Json :=
  Lean.toJson (escapeActTag a)

def escapeStep (allowMut : Option EscapeAct) (s : EscapeState) (a : EscapeAct) :
    Option EscapeState :=
  match a with
  | .startSatb =>
      if !s.satbActive then
        some { s with satbActive := true }
      else none
  | .allocLocal =>
      if s.objLoc == .none then
        some { s with objLoc := .localNursery, localAliasLoc := .localNursery,
                      sharedSlotLoc := .none, fieldsPublished := false,
                      hasWhiteMatureChild := false, promotedBlack := false,
                      whiteChildShadedGrey := false }
      else none
  | .allocLocalWithWhiteChild =>
      if s.objLoc == .none then
        some { s with objLoc := .localNursery, localAliasLoc := .localNursery,
                      sharedSlotLoc := .none, fieldsPublished := false,
                      hasWhiteMatureChild := true, promotedBlack := false,
                      whiteChildShadedGrey := false }
      else none
  | .eagerEscapePromoteSafe =>
      if s.objLoc == .localNursery && s.sharedSlotLoc == .none && !s.localYoungEscaped then
        some { s with
          objLoc := .maturePlab,
          localAliasLoc := .maturePlab,
          sharedSlotLoc := .maturePlab,
          fieldsPublished := true,
          promotedBlack := s.satbActive,
          whiteChildShadedGrey :=
            if s.satbActive && s.hasWhiteMatureChild then true else s.whiteChildShadedGrey }
      else none
  | .escapeFallbackToStwSafe =>
      if s.objLoc == .localNursery && s.sharedSlotLoc == .none && !s.localYoungEscaped then
        some { s with
          localYoungEscaped := true,
          sharedSlotLoc := .localNursery,
          fieldsPublished := true }
      else none
  | .localMinorGcSafe =>
      if s.objLoc == .localNursery && !s.localYoungEscaped then
        let dang := s.sharedSlotLoc == .localNursery
        some { s with
          objLoc := .none,
          localAliasLoc := .none,
          danglingLocalGcBug := s.danglingLocalGcBug || dang }
      else none
  | .globalStwMinorGcSafe =>
      if s.localYoungEscaped then
        some { s with
          objLoc := if s.objLoc == .localNursery then .matureGlobal else s.objLoc,
          localAliasLoc := if s.localAliasLoc == .localNursery then .matureGlobal else s.localAliasLoc,
          sharedSlotLoc := if s.sharedSlotLoc == .localNursery then .matureGlobal else s.sharedSlotLoc,
          localYoungEscaped := false,
          promotedBlack := if s.objLoc == .localNursery && s.satbActive then true else s.promotedBlack,
          whiteChildShadedGrey :=
            if s.satbActive && s.hasWhiteMatureChild then true else s.whiteChildShadedGrey }
      else none
  | .badPartialCopySplitBrain =>
      if allowMut == some .badPartialCopySplitBrain &&
         s.objLoc == .localNursery && s.sharedSlotLoc == .none && !s.localYoungEscaped then
        some { s with
          objLoc := .maturePlab,
          sharedSlotLoc := .maturePlab,
          fieldsPublished := true,
          splitBrainBug := true }
      else none
  | .badBlackToWhiteSatb =>
      if allowMut == some .badBlackToWhiteSatb &&
         s.objLoc == .localNursery && s.sharedSlotLoc == .none &&
         s.satbActive && s.hasWhiteMatureChild && !s.localYoungEscaped then
        some { s with
          objLoc := .maturePlab,
          localAliasLoc := .maturePlab,
          sharedSlotLoc := .maturePlab,
          fieldsPublished := true,
          promotedBlack := true,
          whiteChildShadedGrey := false,
          satbLostChildBug := true }
      else none
  | .badLocalGcAfterFallback =>
      if allowMut == some .badLocalGcAfterFallback &&
         s.localYoungEscaped && s.sharedSlotLoc == .localNursery then
        some { s with
          objLoc := .none,
          localAliasLoc := .none,
          danglingLocalGcBug := true }
      else none

/-! ## Part 1: Unbounded Inductive Safety Proof (Hardened Protocol) -/

def SafeInv (s : EscapeState) : Prop :=
  s.splitBrainBug = false ∧
  s.satbLostChildBug = false ∧
  s.danglingLocalGcBug = false ∧
  (s.localYoungEscaped = false → s.sharedSlotLoc ≠ .localNursery) ∧
  (s.objLoc = .localNursery → s.localAliasLoc = .localNursery) ∧
  (s.sharedSlotLoc ≠ .none → s.localAliasLoc = s.sharedSlotLoc ∧ s.fieldsPublished = true) ∧
  (s.promotedBlack = true → s.hasWhiteMatureChild = true → s.whiteChildShadedGrey = true)

inductive SafeReach : EscapeState → Prop where
  | init : SafeReach escapeInit
  | step {s s' : EscapeState} {a : EscapeAct} :
      SafeReach s → escapeStep none s a = some s' → SafeReach s'

theorem escapeInit_safeInv : SafeInv escapeInit := by
  unfold SafeInv escapeInit
  simp

theorem safeStep_preserves_safeInv (s s' : EscapeState) (a : EscapeAct)
    (hInv : SafeInv s) (hStep : escapeStep none s a = some s') :
    SafeInv s' := by
  rcases hInv with ⟨hSB, hSL, hDL, hNoSh, hLocAlias, hAlias, hSatb⟩
  cases a <;> simp [escapeStep] at hStep
  · -- startSatb
    rcases hStep with ⟨_, rfl⟩
    exact ⟨hSB, hSL, hDL, hNoSh, hLocAlias, hAlias, hSatb⟩
  · -- allocLocal
    rcases hStep with ⟨_, rfl⟩
    refine ⟨hSB, hSL, hDL, ?_, ?_, ?_, ?_⟩ <;> simp
  · -- allocLocalWithWhiteChild
    rcases hStep with ⟨_, rfl⟩
    refine ⟨hSB, hSL, hDL, ?_, ?_, ?_, ?_⟩ <;> simp
  · -- eagerEscapePromoteSafe
    rcases hStep with ⟨⟨⟨hObj, hSh⟩, hEsc⟩, rfl⟩
    refine ⟨hSB, hSL, hDL, ?_, ?_, ?_, ?_⟩
    · intro _ hEq; cases hEq
    · intro h; cases h
    · intro _; exact ⟨rfl, rfl⟩
    · intro hPB hW
      dsimp only at hPB hW ⊢
      simp [hPB, hW]
  · -- escapeFallbackToStwSafe
    rcases hStep with ⟨⟨⟨hObj, hSh⟩, hEsc⟩, rfl⟩
    refine ⟨hSB, hSL, hDL, ?_, ?_, ?_, ?_⟩
    · intro h; cases h
    · intro _; exact hLocAlias hObj
    · intro _; exact ⟨hLocAlias hObj, rfl⟩
    · exact hSatb
  · -- localMinorGcSafe
    rcases hStep with ⟨⟨hObj, hEsc⟩, rfl⟩
    have hShNe : s.sharedSlotLoc ≠ .localNursery := hNoSh hEsc
    have hBeqFalse : (s.sharedSlotLoc == ObjLoc.localNursery) = false := by
      cases hS : s.sharedSlotLoc <;> simp [hS] at hShNe ⊢
    refine ⟨hSB, hSL, ?_, hNoSh, ?_, ?_, hSatb⟩
    · simp [hDL, hBeqFalse]
    · intro h; cases h
    · intro hShN
      -- Since objLoc was localNursery and sharedSlotLoc ≠ localNursery, what if sharedSlotLoc ≠ none?
      -- Wait: if sharedSlotLoc ≠ none, hAlias gives localAliasLoc = sharedSlotLoc,
      -- while hLocAlias gives localAliasLoc = localNursery -> sharedSlotLoc = localNursery, contradiction!
      have hA := (hAlias hShN).1
      have hL := hLocAlias hObj
      exact False.elim (hShNe (hA.symm.trans hL))
  · -- globalStwMinorGcSafe
    rcases hStep with ⟨hEsc, rfl⟩
    refine ⟨hSB, hSL, hDL, ?_, ?_, ?_, ?_⟩
    · intro _
      cases hS : s.sharedSlotLoc <;> simp
    · intro hObjL
      cases hO : s.objLoc <;> simp [hO] at hObjL
    · intro hShN
      cases hS : s.sharedSlotLoc <;> simp [hS] at hShN ⊢
      · have hA := hAlias (by simp [hS])
        simp [hA.1, hA.2, hS]
      · have hA := hAlias (by simp [hS])
        simp [hA.1, hA.2, hS]
      · have hA := hAlias (by simp [hS])
        simp [hA.1, hA.2, hS]
    · intro hPB hW
      dsimp only at hPB hW ⊢
      by_cases hAct : s.satbActive = true
      · simp [hAct, hW]
      · have hActF : s.satbActive = false := Bool.eq_false_iff.mpr hAct
        simp [hActF] at hPB ⊢
        exact hSatb hPB hW

theorem reachable_preserves_safeInv (s : EscapeState) (h : SafeReach s) : SafeInv s := by
  induction h with
  | init => exact escapeInit_safeInv
  | step _ hStep ih => exact safeStep_preserves_safeInv _ _ _ ih hStep

/-! ## Part 2: Exhaustive `BackwardSearch` Safety & Shortest `AttackTrace` Synthesis -/

def escapeStepList (allowMut : Option EscapeAct) (s : EscapeState) :
    List (EscapeAct × EscapeState) :=
  let acts : List EscapeAct :=
    [ .startSatb, .allocLocal, .allocLocalWithWhiteChild,
      .eagerEscapePromoteSafe, .escapeFallbackToStwSafe,
      .localMinorGcSafe, .globalStwMinorGcSafe,
      .badPartialCopySplitBrain, .badBlackToWhiteSatb, .badLocalGcAfterFallback ]
  acts.filterMap fun a => (escapeStep allowMut s a).map fun s' => (a, s')

private def escapeCandidatePreds (s' : EscapeState) : List EscapeState :=
  let cStartSatb :=
    if s'.satbActive then [{ s' with satbActive := false }] else []
  let cAlloc :=
    if s'.objLoc == .localNursery && s'.localAliasLoc == .localNursery &&
       s'.sharedSlotLoc == .none && !s'.fieldsPublished && !s'.promotedBlack && !s'.whiteChildShadedGrey then
      [ { s' with objLoc := .none, localAliasLoc := .none, sharedSlotLoc := .none,
                  fieldsPublished := false, hasWhiteMatureChild := false,
                  promotedBlack := false, whiteChildShadedGrey := false } ]
    else []
  let cEagerOrBad :=
    if s'.objLoc == .maturePlab && s'.sharedSlotLoc == .maturePlab && s'.fieldsPublished then
      [ { s' with objLoc := .localNursery, localAliasLoc := .localNursery, sharedSlotLoc := .none,
                  fieldsPublished := false, promotedBlack := false, whiteChildShadedGrey := false,
                  splitBrainBug := false, satbLostChildBug := false } ]
    else []
  let cFallback :=
    if s'.localYoungEscaped && s'.sharedSlotLoc == .localNursery && s'.fieldsPublished then
      [ { s' with localYoungEscaped := false, sharedSlotLoc := .none, fieldsPublished := false } ]
    else []
  let cLocalOrBadGc :=
    if s'.objLoc == .none && s'.localAliasLoc == .none then
      [ { s' with objLoc := .localNursery, localAliasLoc := .localNursery, danglingLocalGcBug := false } ]
    else []
  let cGlobalGc :=
    if !s'.localYoungEscaped && s'.objLoc == .matureGlobal then
      [ { s' with objLoc := .localNursery, localAliasLoc := .localNursery,
                  sharedSlotLoc := .localNursery, localYoungEscaped := true,
                  promotedBlack := false, whiteChildShadedGrey := false } ]
    else []
  cStartSatb ++ cAlloc ++ cEagerOrBad ++ cFallback ++ cLocalOrBadGc ++ cGlobalGc

def escapePredecessors (allowMut : Option EscapeAct) (target : EscapeState) :
    List (EscapeAct × EscapeState) :=
  (escapeCandidatePreds target).flatMap fun s =>
    (escapeStepList allowMut s).filterMap fun (a, next) =>
      if next == target then some (a, s) else none

theorem escapePredecessors_sound (allowMut : Option EscapeAct)
    (target : EscapeState) (a : EscapeAct) (s : EscapeState)
    (hMem : (a, s) ∈ escapePredecessors allowMut target) :
    (a, target) ∈ escapeStepList allowMut s := by
  unfold escapePredecessors at hMem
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
    subst hA; subst hS; subst hTarget
    exact hStep
  · cases hEq

def mkEscapeSys (allowMut : Option EscapeAct) :
    BackwardSystem EscapeState EscapeAct where
  isInit := fun s => s == escapeInit
  stepRel := fun s a s' => (a, s') ∈ escapeStepList allowMut s
  predecessors := escapePredecessors allowMut
  pred_sound := fun s' a s h => escapePredecessors_sound allowMut s' a s h

def escapeBadSplitBrain : List EscapeState :=
  [ { escapeInit with objLoc := .maturePlab, localAliasLoc := .localNursery,
                      sharedSlotLoc := .maturePlab, fieldsPublished := true,
                      splitBrainBug := true } ]

def escapeBadSatbBlackToWhite : List EscapeState :=
  [ { escapeInit with objLoc := .maturePlab, localAliasLoc := .maturePlab,
                      sharedSlotLoc := .maturePlab, fieldsPublished := true,
                      satbActive := true, hasWhiteMatureChild := true,
                      promotedBlack := true, whiteChildShadedGrey := false,
                      satbLostChildBug := true } ]

def escapeBadLocalGcAfterFallback : List EscapeState :=
  [ { escapeInit with objLoc := .none, localAliasLoc := .none,
                      sharedSlotLoc := .localNursery, fieldsPublished := true,
                      localYoungEscaped := true, danglingLocalGcBug := true } ]

def escapeAllBadStates : List EscapeState :=
  escapeBadSplitBrain ++ escapeBadSatbBlackToWhite ++ escapeBadLocalGcAfterFallback

def escapeHardenedResult : BackwardRefuteResult EscapeState EscapeAct :=
  fastBackwardSearchBounded (mkEscapeSys none) escapeAllBadStates 6 64 256

def escapeSplitBrainResult : BackwardRefuteResult EscapeState EscapeAct :=
  fastBackwardSearchBounded (mkEscapeSys (some .badPartialCopySplitBrain)) escapeBadSplitBrain 6 64 256

def escapeSatbBlackToWhiteResult : BackwardRefuteResult EscapeState EscapeAct :=
  fastBackwardSearchBounded (mkEscapeSys (some .badBlackToWhiteSatb)) escapeBadSatbBlackToWhite 6 64 256

def escapeLocalGcAfterFallbackResult : BackwardRefuteResult EscapeState EscapeAct :=
  fastBackwardSearchBounded (mkEscapeSys (some .badLocalGcAfterFallback)) escapeBadLocalGcAfterFallback 6 64 256

theorem escape_hardened_no_bad_state :
    (match escapeHardenedResult with | .exhausted _ => true | _ => false) = true := by
  decide

theorem escape_split_brain_refuted :
    (match escapeSplitBrainResult with
     | .refuted tr => tr.steps.any (fun st => st.1 == .badPartialCopySplitBrain)
     | _ => false) = true := by
  decide

theorem escape_satb_black_to_white_refuted :
    (match escapeSatbBlackToWhiteResult with
     | .refuted tr => tr.steps.any (fun st => st.1 == .badBlackToWhiteSatb)
     | _ => false) = true := by
  decide

theorem escape_local_gc_after_fallback_refuted :
    (match escapeLocalGcAfterFallbackResult with
     | .refuted tr => tr.steps.any (fun st => st.1 == .badLocalGcAfterFallback)
     | _ => false) = true := by
  decide

end Gambit.ModernDesign.EagerEscapePromotionRefinement
