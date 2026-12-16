/-
  Unbounded Inductive Red-Team vs Blue-Team Machine-Checked Formal Proof:
  SRFI-226 Mount-Boundary Eager Blackening + Suspend-Dirtying + Two-Tier
  Half-Window Hysteresis Shadow Stack for ARBITRARY Fiber Count (`Nat`),
  ARBITRARY Window Half-Capacity `h > 0`, ARBITRARY GC Epochs, & ARBITRARY Depth.

  Zero external dependencies (pure Lean 4 core), 0 warnings, 0 `sorry`.
-/

namespace Srfi226RedBlueShadowAudit

structure FrameModel where
  ptrFields : Nat
  frameBytes : Nat
  stackCaptureBytes : Nat

def actualSrfi226Frame : FrameModel :=
  { ptrFields := 8, frameBytes := 104, stackCaptureBytes := 416 }

def naiveMatureShadowBarriers (m : FrameModel) : Nat := 2 * m.ptrFields
def youngNurseryBarriers (_ : FrameModel) : Nat := 0
def mountAmortizedBarriers (epochChanged suspendedWithLive : Bool) : Nat :=
  (if epochChanged then 1 else 0) + (if suspendedWithLive then 1 else 0)

theorem naive_mature_shadow_pays_16_barriers :
    naiveMatureShadowBarriers actualSrfi226Frame = 16 := rfl

theorem young_nursery_pays_zero_barriers :
    youngNurseryBarriers actualSrfi226Frame = 0 := rfl

theorem mount_amortized_bounded_by_two (e s : Bool) :
    mountAmortizedBarriers e s ≤ 2 := by
  cases e <;> cases s <;> decide

theorem shadow_leaves_majority_capture_bytes :
    4 * actualSrfi226Frame.frameBytes ≤ actualSrfi226Frame.stackCaptureBytes := by
  decide

/-! ### Unbounded Inductive Transition System (`∀ h > 0, ∀ N fibers, ∀ epochs`) -/

structure Slot where
  frameId : Nat
  objId : Nat
  isYoung : Bool
  minorEp : Nat
  deriving DecidableEq

structure FiberTC where
  mounted : Bool
  win : List Slot
  mcTail : List Slot
  cardDirty : Bool
  shadedEpoch : Nat

structure SysState (halfCap : Nat) where
  fibers : Nat → FiberTC
  nextFrameId : Nat
  nextObjId : Nat
  minorEpoch : Nat
  gcEpoch : Nat
  satbActive : Bool
  satbSnapshot : Nat → Prop
  satbShaded : Nat → Prop

def inSlots (oid : Nat) (xs : List Slot) : Prop :=
  ∃ s ∈ xs, s.objId = oid

def fiberReachable (oid : Nat) (tc : FiberTC) : Prop :=
  inSlots oid tc.win ∨ inSlots oid tc.mcTail

def sysReachable {h : Nat} (oid : Nat) (st : SysState h) : Prop :=
  ∃ f : Nat, fiberReachable oid (st.fibers f)

def strictlySortedIds : List Slot → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a.frameId < b.frameId ∧ strictlySortedIds (b :: rest)

def allIdsBelow (bound : Nat) (xs : List Slot) : Prop :=
  ∀ s ∈ xs, s.frameId < bound

/-- 9 Coupled System Invariants over UNBOUNDED fiber count `Nat`, UNBOUNDED depth, & UNBOUNDED epochs. -/
structure InvAll {h : Nat} (st : SysState h) : Prop where
  winBounded : ∀ f, (st.fibers f).win.length ≤ 2 * h
  mountedBlackened : st.satbActive = true → ∀ f, (st.fibers f).mounted = true → (st.fibers f).shadedEpoch = st.gcEpoch
  suspendDirtying : ∀ f, (st.fibers f).mounted = false →
    (∃ s ∈ (st.fibers f).win, s.isYoung = true) → (st.fibers f).cardDirty = true
  noDanglingYoung : ∀ f, ∀ s ∈ (st.fibers f).mcTail ++ (st.fibers f).win,
    s.isYoung = true → s.minorEp = st.minorEpoch
  satbPreserved : st.satbActive = true → ∀ oid, st.satbSnapshot oid →
    st.satbShaded oid ∨ sysReachable oid st
  mountedShadedInSatb : st.satbActive = true → ∀ f, (st.fibers f).shadedEpoch = st.gcEpoch →
    ∀ oid, fiberReachable oid (st.fibers f) → st.satbShaded oid
  shadedLeEpoch : ∀ f, (st.fibers f).shadedEpoch ≤ st.gcEpoch
  idsBounded : ∀ f, allIdsBelow st.nextFrameId ((st.fibers f).mcTail ++ (st.fibers f).win)
  idsMonotone : ∀ f, strictlySortedIds ((st.fibers f).mcTail ++ (st.fibers f).win)

def updateFiber (fibers : Nat → FiberTC) (f : Nat) (tc' : FiberTC) : Nat → FiberTC :=
  fun g => if g = f then tc' else fibers g

def forwardSlot (mEp : Nat) (s : Slot) : Slot :=
  if s.isYoung then { s with isYoung := false, minorEp := mEp } else s

def nextPushState {h : Nat} (st : SysState h) (f : Nat) : SysState h :=
  let snew : Slot := { frameId := st.nextFrameId, objId := st.nextObjId, isYoung := true, minorEp := st.minorEpoch }
  let tc' : FiberTC := { st.fibers f with win := (st.fibers f).win ++ [snew] }
  { st with
    fibers := updateFiber st.fibers f tc'
    nextFrameId := st.nextFrameId + 1
    nextObjId := st.nextObjId + 1
    satbShaded := fun o => st.satbShaded o ∨ (st.satbActive = true ∧ o = st.nextObjId) }

def nextPopState {h : Nat} (st : SysState h) (f : Nat) (initWin : List Slot) : SysState h :=
  { st with fibers := updateFiber st.fibers f { st.fibers f with win := initWin } }

def nextSpillState {h : Nat} (st : SysState h) (f : Nat) (bot top : List Slot) : SysState h :=
  { st with fibers := updateFiber st.fibers f { st.fibers f with win := top, mcTail := (st.fibers f).mcTail ++ bot } }

def nextFreezeAllState {h : Nat} (st : SysState h) (f : Nat) : SysState h :=
  { st with fibers := updateFiber st.fibers f { st.fibers f with win := [], mcTail := (st.fibers f).mcTail ++ (st.fibers f).win } }

def nextSuspendState {h : Nat} (st : SysState h) (f : Nat) : SysState h :=
  let dirty' := (st.fibers f).cardDirty || !(st.fibers f).win.isEmpty
  { st with fibers := updateFiber st.fibers f { st.fibers f with mounted := false, cardDirty := dirty' } }

def nextMountState {h : Nat} (st : SysState h) (f : Nat) : SysState h :=
  let need := st.satbActive && decide ((st.fibers f).shadedEpoch ≠ st.gcEpoch)
  let tc' : FiberTC := { st.fibers f with
    mounted := true
    shadedEpoch := if need then st.gcEpoch else (st.fibers f).shadedEpoch }
  { st with
    fibers := updateFiber st.fibers f tc'
    satbShaded := fun o => st.satbShaded o ∨ (need = true ∧ fiberReachable o (st.fibers f)) }

def nextMinorGcState {h : Nat} (st : SysState h) : SysState h :=
  let mEp' := st.minorEpoch + 1
  let fibers' : Nat → FiberTC := fun f =>
    let tc := st.fibers f
    let win' := if tc.mounted || tc.cardDirty then tc.win.map (forwardSlot mEp') else tc.win
    let tail' := tc.mcTail.map (forwardSlot mEp')
    { tc with win := win', mcTail := tail', cardDirty := false }
  { st with fibers := fibers', minorEpoch := mEp' }

def nextMajorStartState {h : Nat} (st : SysState h) : SysState h :=
  let gEp' := st.gcEpoch + 1
  let fibers' : Nat → FiberTC := fun f =>
    let tc := st.fibers f
    if tc.mounted then { tc with shadedEpoch := gEp' } else tc
  { st with
    fibers := fibers'
    gcEpoch := gEp'
    satbActive := true
    satbSnapshot := fun o => sysReachable o st
    satbShaded := fun o => ∃ f, (st.fibers f).mounted = true ∧ fiberReachable o (st.fibers f) }

inductive BlueStep {h : Nat} (hh : 0 < h) : SysState h → SysState h → Prop where
  | fastPush (st : SysState h) (f : Nat)
      (hm : (st.fibers f).mounted = true)
      (hroom : (st.fibers f).win.length < 2 * h) :
      BlueStep hh st (nextPushState st f)
  | fastPop (st : SysState h) (f : Nat) (initWin : List Slot) (top : Slot)
      (hm : (st.fibers f).mounted = true)
      (hwin : (st.fibers f).win = initWin ++ [top]) :
      BlueStep hh st (nextPopState st f initWin)
  | halfWindowSpill (st : SysState h) (f : Nat) (bot top : List Slot)
      (hm : (st.fibers f).mounted = true)
      (hwin : (st.fibers f).win = bot ++ top)
      (hbot : bot.length = h) (htop : top.length = h) :
      BlueStep hh st (nextSpillState st f bot top)
  | composableFreezeAll (st : SysState h) (f : Nat)
      (hm : (st.fibers f).mounted = true) :
      BlueStep hh st (nextFreezeAllState st f)
  | suspend (st : SysState h) (f : Nat)
      (hm : (st.fibers f).mounted = true) :
      BlueStep hh st (nextSuspendState st f)
  | mount (st : SysState h) (f : Nat)
      (hsusp : (st.fibers f).mounted = false) :
      BlueStep hh st (nextMountState st f)
  | minorGc (st : SysState h) :
      BlueStep hh st (nextMinorGcState st)
  | majorStart (st : SysState h) (hoff : st.satbActive = false) :
      BlueStep hh st (nextMajorStartState st)

private theorem strictlySortedIds_append_last {xs : List Slot} {s : Slot}
    (hs : strictlySortedIds xs) (hb : allIdsBelow s.frameId xs) :
    strictlySortedIds (xs ++ [s]) := by
  induction xs with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil => exact ⟨hb a (by simp), trivial⟩
    | cons b tl =>
      rcases hs with ⟨hab, hrest⟩
      refine ⟨hab, ih hrest ?_⟩
      intro x hx
      exact hb x (by simp [hx])

private theorem strictlySortedIds_prefix {xs ys : List Slot}
    (h : strictlySortedIds (xs ++ ys)) : strictlySortedIds xs := by
  induction xs with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil => trivial
    | cons b tl =>
      rcases h with ⟨hab, hrest⟩
      exact ⟨hab, ih hrest⟩

private theorem forwardSlot_frameId (mEp : Nat) (s : Slot) :
    (forwardSlot mEp s).frameId = s.frameId := by
  unfold forwardSlot; cases s.isYoung <;> rfl

private theorem forwardSlot_objId (mEp : Nat) (s : Slot) :
    (forwardSlot mEp s).objId = s.objId := by
  unfold forwardSlot; cases s.isYoung <;> rfl

private theorem forwardSlot_not_young (mEp : Nat) (s : Slot) :
    (forwardSlot mEp s).isYoung = false := by
  unfold forwardSlot; cases hy : s.isYoung <;> simp [hy]

private theorem strictlySortedIds_map_forward (mEp : Nat) (xs : List Slot)
    (h : strictlySortedIds xs) : strictlySortedIds (xs.map (forwardSlot mEp)) := by
  induction xs with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil => trivial
    | cons b tl =>
      rcases h with ⟨hab, hrest⟩
      exact ⟨by simpa [forwardSlot_frameId] using hab, ih hrest⟩

private theorem list_map_id_of_eq {α : Type} {f : α → α} (xs : List α)
    (h : ∀ x ∈ xs, f x = x) : xs.map f = xs := by
  induction xs with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.map_cons]
    rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]

/-- Master Unbounded Inductive Theorem: EVERY Blue-Team transition preserves all 9 invariants! -/
theorem blue_step_preserves_inv {h : Nat} {hh : 0 < h} {st st' : SysState h}
    (hinv : InvAll st) (hstep : BlueStep hh st st') : InvAll st' := by
  cases hstep with
  | fastPush f hm hroom =>
    unfold nextPushState
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro g; unfold updateFiber; by_cases hgf : g = f
      · subst g; simp; omega
      · simp [hgf]; exact hinv.winBounded g
    · intro hsatb g hmg; unfold updateFiber at hmg ⊢; by_cases hgf : g = f
      · subst g; simp; exact hinv.mountedBlackened hsatb f hm
      · simp [hgf] at hmg ⊢; exact hinv.mountedBlackened hsatb g hmg
    · intro g hmg hy; unfold updateFiber at hmg hy ⊢; by_cases hgf : g = f
      · subst g; simp [hm] at hmg
      · simp [hgf] at hmg hy ⊢; exact hinv.suspendDirtying g hmg hy
    · intro g s hs hy; unfold updateFiber at hs; by_cases hgf : g = f
      · subst g; simp only [ite_true, List.mem_append, List.mem_singleton] at hs
        rcases hs with h1 | (h2 | h3)
        · exact hinv.noDanglingYoung f s (by simp [h1]) hy
        · exact hinv.noDanglingYoung f s (by simp [h2]) hy
        · subst h3; rfl
      · simp only [hgf, ite_false] at hs; exact hinv.noDanglingYoung g s hs hy
    · intro hsatb oid hsnap
      rcases hinv.satbPreserved hsatb oid hsnap with hsh | ⟨g, hrg⟩
      · exact Or.inl (Or.inl hsh)
      · refine Or.inr ⟨g, ?_⟩
        unfold updateFiber; by_cases hgf : g = f
        · subst g; simp only [ite_true]
          rcases hrg with ⟨s, hs, hso⟩ | ⟨s, hs, hso⟩
          · exact Or.inl ⟨s, by simp [hs], hso⟩
          · exact Or.inr ⟨s, hs, hso⟩
        · simp [hgf]; exact hrg
    · intro hsatb g hge oid hrg
      unfold updateFiber at hge hrg; by_cases hgf : g = f
      · subst g; simp only [ite_true] at hge hrg
        rcases hrg with ⟨s, hs, hso⟩ | ⟨s, hs, hso⟩
        · simp only [List.mem_append, List.mem_singleton] at hs
          rcases hs with hs1 | hs2
          · exact Or.inl (hinv.mountedShadedInSatb hsatb f hge oid (Or.inl ⟨s, hs1, hso⟩))
          · subst hs2; exact Or.inr ⟨hsatb, hso.symm⟩
        · exact Or.inl (hinv.mountedShadedInSatb hsatb f hge oid (Or.inr ⟨s, hs, hso⟩))
      · simp [hgf] at hge hrg; exact Or.inl (hinv.mountedShadedInSatb hsatb g hge oid hrg)
    · intro g; unfold updateFiber; by_cases hgf : g = f
      · subst g; simp; exact hinv.shadedLeEpoch f
      · simp [hgf]; exact hinv.shadedLeEpoch g
    · intro g s hs; unfold updateFiber at hs; by_cases hgf : g = f
      · subst g; simp only [ite_true, List.mem_append, List.mem_singleton] at hs
        rcases hs with h1 | (h2 | h3)
        · have := hinv.idsBounded f s (by simp [h1]); dsimp only; omega
        · have := hinv.idsBounded f s (by simp [h2]); dsimp only; omega
        · subst h3; dsimp only; omega
      · simp only [hgf, ite_false] at hs; have := hinv.idsBounded g s hs; dsimp only; omega
    · intro g; unfold updateFiber; by_cases hgf : g = f
      · subst g; simp only [ite_true, ← List.append_assoc]
        exact strictlySortedIds_append_last (hinv.idsMonotone f) (hinv.idsBounded f)
      · simp [hgf]; exact hinv.idsMonotone g
  | fastPop f initWin top hm hwin =>
    unfold nextPopState
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro g; unfold updateFiber; by_cases hgf : g = f
      · subst g; simp; have := hinv.winBounded f; rw [hwin] at this; simp at this; omega
      · simp [hgf]; exact hinv.winBounded g
    · intro hsatb g hmg; unfold updateFiber at hmg ⊢; by_cases hgf : g = f
      · subst g; simp; exact hinv.mountedBlackened hsatb f hm
      · simp [hgf] at hmg ⊢; exact hinv.mountedBlackened hsatb g hmg
    · intro g hmg hy; unfold updateFiber at hmg hy ⊢; by_cases hgf : g = f
      · subst g; simp [hm] at hmg
      · simp [hgf] at hmg hy ⊢; exact hinv.suspendDirtying g hmg hy
    · intro g s hs hy; unfold updateFiber at hs; by_cases hgf : g = f
      · subst g; simp only [ite_true, List.mem_append] at hs
        have hs' : s ∈ (st.fibers f).mcTail ++ (st.fibers f).win := by
          rw [hwin]; simp only [List.mem_append]
          rcases hs with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
        exact hinv.noDanglingYoung f s hs' hy
      · simp only [hgf, ite_false] at hs; exact hinv.noDanglingYoung g s hs hy
    · intro hsatb oid hsnap
      rcases hinv.satbPreserved hsatb oid hsnap with hsh | ⟨g, hrg⟩
      · exact Or.inl hsh
      · by_cases hgf : g = f
        · subst g
          have hbe := hinv.mountedBlackened hsatb f hm
          exact Or.inl (hinv.mountedShadedInSatb hsatb f hbe oid hrg)
        · exact Or.inr ⟨g, by simp [updateFiber, hgf]; exact hrg⟩
    · intro hsatb g hge oid hrg
      unfold updateFiber at hge hrg; by_cases hgf : g = f
      · subst g; simp only [ite_true] at hge hrg
        rcases hrg with ⟨s, hs, hso⟩ | ⟨s, hs, hso⟩
        · exact hinv.mountedShadedInSatb hsatb f hge oid (Or.inl ⟨s, by rw [hwin]; simp [hs], hso⟩)
        · exact hinv.mountedShadedInSatb hsatb f hge oid (Or.inr ⟨s, hs, hso⟩)
      · simp [hgf] at hge hrg; exact hinv.mountedShadedInSatb hsatb g hge oid hrg
    · intro g; unfold updateFiber; by_cases hgf : g = f
      · subst g; simp; exact hinv.shadedLeEpoch f
      · simp [hgf]; exact hinv.shadedLeEpoch g
    · intro g s hs; unfold updateFiber at hs; by_cases hgf : g = f
      · subst g; simp only [ite_true, List.mem_append] at hs
        apply hinv.idsBounded f s
        rw [hwin]; simp only [List.mem_append]
        rcases hs with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
      · simp only [hgf, ite_false] at hs; exact hinv.idsBounded g s hs
    · intro g; unfold updateFiber; by_cases hgf : g = f
      · subst g; simp only [ite_true]
        have hm0 := hinv.idsMonotone f
        rw [hwin, ← List.append_assoc] at hm0
        exact strictlySortedIds_prefix hm0
      · simp [hgf]; exact hinv.idsMonotone g
  | halfWindowSpill f bot top hm hwin hbot htop =>
    unfold nextSpillState
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro g; unfold updateFiber; by_cases hgf : g = f
      · subst g; simp [htop]; omega
      · simp [hgf]; exact hinv.winBounded g
    · intro hsatb g hmg; unfold updateFiber at hmg ⊢; by_cases hgf : g = f
      · subst g; simp; exact hinv.mountedBlackened hsatb f hm
      · simp [hgf] at hmg ⊢; exact hinv.mountedBlackened hsatb g hmg
    · intro g hmg hy; unfold updateFiber at hmg hy ⊢; by_cases hgf : g = f
      · subst g; simp [hm] at hmg
      · simp [hgf] at hmg hy ⊢; exact hinv.suspendDirtying g hmg hy
    · intro g s hs hy; unfold updateFiber at hs; by_cases hgf : g = f
      · subst g; simp only [ite_true] at hs
        apply hinv.noDanglingYoung f s _ hy
        rw [hwin]; simpa [List.append_assoc] using hs
      · simp only [hgf, ite_false] at hs; exact hinv.noDanglingYoung g s hs hy
    · intro hsatb oid hsnap
      rcases hinv.satbPreserved hsatb oid hsnap with hsh | ⟨g, hrg⟩
      · exact Or.inl hsh
      · refine Or.inr ⟨g, ?_⟩
        unfold updateFiber; by_cases hgf : g = f
        · subst g; simp only [ite_true]
          rcases hrg with ⟨s, hs, hso⟩ | ⟨s, hs, hso⟩
          · rw [hwin] at hs; simp only [List.mem_append] at hs
            rcases hs with hb | ht
            · exact Or.inr ⟨s, by simp [hb], hso⟩
            · exact Or.inl ⟨s, ht, hso⟩
          · exact Or.inr ⟨s, by simp [hs], hso⟩
        · simp [hgf]; exact hrg
    · intro hsatb g hge oid hrg
      unfold updateFiber at hge hrg; by_cases hgf : g = f
      · subst g; simp only [ite_true] at hge hrg
        rcases hrg with ⟨s, hs, hso⟩ | ⟨s, hs, hso⟩
        · exact hinv.mountedShadedInSatb hsatb f hge oid (Or.inl ⟨s, by rw [hwin]; simp [hs], hso⟩)
        · simp only [List.mem_append] at hs
          rcases hs with h1 | h2
          · exact hinv.mountedShadedInSatb hsatb f hge oid (Or.inr ⟨s, h1, hso⟩)
          · exact hinv.mountedShadedInSatb hsatb f hge oid (Or.inl ⟨s, by rw [hwin]; simp [h2], hso⟩)
      · simp [hgf] at hge hrg; exact hinv.mountedShadedInSatb hsatb g hge oid hrg
    · intro g; unfold updateFiber; by_cases hgf : g = f
      · subst g; simp; exact hinv.shadedLeEpoch f
      · simp [hgf]; exact hinv.shadedLeEpoch g
    · intro g s hs; unfold updateFiber at hs; by_cases hgf : g = f
      · subst g; simp only [ite_true] at hs
        apply hinv.idsBounded f s
        rw [hwin]; simpa [List.append_assoc] using hs
      · simp only [hgf, ite_false] at hs; exact hinv.idsBounded g s hs
    · intro g; unfold updateFiber; by_cases hgf : g = f
      · subst g; simp only [ite_true]
        have hm0 := hinv.idsMonotone f
        rw [hwin] at hm0
        simpa [List.append_assoc] using hm0
      · simp [hgf]; exact hinv.idsMonotone g
  | composableFreezeAll f hm =>
    unfold nextFreezeAllState
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro g; unfold updateFiber; by_cases hgf : g = f
      · subst g; simp
      · simp [hgf]; exact hinv.winBounded g
    · intro hsatb g hmg; unfold updateFiber at hmg ⊢; by_cases hgf : g = f
      · subst g; simp; exact hinv.mountedBlackened hsatb f hm
      · simp [hgf] at hmg ⊢; exact hinv.mountedBlackened hsatb g hmg
    · intro g hmg hy; unfold updateFiber at hmg hy ⊢; by_cases hgf : g = f
      · subst g; simp [hm] at hmg
      · simp [hgf] at hmg hy ⊢; exact hinv.suspendDirtying g hmg hy
    · intro g s hs hy; unfold updateFiber at hs; by_cases hgf : g = f
      · subst g; simp only [ite_true, List.append_nil] at hs; exact hinv.noDanglingYoung f s hs hy
      · simp only [hgf, ite_false] at hs; exact hinv.noDanglingYoung g s hs hy
    · intro hsatb oid hsnap
      rcases hinv.satbPreserved hsatb oid hsnap with hsh | ⟨g, hrg⟩
      · exact Or.inl hsh
      · refine Or.inr ⟨g, ?_⟩
        unfold updateFiber; by_cases hgf : g = f
        · subst g; simp only [ite_true]
          rcases hrg with ⟨s, hs, hso⟩ | ⟨s, hs, hso⟩
          · exact Or.inr ⟨s, by simp [hs], hso⟩
          · exact Or.inr ⟨s, by simp [hs], hso⟩
        · simp [hgf]; exact hrg
    · intro hsatb g hge oid hrg
      unfold updateFiber at hge hrg; by_cases hgf : g = f
      · subst g; simp only [ite_true] at hge hrg
        rcases hrg with ⟨s, hs, _⟩ | ⟨s, hs, hso⟩
        · simp at hs
        · simp only [List.mem_append] at hs
          rcases hs with h1 | h2
          · exact hinv.mountedShadedInSatb hsatb f hge oid (Or.inr ⟨s, h1, hso⟩)
          · exact hinv.mountedShadedInSatb hsatb f hge oid (Or.inl ⟨s, h2, hso⟩)
      · simp [hgf] at hge hrg; exact hinv.mountedShadedInSatb hsatb g hge oid hrg
    · intro g; unfold updateFiber; by_cases hgf : g = f
      · subst g; simp; exact hinv.shadedLeEpoch f
      · simp [hgf]; exact hinv.shadedLeEpoch g
    · intro g s hs; unfold updateFiber at hs; by_cases hgf : g = f
      · subst g; simp only [ite_true, List.append_nil] at hs; exact hinv.idsBounded f s hs
      · simp only [hgf, ite_false] at hs; exact hinv.idsBounded g s hs
    · intro g; unfold updateFiber; by_cases hgf : g = f
      · subst g; simpa using hinv.idsMonotone f
      · simp [hgf]; exact hinv.idsMonotone g
  | suspend f hm =>
    unfold nextSuspendState
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro g; unfold updateFiber; by_cases hgf : g = f
      · subst g; simp; exact hinv.winBounded f
      · simp [hgf]; exact hinv.winBounded g
    · intro hsatb g hmg; unfold updateFiber at hmg ⊢; by_cases hgf : g = f
      · subst g; simp at hmg
      · simp [hgf] at hmg ⊢; exact hinv.mountedBlackened hsatb g hmg
    · intro g hmg hy; unfold updateFiber at hmg hy ⊢; by_cases hgf : g = f
      · subst g; simp only [ite_true] at hy ⊢
        rcases hy with ⟨s, hs, _⟩
        have hne : (st.fibers f).win.isEmpty = false := by
          cases hw : (st.fibers f).win with
          | nil => rw [hw] at hs; simp at hs
          | cons _ _ => rfl
        simp [hne]
      · simp [hgf] at hmg hy ⊢; exact hinv.suspendDirtying g hmg hy
    · intro g s hs hy; unfold updateFiber at hs; by_cases hgf : g = f
      · subst g; simp only [ite_true] at hs; exact hinv.noDanglingYoung f s hs hy
      · simp only [hgf, ite_false] at hs; exact hinv.noDanglingYoung g s hs hy
    · intro hsatb oid hsnap
      rcases hinv.satbPreserved hsatb oid hsnap with hsh | ⟨g, hrg⟩
      · exact Or.inl hsh
      · refine Or.inr ⟨g, ?_⟩
        unfold updateFiber; by_cases hgf : g = f
        · subst g; simp only [ite_true]; exact hrg
        · simp [hgf]; exact hrg
    · intro hsatb g hge oid hrg
      unfold updateFiber at hge hrg; by_cases hgf : g = f
      · subst g; simp only [ite_true] at hge hrg; exact hinv.mountedShadedInSatb hsatb f hge oid hrg
      · simp [hgf] at hge hrg; exact hinv.mountedShadedInSatb hsatb g hge oid hrg
    · intro g; unfold updateFiber; by_cases hgf : g = f
      · subst g; simp; exact hinv.shadedLeEpoch f
      · simp [hgf]; exact hinv.shadedLeEpoch g
    · intro g s hs; unfold updateFiber at hs; by_cases hgf : g = f
      · subst g; simp only [ite_true] at hs; exact hinv.idsBounded f s hs
      · simp only [hgf, ite_false] at hs; exact hinv.idsBounded g s hs
    · intro g; unfold updateFiber; by_cases hgf : g = f
      · subst g; simp only [ite_true]; exact hinv.idsMonotone f
      · simp [hgf]; exact hinv.idsMonotone g
  | mount f hsusp =>
    unfold nextMountState
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro g; unfold updateFiber; by_cases hgf : g = f
      · subst g; simp; exact hinv.winBounded f
      · simp [hgf]; exact hinv.winBounded g
    · intro hsatb g hmg; unfold updateFiber at hmg ⊢; dsimp only at hsatb; by_cases hgf : g = f
      · subst g; simp only [ite_true]
        by_cases heq : (st.fibers f).shadedEpoch = st.gcEpoch
        · simp [heq]
        · simp [hsatb, heq]
      · simp [hgf] at hmg ⊢; exact hinv.mountedBlackened hsatb g hmg
    · intro g hmg hy; unfold updateFiber at hmg hy ⊢; by_cases hgf : g = f
      · subst g; simp at hmg
      · simp [hgf] at hmg hy ⊢; exact hinv.suspendDirtying g hmg hy
    · intro g s hs hy; unfold updateFiber at hs; by_cases hgf : g = f
      · subst g; simp only [ite_true] at hs; exact hinv.noDanglingYoung f s hs hy
      · simp only [hgf, ite_false] at hs; exact hinv.noDanglingYoung g s hs hy
    · intro hsatb oid hsnap
      rcases hinv.satbPreserved hsatb oid hsnap with hsh | ⟨g, hrg⟩
      · exact Or.inl (Or.inl hsh)
      · refine Or.inr ⟨g, ?_⟩
        unfold updateFiber; by_cases hgf : g = f
        · subst g; simp only [ite_true]; exact hrg
        · simp [hgf]; exact hrg
    · intro hsatb g hge oid hrg
      unfold updateFiber at hge hrg; dsimp only at hsatb; by_cases hgf : g = f
      · subst g; simp only [ite_true] at hge hrg
        by_cases heq : (st.fibers f).shadedEpoch = st.gcEpoch
        · exact Or.inl (hinv.mountedShadedInSatb hsatb f heq oid hrg)
        · exact Or.inr ⟨by simp [hsatb, heq], hrg⟩
      · simp [hgf] at hge hrg; exact Or.inl (hinv.mountedShadedInSatb hsatb g hge oid hrg)
    · intro g; unfold updateFiber; by_cases hgf : g = f
      · subst g; simp only [ite_true]
        by_cases hneed : (st.satbActive && decide ((st.fibers f).shadedEpoch ≠ st.gcEpoch)) = true
        · simp only [hneed, ite_true]; exact Nat.le_refl _
        · simp only [hneed]; exact hinv.shadedLeEpoch f
      · simp [hgf]; exact hinv.shadedLeEpoch g
    · intro g s hs; unfold updateFiber at hs; by_cases hgf : g = f
      · subst g; simp only [ite_true] at hs; exact hinv.idsBounded f s hs
      · simp only [hgf, ite_false] at hs; exact hinv.idsBounded g s hs
    · intro g; unfold updateFiber; by_cases hgf : g = f
      · subst g; simp only [ite_true]; exact hinv.idsMonotone f
      · simp [hgf]; exact hinv.idsMonotone g
  | minorGc =>
    unfold nextMinorGcState
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro g; dsimp only
      by_cases hsc : ((st.fibers g).mounted || (st.fibers g).cardDirty) = true
      · simp [hsc, hinv.winBounded g]
      · simp [hsc]; exact hinv.winBounded g
    · intro hsatb g hmg; exact hinv.mountedBlackened hsatb g hmg
    · intro g hmg hy; dsimp only at hy
      by_cases hsc : ((st.fibers g).mounted || (st.fibers g).cardDirty) = true
      · simp [hsc] at hy
        rcases hy with ⟨s, ⟨s0, _, rfl⟩, hy'⟩
        rw [forwardSlot_not_young] at hy'; contradiction
      · simp [hsc] at hy
        have hd0 : (st.fibers g).cardDirty = false := by
          cases hm : (st.fibers g).mounted <;> cases hd : (st.fibers g).cardDirty <;> simp_all
        have hmust := hinv.suspendDirtying g hmg hy
        rw [hd0] at hmust; contradiction
    · intro g s hs hy; dsimp only at hs
      simp only [List.mem_append, List.mem_map] at hs
      rcases hs with ⟨s0, _, rfl⟩ | hs2
      · rw [forwardSlot_not_young] at hy; contradiction
      · by_cases hsc : ((st.fibers g).mounted || (st.fibers g).cardDirty) = true
        · simp only [hsc, ite_true, List.mem_map] at hs2
          rcases hs2 with ⟨s0, _, rfl⟩
          rw [forwardSlot_not_young] at hy; contradiction
        · simp only [hsc] at hs2
          have hm0 : (st.fibers g).mounted = false := by
            cases hm : (st.fibers g).mounted <;> simp_all
          have hd0 : (st.fibers g).cardDirty = false := by
            cases hd : (st.fibers g).cardDirty <;> simp_all
          have hmust := hinv.suspendDirtying g hm0 ⟨s, hs2, hy⟩
          rw [hd0] at hmust; contradiction
    · intro hsatb oid hsnap
      rcases hinv.satbPreserved hsatb oid hsnap with hsh | ⟨g, hrg⟩
      · exact Or.inl hsh
      · refine Or.inr ⟨g, ?_⟩
        dsimp only; rcases hrg with ⟨s, hs, hso⟩ | ⟨s, hs, hso⟩
        · by_cases hsc : ((st.fibers g).mounted || (st.fibers g).cardDirty) = true
          · simp only [hsc, ite_true]
            exact Or.inl ⟨forwardSlot (st.minorEpoch + 1) s, List.mem_map.mpr ⟨s, hs, rfl⟩, by rw [forwardSlot_objId, hso]⟩
          · simp only [hsc]
            exact Or.inl ⟨s, hs, hso⟩
        · exact Or.inr ⟨forwardSlot (st.minorEpoch + 1) s, List.mem_map.mpr ⟨s, hs, rfl⟩, by rw [forwardSlot_objId, hso]⟩
    · intro hsatb g hge oid hrg
      dsimp only at hge hrg
      apply hinv.mountedShadedInSatb hsatb g hge oid
      rcases hrg with ⟨s, hs, hso⟩ | ⟨s, hs, hso⟩
      · by_cases hsc : ((st.fibers g).mounted || (st.fibers g).cardDirty) = true
        · simp only [hsc, ite_true, List.mem_map] at hs
          rcases hs with ⟨s0, hs0, rfl⟩
          exact Or.inl ⟨s0, hs0, by simpa [forwardSlot_objId] using hso⟩
        · simp only [hsc] at hs
          exact Or.inl ⟨s, hs, hso⟩
      · simp only [List.mem_map] at hs
        rcases hs with ⟨s0, hs0, rfl⟩
        exact Or.inr ⟨s0, hs0, by simpa [forwardSlot_objId] using hso⟩
    · intro g; exact hinv.shadedLeEpoch g
    · intro g s hs; dsimp only at hs
      simp only [List.mem_append, List.mem_map] at hs
      rcases hs with ⟨s0, hs0, rfl⟩ | hs2
      · rw [forwardSlot_frameId]; exact hinv.idsBounded g s0 (by simp [hs0])
      · by_cases hsc : ((st.fibers g).mounted || (st.fibers g).cardDirty) = true
        · simp only [hsc, ite_true, List.mem_map] at hs2
          rcases hs2 with ⟨s0, hs0, rfl⟩
          rw [forwardSlot_frameId]; exact hinv.idsBounded g s0 (by simp [hs0])
        · simp only [hsc] at hs2
          exact hinv.idsBounded g s (List.mem_append_right _ hs2)
    · intro g; dsimp only
      by_cases hsc : ((st.fibers g).mounted || (st.fibers g).cardDirty) = true
      · simp only [hsc, ite_true, ← List.map_append]
        exact strictlySortedIds_map_forward (st.minorEpoch + 1) _ (hinv.idsMonotone g)
      · simp only [hsc, Bool.false_eq_true, ite_false]
        have hno : ∀ s ∈ (st.fibers g).win, forwardSlot (st.minorEpoch + 1) s = s := by
          intro s hs
          have hm0 : (st.fibers g).mounted = false := by cases hm : (st.fibers g).mounted <;> simp_all
          have hd0 : (st.fibers g).cardDirty = false := by cases hd : (st.fibers g).cardDirty <;> simp_all
          unfold forwardSlot
          cases hy : s.isYoung with
          | false => rfl
          | true =>
            have hmust := hinv.suspendDirtying g hm0 ⟨s, hs, hy⟩
            rw [hd0] at hmust; contradiction
        have hmap : (st.fibers g).win = (st.fibers g).win.map (forwardSlot (st.minorEpoch + 1)) :=
          (list_map_id_of_eq _ hno).symm
        rw [hmap, ← List.map_append]
        exact strictlySortedIds_map_forward (st.minorEpoch + 1) _ (hinv.idsMonotone g)
  | majorStart _ =>
    unfold nextMajorStartState
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro g; dsimp only; by_cases hm : (st.fibers g).mounted = true
      · simp [hm]; exact hinv.winBounded g
      · simp [hm]; exact hinv.winBounded g
    · intro _ g hmg; dsimp only at hmg ⊢; by_cases hm : (st.fibers g).mounted = true
      · simp [hm]
      · simp [hm] at hmg
    · intro g hmg hy; dsimp only at hmg hy ⊢; by_cases hm : (st.fibers g).mounted = true
      · simp [hm] at hmg
      · simp only [hm] at hmg hy ⊢; exact hinv.suspendDirtying g hmg hy
    · intro g s hs hy; dsimp only at hs; by_cases hm : (st.fibers g).mounted = true
      · simp only [hm, ite_true] at hs; exact hinv.noDanglingYoung g s hs hy
      · simp only [hm] at hs; exact hinv.noDanglingYoung g s hs hy
    · intro _ oid hsnap
      rcases hsnap with ⟨g, hrg⟩
      refine Or.inr ⟨g, ?_⟩
      dsimp only; by_cases hm : (st.fibers g).mounted = true
      · simp [hm]; exact hrg
      · simp [hm]; exact hrg
    · intro _ g hge oid hrg
      dsimp only at hge hrg
      by_cases hm : (st.fibers g).mounted = true
      · simp [hm] at hrg; exact ⟨g, hm, hrg⟩
      · simp [hm] at hge
        have hle := hinv.shadedLeEpoch g
        omega
    · intro g; dsimp only; by_cases hm : (st.fibers g).mounted = true
      · simp [hm]
      · simp [hm]; exact Nat.le_succ_of_le (hinv.shadedLeEpoch g)
    · intro g s hs; dsimp only at hs; by_cases hm : (st.fibers g).mounted = true
      · simp only [hm, ite_true] at hs; exact hinv.idsBounded g s hs
      · simp only [hm] at hs; exact hinv.idsBounded g s hs
    · intro g; dsimp only; by_cases hm : (st.fibers g).mounted = true
      · simp [hm]; exact hinv.idsMonotone g
      · simp [hm]; exact hinv.idsMonotone g

/-- Multi-step Reachability Induction: ANY arbitrary-length execution from a valid initial state
    preserves ALL 9 coupled invariants across unbounded fibers, depths, and GC epochs! -/
inductive Reachable {h : Nat} (hh : 0 < h) (s0 : SysState h) : SysState h → Prop where
  | refl : Reachable hh s0 s0
  | step {s1 s2 : SysState h} : Reachable hh s0 s1 → BlueStep hh s1 s2 → Reachable hh s0 s2

theorem reachable_preserves_inv {h : Nat} {hh : 0 < h} {s0 s : SysState h}
    (h0 : InvAll s0) (hr : Reachable hh s0 s) : InvAll s := by
  induction hr with
  | refl => exact h0
  | step _ hstep ih => exact blue_step_preserves_inv ih hstep

/-! ### Abstract Stack Homomorphism & Refinement / Stuttering Simulation -/

def absStack (tc : FiberTC) : List Slot :=
  tc.mcTail ++ tc.win

def absFrameIds (tc : FiberTC) : List Nat :=
  (absStack tc).map Slot.frameId

inductive AbsFrameStep : (Nat → List Nat) → (Nat → List Nat) → Prop where
  | stutter (a : Nat → List Nat) : AbsFrameStep a a
  | push (a : Nat → List Nat) (f fid : Nat) :
      AbsFrameStep a (fun g => if g = f then a f ++ [fid] else a g)
  | pop (a : Nat → List Nat) (f : Nat) (init : List Nat) (top : Nat)
      (h : a f = init ++ [top]) :
      AbsFrameStep a (fun g => if g = f then init else a g)

theorem halfWindowSpill_preserves_absStack {h : Nat} (st : SysState h) (f : Nat)
    (bot top : List Slot) (hwin : (st.fibers f).win = bot ++ top) :
    ∀ g, absStack ((nextSpillState st f bot top).fibers g) = absStack (st.fibers g) := by
  intro g
  unfold nextSpillState updateFiber absStack
  by_cases hg : g = f
  · subst hg
    simp only [ite_true, hwin, List.append_assoc]
  · simp only [hg, ite_false]

theorem composableFreezeAll_preserves_absStack {h : Nat} (st : SysState h) (f : Nat) :
    ∀ g, absStack ((nextFreezeAllState st f).fibers g) = absStack (st.fibers g) := by
  intro g
  unfold nextFreezeAllState updateFiber absStack
  by_cases hg : g = f
  · subst hg
    simp only [ite_true, List.append_nil]
  · simp only [hg, ite_false]

private theorem map_frameId_forward (mEp : Nat) (xs : List Slot) :
    (xs.map (forwardSlot mEp)).map Slot.frameId = xs.map Slot.frameId := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, forwardSlot_frameId, ih]

theorem minorGc_preserves_absFrameIds {h : Nat} (st : SysState h) :
    ∀ g, absFrameIds ((nextMinorGcState st).fibers g) = absFrameIds (st.fibers g) := by
  intro g
  unfold nextMinorGcState absFrameIds absStack
  dsimp only
  rw [List.map_append, List.map_append, map_frameId_forward]
  by_cases hsc : ((st.fibers g).mounted || (st.fibers g).cardDirty) = true
  · simp only [hsc, ite_true, map_frameId_forward]
  · simp only [hsc, Bool.false_eq_true, ite_false]

/-- Unified Refinement Theorem: Every concrete `BlueStep` refines the ideal unbounded
    single-stack operational specification (`AbsFrameStep`) via `absFrameIds`. -/
theorem blue_step_refines_abs {h : Nat} {hh : 0 < h} {st st' : SysState h}
    (hstep : BlueStep hh st st') :
    AbsFrameStep (fun g => absFrameIds (st.fibers g)) (fun g => absFrameIds (st'.fibers g)) := by
  cases hstep with
  | fastPush f _ _ =>
    have heq : (fun g => absFrameIds ((nextPushState st f).fibers g)) =
        (fun g => if g = f then absFrameIds (st.fibers f) ++ [st.nextFrameId] else absFrameIds (st.fibers g)) := by
      funext g
      unfold nextPushState updateFiber absFrameIds absStack
      by_cases hg : g = f
      · subst hg
        simp only [ite_true, ← List.append_assoc, List.map_append, List.map_cons, List.map_nil]
      · simp only [hg, ite_false]
    rw [heq]
    exact AbsFrameStep.push _ f st.nextFrameId
  | fastPop f initWin top _ hwin =>
    have hsplit : absFrameIds (st.fibers f) =
        ((st.fibers f).mcTail ++ initWin).map Slot.frameId ++ [top.frameId] := by
      unfold absFrameIds absStack
      rw [hwin, ← List.append_assoc, List.map_append]
      rfl
    have heq : (fun g => absFrameIds ((nextPopState st f initWin).fibers g)) =
        (fun g => if g = f then ((st.fibers f).mcTail ++ initWin).map Slot.frameId else absFrameIds (st.fibers g)) := by
      funext g
      unfold nextPopState updateFiber absFrameIds absStack
      by_cases hg : g = f
      · subst hg; simp only [ite_true]
      · simp only [hg, ite_false]
    rw [heq]
    exact AbsFrameStep.pop _ f _ top.frameId hsplit
  | halfWindowSpill f bot top _ hwin _ _ =>
    have heq : (fun g => absFrameIds ((nextSpillState st f bot top).fibers g)) =
        (fun g => absFrameIds (st.fibers g)) := by
      funext g; unfold absFrameIds; rw [halfWindowSpill_preserves_absStack st f bot top hwin g]
    rw [heq]
    exact AbsFrameStep.stutter _
  | composableFreezeAll f _ =>
    have heq : (fun g => absFrameIds ((nextFreezeAllState st f).fibers g)) =
        (fun g => absFrameIds (st.fibers g)) := by
      funext g; unfold absFrameIds; rw [composableFreezeAll_preserves_absStack st f g]
    rw [heq]
    exact AbsFrameStep.stutter _
  | suspend f _ =>
    have heq : (fun g => absFrameIds ((nextSuspendState st f).fibers g)) =
        (fun g => absFrameIds (st.fibers g)) := by
      funext g; unfold nextSuspendState updateFiber absFrameIds absStack
      by_cases hg : g = f <;> simp [hg]
    rw [heq]
    exact AbsFrameStep.stutter _
  | mount f _ =>
    have heq : (fun g => absFrameIds ((nextMountState st f).fibers g)) =
        (fun g => absFrameIds (st.fibers g)) := by
      funext g; unfold nextMountState updateFiber absFrameIds absStack
      by_cases hg : g = f <;> simp [hg]
    rw [heq]
    exact AbsFrameStep.stutter _
  | minorGc =>
    have heq : (fun g => absFrameIds ((nextMinorGcState st).fibers g)) =
        (fun g => absFrameIds (st.fibers g)) := by
      funext g; exact minorGc_preserves_absFrameIds st g
    rw [heq]
    exact AbsFrameStep.stutter _
  | majorStart _ =>
    have heq : (fun g => absFrameIds ((nextMajorStartState st).fibers g)) =
        (fun g => absFrameIds (st.fibers g)) := by
      funext g; unfold nextMajorStartState absFrameIds absStack
      dsimp only
      by_cases hm : (st.fibers g).mounted = true <;> simp [hm]
    rw [heq]
    exact AbsFrameStep.stutter _

/-! ### Formal Initial State & Machine-Checked Red-Team Refutation Theorems (`RedStep`) -/

def emptyTC : FiberTC :=
  { mounted := false, win := [], mcTail := [], cardDirty := false, shadedEpoch := 0 }

def initState (h : Nat) : SysState h :=
  { fibers := fun _ => emptyTC
    nextFrameId := 1
    nextObjId := 1
    minorEpoch := 0
    gcEpoch := 0
    satbActive := false
    satbSnapshot := fun _ => False
    satbShaded := fun _ => False }

theorem init_satisfies_inv (h : Nat) : InvAll (initState h) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _; simp [initState, emptyTC]
  · intro hact; simp [initState] at hact
  · intro _ _ ⟨s, hs, _⟩; simp [initState, emptyTC] at hs
  · intro _ s hs; simp [initState, emptyTC] at hs
  · intro hact; simp [initState] at hact
  · intro hact; simp [initState] at hact
  · intro _; simp [initState, emptyTC]
  · intro _ s hs; simp [initState, emptyTC] at hs
  · intro _; simp [initState, emptyTC, strictlySortedIds]

/-- Red-Team Mutation 1: Minor GC mistakenly skips mounted fiber windows. -/
def redMinorGcOmitMounted {h : Nat} (st : SysState h) : SysState h :=
  let mEp' := st.minorEpoch + 1
  let fibers' : Nat → FiberTC := fun f =>
    let tc := st.fibers f
    let win' := if tc.cardDirty then tc.win.map (forwardSlot mEp') else tc.win
    let tail' := tc.mcTail.map (forwardSlot mEp')
    { tc with win := win', mcTail := tail', cardDirty := false }
  { st with fibers := fibers', minorEpoch := mEp' }

/-- Red-Team Refutation 1: From a valid reachable state (`initState h` -> mount 0 -> push 0),
    omitting mounted roots in Minor GC provably violates `InvAll` (`noDanglingYoung`). -/
theorem red_omit_mounted_root_violates_inv {h : Nat} (hh : 0 < h) :
    ∃ s0 : SysState h, Reachable hh (initState h) s0 ∧ ¬ InvAll (redMinorGcOmitMounted s0) := by
  let s1 := nextMountState (initState h) 0
  let s2 := nextPushState s1 0
  have hr1 : Reachable hh (initState h) s1 :=
    Reachable.step Reachable.refl (BlueStep.mount (initState h) 0 rfl)
  have hlen : (s1.fibers 0).win.length < 2 * h := by
    have : (s1.fibers 0).win.length = 0 := by rfl
    omega
  have hr2 : Reachable hh (initState h) s2 :=
    Reachable.step hr1 (BlueStep.fastPush s1 0 rfl hlen)
  refine ⟨s2, hr2, ?_⟩
  intro hinv
  have hbad := hinv.noDanglingYoung 0
    { frameId := 1, objId := 1, isYoung := true, minorEp := 0 }
    (by simp [redMinorGcOmitMounted, s2, s1, nextPushState, nextMountState, updateFiber, initState, emptyTC])
    rfl
  simp [redMinorGcOmitMounted, s2, s1, nextPushState, nextMountState, initState] at hbad

/-- Red-Team Mutation 2: Mounting a suspended fiber during SATB stamps `shadedEpoch`
    WITHOUT eagerly shading its window children (shallow gray / omitted eager blackening). -/
def redMountOmitEagerShade {h : Nat} (st : SysState h) (f : Nat) : SysState h :=
  let tc' : FiberTC := { st.fibers f with mounted := true, shadedEpoch := st.gcEpoch }
  { st with fibers := updateFiber st.fibers f tc' }

/-- Red-Team Refutation 2: From a valid reachable state (`mount -> push -> suspend -> majorStart`),
    shallow mount without eager child shading followed by a raw `fastPop` provably breaks
    Yuasa SATB (`satbPreserved` in `InvAll`)! -/
theorem red_omit_eager_mount_shade_violates_inv {h : Nat} (hh : 0 < h) :
    ∃ s0 s1 s2 : SysState h,
      Reachable hh (initState h) s0 ∧
      s1 = redMountOmitEagerShade s0 0 ∧
      BlueStep hh s1 s2 ∧
      ¬ InvAll s2 := by
  let a1 := nextMountState (initState h) 0
  let a2 := nextPushState a1 0
  let a3 := nextSuspendState a2 0
  let a4 := nextMajorStartState a3
  let r1 := redMountOmitEagerShade a4 0
  let r2 := nextPopState r1 0 []
  have hr1 : Reachable hh (initState h) a1 :=
    Reachable.step Reachable.refl (BlueStep.mount (initState h) 0 rfl)
  have hlen : (a1.fibers 0).win.length < 2 * h := by
    have : (a1.fibers 0).win.length = 0 := by rfl
    omega
  have hr2 : Reachable hh (initState h) a2 :=
    Reachable.step hr1 (BlueStep.fastPush a1 0 rfl hlen)
  have hr3 : Reachable hh (initState h) a3 :=
    Reachable.step hr2 (BlueStep.suspend a2 0 rfl)
  have hr4 : Reachable hh (initState h) a4 :=
    Reachable.step hr3 (BlueStep.majorStart a3 rfl)
  have hpop : BlueStep hh r1 r2 :=
    BlueStep.fastPop r1 0 [] { frameId := 1, objId := 1, isYoung := true, minorEp := 0 } rfl rfl
  refine ⟨a4, r1, r2, hr4, rfl, hpop, ?_⟩
  intro hinv
  have hsnap : r2.satbSnapshot 1 := by
    refine ⟨0, Or.inl ⟨{ frameId := 1, objId := 1, isYoung := true, minorEp := 0 }, ?_, rfl⟩⟩
    simp [a3, a2, a1, nextSuspendState, nextPushState, nextMountState, updateFiber, initState, emptyTC]
  have hpres := hinv.satbPreserved rfl 1 hsnap
  rcases hpres with hsh | hreach
  · rcases hsh with ⟨f, hfm, _⟩
    by_cases hf : f = 0
    · subst hf
      simp [a3, a2, a1, nextSuspendState, nextPushState, nextMountState, updateFiber, initState, emptyTC] at hfm
    · simp [a3, a2, a1, nextSuspendState, nextPushState, nextMountState, updateFiber, initState, emptyTC, hf] at hfm
  · rcases hreach with ⟨f, hrf⟩
    by_cases hf : f = 0
    · subst hf
      rcases hrf with ⟨s, hs, _⟩ | ⟨s, hs, _⟩
      · simp [r2, nextPopState, updateFiber] at hs
      · simp [r2, r1, a4, a3, a2, a1, nextPopState, redMountOmitEagerShade, nextMajorStartState,
              nextSuspendState, nextPushState, nextMountState, updateFiber, initState, emptyTC] at hs
    · rcases hrf with ⟨s, hs, _⟩ | ⟨s, hs, _⟩
      · simp [r2, r1, a4, a3, a2, a1, nextPopState, redMountOmitEagerShade, nextMajorStartState,
              nextSuspendState, nextPushState, nextMountState, updateFiber, initState, emptyTC, hf] at hs
      · simp [r2, r1, a4, a3, a2, a1, nextPopState, redMountOmitEagerShade, nextMajorStartState,
              nextSuspendState, nextPushState, nextMountState, updateFiber, initState, emptyTC, hf] at hs

/-- Red-Team Mutation 3: Suspending a fiber omits setting `cardDirty` when `win` is non-empty. -/
def redSuspendOmitCardDirty {h : Nat} (st : SysState h) (f : Nat) : SysState h :=
  { st with fibers := updateFiber st.fibers f { st.fibers f with mounted := false } }

/-- Red-Team Refutation 3: Omitting Suspend-Dirtying followed by Minor GC provably leaves a
    dangling unforwarded young pointer (`¬ InvAll`). -/
theorem red_omit_suspend_dirty_violates_inv {h : Nat} (hh : 0 < h) :
    ∃ s0 s1 s2 : SysState h,
      Reachable hh (initState h) s0 ∧
      s1 = redSuspendOmitCardDirty s0 0 ∧
      s2 = nextMinorGcState s1 ∧
      ¬ InvAll s2 := by
  let a1 := nextMountState (initState h) 0
  let a2 := nextPushState a1 0
  let r1 := redSuspendOmitCardDirty a2 0
  let r2 := nextMinorGcState r1
  have hr1 : Reachable hh (initState h) a1 :=
    Reachable.step Reachable.refl (BlueStep.mount (initState h) 0 rfl)
  have hlen : (a1.fibers 0).win.length < 2 * h := by
    have : (a1.fibers 0).win.length = 0 := by rfl
    omega
  have hr2 : Reachable hh (initState h) a2 :=
    Reachable.step hr1 (BlueStep.fastPush a1 0 rfl hlen)
  refine ⟨a2, r1, r2, hr2, rfl, rfl, ?_⟩
  intro hinv
  have hbad := hinv.noDanglingYoung 0
    { frameId := 1, objId := 1, isYoung := true, minorEp := 0 }
    (by simp [r2, r1, a2, a1, nextMinorGcState, redSuspendOmitCardDirty, nextPushState,
              nextMountState, updateFiber, initState, emptyTC])
    rfl
  simp [r2, r1, a2, a1, nextMinorGcState, redSuspendOmitCardDirty, nextPushState,
        nextMountState, initState] at hbad

end Srfi226RedBlueShadowAudit
