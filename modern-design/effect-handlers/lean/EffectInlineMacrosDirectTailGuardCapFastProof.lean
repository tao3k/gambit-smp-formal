/-
  Lean 4 Formal Verification for Program P36 (Stage M84 / Phase C137):
  Native `(gambit effect)` Compile-Time Inline Slot/Atomic Macros,
  3-Way Cached `%eh-trampoline-fast?`, Zero-Closure Direct Scoped Top-Level
  Tail Handler & Tail Capability `'unwind-guard`, Empty-Prefix Multi-Shot
  Resume Bypass, and Inline Unfrozen Generator `pframe` Reuse.
-/

namespace EffectInlineMacrosDirectTailGuardCapFastProof

-- 1. 3-Way Cached `%eh-trampoline-fast?` Exactness

structure EhCache where
  trampProc : Option Nat
  outerProc : Option Nat
  deriving Repr, DecidableEq

def cacheSound (isTramp : Nat → Bool) (c : EhCache) : Prop :=
  (∀ t, c.trampProc = some t → isTramp t = true) ∧
  (∀ o, c.outerProc = some o → isTramp o = false)

def ehTrampolineFast (isTramp : Nat → Bool) (c : EhCache) (eh : Nat) : Bool :=
  match c.trampProc with
  | some t =>
      if eh == t then true
      else match c.outerProc with
           | some o => if eh == o then false else isTramp eh
           | none   => isTramp eh
  | none =>
      match c.outerProc with
      | some o => if eh == o then false else isTramp eh
      | none   => isTramp eh

theorem eh_trampoline_fast_exact
    (isTramp : Nat → Bool) (c : EhCache) (eh : Nat)
    (hSound : cacheSound isTramp c) :
    ehTrampolineFast isTramp c eh = isTramp eh := by
  rcases hSound with ⟨hT, hO⟩
  unfold ehTrampolineFast
  cases ht : c.trampProc with
  | none =>
      cases ho : c.outerProc with
      | none => rfl
      | some o =>
          by_cases heq : eh = o
          · subst heq
            simp [hO eh ho]
          · simp [heq]
  | some t =>
      by_cases heqt : eh = t
      · subst heqt
        simp [hT eh ht]
      · simp [heqt]
        cases ho : c.outerProc with
        | none => rfl
        | some o =>
            by_cases heqo : eh = o
            · subst heqo
              simp [hO eh ho]
            · simp [heqo]

-- 2. Direct Scoped Top-Level `'unwind-guard` ABI & Round-Trip Theorems

inductive FrameKind where
  | prompt
  | unwindGuard
  deriving Repr, DecidableEq

structure McFrame where
  kind : FrameKind
  tag : Nat
  frozen : Bool
  escapeK : Option Nat
  savedHandlers : List Nat
  ehScope : Option Nat
  hasCapHook : Bool
  deriving Repr, DecidableEq

def mkDirectTailGuard (entryDw : Nat) (savedHandlers : List Nat)
    (tramp : Nat) (hasCapHook : Bool) : McFrame :=
  { kind := FrameKind.unwindGuard
    tag := entryDw
    frozen := true
    escapeK := none
    savedHandlers := savedHandlers
    ehScope := some tramp
    hasCapHook := hasCapHook }

theorem direct_tail_guard_abi
    (entryDw : Nat) (savedH : List Nat) (tramp : Nat) (hook : Bool) :
    let gf := mkDirectTailGuard entryDw savedH tramp hook
    gf.kind = FrameKind.unwindGuard ∧
    gf.escapeK = none ∧
    gf.tag = entryDw ∧
    gf.ehScope = some tramp := by
  simp [mkDirectTailGuard]

structure ControlState where
  denv : Nat
  mc : List McFrame
  handlers : List Nat
  capLive : Bool
  capOwner : Nat
  deriving Repr, DecidableEq

-- Normal exit from top-level direct tail handler restores exact outer state.
def enterDirectTailHandler (st : ControlState) (tdenv tramp entryDw frameId : Nat) :
    ControlState × McFrame :=
  let gf := mkDirectTailGuard entryDw st.handlers tramp false
  ({ st with
     denv := tdenv
     mc := gf :: st.mc
     handlers := frameId :: st.handlers }, gf)

def exitDirectTailHandler (st : ControlState) (outerDenv : Nat) (gf : McFrame) (frameId : Nat) :
    ControlState :=
  let mc' := match st.mc with
             | f :: rest => if f == gf then rest else st.mc
             | [] => []
  let hs' := match st.handlers with
             | h :: rest => if h == frameId then rest else st.handlers
             | [] => []
  { st with denv := outerDenv, mc := mc', handlers := hs' }

theorem direct_tail_handler_normal_roundtrip
    (st : ControlState) (tdenv tramp entryDw frameId : Nat) :
    let (st1, gf) := enterDirectTailHandler st tdenv tramp entryDw frameId
    exitDirectTailHandler st1 st.denv gf frameId = st := by
  cases st
  simp [enterDirectTailHandler, exitDirectTailHandler]

-- Normal exit from top-level direct tail capability restores exact outer state & invalidates cap.
def enterDirectTailCap (st : ControlState) (tdenv tramp entryDw owner : Nat) :
    ControlState × McFrame :=
  let gf := mkDirectTailGuard entryDw st.handlers tramp true
  ({ st with
     denv := tdenv
     mc := gf :: st.mc
     capLive := true
     capOwner := owner }, gf)

def exitDirectTailCap (st : ControlState) (outerDenv : Nat) (gf : McFrame) :
    ControlState :=
  let mc' := match st.mc with
             | f :: rest => if f == gf then rest else st.mc
             | [] => []
  { st with denv := outerDenv, mc := mc', capLive := false }

theorem direct_tail_cap_normal_roundtrip
    (st : ControlState) (tdenv tramp entryDw owner : Nat)
    (hCapFalse : st.capLive = false) (hOwner : st.capOwner = owner) :
    let (st1, gf) := enterDirectTailCap st tdenv tramp entryDw owner
    exitDirectTailCap st1 st.denv gf = st := by
  cases st
  simp at hCapFalse hOwner
  subst hCapFalse hOwner
  simp [enterDirectTailCap, exitDirectTailCap]

-- Continuable exception unwind + restore round-trip on tail capability.
def continuableUnwindAndRestore (st : ControlState) (gf : McFrame) (newOwner : Nat) :
    ControlState × ControlState :=
  let duringOuter : ControlState :=
    { st with
      mc := st.mc.tail
      handlers := gf.savedHandlers
      capLive := false }
  let afterReturn : ControlState :=
    { st with
      capLive := true
      capOwner := newOwner }
  (duringOuter, afterReturn)

theorem continuable_cap_unwind_and_restore
    (st : ControlState) (tdenv tramp entryDw owner newOwner : Nat) :
    let (st1, gf) := enterDirectTailCap st tdenv tramp entryDw owner
    let (duringOuter, afterReturn) := continuableUnwindAndRestore st1 gf newOwner
    duringOuter.capLive = false ∧
    duringOuter.mc = st.mc ∧
    afterReturn.capLive = true ∧
    afterReturn.capOwner = newOwner ∧
    afterReturn.mc = gf :: st.mc := by
  simp [enterDirectTailCap, continuableUnwindAndRestore]

-- Transactional dynamic-wind escape: after-thunks run before guard teardown.
theorem transactional_dw_escape_sees_active
    (st : ControlState) (tdenv tramp entryDw owner : Nat) :
    let (st1, gf) := enterDirectTailCap st tdenv tramp entryDw owner
    let afterThunkSeesLive := st1.capLive
    let afterTeardown := exitDirectTailCap st1 st.denv gf
    afterThunkSeesLive = true ∧ afterTeardown.capLive = false ∧ afterTeardown.mc = st.mc := by
  simp [enterDirectTailCap, exitDirectTailCap]

-- 3. Inline 1st-Entry Lookup Exactness (`%find-entry-in-frame-fast`)

structure HandlerEntry where
  eff : Nat
  kind : Nat
  deriving Repr, DecidableEq

def findEntrySlow (eff : Nat) : List HandlerEntry → Option HandlerEntry
  | [] => none
  | e :: rest => if e.eff == eff then some e else findEntrySlow eff rest

def findEntryFast (eff : Nat) (entries : List HandlerEntry) : Option HandlerEntry :=
  match entries with
  | [] => none
  | e :: rest => if e.eff == eff then some e else findEntrySlow eff rest

theorem find_entry_fast_exact (eff : Nat) (entries : List HandlerEntry) :
    findEntryFast eff entries = findEntrySlow eff entries := by
  cases entries with
  | nil => rfl
  | cons e rest => rfl

-- 4. Empty-Prefix Bypass in `resume-multishot` / `%resume-checked-1!`

def rebasePrefix (f : McFrame → McFrame) (prefixFrames : List McFrame) : List McFrame :=
  prefixFrames.map f

def rebasePrefixFast (f : McFrame → McFrame) (prefixFrames : List McFrame) : List McFrame :=
  if prefixFrames.isEmpty then [] else rebasePrefix f prefixFrames

theorem empty_prefix_rebase_bypass_exact
    (f : McFrame → McFrame) (prefixFrames : List McFrame) :
    rebasePrefixFast f prefixFrames = rebasePrefix f prefixFrames := by
  cases prefixFrames with
  | nil => rfl
  | cons x xs => rfl

-- 5. Inline Unfrozen Generator `pframe` Reuse Safety

structure GenPframe where
  frozen : Bool
  escapeK : Nat
  deriving Repr, DecidableEq

def installGenPframe (pf : GenPframe) (newK : Nat) : GenPframe × Bool :=
  if !pf.frozen then
    ({ pf with escapeK := newK }, true)  -- reused in-place
  else
    ({ frozen := false, escapeK := newK }, false) -- fresh COW frame

theorem gen_install_pframe_never_mutates_frozen (pf : GenPframe) (newK : Nat) :
    pf.frozen = true →
    let (newPf, reused) := installGenPframe pf newK
    reused = false ∧ newPf.frozen = false ∧ newPf.escapeK = newK := by
  intro hFrozen
  simp [installGenPframe, hFrozen]

end EffectInlineMacrosDirectTailGuardCapFastProof
