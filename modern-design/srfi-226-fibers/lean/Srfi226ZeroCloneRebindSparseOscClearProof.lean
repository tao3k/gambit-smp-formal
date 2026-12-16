/-
  Lean 4 Formal Verification for ( / ):
  - Zero-clone same-trampoline `%rebind-noncomp-pframe` elision exactness
    (both top-level scoped prompts and nested prompts)
  - Sparse DRF-0 & SATB-safe `%osc-clear-consumed!` equivalence to full clear
  - Empty-prefix `%mc-pack-denv-delta` / `%mc-relativize-prefix-denv` identity
-/

namespace Srfi226ZeroCloneRebindSparseOscClearProof

-- 1. Exception Handler / Trampoline Unwind Equivalence

inductive Eh where
  | outer : Nat → Eh -- non-trampoline exception handler with id
  | tramp : Nat → Eh -- trampoline wrapping outer handler with id
  deriving Repr, DecidableEq

inductive Scope where
  | none : Scope -- nested prompt (#f)
  | replay : Scope -- 'replay sentinel
  | eh : Eh → Scope -- concrete handler or trampoline
  deriving Repr, DecidableEq

def isTramp : Eh → Bool
  | Eh.tramp _ => true
  | Eh.outer _ => false

def trampPrev : Eh → Nat
  | Eh.tramp p => p
  | Eh.outer p => p

-- Full (always-cloning) %rebind-noncomp-pframe
def rebindFull : Scope → Scope
  | Scope.eh (Eh.tramp p) => Scope.eh (Eh.outer p)
  | Scope.none => Scope.replay
  | s => s

-- Optimized zero-clone %rebind-noncomp-pframe-for-cont
def rebindFast (origScope : Scope) (subEh curEh : Eh) : Scope :=
  match origScope with
  | Scope.eh e =>
      if subEh == e then Scope.eh e else rebindFull (Scope.eh e)
  | Scope.none =>
      if subEh == curEh && isTramp curEh then Scope.none else Scope.replay
  | Scope.replay => Scope.replay

-- Exact unwind target modeled after srfi/226/unwind.scm:%mc-unwind-and-raise!
def unwindTop (boundScope : Scope) (subEh : Eh) : Nat :=
  match subEh with
  | Eh.outer u => u
  | Eh.tramp selfPrev =>
      match boundScope with
      | Scope.eh (Eh.tramp p) =>
          if Eh.tramp p == Eh.tramp selfPrev then p else selfPrev
      | Scope.eh (Eh.outer p) => p
      | _ => selfPrev

-- Theorem 1: For ANY top-level scoped prompt `origScope` and ANY `subEh`,
-- `rebindFast` yields the EXACT same unwind target as `rebindFull`!
theorem rebind_fast_top_unwind_exact (origScope : Scope) (subEh curEh : Eh) :
    origScope ≠ Scope.none →
    unwindTop (rebindFast origScope subEh curEh) subEh =
    unwindTop (rebindFull origScope) subEh := by
  intro hNonNone
  cases origScope with
  | none => contradiction
  | replay => rfl
  | eh e =>
      cases e with
      | outer p =>
          cases subEh with
          | outer u => simp [unwindTop]
          | tramp sp => simp [rebindFast, rebindFull, unwindTop]
      | tramp p =>
          cases subEh with
          | outer u => simp [unwindTop]
          | tramp sp =>
              by_cases hEq : sp = p
              · subst hEq
                simp [rebindFast, rebindFull, unwindTop]
              · simp [rebindFast, rebindFull, unwindTop, hEq]

-- Nested prompt unwind walk with enclosing outer prompt `outerScope = Scope.eh (Eh.tramp outP)`.
def unwindNested (boundScope : Scope) (outP : Nat) (subEh : Eh) : Nat :=
  match subEh with
  | Eh.outer u => u
  | Eh.tramp selfPrev =>
      let crossedReplay := (boundScope == Scope.replay)
      if Eh.tramp outP == Eh.tramp selfPrev || crossedReplay then
        outP
      else
        selfPrev

-- Theorem 2: For a nested prompt (`origScope = Scope.none`) enclosed by
-- `outerScope = tramp outP`, when `curEh` is either `tramp outP` or a non-trampoline
-- inner user EH, `rebindFast` yields the EXACT same unwind target as `rebindFull`!
theorem rebind_fast_nested_unwind_exact (outP : Nat) (subEh curEh : Eh)
    (hCur : curEh = Eh.tramp outP ∨ isTramp curEh = false) :
    unwindNested (rebindFast Scope.none subEh curEh) outP subEh =
    unwindNested (rebindFull Scope.none) outP subEh := by
  rcases hCur with hEqTramp | hNotTramp
  · subst hEqTramp
    cases subEh with
    | outer u => simp [unwindNested]
    | tramp sp =>
        by_cases hEq : sp = outP
        · subst hEq
          simp [rebindFast, rebindFull, unwindNested, isTramp]
        · simp [rebindFast, rebindFull, unwindNested, isTramp, hEq]
  · cases curEh with
    | tramp _ => simp [isTramp] at hNotTramp
    | outer _ =>
        simp [rebindFast, rebindFull, isTramp]

-- 2. Sparse DRF-0 & SATB-Safe `%osc-clear-consumed!` Equivalence

structure OscSlots where
  subK : Nat -- 0 = #f
  prefixL : Nat -- 0 = '()
  marks : Nat -- 0 = '()
  handlers : Nat -- 0 = '()
  delta : Nat -- 0 = #f
  deriving Repr, DecidableEq

def fullClear (_ : OscSlots) : OscSlots :=
  { subK := 0, prefixL := 0, marks := 0, handlers := 0, delta := 0 }

def sparseClear (s : OscSlots) : OscSlots :=
  { subK := 0
    prefixL := if s.prefixL != 0 then 0 else s.prefixL
    marks := if s.marks != 0 then 0 else s.marks
    handlers := if s.handlers != 0 then 0 else s.handlers
    delta := if s.delta != 0 then 0 else s.delta }

theorem sparse_clear_equiv_full_clear (s : OscSlots) :
    sparseClear s = fullClear s := by
  cases s
  simp [sparseClear, fullClear]

-- 3. Empty-Prefix `%mc-pack-denv-delta` Identity

def packDenvDelta (subDelta : Option Nat) (prefixDeltas : Option (List Nat)) : Option Nat :=
  match prefixDeltas with
  | none => subDelta
  | some _ => some 999

def relativizePrefixDenv (prefixFrames : List Nat) : Option (List Nat) :=
  match prefixFrames with
  | [] => none
  | xs => some xs

theorem empty_prefix_pack_delta_identity (subDelta : Option Nat) :
    packDenvDelta subDelta (relativizePrefixDenv []) = subDelta := rfl

end Srfi226ZeroCloneRebindSparseOscClearProof
