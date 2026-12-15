-- SPDX-FileCopyrightText: 2026 tao3k team and Contributors
-- SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later
--
-- Downstream Kontinuum Audit — Gerbil `:std/control` Parity
-- Formal Counterexample Witnesses & Fix Refinement Proofs:
--   1. Counterexample (`gerbil-smp/src/std/control/prompt.ss:263-301`):
--      CAS(LIVE -> CONSUMED) before barrier/prompt check burns live one-shots.
--   2. Counterexample (`gerbil-smp/src/std/control/effect.ss:218-225`):
--      Executing `'tail` handler `proc` without shifting `st.handlers` to outer
--      frames hijacks dynamic scope and self-recurses on same-effect delegation.
--   3. Fixed Parity Theorems: pre-CAS validation preserves LIVE; outer-scope
--      shift isolates tail handlers and refines Gambit .

namespace GerbilStdControlC51C52ParityRefinement

inductive OscState where
  | live
  | consumed
  | multishot
  deriving DecidableEq, Repr

/-- Buggy Gerbil `prompt.ss` `%wrap-one-shot`: runs CAS(live -> consumed) BEFORE
    checking `barrierBlocked` or `promptActive`. -/
def buggyGerbilWrapOneShot (st : OscState) (barrierBlocked promptActive : Bool) :
    OscState × Bool :=
  match st with
  | .consumed => (.consumed, false)
  | .multishot =>
    if barrierBlocked || !promptActive then (.multishot, false)
    else (.multishot, true)
  | .live =>
    -- Defect: transitions `.live -> .consumed` unconditionally before raw-k checks!
    if barrierBlocked || !promptActive then (.consumed, false)
    else (.consumed, true)

/-- Fixed Gerbil `prompt.ss`: validates `barrierBlocked` and `promptActive` BEFORE
atomic CAS(live -> consumed), matching Gambit .-/
def fixedGerbilOneShot (st : OscState) (barrierBlocked promptActive : Bool) :
    OscState × Bool :=
  match st with
  | .consumed => (.consumed, false)
  | .multishot =>
    if barrierBlocked || !promptActive then (.multishot, false)
    else (.multishot, true)
  | .live =>
    if barrierBlocked || !promptActive then (.live, false)
    else (.consumed, true)

/-- Theorem 1 (Counterexample): `buggyGerbilWrapOneShot` violates
    Theorem 4 — a barrier-blocked call against a live one-shot returns `jumped = false`
    yet permanently burns the cell to `.consumed`. -/
theorem gerbil_prompt_cas_before_barrier_counterexample :
    buggyGerbilWrapOneShot .live true true = (.consumed, false) ∧
    buggyGerbilWrapOneShot .live false false = (.consumed, false) := by
  decide

/-- Theorem 2 (Fix): `fixedGerbilOneShot` preserves `.live` on every rejected
    call (`barrierBlocked = true ∨ promptActive = false`), allowing subsequent valid
    invocation to succeed exactly once. -/
theorem gerbil_prompt_precheck_before_cas_preserves_live
    (barrierBlocked promptActive : Bool)
    (hReject : barrierBlocked = true ∨ promptActive = false) :
    let (st1, ok1) := fixedGerbilOneShot .live barrierBlocked promptActive
    let (st2, ok2) := fixedGerbilOneShot st1 false true
    ok1 = false ∧ st1 = .live ∧ ok2 = true ∧ st2 = .consumed := by
  cases hReject with
  | inl hb => simp [fixedGerbilOneShot, hb]
  | inr hp => simp [fixedGerbilOneShot, hp]

/-- Lookup first handler matching effect ID `eff` in stack `hs`. -/
def lookupHandler (eff : Nat) : List (Nat × Nat) → Option (Nat × List (Nat × Nat))
  | [] => none
  | (e, hid) :: rest =>
    if e == eff then some (hid, rest) else lookupHandler eff rest

/-- Buggy Gerbil `effect.ss` tail dispatch: invokes matched `proc` while keeping
    the full `hs` (including inner frames and the matched frame itself) active. -/
def buggyTailInnerLookup (hs : List (Nat × Nat)) (outerEff nestedEff : Nat) : Option Nat :=
  match lookupHandler outerEff hs with
  | none => none
  | some (_, _) =>
    -- Defect: nested `perform nestedEff` searches unshifted `hs`!
    (lookupHandler nestedEff hs).map Prod.fst

/-- Fixed Gerbil `effect.ss` tail dispatch: shifts `st.handlers` to `outer`
    (frames strictly outside the matched handler) while executing `proc`. -/
def fixedTailInnerLookup (hs : List (Nat × Nat)) (outerEff nestedEff : Nat) : Option Nat :=
  match lookupHandler outerEff hs with
  | none => none
  | some (_, outer) =>
    (lookupHandler nestedEff outer).map Prod.fst

/-- Theorem 3 (Counterexample): On `[(e2, innerE2), (e1, outerE1), (e2, outerE2)]`,
    `buggyTailInnerLookup` resolves nested `(perform e2)` inside `outerE1` to `innerE2`
    (dynamic scope hijacking), and same-effect delegation `(perform e1)` re-enters `outerE1`
    (infinite self-recursion). -/
theorem gerbil_effect_tail_without_shift_counterexample :
    let hs := [(2, 30), (1, 20), (2, 10)]
    let hsSame := [(1, 20), (1, 10)]
    buggyTailInnerLookup hs 1 2 = some 30 ∧
    buggyTailInnerLookup hsSame 1 1 = some 20 := by
  decide

/-- Theorem 4 (Fix): Shifting `st.handlers` to `outer` resolves nested `(perform e2)`
    inside `outerE1` strictly to `outerE2` (10) and same-effect delegation strictly to
the outer `e1` handler (10), matching Gambit .-/
theorem gerbil_effect_tail_shift_restores_isolation :
    let hs := [(2, 30), (1, 20), (2, 10)]
    let hsSame := [(1, 20), (1, 10)]
    fixedTailInnerLookup hs 1 2 = some 10 ∧
    fixedTailInnerLookup hsSame 1 1 = some 10 := by
  decide

/-- Theorem 5 (General Scope Isolation): For any distinct `e1 ≠ e2` and arbitrary
    outer tail `rest`, `fixedTailInnerLookup` on `[(e2, hInner), (e1, hOuter1), (e2, hOuter2)] ++ rest`
    always resolves `e2` to `hOuter2`, never `hInner`. -/
theorem gerbil_effect_tail_shift_general_isolation
    (e1 e2 hInner hOuter1 hOuter2 : Nat) (rest : List (Nat × Nat)) (hNe : e2 ≠ e1) :
    fixedTailInnerLookup ((e2, hInner) :: (e1, hOuter1) :: (e2, hOuter2) :: rest) e1 e2
      = some hOuter2 := by
  have hbeq : (e2 == e1) = false := by
    cases h : (e2 == e1)
    · rfl
    · exact absurd (eq_of_beq h) hNe
  simp [fixedTailInnerLookup, lookupHandler, hbeq]

end GerbilStdControlC51C52ParityRefinement
