-- SPDX-FileCopyrightText: 2026 Guangtao / Gambit/Gerbil Contributors
-- SPDX-License-Identifier: MIT

/-!
  Machine-checked Lean 4 refinement proofs for delimited dynamic-environment
  (`parameterize` / port) relativization, rebasing, and one-shot delta clearing.
-/

namespace DenvRelativizeAndRebaseRefinement

abbrev ParamKey := Nat
abbrev ParamVal := Nat
abbrev DEnv := ParamKey → ParamVal
abbrev DEnvDelta := ParamKey → Option ParamVal

/-- Compute minimal prompt-local delta from `promptEnv` to `capEnv`. -/
def relativize (promptEnv capEnv : DEnv) : DEnvDelta :=
  fun k => if capEnv k = promptEnv k then none else some (capEnv k)

/-- Apply `delta` on top of the invocation-site environment `callEnv`. -/
def rebase (callEnv : DEnv) (delta : DEnvDelta) : DEnv :=
  fun k => match delta k with
           | none   => callEnv k
           | some v => v

/-- Theorem 1: Parameters not rebound inside the delimiting prompt inherit the
    invocation-site dynamic environment (outer capture-time bindings never leak). -/
theorem rebase_excludes_outer_param (promptEnv capEnv callEnv : DEnv) (k : ParamKey)
    (hOuter : capEnv k = promptEnv k) :
    rebase callEnv (relativize promptEnv capEnv) k = callEnv k := by
  simp [rebase, relativize, hOuter]

/-- Theorem 2: Parameters rebound inside the delimiting prompt retain their
    captured value across replay in any invocation environment. -/
theorem rebase_preserves_inner_param (promptEnv capEnv callEnv : DEnv) (k : ParamKey)
    (hInner : capEnv k ≠ promptEnv k) :
    rebase callEnv (relativize promptEnv capEnv) k = capEnv k := by
  simp [rebase, relativize, hInner]

/-- Theorem 3: Zero-allocation fast path: when no parameter changed inside the
    prompt (`capEnv = promptEnv`), rebasing yields `callEnv` identically. -/
theorem rebase_idempotent_empty_delta (promptEnv callEnv : DEnv) :
    rebase callEnv (relativize promptEnv promptEnv) = callEnv := by
  funext k
  simp [rebase, relativize]

/-- Theorem 4: Multi-shot cross-extent independence: replaying the same
    relativized delta under two distinct outer environments `callEnv₁` and
    `callEnv₂` produces exact per-extent outer values with zero cross-talk. -/
theorem multishot_cross_extent_independence
    (promptEnv capEnv callEnv1 callEnv2 : DEnv) (kOuter kInner : ParamKey)
    (hOuter : capEnv kOuter = promptEnv kOuter)
    (hInner : capEnv kInner ≠ promptEnv kInner) :
    let d := relativize promptEnv capEnv
    rebase callEnv1 d kOuter = callEnv1 kOuter ∧
    rebase callEnv2 d kOuter = callEnv2 kOuter ∧
    rebase callEnv1 d kInner = capEnv kInner ∧
    rebase callEnv2 d kInner = capEnv kInner := by
  simp [rebase, relativize, hOuter, hInner]

inductive CellState where
  | live
  | consumed
  | promoted
  deriving DecidableEq, Repr

structure OneShotDenvCell where
  state     : CellState
  denvDelta : Option DEnvDelta

def consumeOrReplay (c : OneShotDenvCell) (callEnv : DEnv) :
    OneShotDenvCell × Option DEnv :=
  match c.state, c.denvDelta with
  | .live, some d     => ({ state := .consumed, denvDelta := none }, some (rebase callEnv d))
  | .promoted, some d => (c, some (rebase callEnv d))
  | _, _              => (c, none)

/-- Theorem 5: Consuming a live one-shot cell clears `denvDelta` to `none`
    (space safety) while returning the exact rebased environment. -/
theorem oneshot_consume_clears_delta (d : DEnvDelta) (callEnv : DEnv) :
    let res := consumeOrReplay { state := .live, denvDelta := some d } callEnv
    res.1.state = .consumed ∧
    res.1.denvDelta = none ∧
    res.2 = some (rebase callEnv d) := by
  simp [consumeOrReplay]

/-- Theorem 6: Replaying a promoted cell preserves `denvDelta` intact for
    subsequent multi-shot invocations. -/
theorem promoted_replay_preserves_delta (d : DEnvDelta) (callEnv : DEnv) :
    let res := consumeOrReplay { state := .promoted, denvDelta := some d } callEnv
    res.1.state = .promoted ∧
    res.1.denvDelta = some d ∧
    res.2 = some (rebase callEnv d) := by
  simp [consumeOrReplay]

end DenvRelativizeAndRebaseRefinement
