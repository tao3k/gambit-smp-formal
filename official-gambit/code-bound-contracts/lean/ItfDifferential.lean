import Lean.Data.Json

/-!
  Generic Quint ITF (Informal Trace Format) ↔ Live Runtime Differential
  Conformance Engine (`LeanPoo`-ready).

  Parses Quint's standard `.itf.json` trace files (`#meta`, `vars`, `states`,
  including `{"#bigint": "..."}` integer objects) directly via `Lean.Data.Json`,
  and checks step-by-step agreement against real post-states observed from
  replaying those exact actions against a live compiled binary.
-/

namespace Gambit.Official.ItfDifferential

open Lean (Json FromJson fromJson?)

/-! ## 1. Normalized ITF Value & Trace AST -/

inductive ItfValue where
  | bool (b : Bool)
  | int (n : Int)
  | str (s : String)
  | other (repr : String)
  deriving DecidableEq, Repr

def ItfValue.ofJson (j : Json) : ItfValue :=
  match j with
  | .bool b => .bool b
  | .str s  => .str s
  | .num n  => .int n.mantissa
  | .obj _  =>
    match j.getObjValAs? String "#bigint" with
    | .ok s =>
      match s.toInt? with
      | some i => .int i
      | none   => .other s
    | .error _ => .other (j.compress)
  | vOther => .other (vOther.compress)

instance : FromJson ItfValue where
  fromJson? j := .ok (ItfValue.ofJson j)

structure ItfState where
  index : Nat
  bindings : List (String × ItfValue)
  deriving DecidableEq, Repr

def ItfState.lookup (st : ItfState) (varName : String) : Option ItfValue :=
  match st.bindings.find? (fun p => p.1 == varName) with
  | some (_, v) => some v
  | none        => none

instance : FromJson ItfState where
  fromJson? j := do
    match j with
    | .obj kvs =>
      let idx :=
        match j.getObjVal? "#meta" with
        | .ok metaObj => (metaObj.getObjValAs? Nat "index").toOption.getD 0
        | .error _    => 0
      let pairs := kvs.toList.filterMap fun (k, v) =>
        if k == "#meta" then none else some (k, ItfValue.ofJson v)
      pure { index := idx, bindings := pairs }
    | _ => .error "expected JSON object for ITF state"

structure ItfTrace where
  format : String
  source : String
  vars : List String
  states : List ItfState
  deriving DecidableEq, Repr

instance : FromJson ItfTrace where
  fromJson? j := do
    let metaObj ← j.getObjVal? "#meta"
    let format ← metaObj.getObjValAs? String "format"
    let source ← metaObj.getObjValAs? String "source"
    let vars ← j.getObjValAs? (List String) "vars"
    let states ← j.getObjValAs? (List ItfState) "states"
    pure { format, source, vars, states }

/-! ## 2. Live Runtime Replay Observation Schema -/

structure RuntimeStepObservation where
  stepIndex : Nat
  action : String
  observed : List (String × ItfValue)
  runtimeError : Bool := false
  deriving DecidableEq, Repr

def RuntimeStepObservation.lookup (obs : RuntimeStepObservation) (varName : String) : Option ItfValue :=
  match obs.observed.find? (fun p => p.1 == varName) with
  | some (_, v) => some v
  | none        => none

instance : FromJson RuntimeStepObservation where
  fromJson? j := do
    let stepIndex ← j.getObjValAs? Nat "stepIndex"
    let action ← j.getObjValAs? String "action"
    let obsObj ← j.getObjVal? "observed"
    let runtimeError := (j.getObjValAs? Bool "runtimeError").toOption.getD false
    match obsObj with
    | .obj kvs =>
      let pairs := kvs.toList.map fun (k, v) => (k, ItfValue.ofJson v)
      pure { stepIndex, action, observed := pairs, runtimeError }
    | _ => .error "expected JSON object for `observed`"

structure RuntimeReplayLog where
  domain : String
  binaryPath : String
  steps : List RuntimeStepObservation
  deriving DecidableEq, Repr

instance : FromJson RuntimeReplayLog where
  fromJson? j := do
    let domain ← j.getObjValAs? String "domain"
    let binaryPath ← j.getObjValAs? String "binaryPath"
    let steps ← j.getObjValAs? (List RuntimeStepObservation) "steps"
    pure { domain, binaryPath, steps }

/-! ## 3. Bidirectional Step-by-Step Differential Checker -/

/-- Compare one Quint ITF expected state against one live runtime step observation
    across every variable in `checkedVars`. -/
def checkStepAlignment (expected : ItfState) (actual : RuntimeStepObservation)
    (checkedVars : List String) : List String :=
  let errIssues :=
    if actual.runtimeError then
      [s!"step {actual.stepIndex} ({actual.action}): live runtime threw unexpected error"]
    else []
  let varIssues := checkedVars.filterMap fun v =>
    match expected.lookup v, actual.lookup v with
    | some ev, some av =>
      if ev == av then none
      else some s!"step {actual.stepIndex} ({actual.action}) var `{v}`: ITF={repr ev} != live={repr av}"
    | none, _ =>
      some s!"step {actual.stepIndex}: ITF trace missing expected var `{v}`"
    | some _, none =>
      some s!"step {actual.stepIndex} ({actual.action}): live runtime missing observed var `{v}`"
  errIssues ++ varIssues

/-- Compare a full Quint `.itf.json` trace against a live runtime replay log.
    Returns `[]` iff format is `"ITF"`, trace & observations are non-empty and
    equal length, every step succeeded without runtime error, and every checked
    variable matches at every step. -/
def compareItfAgainstRuntime (trace : ItfTrace) (log : RuntimeReplayLog)
    (checkedVars : List String) : List String :=
  if trace.format != "ITF" then
    [s!"invalid ITF format: {trace.format}"]
  else if trace.states.isEmpty then
    ["empty ITF trace (zero states)"]
  else if checkedVars.isEmpty then
    ["empty checkedVars (vacuous differential check)"]
  else if trace.states.length != log.steps.length then
    [s!"step count mismatch: ITF has {trace.states.length} states, live replay has {log.steps.length} steps"]
  else
    (trace.states.zip log.steps).flatMap fun (expSt, actSt) =>
      checkStepAlignment expSt actSt checkedVars

/-! ## 4. Kernel Soundness Theorems (Anti-Vacuity & Bidirectional Divergence Detection) -/

/-- Any live runtime step that reports `runtimeError = true` is GUARANTEED to be
    flagged by `checkStepAlignment` (catches injected/real implementation crashes). -/
theorem checkStepAlignment_catches_runtime_error
    (exp : ItfState) (act : RuntimeStepObservation) (vars : List String)
    (hErr : act.runtimeError = true) :
    checkStepAlignment exp act vars ≠ [] := by
  simp [checkStepAlignment, hErr]

/-- Any checked variable whose ITF value differs from the live binary's observed
    value is GUARANTEED to be flagged by `checkStepAlignment` (catches BOTH a
    buggy implementation AND a lying Quint model). -/
theorem checkStepAlignment_catches_var_divergence
    (exp : ItfState) (act : RuntimeStepObservation) (vars : List String)
    (v : String) (ev av : ItfValue)
    (hMem : v ∈ vars)
    (hExp : exp.lookup v = some ev)
    (hAct : act.lookup v = some av)
    (hNe : ev ≠ av) :
    checkStepAlignment exp act vars ≠ [] := by
  intro hNil
  unfold checkStepAlignment at hNil
  have hVarNil := (List.append_eq_nil_iff.mp hNil).2
  rw [List.filterMap_eq_nil_iff] at hVarNil
  have hNone := hVarNil v hMem
  have hBeqFalse : (ev == av) = false := by
    cases hEq : (ev == av)
    · rfl
    · exact absurd (eq_of_beq hEq) hNe
  simp [hExp, hAct, hBeqFalse] at hNone

/-- Empty ITF traces can NEVER pass differential conformance. -/
theorem compareItf_rejects_empty_trace (trace : ItfTrace) (log : RuntimeReplayLog)
    (vars : List String) (hEmpty : trace.states = []) :
    compareItfAgainstRuntime trace log vars ≠ [] := by
  unfold compareItfAgainstRuntime
  split
  · simp
  · simp [hEmpty]

/-- Vacuous differential checks with `checkedVars = []` are ALWAYS rejected. -/
theorem compareItf_rejects_vacuous_vars (trace : ItfTrace) (log : RuntimeReplayLog) :
    compareItfAgainstRuntime trace log [] ≠ [] := by
  unfold compareItfAgainstRuntime
  split
  · simp
  · split
    · simp
    · simp

end Gambit.Official.ItfDifferential
