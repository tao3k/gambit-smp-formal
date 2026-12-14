import PooQuintTraits

/-!
  Lean-Side Semantic Bridge for `LeanPoo.Quint` (`QntExpr` / `QntAction` Evaluator
  and Kernel-Checked Transition-Preservation Proofs).

  Bridges the emitted Quint Core AST (`QntSpec`) directly to our unbounded
  `GambitCommon` `Protocol` semantics without treating Quint specs as opaque
  strings:
  1. Defines a pure, deterministic Quint Core AST evaluator (`evalExpr`,
     `evalAction`, `evalInvariants`, `evalInit`) with simultaneous pre-state
     primed-assignment semantics.
  2. Proves universally for every `QntSpec` that every variable in
     `spec.frameVars act` is semantically unchanged across `evalAction`, and
     that every `OraclePreserving` mutant evaluates the exact same `invAll`
     oracle as its positive parent.
  3. Proves concrete action-by-action simulation theorems linking
     `lifecyclePositiveSpec` and `boundaryPositiveSpec` actions directly to
     `ownershipTransferProtocol`, `monotonicPublicationProtocol`, and
     `safepointLockProtocol`, plus kernel-checked red-team counterexample
     execution witnesses for `negOwnershipDoubleClaim` and
     `negSafepointUnderLeafLock`.
-/

namespace Gambit.Common.PooQuintEvalBridge

open LeanPoo.Quint
open Gambit.Common.OwnershipAndPublication
open Gambit.Common.SafepointAndContextBoundary
open Gambit.Common.PooQuintTraits

@[inline] private def v (name : String) : QntExpr := .var name

/-! ## 1. Minimal Core Quint AST Evaluator (~65 lines) -/

/-- Runtime values for scalar Quint Core expressions. -/
inductive QntVal where
  | int (n : Int)
  | bool (b : Bool)
  | str (s : String)
  deriving DecidableEq, Repr

/-- State valuation mapping declared state variable names to runtime values. -/
abbrev QntEnv := String → Option QntVal

/-- Update a single slot in a state valuation. -/
def QntEnv.set (env : QntEnv) (k : String) (val : QntVal) : QntEnv :=
  fun x => if x == k then some val else env x

def evalBinOp : QntBinOp → QntVal → QntVal → Option QntVal
  | .add, .int a, .int b => some (.int (a + b))
  | .sub, .int a, .int b => some (.int (a - b))
  | .mul, .int a, .int b => some (.int (a * b))
  | .div, .int a, .int b => if b == 0 then none else some (.int (a / b))
  | .mod, .int a, .int b => if b == 0 then none else some (.int (a % b))
  | .eq, a, b => some (.bool (decide (a = b)))
  | .ne, a, b => some (.bool (decide (a ≠ b)))
  | .lt, .int a, .int b => some (.bool (decide (a < b)))
  | .le, .int a, .int b => some (.bool (decide (a ≤ b)))
  | .gt, .int a, .int b => some (.bool (decide (a > b)))
  | .ge, .int a, .int b => some (.bool (decide (a ≥ b)))
  | .and, .bool a, .bool b => some (.bool (a && b))
  | .or, .bool a, .bool b => some (.bool (a || b))
  | .implies, .bool a, .bool b => some (.bool (!a || b))
  | _, _, _ => none

def evalUnOp : QntUnOp → QntVal → Option QntVal
  | .not, .bool b => some (.bool (!b))
  | .neg, .int n => some (.int (-n))
  | _, _ => none

def evalExpr (env : QntEnv) : QntExpr → Option QntVal
  | .var name => env name
  | .litInt n => some (.int n)
  | .litBool b => some (.bool b)
  | .litStr s => some (.str s)
  | .emptyList => none
  | .emptySet => none
  | .bin op lhs rhs =>
      match evalExpr env lhs, evalExpr env rhs with
      | some lv, some rv => evalBinOp op lv rv
      | _, _ => none
  | .un op arg =>
      match evalExpr env arg with
      | some val => evalUnOp op val
      | none => none
  | .ite cond thenBr elseBr =>
      match evalExpr env cond with
      | some (.bool true) => evalExpr env thenBr
      | some (.bool false) => evalExpr env elseBr
      | _ => none
  | .call _ _ => none
  | .method _ _ _ => none
  | _ => none

/-- All guards of an action hold in `env`. -/
def evalGuards (env : QntEnv) : List QntExpr → Bool
  | [] => true
  | g :: gs =>
      match evalExpr env g with
      | some (.bool true) => evalGuards env gs
      | _ => false

/-- Simultaneous primed-update evaluation: every RHS is evaluated in `pre`,
    matching Quint / TLA+ action semantics. -/
def applyUpdates (pre acc : QntEnv) : List (String × QntExpr) → Option QntEnv
  | [] => some acc
  | (k, rhs) :: rest =>
      match evalExpr pre rhs with
      | some val => applyUpdates pre (acc.set k val) rest
      | none => none

/-- Execute one Quint action if all its guards hold; every variable in
    `spec.frameVars act` automatically retains its `pre` value. -/
def evalAction (act : QntAction) (env : QntEnv) : Option QntEnv :=
  if evalGuards env act.guards then
    applyUpdates env env act.updates
  else
    none

/-- Evaluate all declared invariants (`invAll`) on a state valuation. -/
def evalInvariants (spec : QntSpec) (env : QntEnv) : Bool :=
  spec.invariants.all fun inv =>
    match evalExpr env inv.expr with
    | some (.bool true) => true
    | _ => false

/-- Build the initial state valuation from `spec.vars`. -/
def evalInit (spec : QntSpec) : Option QntEnv :=
  let emptyEnv : QntEnv := fun _ => none
  applyUpdates emptyEnv emptyEnv (spec.vars.map fun x => (x.name, x.init))

/-- Look up an action in `spec` by name. -/
def findAction? (spec : QntSpec) (name : String) : Option QntAction :=
  spec.actions.find? (fun a => a.name == name)

/-- Execute a named action of `spec`. -/
def evalNamedAction (spec : QntSpec) (name : String) (env : QntEnv) : Option QntEnv :=
  match findAction? spec name with
  | some act => evalAction act env
  | none => none

/-! ## 2. Universal Semantic Frame-Preservation & Oracle-Preservation Theorems -/

theorem applyUpdates_preserves_unmodified
    (pre acc : QntEnv) (updates : List (String × QntExpr)) (env' : QntEnv)
    (slot : String) (hv : slot ∉ updates.map Prod.fst)
    (hApply : applyUpdates pre acc updates = some env') :
    env' slot = acc slot := by
  induction updates generalizing acc with
  | nil =>
      simp only [applyUpdates, Option.some.injEq] at hApply
      subst hApply
      rfl
  | cons hd tl ih =>
      rcases hd with ⟨k, rhs⟩
      simp only [List.map_cons, List.mem_cons, not_or] at hv
      rcases hv with ⟨hNe, hNotTl⟩
      simp only [applyUpdates] at hApply
      cases hEval : evalExpr pre rhs with
      | none =>
          rw [hEval] at hApply
          cases hApply
      | some val =>
          rw [hEval] at hApply
          have hRec := ih (acc.set k val) hNotTl hApply
          rw [hRec]
          simp only [QntEnv.set]
          have hBeq : (slot == k) = false := beq_false_of_ne hNe
          rw [hBeq]
          rfl

/-- Universal frame-condition soundness: for ANY `QntSpec` and ANY action `act`,
    every automatically framed slot `slot ∈ spec.frameVars act` retains its exact
    pre-state value across `evalAction`. -/
theorem evalAction_preserves_frameVars
    (spec : QntSpec) (act : QntAction) (env env' : QntEnv)
    (slot : String) (hv : slot ∈ spec.frameVars act)
    (hStep : evalAction act env = some env') :
    env' slot = env slot := by
  have hNotUpdated : slot ∉ act.updatedVars := frameVars_disjoint_updates spec act slot hv
  unfold evalAction at hStep
  split at hStep
  · exact applyUpdates_preserves_unmodified env env act.updates env' slot hNotUpdated hStep
  · cases hStep

/-- Every `OraclePreserving` mutant evaluates the exact same `invAll` predicate
    as its positive parent on every state valuation. -/
theorem evalInvariants_eq_of_same_invariants
    (s1 s2 : QntSpec) (hInv : s2.invariants = s1.invariants) (env : QntEnv) :
    evalInvariants s2 env = evalInvariants s1 env := by
  simp only [evalInvariants, hInv]

/-! ## 3. Transition-Preservation Bridge (`QntSpec` AST ↔ Unbounded `Protocol`s) -/

/-- State embedding from `OwnershipTransferState` into `QntEnv` preserving any
    unrelated slots in `base`. -/
def embedOwnership (base : QntEnv) (s : OwnershipTransferState) : QntEnv :=
  let e1 := QntEnv.set base "claimable" (.bool s.claimable)
  let e2 := QntEnv.set e1 "payload_live" (.bool s.payloadLive)
  let e3 := QntEnv.set e2 "claim_count" (.int s.claimCount)
  QntEnv.set e3 "null_call" (.bool false)

/-- Encoding of `PublicationPhase` matching `monotonicPublicationLayer` (0/1/2). -/
def encodePubPhase : PublicationPhase → Int
  | .uninit => 0
  | .initializing => 1
  | .ready => 2

/-- State embedding from `PublicationState` into `QntEnv`. -/
def embedPublication (base : QntEnv) (s : PublicationState) : QntEnv :=
  let e1 := QntEnv.set base "pub_phase" (.int (encodePubPhase s.phase))
  let e2 := QntEnv.set e1 "active_init" (.int s.activeInit)
  QntEnv.set e2 "ever_published" (.bool s.everPublished)

/-- State embedding from `SafepointLockState` into `QntEnv`. -/
def embedSafepoint (base : QntEnv) (s : SafepointLockState) : QntEnv :=
  let e1 := QntEnv.set base "leaf_holders" (.int s.leafLockHolders)
  let e2 := QntEnv.set e1 "gc_active" (.bool s.gcSafepoint)
  QntEnv.set e2 "deadlock" (.bool false)

private def ownershipClaimAct : QntAction :=
  { name := "ownership_claim_step",
    guards := [v "claimable"],
    updates :=
      [ ("claimable", .bool false),
        ("payload_live", .bool false),
        ("claim_count", (v "claim_count").add (.int 1)),
        ("null_call", (v "null_call").or ((v "payload_live").not)) ] }

theorem lifecycle_findAction_ownership_claim :
    findAction? lifecyclePositiveSpec "ownership_claim_step" = some ownershipClaimAct :=
  rfl

/-- Semantic bridge for Trait 1: whenever `ownershipTransferProtocol` authorizes
    `.atomicClaim` from a valid `s` (so `s.payloadLive = true`), evaluating
    `ownership_claim_step` in `lifecyclePositiveSpec` succeeds and produces the
    exact encoded post-state of `ownershipTransferProtocol.transition`. -/
theorem ownership_claim_ast_simulates_protocol
    (base : QntEnv) (s s' : OwnershipTransferState)
    (hInv : ownershipTransferInv s)
    (hAuth : ownershipTransferProtocol.toEffectSystem.Authorized s .atomicClaim)
    (hTr : ownershipTransferProtocol.toEffectSystem.Transition s .atomicClaim s') :
    ∃ env',
      evalNamedAction lifecyclePositiveSpec "ownership_claim_step" (embedOwnership base s) = some env' ∧
      env' "claimable" = some (.bool s'.claimable) ∧
      env' "payload_live" = some (.bool s'.payloadLive) ∧
      env' "claim_count" = some (.int s'.claimCount) ∧
      env' "null_call" = some (.bool false) := by
  rcases hInv with ⟨_, _, hLive⟩
  dsimp only [Gambit.PooContracts.SmpProtocol.toEffectSystem, LeanPoo.Proof.Protocol.toEffectSystem,
    ownershipTransferProtocol] at hAuth hTr
  have hPL : s.payloadLive = true := hLive hAuth
  subst hTr
  have hEval :
      evalNamedAction lifecyclePositiveSpec "ownership_claim_step" (embedOwnership base s) =
        some (QntEnv.set (QntEnv.set (QntEnv.set (QntEnv.set (embedOwnership base s)
          "claimable" (.bool false))
          "payload_live" (.bool false))
          "claim_count" (.int ((s.claimCount : Int) + 1)))
          "null_call" (.bool false)) := by
    simp [evalNamedAction, lifecycle_findAction_ownership_claim,
      evalAction, ownershipClaimAct, evalGuards, evalExpr, v, QntExpr.add, QntExpr.int,
      QntExpr.bool, QntExpr.or, QntExpr.not, embedOwnership, QntEnv.set,
      hAuth, hPL, applyUpdates, evalBinOp, evalUnOp]
  refine ⟨_, hEval, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · simp only [QntEnv.set]
    change some (QntVal.int ((s.claimCount : Int) + 1)) =
      some (QntVal.int ((s.claimCount + 1 : Nat) : Int))
    congr 1
  · rfl

private def pubBeginAct : QntAction :=
  { name := "publication_begin_step",
    guards := [(v "pub_phase").eq (.int 0)],
    updates :=
      [ ("pub_phase", .int 1),
        ("active_init", (v "active_init").add (.int 1)) ] }

private def pubCommitAct : QntAction :=
  { name := "publication_commit_step",
    guards := [(v "pub_phase").eq (.int 1)],
    updates :=
      [ ("pub_phase", .int 2),
        ("active_init", QntExpr.ite ((v "active_init").gt (.int 0))
          ((v "active_init").sub (.int 1)) (.int 0)),
        ("ever_published", .bool true) ] }

private def pubRollbackAct : QntAction :=
  { name := "publication_rollback_step",
    guards := [(v "pub_phase").eq (.int 1)],
    updates :=
      [ ("pub_phase", .int 0),
        ("active_init", QntExpr.ite ((v "active_init").gt (.int 0))
          ((v "active_init").sub (.int 1)) (.int 0)) ] }

theorem lifecycle_findAction_pub_steps :
    findAction? lifecyclePositiveSpec "publication_begin_step" = some pubBeginAct ∧
    findAction? lifecyclePositiveSpec "publication_commit_step" = some pubCommitAct ∧
    findAction? lifecyclePositiveSpec "publication_rollback_step" = some pubRollbackAct :=
  ⟨rfl, rfl, rfl⟩

/-- Semantic bridge for Trait 2 (`beginInit`): evaluating `publication_begin_step`
    simulates `monotonicPublicationProtocol.transition s .beginInit s'`. -/
theorem publication_begin_ast_simulates_protocol
    (base : QntEnv) (s s' : PublicationState)
    (hInv : monotonicPublicationInv s)
    (hAuth : monotonicPublicationProtocol.toEffectSystem.Authorized s .beginInit)
    (hTr : monotonicPublicationProtocol.toEffectSystem.Transition s .beginInit s') :
    ∃ env',
      evalNamedAction lifecyclePositiveSpec "publication_begin_step" (embedPublication base s) = some env' ∧
      env' "pub_phase" = some (.int (encodePubPhase s'.phase)) ∧
      env' "active_init" = some (.int s'.activeInit) ∧
      env' "ever_published" = some (.bool s'.everPublished) := by
  rcases hInv with ⟨hLe, hBi, _, _⟩
  dsimp only [Gambit.PooContracts.SmpProtocol.toEffectSystem, LeanPoo.Proof.Protocol.toEffectSystem,
    monotonicPublicationProtocol] at hAuth hTr
  have hActiveZero : s.activeInit = 0 := by
    by_cases h1 : s.activeInit = 1
    · have hInit := hBi.mpr h1
      rw [hAuth] at hInit
      cases hInit
    · omega
  subst hTr
  have hEval :
      evalNamedAction lifecyclePositiveSpec "publication_begin_step" (embedPublication base s) =
        some (QntEnv.set (QntEnv.set (embedPublication base s)
          "pub_phase" (.int 1))
          "active_init" (.int 1)) := by
    simp [evalNamedAction, lifecycle_findAction_pub_steps.1,
      evalAction, pubBeginAct, evalGuards, evalExpr, v, QntExpr.eq, QntExpr.add, QntExpr.int,
      embedPublication, QntEnv.set, hAuth, hActiveZero, encodePubPhase, applyUpdates, evalBinOp]
  exact ⟨_, hEval, rfl, rfl, rfl⟩

/-- Semantic bridge for Trait 2 (`commitReady`): evaluating `publication_commit_step`
    simulates `monotonicPublicationProtocol.transition s .commitReady s'`. -/
theorem publication_commit_ast_simulates_protocol
    (base : QntEnv) (s s' : PublicationState)
    (hInv : monotonicPublicationInv s)
    (hAuth : monotonicPublicationProtocol.toEffectSystem.Authorized s .commitReady)
    (hTr : monotonicPublicationProtocol.toEffectSystem.Transition s .commitReady s') :
    ∃ env',
      evalNamedAction lifecyclePositiveSpec "publication_commit_step" (embedPublication base s) = some env' ∧
      env' "pub_phase" = some (.int (encodePubPhase s'.phase)) ∧
      env' "active_init" = some (.int s'.activeInit) ∧
      env' "ever_published" = some (.bool s'.everPublished) := by
  rcases hInv with ⟨_, hBi, _, _⟩
  dsimp only [Gambit.PooContracts.SmpProtocol.toEffectSystem, LeanPoo.Proof.Protocol.toEffectSystem,
    monotonicPublicationProtocol] at hAuth hTr
  have hActiveOne : s.activeInit = 1 := hBi.mp hAuth
  subst hTr
  have hEval :
      evalNamedAction lifecyclePositiveSpec "publication_commit_step" (embedPublication base s) =
        some (QntEnv.set (QntEnv.set (QntEnv.set (embedPublication base s)
          "pub_phase" (.int 2))
          "active_init" (.int 0))
          "ever_published" (.bool true)) := by
    simp [evalNamedAction, lifecycle_findAction_pub_steps.2.1,
      evalAction, pubCommitAct, evalGuards, evalExpr, v, QntExpr.eq, QntExpr.gt, QntExpr.sub,
      QntExpr.int, QntExpr.bool, embedPublication, QntEnv.set,
      hAuth, hActiveOne, encodePubPhase, applyUpdates, evalBinOp]
  exact ⟨_, hEval, rfl, rfl, rfl⟩

/-- Semantic bridge for Trait 2 (`rollbackFailedInit`): evaluating
    `publication_rollback_step` simulates `monotonicPublicationProtocol.transition`. -/
theorem publication_rollback_ast_simulates_protocol
    (base : QntEnv) (s s' : PublicationState)
    (hInv : monotonicPublicationInv s)
    (hAuth : monotonicPublicationProtocol.toEffectSystem.Authorized s .rollbackFailedInit)
    (hTr : monotonicPublicationProtocol.toEffectSystem.Transition s .rollbackFailedInit s') :
    ∃ env',
      evalNamedAction lifecyclePositiveSpec "publication_rollback_step" (embedPublication base s) = some env' ∧
      env' "pub_phase" = some (.int (encodePubPhase s'.phase)) ∧
      env' "active_init" = some (.int s'.activeInit) ∧
      env' "ever_published" = some (.bool s'.everPublished) := by
  rcases hInv with ⟨_, hBi, _, _⟩
  dsimp only [Gambit.PooContracts.SmpProtocol.toEffectSystem, LeanPoo.Proof.Protocol.toEffectSystem,
    monotonicPublicationProtocol] at hAuth hTr
  have hActiveOne : s.activeInit = 1 := hBi.mp hAuth
  subst hTr
  have hEval :
      evalNamedAction lifecyclePositiveSpec "publication_rollback_step" (embedPublication base s) =
        some (QntEnv.set (QntEnv.set (embedPublication base s)
          "pub_phase" (.int 0))
          "active_init" (.int 0)) := by
    simp [evalNamedAction, lifecycle_findAction_pub_steps.2.2,
      evalAction, pubRollbackAct, evalGuards, evalExpr, v, QntExpr.eq, QntExpr.gt, QntExpr.sub,
      QntExpr.int, embedPublication, QntEnv.set,
      hAuth, hActiveOne, encodePubPhase, applyUpdates, evalBinOp]
  exact ⟨_, hEval, rfl, rfl, rfl⟩

private def safepointEnterAct : QntAction :=
  { name := "gc_safepoint_enter",
    guards := [(v "gc_active").not, (v "leaf_holders").eq (.int 0)],
    updates :=
      [ ("gc_active", .bool true),
        ("deadlock", (v "deadlock").or ((v "leaf_holders").gt (.int 0))) ] }

theorem boundary_findAction_gc_safepoint_enter :
    findAction? boundaryPositiveSpec "gc_safepoint_enter" = some safepointEnterAct :=
  rfl

/-- Semantic bridge for Trait 4 (`enterSafepoint`): evaluating `gc_safepoint_enter`
    in `boundaryPositiveSpec` simulates `safepointLockProtocol.transition s .enterSafepoint s'`
    with zero deadlock. -/
theorem safepoint_enter_ast_simulates_protocol
    (base : QntEnv) (s s' : SafepointLockState)
    (hAuth : safepointLockProtocol.toEffectSystem.Authorized s .enterSafepoint)
    (hTr : safepointLockProtocol.toEffectSystem.Transition s .enterSafepoint s') :
    ∃ env',
      evalNamedAction boundaryPositiveSpec "gc_safepoint_enter" (embedSafepoint base s) = some env' ∧
      env' "gc_active" = some (.bool s'.gcSafepoint) ∧
      env' "leaf_holders" = some (.int s'.leafLockHolders) ∧
      env' "deadlock" = some (.bool false) := by
  dsimp only [Gambit.PooContracts.SmpProtocol.toEffectSystem, LeanPoo.Proof.Protocol.toEffectSystem,
    safepointLockProtocol] at hAuth hTr
  rcases hAuth with ⟨hGcFalse, hHoldersZero⟩
  subst hTr
  have hEval :
      evalNamedAction boundaryPositiveSpec "gc_safepoint_enter" (embedSafepoint base s) =
        some (QntEnv.set (QntEnv.set (embedSafepoint base s)
          "gc_active" (.bool true))
          "deadlock" (.bool false)) := by
    simp [evalNamedAction, boundary_findAction_gc_safepoint_enter,
      evalAction, safepointEnterAct, evalGuards, evalExpr, v, QntExpr.not, QntExpr.eq, QntExpr.gt,
      QntExpr.or, QntExpr.int, QntExpr.bool, embedSafepoint, QntEnv.set,
      hGcFalse, hHoldersZero, applyUpdates, evalBinOp, evalUnOp]
  exact ⟨_, hEval, rfl, by simp [QntEnv.set, embedSafepoint, hHoldersZero], rfl⟩

/-! ## 4. Kernel-Checked Initial-State & Red-Team Refutation Execution Witnesses -/

/-- Execute a concrete trace of named actions from `env` and evaluate `invAll`. -/
def runTraceFrom (spec : QntSpec) (env : QntEnv) : List String → Option Bool
  | [] => some (evalInvariants spec env)
  | actName :: rest =>
      match evalNamedAction spec actName env with
      | some env' => runTraceFrom spec env' rest
      | none => none

/-- Execute a concrete trace of named actions from `evalInit spec` and check `invAll`. -/
def runTraceInv (spec : QntSpec) (steps : List String) : Option Bool :=
  match evalInit spec with
  | some env0 => runTraceFrom spec env0 steps
  | none => none

/-- Both positive specs satisfy `invAll` at `init` under the Lean AST evaluator. -/
theorem positive_specs_init_inv_ok :
    runTraceInv lifecyclePositiveSpec [] = some true ∧
    runTraceInv boundaryPositiveSpec [] = some true :=
  ⟨rfl, rfl⟩

/-- Kernel-checked red-team witness: `negOwnershipDoubleClaim` breaks `invAll`
    in 2 `ownership_claim_step` transitions inside the Lean AST evaluator itself. -/
theorem neg_ownership_double_claim_refuted_in_lean :
    runTraceInv negOwnershipDoubleClaim
      ["ownership_claim_step", "ownership_claim_step"] = some false :=
  rfl

/-- Kernel-checked red-team witness: `negSafepointUnderLeafLock` breaks `invAll`
    in 2 transitions (`leaf_lock_acquire` followed by `gc_safepoint_enter`). -/
theorem neg_safepoint_under_leaf_lock_refuted_in_lean :
    runTraceInv negSafepointUnderLeafLock
      ["leaf_lock_acquire", "gc_safepoint_enter"] = some false :=
  rfl

end Gambit.Common.PooQuintEvalBridge
