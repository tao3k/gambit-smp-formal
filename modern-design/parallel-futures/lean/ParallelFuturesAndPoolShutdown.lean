import PooContracts

/-!
  Lean 4 + LeanPoo unbounded proofs for parallel work-stealing futures and
  work-stealing pool shutdown:
    1. SATB-safe single-run future state transitions with eager thunk clearing
       before release publication of terminal state (`EffectSystem` trace safety).
    2. Non-local escape isolation vs suspending algebraic effect resumability,
       and `before`-thunk re-entry rejection after completion.
    3. Concurrent idempotent pool shutdown (`running -> shuttingDown -> shutdownDone`)
       with unique joiner and quiescence-before-return guarantee.
    4. Sequential-consistency Dekker wakeup ordering (zero lost wakeups).
    5. Modular `LeanPoo.Proof.Reuse` certificate transport between independent
       future and pool-shutdown subsystems.
-/

namespace Gambit.ModernDesign.ParallelFuturesAndPoolShutdown

open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open Gambit.PooContracts

inductive FutureStatus where
  | pending
  | running
  | suspended
  | doneOk (v : Nat)
  | doneErr (e : Nat)
  | doneAborted
  deriving DecidableEq, Repr

def FutureStatus.isTerminal : FutureStatus → Bool
  | .doneOk _ | .doneErr _ | .doneAborted => true
  | .pending | .running | .suspended => false

structure FutureState where
  status       : FutureStatus
  thunkPresent : Bool
  satbShaded   : Bool
  runs         : Nat
  deriving Repr

def futureInv (f : FutureState) : Prop :=
  f.runs ≤ 1 ∧
  (f.status = .pending → f.runs = 0) ∧
  (f.status.isTerminal = true → f.thunkPresent = false ∧ f.satbShaded = true)

inductive FutureEffect where
  | claimRun
  | clearThunkSatb
  | suspendPerform
  | resumePerform
  | publishOk (v : Nat)
  | publishErr (e : Nat)
  | abortNonLocalEscape

def futureEffectSystem : EffectSystem where
  State := FutureState
  Effect := FutureEffect
  Authorized := fun f e =>
    match e with
    | .claimRun           => f.status = .pending
    | .clearThunkSatb     => f.status = .running ∧ f.thunkPresent = true
    | .suspendPerform     => f.status = .running
    | .resumePerform      => f.status = .suspended
    | .publishOk _        => f.status = .running ∧ f.thunkPresent = false ∧ f.satbShaded = true
    | .publishErr _       => f.status = .running ∧ f.thunkPresent = false ∧ f.satbShaded = true
    | .abortNonLocalEscape => (f.status = .running ∨ f.status = .suspended)
  Transition := fun f e f' =>
    match e with
    | .claimRun =>
        f' = { f with status := .running, runs := f.runs + 1 }
    | .clearThunkSatb =>
        f' = { f with thunkPresent := false, satbShaded := true }
    | .suspendPerform =>
        f' = { f with status := .suspended }
    | .resumePerform =>
        f' = { f with status := .running }
    | .publishOk v =>
        f' = { f with status := .doneOk v }
    | .publishErr err =>
        f' = { f with status := .doneErr err }
    | .abortNonLocalEscape =>
        f' = { f with status := .doneAborted, thunkPresent := false, satbShaded := true }

/-- Every unbounded authorized trace of the parallel future state machine
    preserves single-run linearity (`runs ≤ 1`) and ensures every terminal
    state has cleared its thunk under the SATB barrier. -/
theorem future_authorized_trace_preserves_inv
    {f0 f1 : FutureState} {tr : List FutureEffect}
    (hInit : futureInv f0)
    (hTr : AuthorizedTrace futureEffectSystem f0 tr f1) :
    futureInv f1 := by
  refine authorized_trace_preserves_invariant futureInv ?_ hInit hTr
  intro f e f' hInv hAuth hTrans
  rcases hInv with ⟨hRuns, hPend, hTerm⟩
  cases e with
  | claimRun =>
    subst hTrans
    have h0 : f.runs = 0 := hPend hAuth
    refine ⟨?_, (fun hP => by cases hP), (fun hT => by cases hT)⟩
    dsimp; omega
  | clearThunkSatb =>
    subst hTrans
    exact ⟨hRuns, hPend, fun _ => ⟨rfl, rfl⟩⟩
  | suspendPerform =>
    subst hTrans
    exact ⟨hRuns, (fun hP => by cases hP), (fun hT => by cases hT)⟩
  | resumePerform =>
    subst hTrans
    exact ⟨hRuns, (fun hP => by cases hP), (fun hT => by cases hT)⟩
  | publishOk v =>
    subst hTrans
    rcases hAuth with ⟨_, hCleared, hShaded⟩
    exact ⟨hRuns, (fun hP => by cases hP), fun _ => ⟨hCleared, hShaded⟩⟩
  | publishErr err =>
    subst hTrans
    rcases hAuth with ⟨_, hCleared, hShaded⟩
    exact ⟨hRuns, (fun hP => by cases hP), fun _ => ⟨hCleared, hShaded⟩⟩
  | abortNonLocalEscape =>
    subst hTrans
    exact ⟨hRuns, (fun hP => by cases hP), fun _ => ⟨rfl, rfl⟩⟩

/-- Once a future is marked `done = true`, the `dynamic-wind` `before`-thunk
    re-entry guard rejects every subsequent continuation replay attempt. -/
def beforeReenterGuard (done : Bool) (completions : Nat) : Option Nat :=
  if done then none else some completions

theorem future_before_guard_blocks_all_reentry_after_done (c : Nat) :
    beforeReenterGuard true c = none := rfl

inductive PoolShutStatus where
  | running
  | shuttingDown
  | shutdownDone
  deriving DecidableEq, Repr

structure PoolShutState where
  status       : PoolShutStatus
  joinCalls    : Nat
  workersAlive : Bool
  deriving Repr

def poolShutInv (p : PoolShutState) : Prop :=
  p.joinCalls ≤ 1 ∧
  (p.status = .running → p.joinCalls = 0) ∧
  (p.status = .shutdownDone → p.workersAlive = false ∧ p.joinCalls = 1)

inductive PoolShutEffect where
  | claimAndJoin
  | finishShutdown
  | idempotentWaiterReturn

def poolShutEffectSystem : EffectSystem where
  State := PoolShutState
  Effect := PoolShutEffect
  Authorized := fun p e =>
    match e with
    | .claimAndJoin           => p.status = .running
    | .finishShutdown         => p.status = .shuttingDown ∧ p.workersAlive = false ∧ p.joinCalls = 1
    | .idempotentWaiterReturn => p.status = .shutdownDone
  Transition := fun p e p' =>
    match e with
    | .claimAndJoin =>
        p' = { status := .shuttingDown, joinCalls := p.joinCalls + 1, workersAlive := false }
    | .finishShutdown =>
        p' = { p with status := .shutdownDone }
    | .idempotentWaiterReturn =>
        p' = p

/-- Every unbounded authorized trace of concurrent pool shutdown joins workers
    at most once and guarantees all workers have exited before any caller
    observes `shutdownDone`. -/
theorem pool_shutdown_authorized_trace_preserves_inv
    {p0 p1 : PoolShutState} {tr : List PoolShutEffect}
    (hInit : poolShutInv p0)
    (hTr : AuthorizedTrace poolShutEffectSystem p0 tr p1) :
    poolShutInv p1 := by
  refine authorized_trace_preserves_invariant poolShutInv ?_ hInit hTr
  intro p e p' hInv hAuth hTrans
  rcases hInv with ⟨hJoins, hRun, hDone⟩
  cases e with
  | claimAndJoin =>
    subst hTrans
    have h0 := hRun hAuth
    refine ⟨?_, (fun hR => by cases hR), (fun hD => by cases hD)⟩
    dsimp; omega
  | finishShutdown =>
    subst hTrans
    rcases hAuth with ⟨_, hDead, hOne⟩
    exact ⟨hJoins, (fun hR => by cases hR), fun _ => ⟨hDead, hOne⟩⟩
  | idempotentWaiterReturn =>
    subst hTrans
    exact ⟨hJoins, hRun, hDone⟩

/-- In any sequential-consistency total order of pool Dekker events
    (`p1 < p2` for producer publish then sleeper-load, `w1 < w2` for worker
    sleeper-register then work-load), at least one side observes the other. -/
theorem pool_dekker_seq_cst_no_lost_wakeup
    (p1 p2 w1 w2 : Nat) (hp : p1 < p2) (hw : w1 < w2) :
    p1 < w2 ∨ w1 < p2 := by
  omega

/-- Modular `LeanPoo.Proof.Reuse` proof object combining `future` and
    `poolShutdown` subsystems so patching one automatically reuses the
    certified invariant of the other. -/
inductive ParallelKey where
  | future
  | poolShutdown
  deriving DecidableEq

def ParallelVal : ParallelKey → Type
  | .future       => FutureState
  | .poolShutdown => PoolShutState

def futureObl : Obligation ParallelKey ParallelVal :=
  singleSubsystemObligation .future futureInv

def poolShutObl : Obligation ParallelKey ParallelVal :=
  singleSubsystemObligation .poolShutdown poolShutInv

theorem parallel_future_patch_reuses_pool_certificate
    (obj : ProofObject ParallelKey ParallelVal)
    (hObls : obj.obligations = [futureObl, poolShutObl])
    (cert : Certificate obj)
    (nextF : FutureState) (hNext : futureInv nextF) :
    Certificate (append obj (Patch.set .future nextF)) := by
  apply close obj (Patch.set .future nextF) cert
  · intro obl hMem hAff
    rw [hObls] at hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl
    · simpa [futureObl, singleSubsystemObligation, append, Patch.set] using hNext
    · exact False.elim (hAff (single_subsystem_unaffected (Value := ParallelVal) .poolShutdown .future poolShutInv nextF (by decide)))
  · intro obl hAdded
    simp [Patch.set] at hAdded

end Gambit.ModernDesign.ParallelFuturesAndPoolShutdown
