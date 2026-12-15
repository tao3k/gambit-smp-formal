-- Bidirectional Gerbil-SMP <-> (gambit fiber)
-- Bridge Refinement Proof (Lean 4)

namespace GerbilFiberBridgeRefinement

inductive Outcome where
  | pending
  | ok
  | err
  | aborted
  deriving DecidableEq, Repr

structure BridgeState where
  taskState        : Outcome
  compState        : Outcome
  gerbilWaiters    : Nat
  bridgeDeliveries : Nat
  srcCompState     : Outcome
  promState        : Outcome
  fiberWaiters     : Nat
  promDeliveries   : Nat
  carrierStalled   : Bool
  nurseryCancelled : Bool
  taskCancelToken  : Bool
  deriving Repr

def bridgeInv (s : BridgeState) : Prop :=
  s.bridgeDeliveries ≤ 1 ∧
  (s.compState = .pending ↔ s.bridgeDeliveries = 0) ∧
  (s.compState ≠ .pending → s.gerbilWaiters = 0 ∧ s.compState = s.taskState) ∧
  s.promDeliveries ≤ 1 ∧
  (s.promState = .pending ↔ s.promDeliveries = 0) ∧
  (s.promState ≠ .pending → s.fiberWaiters = 0 ∧ s.promState = s.srcCompState) ∧
  s.carrierStalled = false ∧
  (s.nurseryCancelled = true → s.taskCancelToken = true ∧ s.taskState ≠ .pending)

def initState : BridgeState :=
  { taskState := .pending
    compState := .pending
    gerbilWaiters := 0
    bridgeDeliveries := 0
    srcCompState := .pending
    promState := .pending
    fiberWaiters := 0
    promDeliveries := 0
    carrierStalled := false
    nurseryCancelled := false
    taskCancelToken := false }

def bridgeTaskToComp (s : BridgeState) : BridgeState :=
  if s.taskState ≠ .pending ∧ s.compState = .pending then
    { s with
      compState := s.taskState
      gerbilWaiters := 0
      bridgeDeliveries := s.bridgeDeliveries + 1 }
  else s

def nurseryCancel (s : BridgeState) : BridgeState :=
  if s.taskState = .pending ∧ s.compState = .pending then
    { s with
      nurseryCancelled := true
      taskCancelToken := true
      taskState := .aborted
      compState := .aborted
      gerbilWaiters := 0
      bridgeDeliveries := s.bridgeDeliveries + 1 }
  else if s.taskState = .pending then
    { s with
      nurseryCancelled := true
      taskCancelToken := true
      taskState := .aborted }
  else
    { s with
      nurseryCancelled := true
      taskCancelToken := true }

def offloadDeliver (s : BridgeState) : BridgeState :=
  if s.srcCompState ≠ .pending ∧ s.promState = .pending then
    { s with
      promState := s.srcCompState
      fiberWaiters := 0
      promDeliveries := s.promDeliveries + 1 }
  else s

theorem init_satisfies_inv : bridgeInv initState := by
  simp [bridgeInv, initState]

theorem bridge_task_to_comp_preserves_inv (s : BridgeState) (h : bridgeInv s) :
    bridgeInv (bridgeTaskToComp s) := by
  by_cases hcond : s.taskState ≠ .pending ∧ s.compState = .pending
  · rcases hcond with ⟨ht, hc⟩
    rcases h with ⟨_, hiff, _, hpd, hpiff, hprom, hstall, hcan⟩
    have hd0 : s.bridgeDeliveries = 0 := hiff.mp hc
    have hstep : bridgeTaskToComp s =
        { s with compState := s.taskState, gerbilWaiters := 0,
                 bridgeDeliveries := s.bridgeDeliveries + 1 } := by
      simp [bridgeTaskToComp, ht, hc]
    rw [hstep]
    refine ⟨?_, ?_, ?_, hpd, hpiff, hprom, hstall, hcan⟩
    · dsimp; omega
    · simp [ht, hd0]
    · intro _; exact ⟨rfl, rfl⟩
  · simp [bridgeTaskToComp, hcond, h]

theorem nursery_cancel_aborts_pending_and_drains_waiters (s : BridgeState) (h : bridgeInv s)
    (ht : s.taskState = .pending) (hc : s.compState = .pending) :
    let s' := nurseryCancel s
    bridgeInv s' ∧ s'.taskState = .aborted ∧ s'.compState = .aborted ∧
    s'.gerbilWaiters = 0 ∧ s'.taskCancelToken = true := by
  rcases h with ⟨_, hiff, _, hpd, hpiff, hprom, hstall, _⟩
  have hd0 : s.bridgeDeliveries = 0 := hiff.mp hc
  have hstep : nurseryCancel s =
      { s with nurseryCancelled := true, taskCancelToken := true,
               taskState := .aborted, compState := .aborted,
               gerbilWaiters := 0, bridgeDeliveries := s.bridgeDeliveries + 1 } := by
    simp [nurseryCancel, ht, hc]
  dsimp only
  rw [hstep]
  refine ⟨⟨?_, ?_, ?_, hpd, hpiff, hprom, hstall, ?_⟩, rfl, rfl, rfl, rfl⟩
  · dsimp; omega
  · simp [hd0]
  · intro _; exact ⟨rfl, rfl⟩
  · intro _; exact ⟨rfl, by simp⟩

theorem nursery_cancel_preserves_completed_task (s : BridgeState) (h : bridgeInv s)
    (ht : s.taskState ≠ .pending) :
    let s' := nurseryCancel s
    bridgeInv s' ∧ s'.taskState = s.taskState := by
  rcases h with ⟨hd, hiff, hcomp, hpd, hpiff, hprom, hstall, _⟩
  have hstep : nurseryCancel s =
      { s with nurseryCancelled := true, taskCancelToken := true } := by
    simp [nurseryCancel, ht]
  dsimp only
  rw [hstep]
  exact ⟨⟨hd, hiff, hcomp, hpd, hpiff, hprom, hstall, fun _ => ⟨rfl, ht⟩⟩, rfl⟩

theorem offload_deliver_zero_carrier_stall (s : BridgeState) (h : bridgeInv s)
    (hs : s.srcCompState ≠ .pending) (hp : s.promState = .pending) :
    let s' := offloadDeliver s
    bridgeInv s' ∧ s'.promState = s.srcCompState ∧ s'.fiberWaiters = 0 ∧
    s'.carrierStalled = false := by
  rcases h with ⟨hd, hiff, hcomp, _, hpiff, _, hstall, hcan⟩
  have hpd0 : s.promDeliveries = 0 := hpiff.mp hp
  have hstep : offloadDeliver s =
      { s with promState := s.srcCompState, fiberWaiters := 0,
               promDeliveries := s.promDeliveries + 1 } := by
    simp [offloadDeliver, hs, hp]
  dsimp only
  rw [hstep]
  refine ⟨⟨hd, hiff, hcomp, ?_, ?_, ?_, hstall, hcan⟩, rfl, rfl, hstall⟩
  · dsimp; omega
  · simp [hs, hpd0]
  · intro _; exact ⟨rfl, rfl⟩

end GerbilFiberBridgeRefinement
