/-
  Stage M49 (Phase C102): Machine-Checked Refinement & Safety Proofs for the
  Unified Waiter, 5-State Timed-Handoff & Mixed Queue Wake Kernel (`waiter.scm`).
-/

namespace FiberUnifiedWaiterKernel

-- ============================================================================
-- 1. 5-State Timed Waiter State Machine
-- ============================================================================

inductive Est where
  | arming     -- 0
  | parked     -- 1
  | woken      -- 2
  | earlyWoken -- 3
  | timedOut   -- 4
  deriving Repr, DecidableEq

inductive ClaimOutcome where
  | wakeFk
  | early
  | none
  deriving Repr, DecidableEq

inductive ParkOutcome where
  | parked
  | early
  | timedOut
  deriving Repr, DecidableEq

def claimStep (s : Est) : Est × ClaimOutcome :=
  match s with
  | Est.parked => (Est.woken, ClaimOutcome.wakeFk)
  | Est.arming => (Est.earlyWoken, ClaimOutcome.early)
  | other      => (other, ClaimOutcome.none)

def timeoutStep (s : Est) : Est × Bool :=
  match s with
  | Est.parked => (Est.timedOut, true)   -- wakes parked fk
  | Est.arming => (Est.timedOut, false)  -- waiter self-resumes on park
  | other      => (other, false)

def parkStep (s : Est) : Est × ParkOutcome :=
  match s with
  | Est.arming     => (Est.parked, ParkOutcome.parked)
  | Est.earlyWoken => (Est.earlyWoken, ParkOutcome.early)
  | Est.timedOut   => (Est.timedOut, ParkOutcome.timedOut)
  | other          => (other, ParkOutcome.parked)

def isTerminal (s : Est) : Bool :=
  match s with
  | Est.woken | Est.earlyWoken | Est.timedOut => true
  | _ => false

theorem terminal_blocks_claim (s : Est) (h : isTerminal s = true) :
    claimStep s = (s, ClaimOutcome.none) := by
  cases s <;> simp [isTerminal, claimStep] at h ⊢

theorem terminal_blocks_timeout (s : Est) (h : isTerminal s = true) :
    timeoutStep s = (s, false) := by
  cases s <;> simp [isTerminal, timeoutStep] at h ⊢

theorem early_claim_blocks_timeout_and_resumes_park :
    let (s1, out1) := claimStep Est.arming
    let (s2, wokeT) := timeoutStep s1
    let (s3, pout) := parkStep s2
    out1 = ClaimOutcome.early ∧ wokeT = false ∧ s3 = Est.earlyWoken ∧ pout = ParkOutcome.early := by
  decide

theorem early_timeout_blocks_claim_and_resumes_park :
    let (s1, wokeT) := timeoutStep Est.arming
    let (s2, cout) := claimStep s1
    let (s3, pout) := parkStep s2
    wokeT = false ∧ cout = ClaimOutcome.none ∧ s3 = Est.timedOut ∧ pout = ParkOutcome.timedOut := by
  decide

theorem park_then_claim_wakes_once_and_blocks_timeout :
    let (s1, pout) := parkStep Est.arming
    let (s2, cout) := claimStep s1
    let (s3, wokeT) := timeoutStep s2
    pout = ParkOutcome.parked ∧ cout = ClaimOutcome.wakeFk ∧ s3 = Est.woken ∧ wokeT = false := by
  decide

theorem park_then_timeout_wakes_once_and_blocks_claim :
    let (s1, pout) := parkStep Est.arming
    let (s2, wokeT) := timeoutStep s1
    let (s3, cout) := claimStep s2
    pout = ParkOutcome.parked ∧ wokeT = true ∧ s3 = Est.timedOut ∧ cout = ClaimOutcome.none := by
  decide

-- ============================================================================
-- 2. Mixed FIFO Wait-Queue Drain Conservation
-- ============================================================================

inductive WaitItem where
  | rawFk (id : Nat)
  | timed (s : Est) (id : Nat)
  | sel (id : Nat)
  deriving Repr, DecidableEq

structure DrainCounts where
  wokenFk  : Nat
  earlyCnt : Nat
  deadSkip : Nat
  wokenSel : Nat
  deriving Repr, DecidableEq

def drainMixed : List WaitItem → DrainCounts
  | [] => { wokenFk := 0, earlyCnt := 0, deadSkip := 0, wokenSel := 0 }
  | item :: rest =>
      let r := drainMixed rest
      match item with
      | WaitItem.rawFk _ =>
          { r with wokenFk := r.wokenFk + 1 }
      | WaitItem.timed s _ =>
          match (claimStep s).2 with
          | ClaimOutcome.wakeFk => { r with wokenFk := r.wokenFk + 1 }
          | ClaimOutcome.early  => { r with earlyCnt := r.earlyCnt + 1 }
          | ClaimOutcome.none   => { r with deadSkip := r.deadSkip + 1 }
      | WaitItem.sel _ =>
          { r with wokenSel := r.wokenSel + 1 }

theorem drain_mixed_exact_conservation (qs : List WaitItem) :
    let c := drainMixed qs
    c.wokenFk + c.earlyCnt + c.deadSkip + c.wokenSel = qs.length := by
  induction qs with
  | nil => simp [drainMixed]
  | cons x rest ih =>
      cases x with
      | rawFk id =>
          simp only [drainMixed, List.length_cons]
          omega
      | sel id =>
          simp only [drainMixed, List.length_cons]
          omega
      | timed s id =>
          cases s <;> simp only [drainMixed, claimStep, List.length_cons] <;> omega

end FiberUnifiedWaiterKernel
