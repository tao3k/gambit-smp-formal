import PooQuintTraits

/-!
  POO-Managed Official Gambit Fork/Reap/Promise/Will/Exit Specification.

  Provides `fork_reap_promise_will_exit_interleaving`: fork child lock-free interrupt
  reset, bounded-space promise absorption, registered/orphan SIGCHLD sweep, emulated-sync
  signal handler contract, atomic will claim, and 3-state exit cleanup (6 zero-`sed`
  POO mutants).
-/

namespace Gambit.Common.PooQuintOfficialForkLifecycle

open LeanPoo.Prototype
open LeanPoo.Object
open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open LeanPoo.Quint
open Gambit.Common.OwnershipAndPublication
open Gambit.Common.PooQuintTraits

@[inline] private def v (name : String) : QntExpr := .var name

def forkHeartbeatLockFreeLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_no_fork_hb_deadlock",
            expr := (v "fork_deadlock_bug").not } ],
      QntSpec.addActions
        [ { name := "peer_lock_hb",
            guards := [(v "hb_mut_held_by_peer").not],
            updates := [("hb_mut_held_by_peer", .bool true)] },
          { name := "fork_child_reset_interrupts",
            guards := [(v "fork_child_done").not],
            updates :=
              [ ("fork_deadlock_bug", v "fork_deadlock_bug"),
                ("fork_child_done", .bool true) ] } ],
      QntSpec.addVars
        [ { name := "hb_mut_held_by_peer", ty := .bool, init := .bool false },
          { name := "fork_child_done", ty := .bool, init := .bool false },
          { name := "fork_deadlock_bug", ty := .bool, init := .bool false } ] ]

def promiseBoundedAbsorptionLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_promise_bounded_chain",
            expr := ((v "mid_chain_depth").le (.int 1)).and
              ((v "competing_child_corrupted").not) } ],
      QntSpec.addActions
        [ { name := "promise_advance_step",
            guards := [(v "promise_step_cnt").lt (.int 3)],
            updates :=
              [ ("promise_step_cnt", (v "promise_step_cnt").add (.int 1)),
                ("mid_chain_depth", .int 1) ] } ],
      QntSpec.addVars
        [ { name := "mid_chain_depth", ty := .int, init := .int 0 },
          { name := "promise_step_cnt", ty := .int, init := .int 0 },
          { name := "competing_child_corrupted", ty := .bool, init := .bool false } ] ]

def sigchldSweepAndOrphanLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_sigchld_reaps_all",
            expr := (v "sweep_done").implies
              ((v "reg_child_reaped").and (v "orphan_reaped")) } ],
      QntSpec.addActions
        [ { name := "children_exit_and_orphan_add",
            guards := [(v "reg_child_exited").not],
            updates :=
              [ ("reg_child_exited", .bool true),
                ("orphan_exited", .bool true),
                ("orphan_in_list", .bool true),
                ("sigchld_flag", .bool true) ] },
          { name := "run_sigchld_sweep",
            guards := [v "sigchld_flag", (v "sweep_done").not],
            updates :=
              [ ("sigchld_flag", .bool false),
                ("reg_child_reaped",
                  QntExpr.ite (v "reg_child_exited") (.bool true) (v "reg_child_reaped")),
                ("orphan_reaped",
                  QntExpr.ite ((v "orphan_in_list").and (v "orphan_exited"))
                    (.bool true) (v "orphan_reaped")),
                ("sweep_done", .bool true) ] } ],
      QntSpec.addVars
        [ { name := "reg_child_exited", ty := .bool, init := .bool false },
          { name := "reg_child_reaped", ty := .bool, init := .bool false },
          { name := "orphan_exited", ty := .bool, init := .bool false },
          { name := "orphan_in_list", ty := .bool, init := .bool false },
          { name := "orphan_reaped", ty := .bool, init := .bool false },
          { name := "sigchld_flag", ty := .bool, init := .bool false },
          { name := "sweep_done", ty := .bool, init := .bool false } ] ]

def emulatedSyncSignalLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_emul_signal_safe",
            expr := ((v "sig_deadlock_bug").not).and ((v "prod_lost_wakeup_bug").not) } ],
      QntSpec.addActions
        [ { name := "interrupted_holds_emul_mut",
            guards := [(v "emul_mutex_held_by_interrupted").not],
            updates := [("emul_mutex_held_by_interrupted", .bool true)] },
          { name := "signal_and_producer_interrupt",
            guards := [],
            updates :=
              [ ("sig_deadlock_bug", v "sig_deadlock_bug"),
                ("prod_lost_wakeup_bug", v "prod_lost_wakeup_bug") ] } ],
      QntSpec.addVars
        [ { name := "emul_mutex_held_by_interrupted", ty := .bool, init := .bool false },
          { name := "sig_deadlock_bug", ty := .bool, init := .bool false },
          { name := "prod_lost_wakeup_bug", ty := .bool, init := .bool false } ] ]

def willAtomicClaimLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_will_atomic_ownership",
            expr :=
              let claims := QntExpr.ite ((v "will_claim_winner").eq (.int 0)) (.int 0) (.int 1)
              ((claims.le (.int 1)).and
                (((v "will_action_live").implies
                  ((claims.eq (.int 0)).and (v "will_testator_live"))).and
                  ((v "will_plain_race_bug").not))) } ],
      QntSpec.addActions
        [ { name := "will_concurrent_claim",
            guards := [v "will_action_live"],
            updates :=
              [ ("will_action_live", .bool false),
                ("will_testator_live", .bool false),
                ("will_claim_winner", .int 1),
                ("will_plain_race_bug", v "will_plain_race_bug") ] } ],
      QntSpec.addVars
        [ { name := "will_action_live", ty := .bool, init := .bool true },
          { name := "will_testator_live", ty := .bool, init := .bool true },
          { name := "will_claim_winner", ty := .int, init := .int 0 },
          { name := "will_plain_race_bug", ty := .bool, init := .bool false } ] ]

def threeStateExitCleanupLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_exit_monotonic_and_no_early",
            expr :=
              let inProg := QntExpr.ite ((v "exit_state").eq (.int 1)) (.int 1) (.int 0)
              ((((v "exit_state").ge (.int 0)).and
                (((v "exit_state").le (.int 2)).and
                  ((inProg.le (.int 1)).and
                    ((((v "exit_state").eq (.int 2)).implies (v "exit_jobs_done")).and
                      (((v "t2_exited_early_bug").not).and
                        ((v "t1_recursive_deadlock_bug").not)))))) ) } ],
      QntSpec.addActions
        [ { name := "exit_t1_start",
            guards := [(v "exit_state").eq (.int 0)],
            updates :=
              [ ("exit_state", .int 1),
                ("exit_jobs_done", .bool false) ] },
          { name := "exit_t2_competing",
            guards := [(v "exit_state").eq (.int 1)],
            updates :=
              [ ("t2_exited_early_bug", v "t2_exited_early_bug") ] },
          { name := "exit_t1_finish",
            guards := [(v "exit_state").eq (.int 1)],
            updates :=
              [ ("exit_jobs_done", .bool true),
                ("exit_state", .int 2) ] },
          { name := "stutter", guards := [], updates := [] } ],
      QntSpec.addVars
        [ { name := "exit_state", ty := .int, init := .int 0 },
          { name := "exit_jobs_done", ty := .bool, init := .bool false },
          { name := "t2_exited_early_bug", ty := .bool, init := .bool false },
          { name := "t1_recursive_deadlock_bug", ty := .bool, init := .bool false } ] ]

structure ForkReapPromiseWillExitSuite where
  base : Unit := ()

instance : C4Dispatch ForkReapPromiseWillExitSuite where
  precedence _ :=
    [ "ThreeStateExitCleanupLayer",
      "WillAtomicClaimLayer",
      "EmulatedSyncSignalLayer",
      "SigchldSweepAndOrphanLayer",
      "PromiseBoundedAbsorptionLayer",
      "ForkHeartbeatLockFreeLayer" ]

def forkReapPromiseWillExitPositiveSpec : QntSpec :=
  composeSpecByC4
    [ ("ForkHeartbeatLockFreeLayer", forkHeartbeatLockFreeLayer),
      ("PromiseBoundedAbsorptionLayer", promiseBoundedAbsorptionLayer),
      ("SigchldSweepAndOrphanLayer", sigchldSweepAndOrphanLayer),
      ("EmulatedSyncSignalLayer", emulatedSyncSignalLayer),
      ("WillAtomicClaimLayer", willAtomicClaimLayer),
      ("ThreeStateExitCleanupLayer", threeStateExitCleanupLayer) ]
    ({} : ForkReapPromiseWillExitSuite)
    (QntSpec.empty "fork_reap_promise_will_exit_interleaving")

def negForkChildLocksHb : QntSpec :=
  QntSpec.deriveMutant forkReapPromiseWillExitPositiveSpec "neg_fork_child_locks_hb"
    [ QntSpec.replaceActionUpdate "fork_child_reset_interrupts" "fork_deadlock_bug"
        ((v "fork_deadlock_bug").or (v "hb_mut_held_by_peer")) ]

def negPromiseUnboundedChain : QntSpec :=
  QntSpec.deriveMutant forkReapPromiseWillExitPositiveSpec "neg_promise_unbounded_chain"
    [ QntSpec.replaceActionUpdate "promise_advance_step" "mid_chain_depth"
        ((v "mid_chain_depth").add (.int 1)) ]

def negSigchldSkipsRegistered : QntSpec :=
  QntSpec.deriveMutant forkReapPromiseWillExitPositiveSpec "neg_sigchld_skips_registered"
    [ QntSpec.replaceActionUpdate "run_sigchld_sweep" "reg_child_reaped"
        (v "reg_child_reaped") ]

def negEmulSignalLocksOrUnfenced : QntSpec :=
  QntSpec.deriveMutant forkReapPromiseWillExitPositiveSpec "neg_emul_signal_locks_or_unfenced"
    [ QntSpec.replaceActionUpdate "signal_and_producer_interrupt" "sig_deadlock_bug"
        ((v "sig_deadlock_bug").or (v "emul_mutex_held_by_interrupted")),
      QntSpec.replaceActionUpdate "signal_and_producer_interrupt" "prod_lost_wakeup_bug"
        (.bool true) ]

def negWillPlainTestatorRace : QntSpec :=
  QntSpec.deriveMutant forkReapPromiseWillExitPositiveSpec "neg_will_plain_testator_race"
    [ QntSpec.replaceActionUpdate "will_concurrent_claim" "will_plain_race_bug"
        (.bool true) ]

def negExitSkipsCleanup : QntSpec :=
  QntSpec.deriveMutant forkReapPromiseWillExitPositiveSpec "neg_exit_skips_cleanup"
    [ QntSpec.replaceActionUpdate "exit_t2_competing" "t2_exited_early_bug"
        (.bool true) ]

theorem forkReapPromiseWillExit_mutants_preserve_oracle :
    (negForkChildLocksHb.vars = forkReapPromiseWillExitPositiveSpec.vars ∧
      negForkChildLocksHb.invariants = forkReapPromiseWillExitPositiveSpec.invariants) ∧
    (negPromiseUnboundedChain.vars = forkReapPromiseWillExitPositiveSpec.vars ∧
      negPromiseUnboundedChain.invariants = forkReapPromiseWillExitPositiveSpec.invariants) ∧
    (negSigchldSkipsRegistered.vars = forkReapPromiseWillExitPositiveSpec.vars ∧
      negSigchldSkipsRegistered.invariants = forkReapPromiseWillExitPositiveSpec.invariants) ∧
    (negEmulSignalLocksOrUnfenced.vars = forkReapPromiseWillExitPositiveSpec.vars ∧
      negEmulSignalLocksOrUnfenced.invariants = forkReapPromiseWillExitPositiveSpec.invariants) ∧
    (negWillPlainTestatorRace.vars = forkReapPromiseWillExitPositiveSpec.vars ∧
      negWillPlainTestatorRace.invariants = forkReapPromiseWillExitPositiveSpec.invariants) ∧
    (negExitSkipsCleanup.vars = forkReapPromiseWillExitPositiveSpec.vars ∧
      negExitSkipsCleanup.invariants = forkReapPromiseWillExitPositiveSpec.invariants) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_singleton] at hm; subst hm
    exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_singleton] at hm; subst hm
    exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_singleton] at hm; subst hm
    exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_singleton] at hm; subst hm
    exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_singleton] at hm; subst hm
    exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _

theorem forkReapPromiseWillExit_frame_disjoint_and_total :
    (∀ act ∈ forkReapPromiseWillExitPositiveSpec.actions, ∀ s ∈ forkReapPromiseWillExitPositiveSpec.frameVars act, s ∉ act.updatedVars) ∧
    (∀ act ∈ forkReapPromiseWillExitPositiveSpec.actions, ∀ s ∈ forkReapPromiseWillExitPositiveSpec.vars,
      s.name ∈ act.updatedVars ∨ s.name ∈ forkReapPromiseWillExitPositiveSpec.frameVars act) :=
  ⟨fun act _ s hv => frameVars_disjoint_updates forkReapPromiseWillExitPositiveSpec act s hv,
   fun act _ s hv => frameVars_cover_all_vars forkReapPromiseWillExitPositiveSpec act s hv⟩

def forkReapPromiseWillExitProjection :
    BoundedQuintProjection OwnershipTransferState OwnershipTransferEffect where
  protocol := ownershipTransferProtocol
  positiveSpec := forkReapPromiseWillExitPositiveSpec
  mutants :=
    [ negForkChildLocksHb,
      negPromiseUnboundedChain,
      negSigchldSkipsRegistered,
      negEmulSignalLocksOrUnfenced,
      negWillPlainTestatorRace,
      negExitSkipsCleanup ]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintOfficialForkLifecycle.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Official Gambit fork/reap/promise/will/exit SMP concurrency contracts\n" ++
    "// with 6 zero-sed POO mutants."

end Gambit.Common.PooQuintOfficialForkLifecycle
