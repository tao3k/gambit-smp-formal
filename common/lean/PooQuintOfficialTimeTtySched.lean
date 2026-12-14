import PooQuintTraits

/-!
  POO-Managed Official Gambit Runtime Specifications: OS Time/CWD, TTY Signals & Scheduler Stack Poll.

  Migrates three pure-scalar `official-gambit/quint/` interleaving specifications onto
  `LeanPoo.Quint` (`QntSpec.Mixin`, `composeSpecByC4`, `QntSpec.deriveMutant`, and
  `BoundedQuintProjection`) with zero hand-copied frame conditions and zero `sed` mutants:
  1. `os_time_and_cwd_interleaving`: atomic heartbeat mask refcount, mutex-serialized
     heartbeat interval updates, and `cwd_mut` process CWD serialization (3 POO mutants).
  2. `tty_mode_stack_and_signals_interleaving`: `mode_save_stack_mut` serialization and
     async-signal-safe `SIGWINCH` / `SIGCONT` monotonic epoch deferral (3 POO mutants).
  3. `scheduler_stack_poll_interleaving`: thread-resume stack-limit poll preventing
     break-frame overflow across msection headers (1 POO mutant).
-/

namespace Gambit.Common.PooQuintOfficialTimeTtySched

open LeanPoo.Prototype
open LeanPoo.Object
open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open LeanPoo.Quint
open Gambit.Common.OwnershipAndPublication
open Gambit.Common.SafepointAndContextBoundary
open Gambit.Common.PooQuintTraits

@[inline] private def v (name : String) : QntExpr := .var name

/-! ## 1. `os_time_and_cwd_interleaving` (2 POO Layers + 3 Zero-`sed` Mutants) -/

def heartbeatMaskAndIntervalLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_mask_safe",
            expr := ((v "fired_while_masked").not).and
              (((v "permanently_disabled").not).and
                ((v "mask_count").eq
                  ((QntExpr.ite (v "p1_masked") (.int 1) (.int 0)).add
                    (QntExpr.ite (v "p2_masked") (.int 1) (.int 0))))) },
          { name := "inv_hb_interval_consistent",
            expr := (((v "p1_hb_pc").eq (.int 0)).and ((v "p2_hb_pc").eq (.int 0))).implies
              ((v "kernel_interval").eq (v "cached_interval")) } ],
      QntSpec.addActions
        [ { name := "p1_mask_begin",
            guards := [(v "p1_masked").not],
            updates :=
              [ ("p1_masked", .bool true),
                ("mask_count", (v "mask_count").add (.int 1)),
                ("p1_saved_bool", v "bool_enabled"),
                ("bool_enabled", .bool false) ] },
          { name := "p2_mask_begin",
            guards := [(v "p2_masked").not],
            updates :=
              [ ("p2_masked", .bool true),
                ("mask_count", (v "mask_count").add (.int 1)),
                ("p2_saved_bool", v "bool_enabled"),
                ("bool_enabled", .bool false) ] },
          { name := "p1_mask_end",
            guards := [v "p1_masked"],
            updates :=
              [ ("p1_masked", .bool false),
                ("mask_count", (v "mask_count").sub (.int 1)),
                ("bool_enabled", v "p1_saved_bool") ] },
          { name := "p2_mask_end",
            guards := [v "p2_masked"],
            updates :=
              [ ("p2_masked", .bool false),
                ("mask_count", (v "mask_count").sub (.int 1)),
                ("bool_enabled", v "p2_saved_bool") ] },
          { name := "heartbeat_thread_tick",
            guards := [(v "mask_count").eq (.int 0)],
            updates :=
              [ ("fired_while_masked",
                  QntExpr.ite ((v "p1_masked").or (v "p2_masked"))
                    (.bool true) (v "fired_while_masked")) ] },
          { name := "p1_set_hb_step1",
            guards := [(v "p1_hb_pc").eq (.int 0), (v "hb_mut_owner").eq (.int 0)],
            updates :=
              [ ("hb_mut_owner", .int 1),
                ("kernel_interval", v "p1_hb_val"),
                ("p1_hb_pc", .int 1) ] },
          { name := "p1_set_hb_step2",
            guards := [(v "p1_hb_pc").eq (.int 1)],
            updates :=
              [ ("cached_interval", v "p1_hb_val"),
                ("p1_hb_pc", .int 0),
                ("hb_mut_owner", .int 0) ] },
          { name := "p2_set_hb_step1",
            guards := [(v "p2_hb_pc").eq (.int 0), (v "hb_mut_owner").eq (.int 0)],
            updates :=
              [ ("hb_mut_owner", .int 2),
                ("kernel_interval", v "p2_hb_val"),
                ("p2_hb_pc", .int 1) ] },
          { name := "p2_set_hb_step2",
            guards := [(v "p2_hb_pc").eq (.int 1)],
            updates :=
              [ ("cached_interval", v "p2_hb_val"),
                ("p2_hb_pc", .int 0),
                ("hb_mut_owner", .int 0) ] } ],
      QntSpec.addVars
        [ { name := "p1_masked", ty := .bool, init := .bool false },
          { name := "p2_masked", ty := .bool, init := .bool false },
          { name := "mask_count", ty := .int, init := .int 0 },
          { name := "bool_enabled", ty := .bool, init := .bool true },
          { name := "p1_saved_bool", ty := .bool, init := .bool true },
          { name := "p2_saved_bool", ty := .bool, init := .bool true },
          { name := "hb_mut_owner", ty := .int, init := .int 0 },
          { name := "kernel_interval", ty := .int, init := .int 1 },
          { name := "cached_interval", ty := .int, init := .int 1 },
          { name := "p1_hb_pc", ty := .int, init := .int 0 },
          { name := "p2_hb_pc", ty := .int, init := .int 0 },
          { name := "p1_hb_val", ty := .int, init := .int 1 },
          { name := "p2_hb_val", ty := .int, init := .int 2 },
          { name := "fired_while_masked", ty := .bool, init := .bool false },
          { name := "permanently_disabled", ty := .bool, init := .bool false } ] ]

def processCwdSerializationLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_cwd_consistent",
            expr := ((v "norm_wrong_result").not).and ((v "setcwd_clobbered").not) } ],
      QntSpec.addActions
        [ { name := "norm_acquire_and_save",
            guards := [(v "norm_pc").eq (.int 0), (v "cwd_mut_owner").eq (.int 0)],
            updates :=
              [ ("cwd_mut_owner", .int 1),
                ("norm_saved_cwd", v "proc_cwd"),
                ("norm_pc", .int 1) ] },
          { name := "norm_chdir_target",
            guards := [(v "norm_pc").eq (.int 1)],
            updates := [("proc_cwd", .int 1), ("norm_pc", .int 2)] },
          { name := "norm_getcwd_and_restore",
            guards := [(v "norm_pc").eq (.int 2)],
            updates :=
              [ ("norm_wrong_result",
                  QntExpr.ite ((v "proc_cwd").ne (.int 1)) (.bool true) (v "norm_wrong_result")),
                ("setcwd_clobbered",
                  QntExpr.ite ((v "setcwd_committed").and ((v "norm_saved_cwd").ne (.int 2)))
                    (.bool true) (v "setcwd_clobbered")),
                ("proc_cwd", v "norm_saved_cwd"),
                ("cwd_mut_owner", .int 0),
                ("norm_pc", .int 0) ] },
          { name := "set_cwd_to_dirB",
            guards := [(v "setcwd_committed").not, (v "cwd_mut_owner").eq (.int 0)],
            updates := [("proc_cwd", .int 2), ("setcwd_committed", .bool true)] } ],
      QntSpec.addVars
        [ { name := "cwd_mut_owner", ty := .int, init := .int 0 },
          { name := "proc_cwd", ty := .int, init := .int 0 },
          { name := "norm_pc", ty := .int, init := .int 0 },
          { name := "norm_saved_cwd", ty := .int, init := .int 0 },
          { name := "norm_wrong_result", ty := .bool, init := .bool false },
          { name := "setcwd_clobbered", ty := .bool, init := .bool false },
          { name := "setcwd_committed", ty := .bool, init := .bool false } ] ]

/-! ## 2. `tty_mode_stack_and_signals_interleaving` (3 POO Layers + 3 Zero-`sed` Mutants) -/

def ttyModeStackMutexLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_no_stack_corruption",
            expr := ((v "stack_corrupted").not).and ((v "active_reversers").le (.int 1)) } ],
      QntSpec.addActions
        [ { name := "c1_begin",
            guards := [(v "c1_phase").eq (.int 0), (v "stack_mut_owner").eq (.int 0)],
            updates :=
              [ ("stack_mut_owner", .int 1),
                ("active_reversers", (v "active_reversers").add (.int 1)),
                ("list_mid_reversal", .bool true),
                ("c1_phase", .int 1),
                ("stack_corrupted", (v "stack_corrupted").or ((v "active_reversers").gt (.int 0))) ] },
          { name := "c1_finish",
            guards := [(v "c1_phase").eq (.int 1)],
            updates :=
              [ ("stack_mut_owner", QntExpr.ite ((v "stack_mut_owner").eq (.int 1)) (.int 0) (v "stack_mut_owner")),
                ("active_reversers", (v "active_reversers").sub (.int 1)),
                ("list_mid_reversal", ((v "active_reversers").sub (.int 1)).gt (.int 0)),
                ("c1_phase", .int 0) ] },
          { name := "c2_begin",
            guards := [(v "c2_phase").eq (.int 0), (v "stack_mut_owner").eq (.int 0)],
            updates :=
              [ ("stack_mut_owner", .int 2),
                ("active_reversers", (v "active_reversers").add (.int 1)),
                ("list_mid_reversal", .bool true),
                ("c2_phase", .int 1),
                ("stack_corrupted", (v "stack_corrupted").or ((v "active_reversers").gt (.int 0))) ] },
          { name := "c2_finish",
            guards := [(v "c2_phase").eq (.int 1)],
            updates :=
              [ ("stack_mut_owner", QntExpr.ite ((v "stack_mut_owner").eq (.int 2)) (.int 0) (v "stack_mut_owner")),
                ("active_reversers", (v "active_reversers").sub (.int 1)),
                ("list_mid_reversal", ((v "active_reversers").sub (.int 1)).gt (.int 0)),
                ("c2_phase", .int 0) ] } ],
      QntSpec.addVars
        [ { name := "stack_mut_owner", ty := .int, init := .int 0 },
          { name := "active_reversers", ty := .int, init := .int 0 },
          { name := "list_mid_reversal", ty := .bool, init := .bool false },
          { name := "c1_phase", ty := .int, init := .int 0 },
          { name := "c2_phase", ty := .int, init := .int 0 },
          { name := "stack_corrupted", ty := .bool, init := .bool false } ] ]

def sigwinchEpochLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_sigwinch_signal_safe",
            expr := ((v "signal_handler_uaf_or_cycle").not).and
              (((v "dev_last_winch_epoch").le (v "sigwinch_epoch")).and ((v "lost_winch_after_idle").not)) } ],
      QntSpec.addActions
        [ { name := "sigwinch_arrive",
            guards := [(v "sigwinch_epoch").lt (.int 3)],
            updates := [("sigwinch_epoch", (v "sigwinch_epoch").add (.int 1))] },
          { name := "winch_update_begin",
            guards := [(v "dev_updating_size").not, (v "sigwinch_epoch").ne (v "dev_last_winch_epoch")],
            updates := [("dev_winch_snap", v "sigwinch_epoch"), ("dev_updating_size", .bool true)] },
          { name := "winch_update_commit",
            guards := [v "dev_updating_size"],
            updates :=
              [ ("dev_last_winch_epoch", v "dev_winch_snap"),
                ("dev_updating_size", .bool false) ] } ],
      QntSpec.addVars
        [ { name := "sigwinch_epoch", ty := .int, init := .int 0 },
          { name := "dev_last_winch_epoch", ty := .int, init := .int 0 },
          { name := "dev_winch_snap", ty := .int, init := .int 0 },
          { name := "dev_updating_size", ty := .bool, init := .bool false },
          { name := "signal_handler_uaf_or_cycle", ty := .bool, init := .bool false },
          { name := "lost_winch_after_idle", ty := .bool, init := .bool false } ] ]

def sigcontDeferredEpochLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_sigcont_signal_safe",
            expr := ((v "signal_self_deadlock").not).and
              (((v "last_sigcont_epoch").le (v "sigcont_epoch")).and ((v "lost_cont_after_idle").not)) } ],
      QntSpec.addActions
        [ { name := "sigcont_arrive",
            guards := [(v "sigcont_epoch").lt (.int 3)],
            updates := [("sigcont_epoch", (v "sigcont_epoch").add (.int 1))] },
          { name := "sigcont_flush_begin",
            guards :=
              [ (v "flushing_cont").not,
                (v "sigcont_epoch").ne (v "last_sigcont_epoch"),
                (v "stack_mut_owner").eq (.int 0) ],
            updates :=
              [ ("stack_mut_owner", .int 3),
                ("cont_snap", v "sigcont_epoch"),
                ("last_sigcont_epoch", v "sigcont_epoch"),
                ("flushing_cont", .bool true),
                ("active_reversers", (v "active_reversers").add (.int 1)),
                ("list_mid_reversal", .bool true),
                ("stack_corrupted", (v "stack_corrupted").or ((v "active_reversers").gt (.int 0))) ] },
          { name := "sigcont_flush_finish",
            guards := [v "flushing_cont"],
            updates :=
              [ ("stack_mut_owner", .int 0),
                ("flushing_cont", .bool false),
                ("active_reversers", (v "active_reversers").sub (.int 1)),
                ("list_mid_reversal", ((v "active_reversers").sub (.int 1)).gt (.int 0)) ] } ],
      QntSpec.addVars
        [ { name := "sigcont_epoch", ty := .int, init := .int 0 },
          { name := "last_sigcont_epoch", ty := .int, init := .int 0 },
          { name := "cont_snap", ty := .int, init := .int 0 },
          { name := "flushing_cont", ty := .bool, init := .bool false },
          { name := "signal_self_deadlock", ty := .bool, init := .bool false },
          { name := "lost_cont_after_idle", ty := .bool, init := .bool false } ] ]

/-! ## 3. `scheduler_stack_poll_interleaving` (1 POO Layer + 1 Zero-`sed` Mutant) -/

def schedulerStackPollLayer : QntSpec.Mixin :=
  let nextBrk := (v "stack_break").sub (.int 4)
  let needsRefill := (v "stack_ptr").lt (.int 4)
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_no_stack_smash",
            expr := ((v "msection_header_smashed").not).and
              (((v "stack_break").ge (.int 0)).and ((v "stack_ptr").ge (.int 0))) },
          { name := "inv_poll_lock_free",
            expr := (v "poll_while_locked").not } ],
      QntSpec.addActions
        [ { name := "thread_save_and_lock",
            guards := [(v "locks_held").eq (.int 0), (v "switches").lt (.int 8)],
            updates :=
              [ ("stack_break", nextBrk),
                ("stack_ptr", nextBrk),
                ("locks_held", .int 2),
                ("switches", (v "switches").add (.int 1)),
                ("msection_header_smashed", (v "msection_header_smashed").or (nextBrk.lt (.int 0))) ] },
          { name := "thread_restore_unlock_and_resume",
            guards := [(v "locks_held").eq (.int 2)],
            updates :=
              [ ("locks_held", .int 0),
                ("stack_ptr", QntExpr.ite needsRefill (.int 16) (v "stack_ptr")),
                ("stack_break", QntExpr.ite needsRefill (.int 16) (v "stack_break")) ] } ],
      QntSpec.addVars
        [ { name := "stack_ptr", ty := .int, init := .int 16 },
          { name := "stack_break", ty := .int, init := .int 16 },
          { name := "locks_held", ty := .int, init := .int 0 },
          { name := "switches", ty := .int, init := .int 0 },
          { name := "msection_header_smashed", ty := .bool, init := .bool false },
          { name := "poll_while_locked", ty := .bool, init := .bool false } ] ]

/-! ## 4. C4-MOP Suite Composition, Mutants & Dual Projections -/

inductive OfficialTimeTtySchedSuite where
  | osTimeCwd
  | ttySignals
  | schedStackPoll
  deriving DecidableEq, Repr

instance : C4Dispatch OfficialTimeTtySchedSuite where
  precedence
    | .osTimeCwd => ["ProcessCwdSerializationLayer", "HeartbeatMaskAndIntervalLayer"]
    | .ttySignals => ["SigcontDeferredEpochLayer", "SigwinchEpochLayer", "TtyModeStackMutexLayer"]
    | .schedStackPoll => ["SchedulerStackPollLayer"]

def officialTimeTtySchedLayers : List (String × QntSpec.Mixin) :=
  [ ("HeartbeatMaskAndIntervalLayer", heartbeatMaskAndIntervalLayer),
    ("ProcessCwdSerializationLayer", processCwdSerializationLayer),
    ("TtyModeStackMutexLayer", ttyModeStackMutexLayer),
    ("SigwinchEpochLayer", sigwinchEpochLayer),
    ("SigcontDeferredEpochLayer", sigcontDeferredEpochLayer),
    ("SchedulerStackPollLayer", schedulerStackPollLayer) ]

def osTimeAndCwdSpec : QntSpec :=
  composeSpecByC4 officialTimeTtySchedLayers OfficialTimeTtySchedSuite.osTimeCwd
    (QntSpec.empty "os_time_and_cwd_interleaving")

def ttyModeStackAndSignalsSpec : QntSpec :=
  composeSpecByC4 officialTimeTtySchedLayers OfficialTimeTtySchedSuite.ttySignals
    (QntSpec.empty "tty_mode_stack_and_signals_interleaving")

def schedulerStackPollSpec : QntSpec :=
  composeSpecByC4 officialTimeTtySchedLayers OfficialTimeTtySchedSuite.schedStackPoll
    (QntSpec.empty "scheduler_stack_poll_interleaving")

def negHbBooleanMaskClobber : QntSpec :=
  QntSpec.deriveMutant osTimeAndCwdSpec "neg_hb_boolean_mask_clobber"
    [ QntSpec.replaceActionUpdate "p1_mask_begin" "mask_count" (v "mask_count"),
      QntSpec.replaceActionUpdate "p2_mask_begin" "mask_count" (v "mask_count"),
      QntSpec.replaceActionUpdate "p1_mask_end" "permanently_disabled"
        (QntExpr.ite (((v "p2_masked").not).and ((v "p1_saved_bool").not))
          (.bool true) (v "permanently_disabled")) ]

def negHbUnlockedInterval : QntSpec :=
  QntSpec.deriveMutant osTimeAndCwdSpec "neg_hb_unlocked_interval"
    [ QntSpec.dropActionGuard "p1_set_hb_step1" 1,
      QntSpec.dropActionGuard "p2_set_hb_step1" 1 ]

def negCwdUnlockedSet : QntSpec :=
  QntSpec.deriveMutant osTimeAndCwdSpec "neg_cwd_unlocked_set"
    [ QntSpec.dropActionGuard "set_cwd_to_dirB" 1 ]

def negTtyUnlockedStackReversal : QntSpec :=
  QntSpec.deriveMutant ttyModeStackAndSignalsSpec "neg_tty_unlocked_stack_reversal"
    [ QntSpec.dropActionGuard "c1_begin" 1,
      QntSpec.dropActionGuard "c2_begin" 1 ]

def negTtySigwinchWalksStack : QntSpec :=
  QntSpec.deriveMutant ttyModeStackAndSignalsSpec "neg_tty_sigwinch_walks_stack"
    [ QntSpec.replaceActionUpdate "sigwinch_arrive" "signal_handler_uaf_or_cycle"
        ((v "signal_handler_uaf_or_cycle").or (v "list_mid_reversal")) ]

def negTtySigcontDirectRestore : QntSpec :=
  QntSpec.deriveMutant ttyModeStackAndSignalsSpec "neg_tty_sigcont_direct_restore"
    [ QntSpec.replaceActionUpdate "sigcont_arrive" "signal_self_deadlock"
        ((v "signal_self_deadlock").or (((v "stack_mut_owner").ne (.int 0)).or (v "list_mid_reversal"))) ]

def negSchedNoStackPollOnResume : QntSpec :=
  QntSpec.deriveMutant schedulerStackPollSpec "neg_sched_no_stack_poll_on_resume"
    [ QntSpec.replaceActionUpdate "thread_restore_unlock_and_resume" "stack_ptr" (v "stack_ptr"),
      QntSpec.replaceActionUpdate "thread_restore_unlock_and_resume" "stack_break" (v "stack_break") ]

def osTimeAndCwdProjection :
    BoundedQuintProjection SafepointLockState SafepointLockEffect where
  protocol := safepointLockProtocol
  positiveSpec := osTimeAndCwdSpec
  mutants := [negHbBooleanMaskClobber, negHbUnlockedInterval, negCwdUnlockedSet]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintOfficialTimeTtySched.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Composes HeartbeatMaskAndInterval + ProcessCwdSerialization via LeanPoo C4-MOP."

def ttyModeStackAndSignalsProjection :
    BoundedQuintProjection ContextBoundaryState ContextBoundaryEffect where
  protocol := executionContextProtocol
  positiveSpec := ttyModeStackAndSignalsSpec
  mutants := [negTtyUnlockedStackReversal, negTtySigwinchWalksStack, negTtySigcontDirectRestore]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintOfficialTimeTtySched.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Composes TtyModeStackMutex + SigwinchEpoch + SigcontDeferredEpoch via LeanPoo C4-MOP."

def schedulerStackPollProjection :
    BoundedQuintProjection SafepointLockState SafepointLockEffect where
  protocol := safepointLockProtocol
  positiveSpec := schedulerStackPollSpec
  mutants := [negSchedNoStackPollOnResume]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintOfficialTimeTtySched.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Models scheduler thread-resume stack-limit poll via LeanPoo C4-MOP."

/-! ## 5. Kernel-Checked Frame & Oracle-Preservation Proofs -/

theorem official_time_tty_sched_frame_disjoint_and_total :
    ((∀ act ∈ osTimeAndCwdSpec.actions, ∀ s ∈ osTimeAndCwdSpec.frameVars act, s ∉ act.updatedVars) ∧
     (∀ act ∈ osTimeAndCwdSpec.actions, ∀ s ∈ osTimeAndCwdSpec.vars,
       s.name ∈ act.updatedVars ∨ s.name ∈ osTimeAndCwdSpec.frameVars act)) ∧
    ((∀ act ∈ ttyModeStackAndSignalsSpec.actions, ∀ s ∈ ttyModeStackAndSignalsSpec.frameVars act, s ∉ act.updatedVars) ∧
     (∀ act ∈ ttyModeStackAndSignalsSpec.actions, ∀ s ∈ ttyModeStackAndSignalsSpec.vars,
       s.name ∈ act.updatedVars ∨ s.name ∈ ttyModeStackAndSignalsSpec.frameVars act)) ∧
    ((∀ act ∈ schedulerStackPollSpec.actions, ∀ s ∈ schedulerStackPollSpec.frameVars act, s ∉ act.updatedVars) ∧
     (∀ act ∈ schedulerStackPollSpec.actions, ∀ s ∈ schedulerStackPollSpec.vars,
       s.name ∈ act.updatedVars ∨ s.name ∈ schedulerStackPollSpec.frameVars act)) :=
  ⟨⟨fun act _ s hv => frameVars_disjoint_updates osTimeAndCwdSpec act s hv,
    fun act _ s hv => frameVars_cover_all_vars osTimeAndCwdSpec act s hv⟩,
   ⟨fun act _ s hv => frameVars_disjoint_updates ttyModeStackAndSignalsSpec act s hv,
    fun act _ s hv => frameVars_cover_all_vars ttyModeStackAndSignalsSpec act s hv⟩,
   ⟨fun act _ s hv => frameVars_disjoint_updates schedulerStackPollSpec act s hv,
    fun act _ s hv => frameVars_cover_all_vars schedulerStackPollSpec act s hv⟩⟩

theorem official_time_tty_sched_mutants_preserve_oracle :
    (negHbBooleanMaskClobber.vars = osTimeAndCwdSpec.vars ∧
      negHbBooleanMaskClobber.invariants = osTimeAndCwdSpec.invariants) ∧
    (negHbUnlockedInterval.vars = osTimeAndCwdSpec.vars ∧
      negHbUnlockedInterval.invariants = osTimeAndCwdSpec.invariants) ∧
    (negCwdUnlockedSet.vars = osTimeAndCwdSpec.vars ∧
      negCwdUnlockedSet.invariants = osTimeAndCwdSpec.invariants) ∧
    (negTtyUnlockedStackReversal.vars = ttyModeStackAndSignalsSpec.vars ∧
      negTtyUnlockedStackReversal.invariants = ttyModeStackAndSignalsSpec.invariants) ∧
    (negTtySigwinchWalksStack.vars = ttyModeStackAndSignalsSpec.vars ∧
      negTtySigwinchWalksStack.invariants = ttyModeStackAndSignalsSpec.invariants) ∧
    (negTtySigcontDirectRestore.vars = ttyModeStackAndSignalsSpec.vars ∧
      negTtySigcontDirectRestore.invariants = ttyModeStackAndSignalsSpec.invariants) ∧
    (negSchedNoStackPollOnResume.vars = schedulerStackPollSpec.vars ∧
      negSchedNoStackPollOnResume.invariants = schedulerStackPollSpec.invariants) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> exact QntSpec.dropActionGuard_oraclePreserving _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_singleton] at hm; subst hm
    exact QntSpec.dropActionGuard_oraclePreserving _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> exact QntSpec.dropActionGuard_oraclePreserving _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_singleton] at hm; subst hm
    exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_singleton] at hm; subst hm
    exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _

#guard osTimeAndCwdSpec.vars.length == 22
#guard osTimeAndCwdSpec.invariants.length == 3
#guard ttyModeStackAndSignalsSpec.vars.length == 18
#guard ttyModeStackAndSignalsSpec.invariants.length == 3
#guard schedulerStackPollSpec.vars.length == 6
#guard schedulerStackPollSpec.invariants.length == 2

end Gambit.Common.PooQuintOfficialTimeTtySched
