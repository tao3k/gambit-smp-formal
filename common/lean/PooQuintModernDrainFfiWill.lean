import PooQuintTraits

/-!
  POO-Managed Split PR Tracks Domain Quint Specifications (`GambitProductionQuint`):
  Exit-Domain Drain, FFI Drain/Scrub, Weak Admission Coverage, and Will-Cut Drain.

  Migrates four pure-scalar `pr-tracks/*/quint/` interleaving specifications onto
  `LeanPoo.Quint` (`QntSpec.Mixin`, `composeSpecByC4`, `QntSpec.deriveMutant`, and
  `BoundedQuintProjection`) with zero hand-copied frame conditions and zero `sed` mutants.
-/

namespace Gambit.Common.PooQuintModernDrainFfiWill

open LeanPoo.Prototype
open LeanPoo.Object
open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open LeanPoo.Quint
open Gambit.Common.OwnershipAndPublication
open Gambit.Common.SafepointAndContextBoundary
open Gambit.Common.PooQuintTraits

@[inline] private def v (name : String) : QntExpr := .var name

inductive DrainFfiWillSuite
  | exitDomainDrain
  | ffiDrainScrub
  | weakAdmissionCoverage
  | willCutDrain
  deriving DecidableEq

instance : C4Dispatch DrainFfiWillSuite where
  precedence
    | .exitDomainDrain => ["exit_domain_drain"]
    | .ffiDrainScrub => ["ffi_workers", "drain_and_gc_safepoint"]
    | .weakAdmissionCoverage => ["weak_admission_coverage"]
    | .willCutDrain => ["will_cut_drain"]

/-! ## 4. `exit_domain_drain_interleaving` (1 POO Layer + 3 Mutants) -/

def exitDomainDrainLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_exit_domain_drain",
            expr := ((v "key_retired_with_pin").not).and
              (((v "freed_while_attached").not).and
                (((v "drained_while_unknown").not).and
                  (((v "key_live").not).implies
                    (((v "lookup_pins").eq (.int 0)).and
                      (((v "tsd_data_live").not).and ((v "slot_attached").not)))))) } ],
      QntSpec.addActions
        [ { name := "acquire_lookup_pin",
            guards := [(v "phase").le (.int 2), v "key_live", (v "lookup_pins").lt (.int 2)],
            updates := [("lookup_pins", (v "lookup_pins").add (.int 1))] },
          { name := "release_lookup_pin",
            guards := [(v "lookup_pins").gt (.int 0)],
            updates := [("lookup_pins", (v "lookup_pins").sub (.int 1))] },
          { name := "resolve_unknown_callback",
            guards := [v "unknown_active"],
            updates := [("unknown_active", .bool false)] },
          { name := "finish_callback_drain",
            guards := [(v "phase").lt (.int 2), (v "unknown_active").not],
            updates :=
              [ ("drained_while_unknown", (v "drained_while_unknown").or (v "unknown_active")),
                ("phase", .int 2) ] },
          { name := "detach_slot",
            guards := [(v "phase").eq (.int 2), (v "lookup_pins").eq (.int 0), v "slot_attached"],
            updates := [("slot_attached", .bool false), ("phase", .int 3)] },
          { name := "free_tsd_data",
            guards := [v "tsd_data_live", (v "phase").ge (.int 2), (v "slot_attached").not],
            updates :=
              [ ("freed_while_attached", (v "freed_while_attached").or (v "slot_attached")),
                ("tsd_data_live", .bool false),
                ("phase", .int 4) ] },
          { name := "retire_key",
            guards :=
              [ v "key_live",
                (v "phase").ge (.int 2),
                ((v "lookup_pins").eq (.int 0)).and (((v "tsd_data_live").not).and ((v "phase").eq (.int 4))) ],
            updates :=
              [ ("key_retired_with_pin", (v "key_retired_with_pin").or ((v "lookup_pins").gt (.int 0))),
                ("key_live", .bool false),
                ("phase", .int 6) ] },
          { name := "stutter",
            guards := [],
            updates := [] } ],
      QntSpec.addVars
        [ { name := "phase", ty := .int, init := .int 0 },
          { name := "lookup_pins", ty := .int, init := .int 0 },
          { name := "unknown_active", ty := .bool, init := .bool true },
          { name := "slot_attached", ty := .bool, init := .bool true },
          { name := "tsd_data_live", ty := .bool, init := .bool true },
          { name := "key_live", ty := .bool, init := .bool true },
          { name := "key_retired_with_pin", ty := .bool, init := .bool false },
          { name := "freed_while_attached", ty := .bool, init := .bool false },
          { name := "drained_while_unknown", ty := .bool, init := .bool false } ] ]

private def exitDomainDrainRegistry : List (String × QntSpec.Mixin) :=
  [("exit_domain_drain", exitDomainDrainLayer)]

def exitDomainDrainSpec : QntSpec :=
  composeSpecByC4 exitDomainDrainRegistry DrainFfiWillSuite.exitDomainDrain
    (QntSpec.empty "exit_domain_drain_interleaving")

def negEddRetireWithPin : QntSpec :=
  QntSpec.deriveMutant exitDomainDrainSpec "neg_edd_retire_with_pin"
    [QntSpec.dropActionGuard "retire_key" 2]

def negEddFreeWhileAttached : QntSpec :=
  QntSpec.deriveMutant exitDomainDrainSpec "neg_edd_free_while_attached"
    [QntSpec.dropActionGuard "free_tsd_data" 2]

def negEddDrainWhileUnknown : QntSpec :=
  QntSpec.deriveMutant exitDomainDrainSpec "neg_edd_drain_while_unknown"
    [QntSpec.dropActionGuard "finish_callback_drain" 1]

def exitDomainDrainProjection :
    BoundedQuintProjection SafepointLockState SafepointLockEffect where
  protocol := safepointLockProtocol
  positiveSpec := exitDomainDrainSpec
  mutants :=
    [ negEddRetireWithPin,
      negEddFreeWhileAttached,
      negEddDrainWhileUnknown ]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintModernDrainFfiWill.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Multi-actor interleaving specification for Exit-Domain Drain & TSD Retirement (3 POO mutants)."

/-! ## 5. `ffi_drain_and_scrub_interleaving` (2 POO Layers + 3 Mutants) -/

def ffiWorkersLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_no_raw_f64_in_gc",
            expr := (v "gc_active").implies (((v "w1_raw_f64").not).and ((v "w2_raw_f64").not)) } ],
      QntSpec.addActions
        [ { name := "w1_enter_ffi",
            guards := [(v "phase").eq (.int 0), (v "gc_active").not, (v "w1_borrowed").not],
            updates := [("w1_borrowed", .bool true), ("w1_raw_f64", .bool true)] },
          { name := "w1_scrub_f64",
            guards := [v "w1_raw_f64", (v "gc_active").not],
            updates := [("w1_raw_f64", .bool false)] },
          { name := "w1_exit_ffi",
            guards := [v "w1_borrowed", (v "w1_raw_f64").not],
            updates := [("w1_borrowed", .bool false)] },
          { name := "w2_enter_ffi",
            guards := [(v "phase").eq (.int 0), (v "gc_active").not, (v "w2_borrowed").not],
            updates := [("w2_borrowed", .bool true), ("w2_raw_f64", .bool true)] },
          { name := "w2_scrub_f64",
            guards := [v "w2_raw_f64", (v "gc_active").not],
            updates := [("w2_raw_f64", .bool false)] },
          { name := "w2_exit_ffi",
            guards := [v "w2_borrowed", (v "w2_raw_f64").not],
            updates := [("w2_borrowed", .bool false)] } ],
      QntSpec.addVars
        [ { name := "w1_borrowed", ty := .bool, init := .bool false },
          { name := "w2_borrowed", ty := .bool, init := .bool false },
          { name := "w1_raw_f64", ty := .bool, init := .bool false },
          { name := "w2_raw_f64", ty := .bool, init := .bool false } ] ]

def drainAndGcSafepointLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_drain_excludes_gc",
            expr := ((v "phase").ne (.int 0)).implies ((v "gc_active").not) },
          { name := "inv_closed_zero_borrows",
            expr := ((v "phase").eq (.int 2)).implies (((v "w1_borrowed").not).and ((v "w2_borrowed").not)) } ],
      QntSpec.addActions
        [ { name := "controller_begin_drain",
            guards := [(v "phase").eq (.int 0), (v "gc_active").not],
            updates := [("phase", .int 1)] },
          { name := "controller_finish_drain",
            guards := [(v "phase").eq (.int 1), (v "w1_borrowed").not, (v "w2_borrowed").not],
            updates := [("phase", .int 2)] },
          { name := "gc_enter_safepoint",
            guards := [(v "phase").eq (.int 0), (v "gc_active").not, (v "w1_raw_f64").not, (v "w2_raw_f64").not],
            updates := [("gc_active", .bool true)] },
          { name := "gc_exit_safepoint",
            guards := [v "gc_active"],
            updates := [("gc_active", .bool false)] },
          { name := "stutter",
            guards := [],
            updates := [] } ],
      QntSpec.addVars
        [ { name := "phase", ty := .int, init := .int 0 },
          { name := "gc_active", ty := .bool, init := .bool false } ] ]

private def ffiDrainScrubRegistry : List (String × QntSpec.Mixin) :=
  [ ("ffi_workers", ffiWorkersLayer),
    ("drain_and_gc_safepoint", drainAndGcSafepointLayer) ]

def ffiDrainScrubSpec : QntSpec :=
  composeSpecByC4 ffiDrainScrubRegistry DrainFfiWillSuite.ffiDrainScrub
    (QntSpec.empty "ffi_drain_and_scrub_interleaving")

def negFfiUnscrubbedF64AtGc : QntSpec :=
  QntSpec.deriveMutant ffiDrainScrubSpec "neg_ffi_unscrubbed_f64_at_gc"
    [QntSpec.dropActionGuard "gc_enter_safepoint" 2]

def negFfiGcDuringDrain : QntSpec :=
  QntSpec.deriveMutant ffiDrainScrubSpec "neg_ffi_gc_during_drain"
    [QntSpec.dropActionGuard "gc_enter_safepoint" 0]

def negFfiCloseWithLiveBorrow : QntSpec :=
  QntSpec.deriveMutant ffiDrainScrubSpec "neg_ffi_close_with_live_borrow"
    [QntSpec.dropActionGuard "controller_finish_drain" 1]

def ffiDrainScrubProjection :
    BoundedQuintProjection SafepointLockState SafepointLockEffect where
  protocol := safepointLockProtocol
  positiveSpec := ffiDrainScrubSpec
  mutants :=
    [ negFfiUnscrubbedF64AtGc,
      negFfiGcDuringDrain,
      negFfiCloseWithLiveBorrow ]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintModernDrainFfiWill.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Multi-actor concurrent interleaving model for FFI Owner-Drain Custody and F64 Scrubbing (3 POO mutants)."

/-! ## 6. `weak_admission_coverage_interleaving` (1 POO Layer + 3 Mutants) -/

def weakAdmissionCoverageLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_weak_admission",
            expr := ((v "premature_weak").not).and
              (((v "finished_with_pending").not).and
                (((v "cleaned_before_finish").not).and
                  (((v "pending").add (v "settled")).eq (v "admitted")))) } ],
      QntSpec.addActions
        [ { name := "freeze_strong",
            guards := [(v "strong_frozen").not],
            updates := [("strong_frozen", .bool true)] },
          { name := "open_weak",
            guards := [v "strong_frozen", (v "weak_open").not, (v "weak_finished").not],
            updates :=
              [ ("weak_open", .bool true),
                ("premature_weak", (v "premature_weak").or ((v "strong_frozen").not)) ] },
          { name := "admit_producer",
            guards := [v "weak_open", (v "weak_finished").not, (v "admitted").lt (.int 3)],
            updates :=
              [ ("admitted", (v "admitted").add (.int 1)),
                ("pending", (v "pending").add (.int 1)) ] },
          { name := "settle_task",
            guards := [v "weak_open", (v "pending").gt (.int 0)],
            updates :=
              [ ("pending", (v "pending").sub (.int 1)),
                ("settled", (v "settled").add (.int 1)) ] },
          { name := "finish_weak",
            guards := [v "weak_open", (v "weak_finished").not, (v "pending").eq (.int 0)],
            updates :=
              [ ("weak_finished", .bool true),
                ("finished_with_pending", (v "finished_with_pending").or ((v "pending").gt (.int 0))) ] },
          { name := "cleanup",
            guards := [v "weak_open", (v "cleaned_up").not, v "weak_finished"],
            updates :=
              [ ("cleaned_up", .bool true),
                ("cleaned_before_finish", (v "cleaned_before_finish").or ((v "weak_finished").not)) ] },
          { name := "stutter",
            guards := [],
            updates := [] } ],
      QntSpec.addVars
        [ { name := "strong_frozen", ty := .bool, init := .bool false },
          { name := "weak_open", ty := .bool, init := .bool false },
          { name := "weak_finished", ty := .bool, init := .bool false },
          { name := "cleaned_up", ty := .bool, init := .bool false },
          { name := "admitted", ty := .int, init := .int 0 },
          { name := "pending", ty := .int, init := .int 0 },
          { name := "settled", ty := .int, init := .int 0 },
          { name := "premature_weak", ty := .bool, init := .bool false },
          { name := "finished_with_pending", ty := .bool, init := .bool false },
          { name := "cleaned_before_finish", ty := .bool, init := .bool false } ] ]

private def weakAdmissionCoverageRegistry : List (String × QntSpec.Mixin) :=
  [("weak_admission_coverage", weakAdmissionCoverageLayer)]

def weakAdmissionCoverageSpec : QntSpec :=
  composeSpecByC4 weakAdmissionCoverageRegistry DrainFfiWillSuite.weakAdmissionCoverage
    (QntSpec.empty "weak_admission_coverage_interleaving")

def negWacOpenBeforeFreeze : QntSpec :=
  QntSpec.deriveMutant weakAdmissionCoverageSpec "neg_wac_open_before_freeze"
    [QntSpec.dropActionGuard "open_weak" 0]

def negWacFinishWithPending : QntSpec :=
  QntSpec.deriveMutant weakAdmissionCoverageSpec "neg_wac_finish_with_pending"
    [QntSpec.dropActionGuard "finish_weak" 2]

def negWacCleanupBeforeFinish : QntSpec :=
  QntSpec.deriveMutant weakAdmissionCoverageSpec "neg_wac_cleanup_before_finish"
    [QntSpec.dropActionGuard "cleanup" 2]

def weakAdmissionCoverageProjection :
    BoundedQuintProjection PublicationState PublicationEffect where
  protocol := monotonicPublicationProtocol
  positiveSpec := weakAdmissionCoverageSpec
  mutants :=
    [ negWacOpenBeforeFreeze,
      negWacFinishWithPending,
      negWacCleanupBeforeFinish ]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintModernDrainFfiWill.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Weak-Phase Producer Admission & Coverage Interleaving (3 POO-derived mutants, zero `sed`)."

/-! ## 7. `will_cut_drain_interleaving` (1 POO Layer + 3 Mutants) -/

def willCutDrainLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_worker_unanimity",
            expr := ((v "worker_a_decided").and (v "worker_b_decided")).implies
              ((v "worker_a_alive").eq (v "worker_b_alive")) },
          { name := "inv_weak_mark_isolated_from_cut",
            expr := (v "weak_marked").implies
              ((v "cut_classified").and ((v "strong_marked").eq (v "cut_alive"))) },
          { name := "inv_drain_after_cut_consensus",
            expr := (v "drained").implies
              ((v "cut_classified").and ((v "worker_a_decided").and (v "worker_b_decided"))) } ],
      QntSpec.addActions
        [ { name := "mark_strong",
            guards := [(v "cut_classified").not, (v "strong_marked").not],
            updates := [("strong_marked", .bool true)] },
          { name := "classify_cut",
            guards := [(v "cut_classified").not],
            updates := [("cut_classified", .bool true), ("cut_alive", v "strong_marked")] },
          { name := "weak_mark_for_will",
            guards := [(v "weak_marked").not, v "cut_classified"],
            updates := [("weak_marked", .bool true), ("strong_marked", v "strong_marked")] },
          { name := "worker_a_decide",
            guards := [(v "worker_a_decided").not, v "cut_classified"],
            updates := [("worker_a_decided", .bool true), ("worker_a_alive", v "cut_alive")] },
          { name := "worker_b_decide",
            guards := [(v "worker_b_decided").not, v "cut_classified"],
            updates := [("worker_b_decided", .bool true), ("worker_b_alive", v "cut_alive")] },
          { name := "drain_wills",
            guards :=
              [ (v "drained").not,
                (v "cut_classified").and ((v "worker_a_decided").and (v "worker_b_decided")) ],
            updates := [("drained", .bool true)] },
          { name := "stutter",
            guards := [],
            updates := [] } ],
      QntSpec.addVars
        [ { name := "strong_marked", ty := .bool, init := .bool false },
          { name := "weak_marked", ty := .bool, init := .bool false },
          { name := "cut_classified", ty := .bool, init := .bool false },
          { name := "cut_alive", ty := .bool, init := .bool false },
          { name := "worker_a_decided", ty := .bool, init := .bool false },
          { name := "worker_a_alive", ty := .bool, init := .bool false },
          { name := "worker_b_decided", ty := .bool, init := .bool false },
          { name := "worker_b_alive", ty := .bool, init := .bool false },
          { name := "drained", ty := .bool, init := .bool false } ] ]

private def willCutDrainRegistry : List (String × QntSpec.Mixin) :=
  [("will_cut_drain", willCutDrainLayer)]

def willCutDrainSpec : QntSpec :=
  composeSpecByC4 willCutDrainRegistry DrainFfiWillSuite.willCutDrain
    (QntSpec.empty "will_cut_drain_interleaving")

def negWcdDecideBeforeCut : QntSpec :=
  QntSpec.deriveMutant willCutDrainSpec "neg_wcd_decide_before_cut"
    [ QntSpec.dropActionGuard "worker_a_decide" 1,
      QntSpec.replaceActionUpdate "worker_a_decide" "worker_a_alive" (v "strong_marked"),
      QntSpec.dropActionGuard "worker_b_decide" 1,
      QntSpec.replaceActionUpdate "worker_b_decide" "worker_b_alive" (v "strong_marked") ]

def negWcdWeakMarkCorruptsCut : QntSpec :=
  QntSpec.deriveMutant willCutDrainSpec "neg_wcd_weak_mark_corrupts_cut"
    [ QntSpec.dropActionGuard "weak_mark_for_will" 1,
      QntSpec.replaceActionUpdate "weak_mark_for_will" "strong_marked" (.bool true) ]

def negWcdDrainBeforeConsensus : QntSpec :=
  QntSpec.deriveMutant willCutDrainSpec "neg_wcd_drain_before_consensus"
    [QntSpec.dropActionGuard "drain_wills" 1]

def willCutDrainProjection :
    BoundedQuintProjection SafepointLockState SafepointLockEffect where
  protocol := safepointLockProtocol
  positiveSpec := willCutDrainSpec
  mutants :=
    [ negWcdDecideBeforeCut,
      negWcdWeakMarkCorruptsCut,
      negWcdDrainBeforeConsensus ]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintModernDrainFfiWill.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Managed Will-Cut Consensus & Cleanup-Ingress Drain Interleaving (3 POO mutants)."


/-! ## Oracle Preservation & Frame Soundness Theorems -/

theorem modern_drain_ffi_will_frame_sound :
    ((∀ act ∈ exitDomainDrainSpec.actions, ∀ s ∈ exitDomainDrainSpec.frameVars act, s ∉ act.updatedVars) ∧
     (∀ act ∈ exitDomainDrainSpec.actions, ∀ s ∈ exitDomainDrainSpec.vars,
       s.name ∈ act.updatedVars ∨ s.name ∈ exitDomainDrainSpec.frameVars act)) ∧
    ((∀ act ∈ ffiDrainScrubSpec.actions, ∀ s ∈ ffiDrainScrubSpec.frameVars act, s ∉ act.updatedVars) ∧
     (∀ act ∈ ffiDrainScrubSpec.actions, ∀ s ∈ ffiDrainScrubSpec.vars,
       s.name ∈ act.updatedVars ∨ s.name ∈ ffiDrainScrubSpec.frameVars act)) ∧
    ((∀ act ∈ weakAdmissionCoverageSpec.actions, ∀ s ∈ weakAdmissionCoverageSpec.frameVars act, s ∉ act.updatedVars) ∧
     (∀ act ∈ weakAdmissionCoverageSpec.actions, ∀ s ∈ weakAdmissionCoverageSpec.vars,
       s.name ∈ act.updatedVars ∨ s.name ∈ weakAdmissionCoverageSpec.frameVars act)) ∧
    ((∀ act ∈ willCutDrainSpec.actions, ∀ s ∈ willCutDrainSpec.frameVars act, s ∉ act.updatedVars) ∧
     (∀ act ∈ willCutDrainSpec.actions, ∀ s ∈ willCutDrainSpec.vars,
       s.name ∈ act.updatedVars ∨ s.name ∈ willCutDrainSpec.frameVars act)) :=
  ⟨⟨fun act _ s hv => frameVars_disjoint_updates exitDomainDrainSpec act s hv,
    fun act _ s hv => frameVars_cover_all_vars exitDomainDrainSpec act s hv⟩,
   ⟨fun act _ s hv => frameVars_disjoint_updates ffiDrainScrubSpec act s hv,
    fun act _ s hv => frameVars_cover_all_vars ffiDrainScrubSpec act s hv⟩,
   ⟨fun act _ s hv => frameVars_disjoint_updates weakAdmissionCoverageSpec act s hv,
    fun act _ s hv => frameVars_cover_all_vars weakAdmissionCoverageSpec act s hv⟩,
   ⟨fun act _ s hv => frameVars_disjoint_updates willCutDrainSpec act s hv,
    fun act _ s hv => frameVars_cover_all_vars willCutDrainSpec act s hv⟩⟩

theorem modern_drain_ffi_will_mutants_preserve_oracles :
    (negEddRetireWithPin.vars = exitDomainDrainSpec.vars ∧
      negEddRetireWithPin.invariants = exitDomainDrainSpec.invariants) ∧
    (negEddFreeWhileAttached.vars = exitDomainDrainSpec.vars ∧
      negEddFreeWhileAttached.invariants = exitDomainDrainSpec.invariants) ∧
    (negEddDrainWhileUnknown.vars = exitDomainDrainSpec.vars ∧
      negEddDrainWhileUnknown.invariants = exitDomainDrainSpec.invariants) ∧
    (negFfiUnscrubbedF64AtGc.vars = ffiDrainScrubSpec.vars ∧
      negFfiUnscrubbedF64AtGc.invariants = ffiDrainScrubSpec.invariants) ∧
    (negFfiGcDuringDrain.vars = ffiDrainScrubSpec.vars ∧
      negFfiGcDuringDrain.invariants = ffiDrainScrubSpec.invariants) ∧
    (negFfiCloseWithLiveBorrow.vars = ffiDrainScrubSpec.vars ∧
      negFfiCloseWithLiveBorrow.invariants = ffiDrainScrubSpec.invariants) ∧
    (negWacOpenBeforeFreeze.vars = weakAdmissionCoverageSpec.vars ∧
      negWacOpenBeforeFreeze.invariants = weakAdmissionCoverageSpec.invariants) ∧
    (negWacFinishWithPending.vars = weakAdmissionCoverageSpec.vars ∧
      negWacFinishWithPending.invariants = weakAdmissionCoverageSpec.invariants) ∧
    (negWacCleanupBeforeFinish.vars = weakAdmissionCoverageSpec.vars ∧
      negWacCleanupBeforeFinish.invariants = weakAdmissionCoverageSpec.invariants) ∧
    (negWcdDecideBeforeCut.vars = willCutDrainSpec.vars ∧
      negWcdDecideBeforeCut.invariants = willCutDrainSpec.invariants) ∧
    (negWcdWeakMarkCorruptsCut.vars = willCutDrainSpec.vars ∧
      negWcdWeakMarkCorruptsCut.invariants = willCutDrainSpec.invariants) ∧
    (negWcdDrainBeforeConsensus.vars = willCutDrainSpec.vars ∧
      negWcdDrainBeforeConsensus.invariants = willCutDrainSpec.invariants) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm; simp only [List.mem_singleton] at hm; subst hm; exact QntSpec.dropActionGuard_oraclePreserving _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm; simp only [List.mem_singleton] at hm; subst hm; exact QntSpec.dropActionGuard_oraclePreserving _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm; simp only [List.mem_singleton] at hm; subst hm; exact QntSpec.dropActionGuard_oraclePreserving _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm; simp only [List.mem_singleton] at hm; subst hm; exact QntSpec.dropActionGuard_oraclePreserving _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm; simp only [List.mem_singleton] at hm; subst hm; exact QntSpec.dropActionGuard_oraclePreserving _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm; simp only [List.mem_singleton] at hm; subst hm; exact QntSpec.dropActionGuard_oraclePreserving _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm; simp only [List.mem_singleton] at hm; subst hm; exact QntSpec.dropActionGuard_oraclePreserving _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm; simp only [List.mem_singleton] at hm; subst hm; exact QntSpec.dropActionGuard_oraclePreserving _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm; simp only [List.mem_singleton] at hm; subst hm; exact QntSpec.dropActionGuard_oraclePreserving _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl | rfl | rfl; exact QntSpec.dropActionGuard_oraclePreserving _ _; exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _; exact QntSpec.dropActionGuard_oraclePreserving _ _; exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl; exact QntSpec.dropActionGuard_oraclePreserving _ _; exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm; simp only [List.mem_singleton] at hm; subst hm; exact QntSpec.dropActionGuard_oraclePreserving _ _

end Gambit.Common.PooQuintModernDrainFfiWill
