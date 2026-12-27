import PooQuintTraits

/-!
  POO-Managed Split PR Tracks Domain Quint Specifications (`GambitProductionQuint`):
  Chain Sealing & Derivation Receipts, RC Storage Reader-Grace & Cohort
  Retirement, and Generational Write Barrier & Local Young Nursery Reclamation.

  Migrates `chain_seal_derivation_interleaving`, `rc_storage_grace_interleaving`,
  and `generational_nursery_contracts` onto `LeanPoo.Quint` with automatic frame
  synthesis and 10 surgical POO-derived negative mutants.
-/

namespace Gambit.Common.PooQuintModernSealGraceNursery

open LeanPoo.Prototype
open LeanPoo.Object
open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open LeanPoo.Quint
open Gambit.Common.OwnershipAndPublication
open Gambit.Common.SafepointAndContextBoundary
open Gambit.Common.PooQuintTraits

@[inline] private def v (name : String) : QntExpr := .var name

inductive SealGraceNurserySuite
  | chainSealDerivation
  | rcStorageGrace
  | generationalNursery
  deriving DecidableEq

instance : C4Dispatch SealGraceNurserySuite where
  precedence
    | .chainSealDerivation => ["chain_seal_derivation"]
    | .rcStorageGrace => ["rc_storage_grace"]
    | .generationalNursery => ["local_young_nursery_reclaim", "generational_write_barrier"]

/-! ## 1. `chain_seal_derivation_interleaving` (1 POO Layer + 3 Mutants) -/

def chainSealDerivationLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_suffix_drained",
            expr := (v "suffix_cert").implies
              ((v "copy_init").and
                ((((v "pub_prefix").eq (.int 2)).and
                  (((v "pub_deferred").eq (v "deferred")).and ((v "cap_failed").not))))) },
          { name := "inv_terminal_consistent",
            expr := (v "terminal_sealed").implies
              ((v "suffix_cert").and ((v "cap_failed").not)) },
          { name := "inv_retag_requires_terminal",
            expr := (v "root_retagged").implies (v "terminal_sealed") },
          { name := "inv_bounds",
            expr := ((v "pub_deferred").le (v "deferred")).and
              ((v "pub_prefix").le (.int 2)) } ],
      QntSpec.addActions
        [ { name := "do_reserve",
            guards := [(v "reserved").not],
            updates := [("reserved", .bool true)] },
          { name := "do_init_copy",
            guards := [v "reserved", (v "copy_init").not],
            updates := [("copy_init", .bool true)] },
          { name := "do_defer_chunk",
            guards :=
              [ v "copy_init", (v "suffix_cert").not, (v "cap_failed").not,
                (v "deferred").lt (.int 2) ],
            updates := [("deferred", (v "deferred").add (.int 1))] },
          { name := "do_publish_deferred",
            guards := [(v "pub_deferred").lt (v "deferred"), (v "cap_failed").not],
            updates := [("pub_deferred", (v "pub_deferred").add (.int 1))] },
          { name := "do_publish_prefix",
            guards := [v "copy_init", (v "pub_prefix").lt (.int 2), (v "cap_failed").not],
            updates := [("pub_prefix", (v "pub_prefix").add (.int 1))] },
          { name := "do_certify_suffix",
            guards :=
              [ v "copy_init", (v "suffix_cert").not, (v "cap_failed").not,
                ((v "pub_prefix").eq (.int 2)).and ((v "pub_deferred").eq (v "deferred")) ],
            updates := [("suffix_cert", .bool true)] },
          { name := "do_seal_terminal",
            guards := [v "suffix_cert", (v "terminal_sealed").not, (v "cap_failed").not],
            updates := [("terminal_sealed", .bool true)] },
          { name := "do_fail_capacity",
            guards := [(v "suffix_cert").not, (v "terminal_sealed").not, (v "cap_failed").not],
            updates := [("cap_failed", .bool true)] },
          { name := "do_retag_root",
            guards := [v "terminal_sealed", (v "root_retagged").not],
            updates := [("root_retagged", .bool true)] },
          { name := "stutter", guards := [], updates := [] } ],
      QntSpec.addVars
        [ { name := "reserved", ty := .bool, init := .bool false },
          { name := "copy_init", ty := .bool, init := .bool false },
          { name := "deferred", ty := .int, init := .int 0 },
          { name := "pub_deferred", ty := .int, init := .int 0 },
          { name := "pub_prefix", ty := .int, init := .int 0 },
          { name := "suffix_cert", ty := .bool, init := .bool false },
          { name := "terminal_sealed", ty := .bool, init := .bool false },
          { name := "cap_failed", ty := .bool, init := .bool false },
          { name := "root_retagged", ty := .bool, init := .bool false } ] ]

private def chainSealDerivationRegistry : List (String × QntSpec.Mixin) :=
  [("chain_seal_derivation", chainSealDerivationLayer)]

def chainSealDerivationSpec : QntSpec :=
  composeSpecByC4 chainSealDerivationRegistry SealGraceNurserySuite.chainSealDerivation
    (QntSpec.empty "chain_seal_derivation_interleaving")

def negCsSealSuffixEarly : QntSpec :=
  QntSpec.deriveMutant chainSealDerivationSpec "neg_cs_seal_suffix_early"
    [QntSpec.dropActionGuard "do_certify_suffix" 3]

def negCsSealAfterCapFail : QntSpec :=
  QntSpec.deriveMutant chainSealDerivationSpec "neg_cs_seal_after_cap_fail"
    [ QntSpec.dropActionGuard "do_certify_suffix" 2,
      QntSpec.dropActionGuard "do_seal_terminal" 2 ]

def negCsRetagBeforeTerminal : QntSpec :=
  QntSpec.deriveMutant chainSealDerivationSpec "neg_cs_retag_before_terminal"
    [ QntSpec.overrideAction "do_retag_root" fun a =>
        { a with guards := [v "copy_init", (v "root_retagged").not] } ]

def chainSealDerivationProjection :
    BoundedQuintProjection PublicationState PublicationEffect where
  protocol := monotonicPublicationProtocol
  positiveSpec := chainSealDerivationSpec
  mutants := [negCsSealSuffixEarly, negCsSealAfterCapFail, negCsRetagBeforeTerminal]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintModernSealGraceNursery.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Chain sealing & derivation receipts interleaving (3 POO mutants, zero `sed`)."

/-! ## 2. `rc_storage_grace_interleaving` (1 POO Layer + 3 Mutants) -/

def rcStorageGraceLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_drain_exact",
            expr := (v "cohort_drained").implies
              ((v "admission_closed").and ((v "active_descendants").eq (.int 0))) },
          { name := "inv_unlink_quiescent",
            expr := (v "node_unlinked").implies
              ((v "admission_closed").and
                (((v "cohort_drained").and
                  ((((v "active_descendants").eq (.int 0)).and
                    ((((v "active_lookups").eq (.int 0)).and
                      ((v "active_scans").eq (.int 0))))))))) },
          { name := "inv_retire_clean",
            expr := refcountReclamationInvExpr
              ((v "node_unlinked").not)
              (v "diag_borrowed")
              (v "domain_retired")
              (QntExpr.ite (v "domain_retired") (.int 1) (.int 0))
              (.bool false) } ],
      QntSpec.addActions
        [ { name := "spawn_desc",
            guards := [(v "admission_closed").not, (v "active_descendants").lt (.int 2)],
            updates := [("active_descendants", (v "active_descendants").add (.int 1))] },
          { name := "finish_desc",
            guards := [(v "active_descendants").gt (.int 0)],
            updates := [("active_descendants", (v "active_descendants").sub (.int 1))] },
          { name := "close_admission",
            guards := [(v "admission_closed").not],
            updates := [("admission_closed", .bool true)] },
          { name := "confirm_drain",
            guards :=
              [ v "admission_closed", (v "active_descendants").eq (.int 0),
                (v "cohort_drained").not ],
            updates := [("cohort_drained", .bool true)] },
          { name := "enter_lookup",
            guards := [(v "admission_closed").not, (v "active_lookups").lt (.int 2)],
            updates := [("active_lookups", (v "active_lookups").add (.int 1))] },
          { name := "complete_lookup",
            guards := [(v "active_lookups").gt (.int 0)],
            updates := [("active_lookups", (v "active_lookups").sub (.int 1))] },
          { name := "begin_scan",
            guards := [(v "node_unlinked").not, (v "active_scans").lt (.int 2)],
            updates := [("active_scans", (v "active_scans").add (.int 1))] },
          { name := "end_scan",
            guards := [(v "active_scans").gt (.int 0)],
            updates := [("active_scans", (v "active_scans").sub (.int 1))] },
          { name := "borrow_diag",
            guards := [(v "domain_retired").not, (v "diag_borrowed").lt (.int 2)],
            updates := [("diag_borrowed", (v "diag_borrowed").add (.int 1))] },
          { name := "return_diag",
            guards := [(v "diag_borrowed").gt (.int 0)],
            updates := [("diag_borrowed", (v "diag_borrowed").sub (.int 1))] },
          { name := "unlink_node",
            guards :=
              [ v "admission_closed", v "cohort_drained",
                (v "active_lookups").eq (.int 0), (v "active_scans").eq (.int 0),
                (v "node_unlinked").not ],
            updates := [("node_unlinked", .bool true)] },
          { name := "retire_domain",
            guards :=
              [ v "node_unlinked", (v "diag_borrowed").eq (.int 0), (v "domain_retired").not ],
            updates := [("domain_retired", .bool true)] },
          { name := "stutter", guards := [], updates := [] } ],
      QntSpec.addVars
        [ { name := "admission_closed", ty := .bool, init := .bool false },
          { name := "active_descendants", ty := .int, init := .int 0 },
          { name := "cohort_drained", ty := .bool, init := .bool false },
          { name := "active_lookups", ty := .int, init := .int 0 },
          { name := "active_scans", ty := .int, init := .int 0 },
          { name := "diag_borrowed", ty := .int, init := .int 0 },
          { name := "node_unlinked", ty := .bool, init := .bool false },
          { name := "domain_retired", ty := .bool, init := .bool false } ] ]

private def rcStorageGraceRegistry : List (String × QntSpec.Mixin) :=
  [("rc_storage_grace", rcStorageGraceLayer)]

def rcStorageGraceSpec : QntSpec :=
  composeSpecByC4 rcStorageGraceRegistry SealGraceNurserySuite.rcStorageGrace
    (QntSpec.empty "rc_storage_grace_interleaving")

def negRcUnlinkActiveLookup : QntSpec :=
  QntSpec.deriveMutant rcStorageGraceSpec "neg_rc_unlink_active_lookup"
    [QntSpec.dropActionGuard "unlink_node" 2]

def negRcRetireDuringScan : QntSpec :=
  QntSpec.deriveMutant rcStorageGraceSpec "neg_rc_retire_during_scan"
    [QntSpec.dropActionGuard "unlink_node" 3]

def negRcLateAdmit : QntSpec :=
  QntSpec.deriveMutant rcStorageGraceSpec "neg_rc_late_admit"
    [ QntSpec.dropActionGuard "spawn_desc" 0,
      QntSpec.dropActionGuard "enter_lookup" 0 ]

def rcStorageGraceProjection :
    BoundedQuintProjection RefcountState RefcountEffect where
  protocol := refcountReclamationProtocol
  positiveSpec := rcStorageGraceSpec
  mutants := [negRcUnlinkActiveLookup, negRcRetireDuringScan, negRcLateAdmit]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintModernSealGraceNursery.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// RC storage reader-grace & cohort retirement interleaving (3 POO mutants, zero `sed`)."

/-! ## 3. `generational_nursery_contracts` (2 POO Layers + 4 Mutants) -/

def generationalWriteBarrierLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_no_dangling_mature_to_young",
            expr := (v "m_edge_y1").implies
              ((v "y1_live_minor").and (v "y2_live_minor")) } ],
      QntSpec.addActions
        [ { name := "mature_store_young",
            guards := [(v "minor_gc_done").not, (v "m_edge_y1").not],
            updates := [("m_edge_y1", .bool true), ("m_dirty", .bool true)] },
          { name := "run_minor_gc",
            guards := [(v "minor_gc_done").not],
            updates :=
              [ ("minor_gc_done", .bool true),
                ("y1_live_minor", QntExpr.ite ((v "m_dirty").and (v "m_edge_y1")) (.bool true) (.bool false)),
                ("y2_live_minor", QntExpr.ite ((v "m_dirty").and (v "m_edge_y1")) (.bool true) (.bool false)),
                ("m_dirty", .bool false) ] } ],
      QntSpec.addVars
        [ { name := "m_edge_y1", ty := .bool, init := .bool false },
          { name := "m_dirty", ty := .bool, init := .bool false },
          { name := "y1_live_minor", ty := .bool, init := .bool true },
          { name := "y2_live_minor", ty := .bool, init := .bool true },
          { name := "minor_gc_done", ty := .bool, init := .bool false } ] ]

def localYoungNurseryReclaimLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_no_escaped_uaf",
            expr := (v "sibling_sees_ly1").implies ((v "ly1_reclaimed").not) },
          { name := "inv_abort_preserves_transitive_live",
            expr := (v "ly1_marked").implies ((v "ly2_reclaimed").not) },
          { name := "inv_no_local_gc_during_major",
            expr := (v "local_gc_during_major").not } ],
      QntSpec.addActions
        [ { name := "escape_ly1_to_sibling",
            guards := [(v "ly1_reclaimed").not, (v "sibling_sees_ly1").not],
            updates :=
              [ ("sibling_sees_ly1", .bool true),
                ("local_young_escaped", .bool true) ] },
          { name := "toggle_major_gc",
            guards := [(v "major_gc_active").not, (v "local_gc_stage").eq (.int 0)],
            updates := [("major_gc_active", .bool true)] },
          { name := "local_gc_begin",
            guards :=
              [ (v "local_gc_stage").eq (.int 0), (v "local_young_escaped").not,
                (v "major_gc_active").not ],
            updates :=
              [ ("local_gc_during_major", v "major_gc_active"),
                ("ly1_marked", (v "sibling_sees_ly1").not),
                ("local_gc_stage", .int 1) ] },
          { name := "local_gc_drain_ok",
            guards := [(v "local_gc_stage").eq (.int 1)],
            updates :=
              [ ("ly2_marked", v "ly1_marked"),
                ("tracer_aborted", .bool false),
                ("local_gc_stage", .int 2) ] },
          { name := "local_gc_drain_overflow_abort",
            guards := [(v "local_gc_stage").eq (.int 1)],
            updates :=
              [ ("tracer_aborted", .bool true),
                ("ly2_marked", .bool false),
                ("local_gc_stage", .int 2) ] },
          { name := "local_gc_sweep",
            guards := [(v "local_gc_stage").eq (.int 2)],
            updates :=
              [ ("ly1_reclaimed",
                  QntExpr.ite (((v "tracer_aborted").not).and ((v "ly1_marked").not))
                    (.bool true) (v "ly1_reclaimed")),
                ("ly2_reclaimed",
                  QntExpr.ite (((v "tracer_aborted").not).and ((v "ly2_marked").not))
                    (.bool true) (v "ly2_reclaimed")),
                ("local_gc_stage", .int 3) ] },
          { name := "stutter", guards := [], updates := [] } ],
      QntSpec.addVars
        [ { name := "local_young_escaped", ty := .bool, init := .bool false },
          { name := "sibling_sees_ly1", ty := .bool, init := .bool false },
          { name := "major_gc_active", ty := .bool, init := .bool false },
          { name := "tracer_aborted", ty := .bool, init := .bool false },
          { name := "ly1_marked", ty := .bool, init := .bool false },
          { name := "ly2_marked", ty := .bool, init := .bool false },
          { name := "ly1_reclaimed", ty := .bool, init := .bool false },
          { name := "ly2_reclaimed", ty := .bool, init := .bool false },
          { name := "local_gc_stage", ty := .int, init := .int 0 },
          { name := "local_gc_during_major", ty := .bool, init := .bool false } ] ]

private def generationalNurseryRegistry : List (String × QntSpec.Mixin) :=
  [ ("generational_write_barrier", generationalWriteBarrierLayer),
    ("local_young_nursery_reclaim", localYoungNurseryReclaimLayer) ]

def generationalNurserySpec : QntSpec :=
  composeSpecByC4 generationalNurseryRegistry SealGraceNurserySuite.generationalNursery
    (QntSpec.empty "generational_nursery_contracts")

def negGnMissingWriteBarrier : QntSpec :=
  QntSpec.deriveMutant generationalNurserySpec "neg_gn_missing_write_barrier"
    [QntSpec.replaceActionUpdate "mature_store_young" "m_dirty" (v "m_dirty")]

def negGnMissingEscapeFlag : QntSpec :=
  QntSpec.deriveMutant generationalNurserySpec "neg_gn_missing_escape_flag"
    [QntSpec.replaceActionUpdate "escape_ly1_to_sibling" "local_young_escaped" (v "local_young_escaped")]

def negGnSweepAfterAbort : QntSpec :=
  QntSpec.deriveMutant generationalNurserySpec "neg_gn_sweep_after_abort"
    [ QntSpec.replaceActionUpdate "local_gc_sweep" "ly1_reclaimed"
        (QntExpr.ite ((v "ly1_marked").not) (.bool true) (v "ly1_reclaimed")),
      QntSpec.replaceActionUpdate "local_gc_sweep" "ly2_reclaimed"
        (QntExpr.ite ((v "ly2_marked").not) (.bool true) (v "ly2_reclaimed")) ]

def negGnLocalGcDuringMajor : QntSpec :=
  QntSpec.deriveMutant generationalNurserySpec "neg_gn_local_gc_during_major"
    [QntSpec.dropActionGuard "local_gc_begin" 2]

def generationalNurseryProjection :
    BoundedQuintProjection SafepointLockState SafepointLockEffect where
  protocol := safepointLockProtocol
  positiveSpec := generationalNurserySpec
  mutants :=
    [ negGnMissingWriteBarrier,
      negGnMissingEscapeFlag,
      negGnSweepAfterAbort,
      negGnLocalGcDuringMajor ]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintModernSealGraceNursery.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Generational write barrier, remembered-set card dirtying, and zero-STW\n" ++
    "// processor-local young nursery reclamation (4 POO-derived mutants, zero `sed`)."

/-! ## 4. Kernel-Checked Frame Coverage & Mutant Oracle-Preservation Proofs -/

theorem seal_grace_nursery_frames_sound :
    (∀ act ∈ chainSealDerivationSpec.actions, ∀ s,
      s ∈ chainSealDerivationSpec.frameVars act → s ∉ act.updatedVars) ∧
    (∀ act ∈ rcStorageGraceSpec.actions, ∀ s,
      s ∈ rcStorageGraceSpec.frameVars act → s ∉ act.updatedVars) ∧
    (∀ act ∈ generationalNurserySpec.actions, ∀ s,
      s ∈ generationalNurserySpec.frameVars act → s ∉ act.updatedVars) :=
  ⟨fun act _ s hv => frameVars_disjoint_updates chainSealDerivationSpec act s hv,
   fun act _ s hv => frameVars_disjoint_updates rcStorageGraceSpec act s hv,
   fun act _ s hv => frameVars_disjoint_updates generationalNurserySpec act s hv⟩

theorem seal_grace_nursery_mutants_preserve_oracles :
    negCsSealSuffixEarly.invariants = chainSealDerivationSpec.invariants ∧
    negCsSealAfterCapFail.invariants = chainSealDerivationSpec.invariants ∧
    negCsRetagBeforeTerminal.invariants = chainSealDerivationSpec.invariants ∧
    negRcUnlinkActiveLookup.invariants = rcStorageGraceSpec.invariants ∧
    negRcRetireDuringScan.invariants = rcStorageGraceSpec.invariants ∧
    negRcLateAdmit.invariants = rcStorageGraceSpec.invariants ∧
    negGnMissingWriteBarrier.invariants = generationalNurserySpec.invariants ∧
    negGnMissingEscapeFlag.invariants = generationalNurserySpec.invariants ∧
    negGnSweepAfterAbort.invariants = generationalNurserySpec.invariants ∧
    negGnLocalGcDuringMajor.invariants = generationalNurserySpec.invariants := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (QntSpec.deriveMutant_preserves_oracle chainSealDerivationSpec _ _
      (by simp [QntSpec.dropActionGuard_oraclePreserving])).2
  · exact (QntSpec.deriveMutant_preserves_oracle chainSealDerivationSpec _ _
      (by simp [QntSpec.dropActionGuard_oraclePreserving])).2
  · exact (QntSpec.deriveMutant_preserves_oracle chainSealDerivationSpec _ _
      (by simp [QntSpec.overrideAction_oraclePreserving])).2
  · exact (QntSpec.deriveMutant_preserves_oracle rcStorageGraceSpec _ _
      (by simp [QntSpec.dropActionGuard_oraclePreserving])).2
  · exact (QntSpec.deriveMutant_preserves_oracle rcStorageGraceSpec _ _
      (by simp [QntSpec.dropActionGuard_oraclePreserving])).2
  · exact (QntSpec.deriveMutant_preserves_oracle rcStorageGraceSpec _ _
      (by simp [QntSpec.dropActionGuard_oraclePreserving])).2
  · exact (QntSpec.deriveMutant_preserves_oracle generationalNurserySpec _ _
      (by simp [QntSpec.replaceActionUpdate_oraclePreserving])).2
  · exact (QntSpec.deriveMutant_preserves_oracle generationalNurserySpec _ _
      (by simp [QntSpec.replaceActionUpdate_oraclePreserving])).2
  · exact (QntSpec.deriveMutant_preserves_oracle generationalNurserySpec _ _
      (by simp [QntSpec.replaceActionUpdate_oraclePreserving])).2
  · exact (QntSpec.deriveMutant_preserves_oracle generationalNurserySpec _ _
      (by simp [QntSpec.dropActionGuard_oraclePreserving])).2

end Gambit.Common.PooQuintModernSealGraceNursery
