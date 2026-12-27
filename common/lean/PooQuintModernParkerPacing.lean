import PooQuintTraits

/-!
  POO-Managed Split PR Tracks Domain Quint Specifications (`GambitProductionQuint`):
  Heterogeneous Dekker Parker / Searching Permits and Off-Heap RefC / Major Mark Pacing.

  Migrates `dekker_parker_interleaving` and `gc_pacing_and_refc_contracts` onto
  `LeanPoo.Quint` (`QntSpec.Mixin`, `composeSpecByC4`, `QntSpec.deriveMutant`, and
  `BoundedQuintProjection`) with automatic frame-condition synthesis and zero `sed`.
-/

namespace Gambit.Common.PooQuintModernParkerPacing

open LeanPoo.Prototype
open LeanPoo.Object
open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open LeanPoo.Quint
open Gambit.Common.OwnershipAndPublication
open Gambit.Common.SafepointAndContextBoundary
open Gambit.Common.PooQuintTraits

@[inline] private def v (name : String) : QntExpr := .var name

inductive ParkerPacingSuite
  | dekkerParker
  | gcPacingRefc
  deriving DecidableEq

instance : C4Dispatch ParkerPacingSuite where
  precedence
    | .dekkerParker => ["thief_searching_permits", "dekker_parker_fence"]
    | .gcPacingRefc => ["major_mark_pacing_phantom", "offheap_refc_binary"]

/-! ## 1. `dekker_parker_interleaving` (2 POO Layers + 3 Mutants) -/

def dekkerParkerFenceLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_dekker_no_lost_wakeup",
            expr := ((v "lost_wakeup").not).and
              ((((((v "parker_pc").eq (.int 3)).and (v "work_published")).and
                ((v "prod_pc").eq (.int 2)))).implies (v "wake_signal")) } ],
      QntSpec.addActions
        [ { name := "prod_store_work",
            guards := [(v "prod_pc").eq (.int 0), (v "work_published").not],
            updates := [("work_published", .bool true), ("prod_pc", .int 1)] },
          { name := "prod_check_and_wake",
            guards := [(v "prod_pc").eq (.int 1)],
            updates :=
              [ ("prod_pc", .int 2),
                ("wake_signal", QntExpr.ite (v "park_intent") (.bool true) (v "wake_signal")) ] },
          { name := "parker_set_intent",
            guards := [(v "parker_pc").eq (.int 0)],
            updates := [("park_intent", .bool true), ("parker_pc", .int 1)] },
          { name := "parker_recheck_abort",
            guards := [(v "parker_pc").eq (.int 1), v "work_published"],
            updates :=
              [ ("park_intent", .bool false),
                ("parker_pc", .int 0),
                ("work_published", .bool false),
                ("prod_pc", QntExpr.ite ((v "prod_pc").eq (.int 2)) (.int 0) (v "prod_pc")) ] },
          { name := "parker_recheck_sleep",
            guards := [(v "parker_pc").eq (.int 1), (v "work_published").not],
            updates := [("parker_pc", .int 3)] },
          { name := "parker_wake_and_drain",
            guards := [(v "parker_pc").eq (.int 3), v "wake_signal"],
            updates :=
              [ ("parker_pc", .int 0),
                ("park_intent", .bool false),
                ("wake_signal", .bool false),
                ("work_published", .bool false),
                ("prod_pc", QntExpr.ite ((v "prod_pc").eq (.int 2)) (.int 0) (v "prod_pc")) ] },
          { name := "stutter", guards := [], updates := [] } ],
      QntSpec.addVars
        [ { name := "work_published", ty := .bool, init := .bool false },
          { name := "park_intent", ty := .bool, init := .bool false },
          { name := "parker_pc", ty := .int, init := .int 0 },
          { name := "prod_pc", ty := .int, init := .int 0 },
          { name := "wake_signal", ty := .bool, init := .bool false },
          { name := "lost_wakeup", ty := .bool, init := .bool false } ] ]

def thiefSearchingPermitsLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_permit_exact",
            expr := ((v "searching_cnt").eq
              ((QntExpr.ite (v "t1_searching") (.int 1) (.int 0)).add
                (QntExpr.ite (v "t2_searching") (.int 1) (.int 0)))).and
              ((v "searching_cnt").le (.int 1)) } ],
      QntSpec.addActions
        [ { name := "thief1_acquire",
            guards := [(v "t1_searching").not, (v "searching_cnt").lt (.int 1)],
            updates :=
              [ ("t1_searching", .bool true),
                ("searching_cnt", (v "searching_cnt").add (.int 1)) ] },
          { name := "thief1_release",
            guards := [v "t1_searching"],
            updates :=
              [ ("t1_searching", .bool false),
                ("searching_cnt", (v "searching_cnt").sub (.int 1)) ] },
          { name := "thief2_acquire",
            guards := [(v "t2_searching").not, (v "searching_cnt").lt (.int 1)],
            updates :=
              [ ("t2_searching", .bool true),
                ("searching_cnt", (v "searching_cnt").add (.int 1)) ] },
          { name := "thief2_release",
            guards := [v "t2_searching"],
            updates :=
              [ ("t2_searching", .bool false),
                ("searching_cnt", (v "searching_cnt").sub (.int 1)) ] } ],
      QntSpec.addVars
        [ { name := "t1_searching", ty := .bool, init := .bool false },
          { name := "t2_searching", ty := .bool, init := .bool false },
          { name := "searching_cnt", ty := .int, init := .int 0 } ] ]

private def dekkerParkerRegistry : List (String × QntSpec.Mixin) :=
  [ ("dekker_parker_fence", dekkerParkerFenceLayer),
    ("thief_searching_permits", thiefSearchingPermitsLayer) ]

def dekkerParkerSpec : QntSpec :=
  composeSpecByC4 dekkerParkerRegistry ParkerPacingSuite.dekkerParker
    (QntSpec.empty "dekker_parker_interleaving")

def negDpMissingDekkerFence : QntSpec :=
  QntSpec.deriveMutant dekkerParkerSpec "neg_dp_missing_dekker_fence"
    [QntSpec.dropActionGuard "parker_recheck_sleep" 1]

def negDpPermitRace : QntSpec :=
  QntSpec.deriveMutant dekkerParkerSpec "neg_dp_permit_race"
    [QntSpec.dropActionGuard "thief2_acquire" 1]

def negDpSkipWake : QntSpec :=
  QntSpec.deriveMutant dekkerParkerSpec "neg_dp_skip_wake"
    [QntSpec.replaceActionUpdate "prod_check_and_wake" "wake_signal" (.bool false)]

def dekkerParkerProjection :
    BoundedQuintProjection SafepointLockState SafepointLockEffect where
  protocol := safepointLockProtocol
  positiveSpec := dekkerParkerSpec
  mutants := [negDpMissingDekkerFence, negDpPermitRace, negDpSkipWake]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintModernParkerPacing.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Multi-actor interleaving model for the Heterogeneous Dekker Parker\n" ++
    "// (Producer + Parker store-load fence) and 2-thief searching permits (3 POO mutants)."

/-! ## 2. `gc_pacing_and_refc_contracts` (2 POO Layers + 6 Mutants) -/

def offheapRefcBinaryLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_refc_safety",
            expr := ((v "refc_uaf_bug").not).and
              ((((v "mutable_off_heap_corrupt_bug").not).and
                (((v "refc_missing_release_fence_bug").not).and
                  ((((v "bin_freed").and ((v "bin_active_readers").gt (.int 0))).not).and
                    (((v "bin_shared_off_heap").and ((v "bin_immutable").not)).not))))) } ],
      QntSpec.addActions
        [ { name := "safe_share_immutable_binary",
            guards :=
              [ (v "bin_freed").not, v "bin_immutable",
                (v "bin_ref_count").ge (.int 1), (v "bin_ref_count").lt (.int 3),
                (v "bin_release_fenced_drops").lt (.int 4) ],
            updates :=
              [ ("bin_shared_off_heap", .bool true),
                ("bin_ref_count", (v "bin_ref_count").add (.int 1)) ] },
          { name := "safe_reader_begin",
            guards :=
              [ (v "bin_freed").not, v "bin_shared_off_heap",
                (v "bin_active_readers").lt (v "bin_ref_count") ],
            updates :=
              [ ("bin_active_readers", (v "bin_active_readers").add (.int 1)),
                ("bin_reader_observed_version", v "bin_payload_version") ] },
          { name := "safe_reader_finish_and_drop",
            guards :=
              [ (v "bin_freed").not, (v "bin_active_readers").gt (.int 0),
                (v "bin_ref_count").gt (.int 0), (v "bin_release_fenced_drops").lt (.int 6) ],
            updates :=
              [ ("bin_active_readers", (v "bin_active_readers").sub (.int 1)),
                ("bin_ref_count", (v "bin_ref_count").sub (.int 1)),
                ("bin_release_fenced_drops", (v "bin_release_fenced_drops").add (.int 1)),
                ("bin_freed", ((v "bin_ref_count").sub (.int 1)).eq (.int 0)),
                ("refc_uaf_bug",
                  (v "refc_uaf_bug").or
                    ((((v "bin_ref_count").sub (.int 1)).eq (.int 0)).and
                      (((v "bin_active_readers").sub (.int 1)).gt (.int 0)))) ] },
          { name := "safe_owner_drop_ref",
            guards :=
              [ (v "bin_freed").not, (v "bin_ref_count").gt (v "bin_active_readers"),
                (v "bin_release_fenced_drops").lt (.int 6) ],
            updates :=
              [ ("bin_ref_count", (v "bin_ref_count").sub (.int 1)),
                ("bin_release_fenced_drops", (v "bin_release_fenced_drops").add (.int 1)),
                ("bin_freed", ((v "bin_ref_count").sub (.int 1)).eq (.int 0)),
                ("refc_uaf_bug",
                  (v "refc_uaf_bug").or
                    ((((v "bin_ref_count").sub (.int 1)).eq (.int 0)).and
                      ((v "bin_active_readers").gt (.int 0)))) ] } ],
      QntSpec.addVars
        [ { name := "bin_immutable", ty := .bool, init := .bool true },
          { name := "bin_shared_off_heap", ty := .bool, init := .bool false },
          { name := "bin_ref_count", ty := .int, init := .int 1 },
          { name := "bin_active_readers", ty := .int, init := .int 0 },
          { name := "bin_release_fenced_drops", ty := .int, init := .int 0 },
          { name := "bin_freed", ty := .bool, init := .bool false },
          { name := "bin_payload_version", ty := .int, init := .int 1 },
          { name := "bin_reader_observed_version", ty := .int, init := .int 1 },
          { name := "refc_uaf_bug", ty := .bool, init := .bool false },
          { name := "mutable_off_heap_corrupt_bug", ty := .bool, init := .bool false },
          { name := "refc_missing_release_fence_bug", ty := .bool, init := .bool false } ] ]

def majorMarkPacingPhantomLayer : QntSpec.Mixin :=
  let nextWork1 := QntExpr.ite ((v "major_work_done").lt (.int 8))
    ((v "major_work_done").add (.int 1)) (v "major_work_done")
  let nextWork2 := QntExpr.ite (((v "major_work_done").add (.int 2)).le (.int 8))
    ((v "major_work_done").add (.int 2)) (.int 8)
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_pacing_and_phantom",
            expr := ((v "emergency_stw_fallback_bug").not).and
              ((((v "phantom_hidden_oom_bug").not).and
                (((v "pacing_lost_slice_bug").not).and
                  ((((v "tracked_alloc").eq ((v "managed_alloc").add (v "phantom_bytes"))).and
                    ((((v "managed_alloc").add (v "phantom_bytes")).le (.int 8)).and
                      (((v "tracked_alloc").lt (.int 8)).or (v "major_mark_complete")))))))) } ],
      QntSpec.addActions
        [ { name := "safe_managed_alloc_with_pacing",
            guards := [(v "tracked_alloc").lt (.int 8)],
            updates :=
              [ ("managed_alloc", (v "managed_alloc").add (.int 1)),
                ("tracked_alloc", (v "tracked_alloc").add (.int 1)),
                ("major_work_done", nextWork1),
                ("major_mark_complete", nextWork1.ge (.int 8)) ] },
          { name := "safe_phantom_alloc_with_pacing",
            guards := [((v "tracked_alloc").add (.int 2)).le (.int 8)],
            updates :=
              [ ("phantom_bytes", (v "phantom_bytes").add (.int 2)),
                ("tracked_alloc", (v "tracked_alloc").add (.int 2)),
                ("major_work_done", nextWork2),
                ("major_mark_complete", nextWork2.ge (.int 8)) ] },
          { name := "safe_check_heap_limit_boundary",
            guards := [(v "tracked_alloc").eq (.int 8)],
            updates :=
              [ ("emergency_stw_fallback_bug",
                  (v "emergency_stw_fallback_bug").or ((v "major_mark_complete").not)),
                ("phantom_hidden_oom_bug",
                  (v "phantom_hidden_oom_bug").or
                    (((v "managed_alloc").add (v "phantom_bytes")).gt (.int 8))) ] },
          { name := "stutter", guards := [], updates := [] } ],
      QntSpec.addVars
        [ { name := "managed_alloc", ty := .int, init := .int 0 },
          { name := "phantom_bytes", ty := .int, init := .int 0 },
          { name := "tracked_alloc", ty := .int, init := .int 0 },
          { name := "major_work_done", ty := .int, init := .int 0 },
          { name := "major_mark_complete", ty := .bool, init := .bool false },
          { name := "emergency_stw_fallback_bug", ty := .bool, init := .bool false },
          { name := "phantom_hidden_oom_bug", ty := .bool, init := .bool false },
          { name := "pacing_lost_slice_bug", ty := .bool, init := .bool false } ] ]

private def gcPacingRefcRegistry : List (String × QntSpec.Mixin) :=
  [ ("offheap_refc_binary", offheapRefcBinaryLayer),
    ("major_mark_pacing_phantom", majorMarkPacingPhantomLayer) ]

def gcPacingRefcSpec : QntSpec :=
  composeSpecByC4 gcPacingRefcRegistry ParkerPacingSuite.gcPacingRefc
    (QntSpec.empty "gc_pacing_and_refc_contracts")

def negGprFreeWhileReaderAlive : QntSpec :=
  QntSpec.deriveMutant gcPacingRefcSpec "neg_gpr_free_while_reader_alive"
    [ QntSpec.overrideAction "safe_owner_drop_ref" fun a =>
        { a with guards := [(v "bin_freed").not, (v "bin_ref_count").gt (.int 0),
          (v "bin_release_fenced_drops").lt (.int 6)] } ]

def negGprShareMutableBinary : QntSpec :=
  QntSpec.deriveMutant gcPacingRefcSpec "neg_gpr_share_mutable_binary"
    [ QntSpec.injectAction
        { name := "buggy_share_mutable_binary",
          guards := [(v "bin_freed").not],
          updates :=
            [ ("bin_immutable", .bool false),
              ("bin_shared_off_heap", .bool true),
              ("bin_payload_version", (v "bin_payload_version").add (.int 1)),
              ("mutable_off_heap_corrupt_bug", .bool true) ] } ]

def negGprDropWithoutReleaseFence : QntSpec :=
  QntSpec.deriveMutant gcPacingRefcSpec "neg_gpr_drop_without_release_fence"
    [ QntSpec.overrideAction "safe_reader_finish_and_drop" fun a =>
        { a with updates :=
            [ ("bin_active_readers", (v "bin_active_readers").sub (.int 1)),
              ("bin_ref_count", .int 0),
              ("bin_freed", .bool true),
              ("refc_missing_release_fence_bug", .bool true) ] } ]

def negGprAllocWithoutPacingSlice : QntSpec :=
  QntSpec.deriveMutant gcPacingRefcSpec "neg_gpr_alloc_without_pacing_slice"
    [ QntSpec.overrideAction "safe_managed_alloc_with_pacing" fun a =>
        { a with updates :=
            [ ("managed_alloc", (v "managed_alloc").add ((QntExpr.int 8).sub (v "tracked_alloc"))),
              ("tracked_alloc", .int 8),
              ("emergency_stw_fallback_bug", (v "major_mark_complete").not) ] } ]

def negGprPhantomAllocUnaccounted : QntSpec :=
  QntSpec.deriveMutant gcPacingRefcSpec "neg_gpr_phantom_alloc_unaccounted"
    [ QntSpec.overrideAction "safe_phantom_alloc_with_pacing" fun a =>
        { a with updates :=
            [ ("phantom_bytes", (v "phantom_bytes").add (.int 2)),
              ("phantom_hidden_oom_bug", .bool true) ] } ]

def negGprNonAtomicWorkCounterDrift : QntSpec :=
  QntSpec.deriveMutant gcPacingRefcSpec "neg_gpr_nonatomic_work_counter_drift"
    [ QntSpec.overrideAction "safe_phantom_alloc_with_pacing" fun a =>
        { a with updates :=
            [ ("phantom_bytes", (v "phantom_bytes").add (.int 2)),
              ("tracked_alloc", (v "tracked_alloc").add (.int 2)),
              ("major_work_done", (v "major_work_done").add (.int 1)),
              ("pacing_lost_slice_bug", .bool true) ] } ]

def gcPacingRefcProjection :
    BoundedQuintProjection RefcountState RefcountEffect where
  protocol := refcountReclamationProtocol
  positiveSpec := gcPacingRefcSpec
  mutants :=
    [ negGprFreeWhileReaderAlive,
      negGprShareMutableBinary,
      negGprDropWithoutReleaseFence,
      negGprAllocWithoutPacingSlice,
      negGprPhantomAllocUnaccounted,
      negGprNonAtomicWorkCounterDrift ]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintModernParkerPacing.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Off-heap immutable RefC binary safety, global alloc/work major mark pacing,\n" ++
    "// and phantom external-memory accounting (6 POO-derived mutants, zero `sed`)."

/-! ## 3. Kernel-Checked Frame Coverage & Mutant Oracle-Preservation Proofs -/

theorem parker_pacing_frames_sound :
    (∀ act ∈ dekkerParkerSpec.actions, ∀ s,
      s ∈ dekkerParkerSpec.frameVars act → s ∉ act.updatedVars) ∧
    (∀ act ∈ gcPacingRefcSpec.actions, ∀ s,
      s ∈ gcPacingRefcSpec.frameVars act → s ∉ act.updatedVars) :=
  ⟨fun act _ s hv => frameVars_disjoint_updates dekkerParkerSpec act s hv,
   fun act _ s hv => frameVars_disjoint_updates gcPacingRefcSpec act s hv⟩

theorem parker_pacing_mutants_preserve_oracles :
    negDpMissingDekkerFence.invariants = dekkerParkerSpec.invariants ∧
    negDpPermitRace.invariants = dekkerParkerSpec.invariants ∧
    negDpSkipWake.invariants = dekkerParkerSpec.invariants ∧
    negGprFreeWhileReaderAlive.invariants = gcPacingRefcSpec.invariants ∧
    negGprShareMutableBinary.invariants = gcPacingRefcSpec.invariants ∧
    negGprDropWithoutReleaseFence.invariants = gcPacingRefcSpec.invariants ∧
    negGprAllocWithoutPacingSlice.invariants = gcPacingRefcSpec.invariants ∧
    negGprPhantomAllocUnaccounted.invariants = gcPacingRefcSpec.invariants ∧
    negGprNonAtomicWorkCounterDrift.invariants = gcPacingRefcSpec.invariants := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (QntSpec.deriveMutant_preserves_oracle dekkerParkerSpec _ _
      (by simp [QntSpec.dropActionGuard_oraclePreserving])).2
  · exact (QntSpec.deriveMutant_preserves_oracle dekkerParkerSpec _ _
      (by simp [QntSpec.dropActionGuard_oraclePreserving])).2
  · exact (QntSpec.deriveMutant_preserves_oracle dekkerParkerSpec _ _
      (by simp [QntSpec.replaceActionUpdate_oraclePreserving])).2
  · exact (QntSpec.deriveMutant_preserves_oracle gcPacingRefcSpec _ _
      (by simp [QntSpec.overrideAction_oraclePreserving])).2
  · exact (QntSpec.deriveMutant_preserves_oracle gcPacingRefcSpec _ _
      (by simp [QntSpec.injectAction_oraclePreserving])).2
  · exact (QntSpec.deriveMutant_preserves_oracle gcPacingRefcSpec _ _
      (by simp [QntSpec.overrideAction_oraclePreserving])).2
  · exact (QntSpec.deriveMutant_preserves_oracle gcPacingRefcSpec _ _
      (by simp [QntSpec.overrideAction_oraclePreserving])).2
  · exact (QntSpec.deriveMutant_preserves_oracle gcPacingRefcSpec _ _
      (by simp [QntSpec.overrideAction_oraclePreserving])).2
  · exact (QntSpec.deriveMutant_preserves_oracle gcPacingRefcSpec _ _
      (by simp [QntSpec.overrideAction_oraclePreserving])).2

end Gambit.Common.PooQuintModernParkerPacing
