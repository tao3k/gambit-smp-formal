import PooQuintTraits

/-!
  POO-Managed Split PR Tracks Domain Quint Specifications (`GambitProductionQuint`):
  Runtime TLS Readiness & Image Enrollment, Scheme-Function Admission Section
  Leases, and Allocation Ticket Capture Lifecycle.

  Migrates three `pr-tracks/*/quint/` specs onto `LeanPoo.Quint` using
  reusable `PooQuintTraits` combinators and string-typed state variables, with
  automatic frame synthesis, Lean kernel `rfl` executability, and 9 POO mutants.
-/

namespace Gambit.Common.PooQuintModernTlsSfunAlloc

open LeanPoo.Prototype
open LeanPoo.Object
open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open LeanPoo.Quint
open Gambit.Common.OwnershipAndPublication
open Gambit.Common.SafepointAndContextBoundary
open Gambit.Common.PooQuintTraits

@[inline] private def v (name : String) : QntExpr := .var name

inductive TlsSfunAllocSuite
  | runtimeTlsImage
  | sfunAdmissionLeases
  | allocationTicketCapture
  deriving DecidableEq

instance : C4Dispatch TlsSfunAllocSuite where
  precedence
    | .runtimeTlsImage => ["runtime_tls_image"]
    | .sfunAdmissionLeases => ["sfun_admission_leases"]
    | .allocationTicketCapture => ["allocation_ticket_capture"]

/-! ## 1. `runtime_tls_image_interleaving` (1 POO Layer + 3 Mutants) -/

def runtimeTlsImageLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_fast_not_closing",
            expr := ((v "fast_published").implies (v "cache_published")).and
              (safepointLockInvExpr
                (QntExpr.ite (v "fast_published") (.int 1) (.int 0))
                (v "global_closing") (.bool false)) },
          { name := "inv_finalizer_drained",
            expr := ((v "finalizer_done").implies (v "global_closing")).and
              (safepointLockInvExpr
                (((v "late_tsd_pending").add (v "active_images")).add
                  (QntExpr.ite (v "fast_published") (.int 1) (.int 0)))
                (v "finalizer_done") (.bool false)) } ],
      QntSpec.addActions
        [ { name := "publish_runtime",
            guards := [(v "runtime_published").not],
            updates := [("runtime_published", .bool true)] },
          { name := "publish_cache",
            guards := [v "runtime_published", (v "cache_published").not],
            updates := [("cache_published", .bool true)] },
          { name := "publish_fast",
            guards :=
              [ v "cache_published", (v "fast_published").not, (v "global_closing").not ],
            updates := [("fast_published", .bool true)] },
          { name := "enroll_image",
            guards :=
              [ v "runtime_published", (v "active_images").lt (.int 2),
                (v "global_closing").not ],
            updates := [("active_images", (v "active_images").add (.int 1))] },
          { name := "unload_image",
            guards := [(v "active_images").gt (.int 0)],
            updates := [("active_images", (v "active_images").sub (.int 1))] },
          { name := "begin_global_close",
            guards := [v "runtime_published", (v "global_closing").not],
            updates := [("global_closing", .bool true), ("fast_published", .bool false)] },
          { name := "derive_late_tsd",
            guards :=
              [ v "global_closing", (v "finalizer_done").not,
                (v "late_tsd_pending").lt (.int 2) ],
            updates := [("late_tsd_pending", (v "late_tsd_pending").add (.int 1))] },
          { name := "drain_late_tsd",
            guards := [(v "late_tsd_pending").gt (.int 0)],
            updates := [("late_tsd_pending", (v "late_tsd_pending").sub (.int 1))] },
          { name := "finish_finalizer",
            guards :=
              [ v "global_closing", (v "finalizer_done").not,
                (((v "late_tsd_pending").eq (.int 0)).and ((v "fast_published").not)).and
                  ((v "active_images").eq (.int 0)) ],
            updates := [("finalizer_done", .bool true)] },
          { name := "stutter", guards := [], updates := [] } ],
      QntSpec.addVars
        [ { name := "runtime_published", ty := .bool, init := .bool false },
          { name := "cache_published", ty := .bool, init := .bool false },
          { name := "fast_published", ty := .bool, init := .bool false },
          { name := "global_closing", ty := .bool, init := .bool false },
          { name := "late_tsd_pending", ty := .int, init := .int 0 },
          { name := "active_images", ty := .int, init := .int 0 },
          { name := "finalizer_done", ty := .bool, init := .bool false } ] ]

private def runtimeTlsImageRegistry : List (String × QntSpec.Mixin) :=
  [("runtime_tls_image", runtimeTlsImageLayer)]

def runtimeTlsImageSpec : QntSpec :=
  composeSpecByC4 runtimeTlsImageRegistry TlsSfunAllocSuite.runtimeTlsImage
    (QntSpec.empty "runtime_tls_image_interleaving")

def negRtFastDuringClose : QntSpec :=
  QntSpec.deriveMutant runtimeTlsImageSpec "neg_rt_fast_during_close"
    [QntSpec.dropActionGuard "publish_fast" 2]

def negRtEnrollAfterClose : QntSpec :=
  QntSpec.deriveMutant runtimeTlsImageSpec "neg_rt_enroll_after_close"
    [QntSpec.dropActionGuard "enroll_image" 2]

def negRtFinalizeUndrained : QntSpec :=
  QntSpec.deriveMutant runtimeTlsImageSpec "neg_rt_finalize_undrained"
    [QntSpec.dropActionGuard "finish_finalizer" 2]

def runtimeTlsImageProjection :
    BoundedQuintProjection PublicationState PublicationEffect where
  protocol := monotonicPublicationProtocol
  positiveSpec := runtimeTlsImageSpec
  mutants := [negRtFastDuringClose, negRtEnrollAfterClose, negRtFinalizeUndrained]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintModernTlsSfunAlloc.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Runtime TLS Readiness Initialization/Finalization & Image Enrollment (3 POO mutants)."

/-! ## 2. `sfun_admission_leases_interleaving` (1 POO Layer + 3 Mutants) -/

def sfunAdmissionLeasesLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_delivered_clean",
            expr := (v "delivered").implies ((v "body_done").and ((v "marker_held").not)) },
          { name := "inv_guard_closed_clean",
            expr := (v "guard_closed").implies ((v "marker_held").not) },
          { name := "inv_section_retired_clean",
            expr := refcountReclamationInvExpr
              ((v "guard_closed").not)
              (v "active_leases")
              (v "section_retired")
              (QntExpr.ite (v "section_retired") (.int 1) (.int 0))
              (.bool false) } ],
      QntSpec.addActions
        [ { name := "acquire_lease",
            guards := [(v "section_retired").not, (v "active_leases").lt (.int 2)],
            updates := [("active_leases", (v "active_leases").add (.int 1))] },
          { name := "release_lease",
            guards := [(v "active_leases").gt (.int 0)],
            updates := [("active_leases", (v "active_leases").sub (.int 1))] },
          { name := "reserve_and_ack",
            guards :=
              [ (v "section_retired").not, (v "guard_closed").not,
                (v "handoff_acked").not ],
            updates := [("guard_reserved", .bool true), ("handoff_acked", .bool true)] },
          { name := "alloc_marker_and_run_body",
            guards :=
              [ v "handoff_acked", (v "guard_closed").not,
                (v "marker_held").not, (v "delivered").not ],
            updates := [("marker_held", .bool true), ("body_done", .bool true)] },
          { name := "release_marker",
            guards := [v "marker_held"],
            updates := [("marker_held", .bool false)] },
          { name := "deliver_result",
            guards := [v "body_done", (v "delivered").not, (v "marker_held").not],
            updates := [("delivered", .bool true)] },
          { name := "close_guard",
            guards := [(v "guard_closed").not, (v "marker_held").not],
            updates := [("guard_closed", .bool true)] },
          { name := "retire_section",
            guards :=
              [ (v "section_retired").not,
                ((v "active_leases").eq (.int 0)).and (v "guard_closed") ],
            updates := [("section_retired", .bool true)] },
          { name := "stutter", guards := [], updates := [] } ],
      QntSpec.addVars
        [ { name := "active_leases", ty := .int, init := .int 0 },
          { name := "guard_reserved", ty := .bool, init := .bool false },
          { name := "handoff_acked", ty := .bool, init := .bool false },
          { name := "marker_held", ty := .bool, init := .bool false },
          { name := "body_done", ty := .bool, init := .bool false },
          { name := "delivered", ty := .bool, init := .bool false },
          { name := "guard_closed", ty := .bool, init := .bool false },
          { name := "section_retired", ty := .bool, init := .bool false } ] ]

private def sfunAdmissionLeasesRegistry : List (String × QntSpec.Mixin) :=
  [("sfun_admission_leases", sfunAdmissionLeasesLayer)]

def sfunAdmissionLeasesSpec : QntSpec :=
  composeSpecByC4 sfunAdmissionLeasesRegistry TlsSfunAllocSuite.sfunAdmissionLeases
    (QntSpec.empty "sfun_admission_leases_interleaving")

def negSfDeliverWithMarker : QntSpec :=
  QntSpec.deriveMutant sfunAdmissionLeasesSpec "neg_sf_deliver_with_marker"
    [QntSpec.dropActionGuard "deliver_result" 2]

def negSfCloseGuardWithMarker : QntSpec :=
  QntSpec.deriveMutant sfunAdmissionLeasesSpec "neg_sf_close_guard_with_marker"
    [QntSpec.dropActionGuard "close_guard" 1]

def negSfRetireWithLeases : QntSpec :=
  QntSpec.deriveMutant sfunAdmissionLeasesSpec "neg_sf_retire_with_leases"
    [QntSpec.dropActionGuard "retire_section" 1]

def sfunAdmissionLeasesProjection :
    BoundedQuintProjection RefcountState RefcountEffect where
  protocol := refcountReclamationProtocol
  positiveSpec := sfunAdmissionLeasesSpec
  mutants := [negSfDeliverWithMarker, negSfCloseGuardWithMarker, negSfRetireWithLeases]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintModernTlsSfunAlloc.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Scheme-Function Admission Lifecycle & Section Leases Custody (3 POO mutants)."

/-! ## 3. `allocation_ticket_capture_interleaving` (1 POO Layer + 3 Mutants) -/

def allocationTicketCaptureLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_no_commit_and_private_free",
            expr := ((v "committed_in_index").and ((v "private_free_count").gt (.int 0))).not },
          { name := "inv_at_most_once_terminal",
            expr := ((v "commit_count").le (.int 1)).and
              ((v "private_free_count").le (.int 1)) } ],
      QntSpec.addActions
        [ { name := "issue_ticket",
            guards := [(v "ticket_state").eq (.str "idle")],
            updates := [("ticket_state", .str "issued")] },
          { name := "capture_return",
            guards := [(v "ticket_state").eq (.str "issued")],
            updates := [("ticket_state", .str "captured")] },
          { name := "outcome_becomes_unknown_committed",
            guards := [(v "ticket_state").eq (.str "captured")],
            updates :=
              [ ("ticket_state", .str "unknown"),
                ("committed_in_index", .bool true),
                ("commit_count", (v "commit_count").add (.int 1)) ] },
          { name := "outcome_becomes_unknown_absent",
            guards := [(v "ticket_state").eq (.str "captured")],
            updates :=
              [ ("ticket_state", .str "unknown"),
                ("committed_in_index", .bool false) ] },
          { name := "commit_captured",
            guards := [(v "ticket_state").eq (.str "captured")],
            updates :=
              [ ("ticket_state", .str "committed"),
                ("committed_in_index", .bool true),
                ("commit_count", (v "commit_count").add (.int 1)) ] },
          { name := "resolve_unknown_committed",
            guards := [(v "ticket_state").eq (.str "unknown"), v "committed_in_index"],
            updates := [("ticket_state", .str "committed")] },
          { name := "resolve_unknown_absent",
            guards := [(v "ticket_state").eq (.str "unknown"), (v "committed_in_index").not],
            updates :=
              [ ("ticket_state", .str "freed"),
                ("private_free_count", (v "private_free_count").add (.int 1)) ] },
          { name := "private_free_attempt",
            guards := [(v "ticket_state").eq (.str "captured")],
            updates :=
              [ ("ticket_state", .str "freed"),
                ("private_free_count", (v "private_free_count").add (.int 1)) ] },
          { name := "stutter", guards := [], updates := [] } ],
      QntSpec.addVars
        [ { name := "ticket_state", ty := .str, init := .str "idle" },
          { name := "committed_in_index", ty := .bool, init := .bool false },
          { name := "private_free_count", ty := .int, init := .int 0 },
          { name := "commit_count", ty := .int, init := .int 0 } ] ]

private def allocationTicketCaptureRegistry : List (String × QntSpec.Mixin) :=
  [("allocation_ticket_capture", allocationTicketCaptureLayer)]

def allocationTicketCaptureSpec : QntSpec :=
  composeSpecByC4 allocationTicketCaptureRegistry TlsSfunAllocSuite.allocationTicketCapture
    (QntSpec.empty "allocation_ticket_capture_interleaving")

def negAtPrivateFreeWhileUnknown : QntSpec :=
  QntSpec.deriveMutant allocationTicketCaptureSpec "neg_at_private_free_while_unknown"
    [ QntSpec.overrideAction "private_free_attempt" fun a =>
        { a with guards :=
            [((v "ticket_state").eq (.str "captured")).or
              ((v "ticket_state").eq (.str "unknown"))] } ]

def negAtBlindCommitUnknown : QntSpec :=
  QntSpec.deriveMutant allocationTicketCaptureSpec "neg_at_blind_commit_unknown"
    [ QntSpec.injectAction
        { name := "blind_commit_unknown",
          guards := [(v "ticket_state").eq (.str "unknown")],
          updates :=
            [ ("ticket_state", .str "committed"),
              ("committed_in_index", .bool true),
              ("commit_count", (v "commit_count").add (.int 1)) ] } ]

def negAtDoublePrivateFree : QntSpec :=
  QntSpec.deriveMutant allocationTicketCaptureSpec "neg_at_double_private_free"
    [ QntSpec.injectAction
        { name := "duplicate_private_free",
          guards := [(v "ticket_state").eq (.str "freed")],
          updates :=
            [ ("ticket_state", .str "freed"),
              ("private_free_count", (v "private_free_count").add (.int 1)) ] } ]

def allocationTicketCaptureProjection :
    BoundedQuintProjection OwnershipTransferState OwnershipTransferEffect where
  protocol := ownershipTransferProtocol
  positiveSpec := allocationTicketCaptureSpec
  mutants :=
    [ negAtPrivateFreeWhileUnknown,
      negAtBlindCommitUnknown,
      negAtDoublePrivateFree ]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintModernTlsSfunAlloc.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Allocation Ticket & Capture lifecycle: unknown-outcome resolution, commit\n" ++
    "// publication, and private-free abort (3 POO-derived mutants, zero `sed`)."

/-! ## 4. Kernel-Checked Frame Coverage & Mutant Oracle-Preservation Proofs -/

theorem tls_sfun_alloc_frames_sound :
    (∀ act ∈ runtimeTlsImageSpec.actions, ∀ s,
      s ∈ runtimeTlsImageSpec.frameVars act → s ∉ act.updatedVars) ∧
    (∀ act ∈ sfunAdmissionLeasesSpec.actions, ∀ s,
      s ∈ sfunAdmissionLeasesSpec.frameVars act → s ∉ act.updatedVars) ∧
    (∀ act ∈ allocationTicketCaptureSpec.actions, ∀ s,
      s ∈ allocationTicketCaptureSpec.frameVars act → s ∉ act.updatedVars) :=
  ⟨fun act _ s hv => frameVars_disjoint_updates runtimeTlsImageSpec act s hv,
   fun act _ s hv => frameVars_disjoint_updates sfunAdmissionLeasesSpec act s hv,
   fun act _ s hv => frameVars_disjoint_updates allocationTicketCaptureSpec act s hv⟩

theorem tls_sfun_alloc_mutants_preserve_oracles :
    negRtFastDuringClose.invariants = runtimeTlsImageSpec.invariants ∧
    negRtEnrollAfterClose.invariants = runtimeTlsImageSpec.invariants ∧
    negRtFinalizeUndrained.invariants = runtimeTlsImageSpec.invariants ∧
    negSfDeliverWithMarker.invariants = sfunAdmissionLeasesSpec.invariants ∧
    negSfCloseGuardWithMarker.invariants = sfunAdmissionLeasesSpec.invariants ∧
    negSfRetireWithLeases.invariants = sfunAdmissionLeasesSpec.invariants ∧
    negAtPrivateFreeWhileUnknown.invariants = allocationTicketCaptureSpec.invariants ∧
    negAtBlindCommitUnknown.invariants = allocationTicketCaptureSpec.invariants ∧
    negAtDoublePrivateFree.invariants = allocationTicketCaptureSpec.invariants := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (QntSpec.deriveMutant_preserves_oracle runtimeTlsImageSpec _ _
      (by simp [QntSpec.dropActionGuard_oraclePreserving])).2
  · exact (QntSpec.deriveMutant_preserves_oracle runtimeTlsImageSpec _ _
      (by simp [QntSpec.dropActionGuard_oraclePreserving])).2
  · exact (QntSpec.deriveMutant_preserves_oracle runtimeTlsImageSpec _ _
      (by simp [QntSpec.dropActionGuard_oraclePreserving])).2
  · exact (QntSpec.deriveMutant_preserves_oracle sfunAdmissionLeasesSpec _ _
      (by simp [QntSpec.dropActionGuard_oraclePreserving])).2
  · exact (QntSpec.deriveMutant_preserves_oracle sfunAdmissionLeasesSpec _ _
      (by simp [QntSpec.dropActionGuard_oraclePreserving])).2
  · exact (QntSpec.deriveMutant_preserves_oracle sfunAdmissionLeasesSpec _ _
      (by simp [QntSpec.dropActionGuard_oraclePreserving])).2
  · exact (QntSpec.deriveMutant_preserves_oracle allocationTicketCaptureSpec _ _
      (by simp [QntSpec.overrideAction_oraclePreserving])).2
  · exact (QntSpec.deriveMutant_preserves_oracle allocationTicketCaptureSpec _ _
      (by simp [QntSpec.injectAction_oraclePreserving])).2
  · exact (QntSpec.deriveMutant_preserves_oracle allocationTicketCaptureSpec _ _
      (by simp [QntSpec.injectAction_oraclePreserving])).2

end Gambit.Common.PooQuintModernTlsSfunAlloc
