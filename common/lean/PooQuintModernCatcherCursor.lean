import PooQuintTraits

/-!
  POO-Managed Split PR Tracks Domain Quint Specifications (`GambitProductionQuint`):
  Catcher Settlement Escrow, Collector Ticket/Cleanup Ingress, and Frame Cursor Roots.

  Migrates three pure-scalar `pr-tracks/*/quint/` interleaving specifications onto
  `LeanPoo.Quint` (`QntSpec.Mixin`, `composeSpecByC4`, `QntSpec.deriveMutant`, and
  `BoundedQuintProjection`) with zero hand-copied frame conditions and zero `sed` mutants.
-/

namespace Gambit.Common.PooQuintModernCatcherCursor

open LeanPoo.Prototype
open LeanPoo.Object
open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open LeanPoo.Quint
open Gambit.Common.OwnershipAndPublication
open Gambit.Common.SafepointAndContextBoundary
open Gambit.Common.PooQuintTraits

@[inline] private def v (name : String) : QntExpr := .var name

inductive CatcherCursorSuite
  | catcherSettlement
  | collectorTicketIngress
  | frameCursorRoots
  deriving DecidableEq

instance : C4Dispatch CatcherCursorSuite where
  precedence
    | .catcherSettlement => ["catcher_release", "catcher_escrow_grace"]
    | .collectorTicketIngress => ["collector_ticket_fifo", "cleanup_ingress_debt", "detachment_cert"]
    | .frameCursorRoots => ["frame_cursor_roots"]

/-! ## 4. `catcher_settlement_escrow_interleaving` (2 POO Layers + 3 Mutants) -/

def catcherReleaseLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_release_order",
            expr := (v "outer_before_inner").not } ],
      QntSpec.addActions
        [ { name := "commit_inner_release",
            guards := [(v "inner_refs").gt (.int 0)],
            updates := [("inner_refs", (v "inner_refs").sub (.int 1))] },
          { name := "commit_outer_release",
            guards := [(v "outer_refs").gt (.int 0), (v "inner_refs").eq (.int 0)],
            updates :=
              [ ("outer_before_inner", (v "outer_before_inner").or ((v "inner_refs").gt (.int 0))),
                ("outer_refs", (v "outer_refs").sub (.int 1)) ] } ],
      QntSpec.addVars
        [ { name := "inner_refs", ty := .int, init := .int 1 },
          { name := "outer_refs", ty := .int, init := .int 1 },
          { name := "outer_before_inner", ty := .bool, init := .bool false } ] ]

def catcherEscrowGraceLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_escrow_grace",
            expr := ((v "premature_descriptor_retire").not).and
              (((v "roots_retired_while_open").not).and
                (((v "descriptor_live").not).implies
                  ((v "grace_acked").and (((v "inner_refs").eq (.int 0)).and ((v "outer_refs").eq (.int 0)))))) } ],
      QntSpec.addActions
        [ { name := "close_root_admission",
            guards := [v "admission_open"],
            updates := [("admission_open", .bool false)] },
          { name := "retire_roots",
            guards := [(v "roots_retired").not, (v "admission_open").not],
            updates :=
              [ ("roots_retired_while_open", (v "roots_retired_while_open").or (v "admission_open")),
                ("roots_retired", .bool true) ] },
          { name := "ack_descriptor_grace",
            guards := [v "roots_retired", (v "grace_acked").not],
            updates := [("grace_acked", .bool true)] },
          { name := "retire_descriptor",
            guards :=
              [ v "descriptor_live",
                (v "grace_acked").and (((v "inner_refs").eq (.int 0)).and ((v "outer_refs").eq (.int 0))) ],
            updates :=
              [ ("premature_descriptor_retire",
                  ((v "premature_descriptor_retire").or ((v "grace_acked").not)).or
                    (((v "inner_refs").gt (.int 0)).or ((v "outer_refs").gt (.int 0)))),
                ("descriptor_live", .bool false) ] },
          { name := "stutter",
            guards := [],
            updates := [] } ],
      QntSpec.addVars
        [ { name := "admission_open", ty := .bool, init := .bool true },
          { name := "roots_retired", ty := .bool, init := .bool false },
          { name := "grace_acked", ty := .bool, init := .bool false },
          { name := "descriptor_live", ty := .bool, init := .bool true },
          { name := "premature_descriptor_retire", ty := .bool, init := .bool false },
          { name := "roots_retired_while_open", ty := .bool, init := .bool false } ] ]

private def catcherSettlementRegistry : List (String × QntSpec.Mixin) :=
  [ ("catcher_release", catcherReleaseLayer),
    ("catcher_escrow_grace", catcherEscrowGraceLayer) ]

def catcherSettlementSpec : QntSpec :=
  composeSpecByC4 catcherSettlementRegistry CatcherCursorSuite.catcherSettlement
    (QntSpec.empty "catcher_settlement_escrow_interleaving")

def negCatcherPrematureRetire : QntSpec :=
  QntSpec.deriveMutant catcherSettlementSpec "neg_catcher_premature_retire"
    [QntSpec.dropActionGuard "retire_descriptor" 1]

def negCatcherOuterBeforeInner : QntSpec :=
  QntSpec.deriveMutant catcherSettlementSpec "neg_catcher_outer_before_inner"
    [QntSpec.dropActionGuard "commit_outer_release" 1]

def negCatcherRetireRootsWhileOpen : QntSpec :=
  QntSpec.deriveMutant catcherSettlementSpec "neg_catcher_retire_roots_while_open"
    [QntSpec.dropActionGuard "retire_roots" 1]

def catcherSettlementProjection :
    BoundedQuintProjection SafepointLockState SafepointLockEffect where
  protocol := safepointLockProtocol
  positiveSpec := catcherSettlementSpec
  mutants :=
    [ negCatcherPrematureRetire,
      negCatcherOuterBeforeInner,
      negCatcherRetireRootsWhileOpen ]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintModernCatcherCursor.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Multi-actor interleaving specification for Catcher Settlement, Escrow & GC Grace\n" ++
    "// (inner/outer release ordering, root admission closure, grace ack, descriptor retire)."

/-! ## 5. `collector_ticket_cleanup_ingress_interleaving` (3 POO Layers + 3 Mutants) -/

def collectorTicketFifoLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_ticket_fifo",
            expr := (v "serving").le (v "ticket_head") } ],
      QntSpec.addActions
        [ { name := "claim_ticket",
            guards := [(v "ticket_head").lt (.int 2)],
            updates := [("ticket_head", (v "ticket_head").add (.int 1))] },
          { name := "serve_ticket",
            guards := [(v "serving").lt (v "ticket_head")],
            updates := [("serving", (v "serving").add (.int 1))] } ],
      QntSpec.addVars
        [ { name := "serving", ty := .int, init := .int 0 },
          { name := "ticket_head", ty := .int, init := .int 0 } ] ]

def cleanupIngressDebtLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_child_outer",
            expr := ((v "child").gt (.int 0)).implies ((v "outer").gt (.int 0)) },
          { name := "inv_retire_drained",
            expr := (v "retired").implies
              (((v "outer").eq (.int 0)).and (((v "child").eq (.int 0)).and ((v "result_debt").eq (.int 0)))) } ],
      QntSpec.addActions
        [ { name := "settle_child",
            guards := [(v "child").gt (.int 0)],
            updates := [("child", .int 0)] },
          { name := "settle_outer",
            guards := [(v "outer").gt (.int 0), (v "child").eq (.int 0)],
            updates := [("outer", .int 0)] },
          { name := "pay_debt",
            guards := [(v "result_debt").gt (.int 0)],
            updates := [("result_debt", .int 0)] },
          { name := "retire_ingress",
            guards :=
              [ (v "retired").not,
                (v "outer").eq (.int 0),
                (v "child").eq (.int 0),
                (v "result_debt").eq (.int 0) ],
            updates := [("retired", .bool true)] } ],
      QntSpec.addVars
        [ { name := "outer", ty := .int, init := .int 1 },
          { name := "child", ty := .int, init := .int 1 },
          { name := "result_debt", ty := .int, init := .int 1 },
          { name := "retired", ty := .bool, init := .bool false } ] ]

def detachmentCertLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_free_certified",
            expr := (v "freed").implies (((v "cert_layout").eq (v "layout")).and ((v "active").eq (.int 0))) } ],
      QntSpec.addActions
        [ { name := "drain_active",
            guards := [(v "active").gt (.int 0)],
            updates := [("active", .int 0)] },
          { name := "issue_cert",
            guards := [(v "active").eq (.int 0), (v "cert_layout").ne (v "layout")],
            updates := [("cert_layout", v "layout")] },
          { name := "free_detached",
            guards :=
              [ (v "freed").not,
                ((v "cert_layout").eq (v "layout")).and ((v "active").eq (.int 0)) ],
            updates := [("freed", .bool true)] },
          { name := "stutter",
            guards := [],
            updates := [] } ],
      QntSpec.addVars
        [ { name := "layout", ty := .int, init := .int 1 },
          { name := "cert_layout", ty := .int, init := .int 0 },
          { name := "active", ty := .int, init := .int 1 },
          { name := "freed", ty := .bool, init := .bool false } ] ]

private def collectorTicketIngressRegistry : List (String × QntSpec.Mixin) :=
  [ ("collector_ticket_fifo", collectorTicketFifoLayer),
    ("cleanup_ingress_debt", cleanupIngressDebtLayer),
    ("detachment_cert", detachmentCertLayer) ]

def collectorTicketIngressSpec : QntSpec :=
  composeSpecByC4 collectorTicketIngressRegistry CatcherCursorSuite.collectorTicketIngress
    (QntSpec.empty "collector_ticket_cleanup_ingress_interleaving")

def negCtiRetireWithDebt : QntSpec :=
  QntSpec.deriveMutant collectorTicketIngressSpec "neg_cti_retire_with_debt"
    [QntSpec.dropActionGuard "retire_ingress" 3]

def negCtiFreeWithoutCert : QntSpec :=
  QntSpec.deriveMutant collectorTicketIngressSpec "neg_cti_free_without_cert"
    [QntSpec.dropActionGuard "free_detached" 1]

def negCtiServePastHead : QntSpec :=
  QntSpec.deriveMutant collectorTicketIngressSpec "neg_cti_serve_past_head"
    [ QntSpec.overrideAction "serve_ticket" fun a =>
        { a with guards := [(v "serving").lt (.int 2)] } ]

def collectorTicketIngressProjection :
    BoundedQuintProjection RefcountState RefcountEffect where
  protocol := refcountReclamationProtocol
  positiveSpec := collectorTicketIngressSpec
  mutants :=
    [ negCtiRetireWithDebt,
      negCtiFreeWithoutCert,
      negCtiServePastHead ]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintModernCatcherCursor.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Multi-actor interleaving model for collector FIFO ticket claim,\n" ++
    "// cleanup-ingress retirement gating, and detachment certificate validation (3 POO mutants)."

/-! ## 6. `frame_cursor_roots_interleaving` (1 POO Layer + 3 Mutants) -/

def frameCursorRootsLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_cursor_bounds",
            expr := ((v "scanned_roots").le (v "cursor_pos")).and ((v "cursor_pos").le (.int 3)) },
          { name := "inv_scan_sealed",
            expr := (v "scan_complete").implies
              ((v "frame_sealed").and ((v "scanned_roots").eq (v "cursor_pos"))) } ],
      QntSpec.addActions
        [ { name := "push_word",
            guards :=
              [ (v "frame_sealed").not,
                (v "cursor_pos").lt (.int 3),
                (v "cursor_pos").le (.int 3) ],
            updates := [("cursor_pos", (v "cursor_pos").add (.int 1))] },
          { name := "seal_frame",
            guards := [(v "frame_sealed").not],
            updates := [("frame_sealed", .bool true)] },
          { name := "scan_one_root",
            guards := [v "frame_sealed", (v "scanned_roots").lt (v "cursor_pos")],
            updates := [("scanned_roots", (v "scanned_roots").add (.int 1))] },
          { name := "finish_scan",
            guards :=
              [ (v "scan_complete").not,
                (v "frame_sealed").and ((v "scanned_roots").eq (v "cursor_pos")) ],
            updates := [("scan_complete", .bool true)] },
          { name := "stutter",
            guards := [],
            updates := [] } ],
      QntSpec.addVars
        [ { name := "cursor_pos", ty := .int, init := .int 0 },
          { name := "scanned_roots", ty := .int, init := .int 0 },
          { name := "frame_sealed", ty := .bool, init := .bool false },
          { name := "scan_complete", ty := .bool, init := .bool false } ] ]

private def frameCursorRootsRegistry : List (String × QntSpec.Mixin) :=
  [("frame_cursor_roots", frameCursorRootsLayer)]

def frameCursorRootsSpec : QntSpec :=
  composeSpecByC4 frameCursorRootsRegistry CatcherCursorSuite.frameCursorRoots
    (QntSpec.empty "frame_cursor_roots_interleaving")

def negFcrOverflowCursor : QntSpec :=
  QntSpec.deriveMutant frameCursorRootsSpec "neg_fcr_overflow_cursor"
    [QntSpec.dropActionGuard "push_word" 1]

def negFcrPushAfterSeal : QntSpec :=
  QntSpec.deriveMutant frameCursorRootsSpec "neg_fcr_push_after_seal"
    [QntSpec.dropActionGuard "push_word" 0]

def negFcrFinishBeforeSeal : QntSpec :=
  QntSpec.deriveMutant frameCursorRootsSpec "neg_fcr_finish_before_seal"
    [QntSpec.dropActionGuard "finish_scan" 1]

def frameCursorRootsProjection :
    BoundedQuintProjection SafepointLockState SafepointLockEffect where
  protocol := safepointLockProtocol
  positiveSpec := frameCursorRootsSpec
  mutants :=
    [ negFcrOverflowCursor,
      negFcrPushAfterSeal,
      negFcrFinishBeforeSeal ]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintModernCatcherCursor.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Finite-state interleaving model for frame cursor native bounds and sealed root scan\n" ++
    "// (3 POO-derived mutants, zero `sed`)."


/-! ## Oracle Preservation & Frame Soundness Theorems -/

theorem modern_catcher_cursor_frame_sound :
    ((∀ act ∈ catcherSettlementSpec.actions, ∀ s ∈ catcherSettlementSpec.frameVars act, s ∉ act.updatedVars) ∧
     (∀ act ∈ catcherSettlementSpec.actions, ∀ s ∈ catcherSettlementSpec.vars,
       s.name ∈ act.updatedVars ∨ s.name ∈ catcherSettlementSpec.frameVars act)) ∧
    ((∀ act ∈ collectorTicketIngressSpec.actions, ∀ s ∈ collectorTicketIngressSpec.frameVars act, s ∉ act.updatedVars) ∧
     (∀ act ∈ collectorTicketIngressSpec.actions, ∀ s ∈ collectorTicketIngressSpec.vars,
       s.name ∈ act.updatedVars ∨ s.name ∈ collectorTicketIngressSpec.frameVars act)) ∧
    ((∀ act ∈ frameCursorRootsSpec.actions, ∀ s ∈ frameCursorRootsSpec.frameVars act, s ∉ act.updatedVars) ∧
     (∀ act ∈ frameCursorRootsSpec.actions, ∀ s ∈ frameCursorRootsSpec.vars,
       s.name ∈ act.updatedVars ∨ s.name ∈ frameCursorRootsSpec.frameVars act)) :=
  ⟨⟨fun act _ s hv => frameVars_disjoint_updates catcherSettlementSpec act s hv,
    fun act _ s hv => frameVars_cover_all_vars catcherSettlementSpec act s hv⟩,
   ⟨fun act _ s hv => frameVars_disjoint_updates collectorTicketIngressSpec act s hv,
    fun act _ s hv => frameVars_cover_all_vars collectorTicketIngressSpec act s hv⟩,
   ⟨fun act _ s hv => frameVars_disjoint_updates frameCursorRootsSpec act s hv,
    fun act _ s hv => frameVars_cover_all_vars frameCursorRootsSpec act s hv⟩⟩

theorem modern_catcher_cursor_mutants_preserve_oracles :
    (negCatcherPrematureRetire.vars = catcherSettlementSpec.vars ∧
      negCatcherPrematureRetire.invariants = catcherSettlementSpec.invariants) ∧
    (negCatcherOuterBeforeInner.vars = catcherSettlementSpec.vars ∧
      negCatcherOuterBeforeInner.invariants = catcherSettlementSpec.invariants) ∧
    (negCatcherRetireRootsWhileOpen.vars = catcherSettlementSpec.vars ∧
      negCatcherRetireRootsWhileOpen.invariants = catcherSettlementSpec.invariants) ∧
    (negCtiRetireWithDebt.vars = collectorTicketIngressSpec.vars ∧
      negCtiRetireWithDebt.invariants = collectorTicketIngressSpec.invariants) ∧
    (negCtiFreeWithoutCert.vars = collectorTicketIngressSpec.vars ∧
      negCtiFreeWithoutCert.invariants = collectorTicketIngressSpec.invariants) ∧
    (negCtiServePastHead.vars = collectorTicketIngressSpec.vars ∧
      negCtiServePastHead.invariants = collectorTicketIngressSpec.invariants) ∧
    (negFcrOverflowCursor.vars = frameCursorRootsSpec.vars ∧
      negFcrOverflowCursor.invariants = frameCursorRootsSpec.invariants) ∧
    (negFcrPushAfterSeal.vars = frameCursorRootsSpec.vars ∧
      negFcrPushAfterSeal.invariants = frameCursorRootsSpec.invariants) ∧
    (negFcrFinishBeforeSeal.vars = frameCursorRootsSpec.vars ∧
      negFcrFinishBeforeSeal.invariants = frameCursorRootsSpec.invariants) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm; simp only [List.mem_singleton] at hm; subst hm; exact QntSpec.dropActionGuard_oraclePreserving _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm; simp only [List.mem_singleton] at hm; subst hm; exact QntSpec.dropActionGuard_oraclePreserving _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm; simp only [List.mem_singleton] at hm; subst hm; exact QntSpec.dropActionGuard_oraclePreserving _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm; simp only [List.mem_singleton] at hm; subst hm; exact QntSpec.dropActionGuard_oraclePreserving _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm; simp only [List.mem_singleton] at hm; subst hm; exact QntSpec.dropActionGuard_oraclePreserving _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm; simp only [List.mem_singleton] at hm; subst hm; exact QntSpec.overrideAction_oraclePreserving _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm; simp only [List.mem_singleton] at hm; subst hm; exact QntSpec.dropActionGuard_oraclePreserving _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm; simp only [List.mem_singleton] at hm; subst hm; exact QntSpec.dropActionGuard_oraclePreserving _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm; simp only [List.mem_singleton] at hm; subst hm; exact QntSpec.dropActionGuard_oraclePreserving _ _

end Gambit.Common.PooQuintModernCatcherCursor
