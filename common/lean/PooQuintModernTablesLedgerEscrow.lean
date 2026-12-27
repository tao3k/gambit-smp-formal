import PooQuintTraits

/-!
  POO-Managed Split PR Tracks Domain Quint Specifications (`GambitProductionQuint`):
  Concurrent Tables/Queues, Delayed Ledger, and Escrow Critical Tail.

  Migrates three pure-scalar `pr-tracks/*/quint/` interleaving specifications onto
  `LeanPoo.Quint` (`QntSpec.Mixin`, `composeSpecByC4`, `QntSpec.deriveMutant`, and
  `BoundedQuintProjection`) with zero hand-copied frame conditions and zero `sed` mutants.
-/

namespace Gambit.Common.PooQuintModernTablesLedgerEscrow

open LeanPoo.Prototype
open LeanPoo.Object
open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open LeanPoo.Quint
open Gambit.Common.OwnershipAndPublication
open Gambit.Common.SafepointAndContextBoundary
open Gambit.Common.PooQuintTraits

@[inline] private def v (name : String) : QntExpr := .var name

inductive TablesLedgerEscrowSuite
  | concurrentTablesQueues
  | delayedLedger
  | escrowCriticalTail
  deriving DecidableEq

instance : C4Dispatch TablesLedgerEscrowSuite where
  precedence
    | .concurrentTablesQueues => ["lfq_segment", "ws_deque_slot", "weak_table_grow"]
    | .delayedLedger => ["delayed_ledger"]
    | .escrowCriticalTail => ["escrow_slots", "escape_copy_reclaim"]

/-! ## 1. `concurrent_tables_and_queues_contracts` (3 POO Layers + 3 Mutants) -/

def lfqSegmentLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_lfq_no_livelock",
            expr := (v "qSpunLivelock").not } ],
      QntSpec.addActions
        [ { name := "lfqAdvanceTail",
            guards := [(v "qTail").lt (.int 2)],
            updates := [("qTail", (v "qTail").add (.int 1))] },
          { name := "lfqDeqItem",
            guards := [(v "qHead").lt (v "qTail")],
            updates := [("qHead", (v "qHead").add (.int 1))] },
          { name := "lfqTryDeqUnlinked",
            guards := [(v "qHead").eq (.int 2), (v "qNextLinked").not],
            updates := [("qSpunLivelock", v "qSpunLivelock")] } ],
      QntSpec.addVars
        [ { name := "qHead", ty := .int, init := .int 0 },
          { name := "qTail", ty := .int, init := .int 0 },
          { name := "qNextLinked", ty := .bool, init := .bool false },
          { name := "qSpunLivelock", ty := .bool, init := .bool false } ] ]

def wsDequeSlotLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_dq_no_collision",
            expr := (v "dqSlotCollision").not } ],
      QntSpec.addActions
        [ { name := "dqOwnerPopAndThiefSteal",
            guards := [(v "dqBot").gt (v "dqTop")],
            updates :=
              [ ("dqBot", QntExpr.ite ((v "dqTop").lt ((v "dqBot").sub (.int 1)))
                  ((v "dqBot").sub (.int 1)) (v "dqBot")),
                ("dqSlotCollision", v "dqSlotCollision") ] } ],
      QntSpec.addVars
        [ { name := "dqTop", ty := .int, init := .int 0 },
          { name := "dqBot", ty := .int, init := .int 2 },
          { name := "dqSlotCollision", ty := .bool, init := .bool false } ] ]

def weakTableGrowLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_wt_no_loss",
            expr := ((v "wtLostLive").not).and ((v "wtLive").le (v "wtCap")) } ],
      QntSpec.addActions
        [ { name := "wtInsert",
            guards := [(v "wtLive").lt (.int 4)],
            updates :=
              [ ("wtLive", (v "wtLive").add (.int 1)),
                ("wtCap", QntExpr.ite ((v "wtLive").lt (v "wtCap"))
                  (v "wtCap") ((v "wtCap").add (v "wtCap"))),
                ("wtLostLive", v "wtLostLive") ] },
          { name := "stutter",
            guards := [],
            updates := [] } ],
      QntSpec.addVars
        [ { name := "wtLive", ty := .int, init := .int 0 },
          { name := "wtCap", ty := .int, init := .int 2 },
          { name := "wtLostLive", ty := .bool, init := .bool false } ] ]

private def concurrentTablesQueuesRegistry : List (String × QntSpec.Mixin) :=
  [ ("lfq_segment", lfqSegmentLayer),
    ("ws_deque_slot", wsDequeSlotLayer),
    ("weak_table_grow", weakTableGrowLayer) ]

def concurrentTablesQueuesSpec : QntSpec :=
  composeSpecByC4 concurrentTablesQueuesRegistry TablesLedgerEscrowSuite.concurrentTablesQueues
    (QntSpec.empty "concurrent_tables_and_queues_contracts")

def negCtqLfqSpinUnlinked : QntSpec :=
  QntSpec.deriveMutant concurrentTablesQueuesSpec "neg_ctq_lfq_spin_unlinked"
    [QntSpec.replaceActionUpdate "lfqTryDeqUnlinked" "qSpunLivelock" (.bool true)]

def negCtqDqSlotCollision : QntSpec :=
  QntSpec.deriveMutant concurrentTablesQueuesSpec "neg_ctq_dq_slot_collision"
    [ QntSpec.replaceActionUpdate "dqOwnerPopAndThiefSteal" "dqSlotCollision"
        ((v "dqSlotCollision").or ((v "dqTop").eq ((v "dqBot").sub (.int 1)))) ]

def negCtqWtOverflowNoGrow : QntSpec :=
  QntSpec.deriveMutant concurrentTablesQueuesSpec "neg_ctq_wt_overflow_no_grow"
    [ QntSpec.replaceActionUpdate "wtInsert" "wtCap" (v "wtCap"),
      QntSpec.replaceActionUpdate "wtInsert" "wtLostLive"
        ((v "wtLostLive").or (((v "wtLive").lt (v "wtCap")).not)) ]

def concurrentTablesQueuesProjection :
    BoundedQuintProjection PublicationState PublicationEffect where
  protocol := monotonicPublicationProtocol
  positiveSpec := concurrentTablesQueuesSpec
  mutants :=
    [ negCtqLfqSpinUnlinked,
      negCtqDqSlotCollision,
      negCtqWtOverflowNoGrow ]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintModernTablesLedgerEscrow.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Split PR Tracks Formal Contract: segmented LFQ empty check, ws-deque slot disjointness,\n" ++
    "// and weak-table overflow growth (3 POO-derived mutants, zero `sed`)."

/-! ## 2. `delayed_ledger_interleaving` (1 POO Layer + 3 Mutants) -/

def delayedLedgerLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_delayed_ledger",
            expr := ((v "premature_accept").not).and
              (((v "observed_unsealed").not).and
                (((v "closed_with_open_child").not).and
                  (((v "settled").le (v "claimed")).and ((v "claimed").le (v "accepted"))))) } ],
      QntSpec.addActions
        [ { name := "freeze_strong",
            guards := [(v "strong_frozen").not],
            updates := [("strong_frozen", .bool true)] },
          { name := "open_weak",
            guards := [v "strong_frozen", (v "weak_open").not, (v "roots_closed").not],
            updates := [("weak_open", .bool true)] },
          { name := "accept_delayed",
            guards := [v "weak_open", (v "ledger_sealed").not, (v "accepted").lt (.int 3)],
            updates :=
              [ ("accepted", (v "accepted").add (.int 1)),
                ("premature_accept", (v "premature_accept").or ((v "weak_open").not)) ] },
          { name := "seal_ledger",
            guards := [v "weak_open", (v "ledger_sealed").not],
            updates := [("ledger_sealed", .bool true)] },
          { name := "publish_and_observe_receipt",
            guards := [v "ledger_sealed", (v "receipts_published").not],
            updates :=
              [ ("receipts_published", .bool true),
                ("observed_unsealed", (v "observed_unsealed").or ((v "ledger_sealed").not)) ] },
          { name := "claim_child",
            guards := [v "receipts_published", (v "claimed").lt (v "accepted")],
            updates := [("claimed", (v "claimed").add (.int 1))] },
          { name := "settle_child",
            guards := [v "receipts_published", (v "settled").lt (v "claimed")],
            updates := [("settled", (v "settled").add (.int 1))] },
          { name := "close_roots",
            guards := [v "receipts_published", (v "roots_closed").not, (v "settled").eq (v "accepted")],
            updates :=
              [ ("roots_closed", .bool true),
                ("closed_with_open_child", (v "closed_with_open_child").or ((v "settled").ne (v "accepted"))) ] },
          { name := "stutter",
            guards := [],
            updates := [] } ],
      QntSpec.addVars
        [ { name := "strong_frozen", ty := .bool, init := .bool false },
          { name := "weak_open", ty := .bool, init := .bool false },
          { name := "ledger_sealed", ty := .bool, init := .bool false },
          { name := "receipts_published", ty := .bool, init := .bool false },
          { name := "roots_closed", ty := .bool, init := .bool false },
          { name := "accepted", ty := .int, init := .int 0 },
          { name := "claimed", ty := .int, init := .int 0 },
          { name := "settled", ty := .int, init := .int 0 },
          { name := "observed_unsealed", ty := .bool, init := .bool false },
          { name := "premature_accept", ty := .bool, init := .bool false },
          { name := "closed_with_open_child", ty := .bool, init := .bool false } ] ]

private def delayedLedgerRegistry : List (String × QntSpec.Mixin) :=
  [("delayed_ledger", delayedLedgerLayer)]

def delayedLedgerSpec : QntSpec :=
  composeSpecByC4 delayedLedgerRegistry TablesLedgerEscrowSuite.delayedLedger
    (QntSpec.empty "delayed_ledger_interleaving")

def negDlAcceptBeforeWeak : QntSpec :=
  QntSpec.deriveMutant delayedLedgerSpec "neg_dl_accept_before_weak"
    [QntSpec.dropActionGuard "accept_delayed" 0]

def negDlObserveUnsealed : QntSpec :=
  QntSpec.deriveMutant delayedLedgerSpec "neg_dl_observe_unsealed"
    [ QntSpec.overrideAction "publish_and_observe_receipt" fun a =>
        { a with guards := [v "weak_open", (v "receipts_published").not] } ]

def negDlCloseBeforeSettled : QntSpec :=
  QntSpec.deriveMutant delayedLedgerSpec "neg_dl_close_before_settled"
    [QntSpec.dropActionGuard "close_roots" 2]

def delayedLedgerProjection :
    BoundedQuintProjection PublicationState PublicationEffect where
  protocol := monotonicPublicationProtocol
  positiveSpec := delayedLedgerSpec
  mutants :=
    [ negDlAcceptBeforeWeak,
      negDlObserveUnsealed,
      negDlCloseBeforeSettled ]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintModernTablesLedgerEscrow.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Delayed-Ledger Weak-Phase Accounting & Settlement Interleaving (3 POO mutants)."

/-! ## 3. `escrow_critical_tail_interleaving` (2 POO Layers + 3 Mutants) -/

def escrowSlotsLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_escrow_conservation",
            expr := ((v "released_published").not).and
              (((v "popped_unreconciled").not).and
                (((((v "free_slots").add (v "unpub_slots")).add (v "reg_slots")).eq (.int 3)).and
                  ((v "unknown_pending").le (v "reg_slots")))) } ],
      QntSpec.addActions
        [ { name := "claim_slot",
            guards := [(v "free_slots").gt (.int 0), (v "copy_reclaimed").not],
            updates :=
              [ ("free_slots", (v "free_slots").sub (.int 1)),
                ("unpub_slots", (v "unpub_slots").add (.int 1)) ] },
          { name := "release_unpublished",
            guards := [(v "unpub_slots").gt (.int 0)],
            updates :=
              [ ("unpub_slots", QntExpr.ite ((v "unpub_slots").gt (.int 0))
                  ((v "unpub_slots").sub (.int 1)) (v "unpub_slots")),
                ("reg_slots", QntExpr.ite ((v "unpub_slots").gt (.int 0))
                  (v "reg_slots") ((v "reg_slots").sub (.int 1))),
                ("free_slots", (v "free_slots").add (.int 1)),
                ("released_published", (v "released_published").or ((v "unpub_slots").eq (.int 0))) ] },
          { name := "register_unknown",
            guards := [(v "unpub_slots").gt (.int 0), (v "copy_reclaimed").not],
            updates :=
              [ ("unpub_slots", (v "unpub_slots").sub (.int 1)),
                ("reg_slots", (v "reg_slots").add (.int 1)),
                ("unknown_pending", (v "unknown_pending").add (.int 1)) ] },
          { name := "reconcile_unknown",
            guards := [(v "unknown_pending").gt (.int 0)],
            updates := [("unknown_pending", (v "unknown_pending").sub (.int 1))] },
          { name := "pop_known_escrow",
            guards := [(v "reg_slots").gt (.int 0), (v "unknown_pending").eq (.int 0)],
            updates :=
              [ ("reg_slots", (v "reg_slots").sub (.int 1)),
                ("free_slots", (v "free_slots").add (.int 1)),
                ("popped_unreconciled", (v "popped_unreconciled").or ((v "unknown_pending").gt (.int 0))) ] } ],
      QntSpec.addVars
        [ { name := "free_slots", ty := .int, init := .int 3 },
          { name := "unpub_slots", ty := .int, init := .int 0 },
          { name := "reg_slots", ty := .int, init := .int 0 },
          { name := "unknown_pending", ty := .int, init := .int 0 },
          { name := "released_published", ty := .bool, init := .bool false },
          { name := "popped_unreconciled", ty := .bool, init := .bool false } ] ]

def escapeCopyReclaimLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_escape_reclaim",
            expr := (v "reclaimed_with_escape").not } ],
      QntSpec.addActions
        [ { name := "mint_escape_token",
            guards := [(v "copy_reclaimed").not, (v "escape_tokens").lt (.int 2)],
            updates := [("escape_tokens", (v "escape_tokens").add (.int 1))] },
          { name := "settle_escape_token",
            guards := [(v "escape_tokens").gt (.int 0)],
            updates := [("escape_tokens", (v "escape_tokens").sub (.int 1))] },
          { name := "reclaim_copy",
            guards := [(v "copy_reclaimed").not, (v "reg_slots").eq (.int 0), (v "escape_tokens").eq (.int 0)],
            updates :=
              [ ("copy_reclaimed", .bool true),
                ("reclaimed_with_escape", (v "reclaimed_with_escape").or ((v "escape_tokens").gt (.int 0))) ] },
          { name := "stutter",
            guards := [],
            updates := [] } ],
      QntSpec.addVars
        [ { name := "escape_tokens", ty := .int, init := .int 0 },
          { name := "copy_reclaimed", ty := .bool, init := .bool false },
          { name := "reclaimed_with_escape", ty := .bool, init := .bool false } ] ]

private def escrowCriticalTailRegistry : List (String × QntSpec.Mixin) :=
  [ ("escrow_slots", escrowSlotsLayer),
    ("escape_copy_reclaim", escapeCopyReclaimLayer) ]

def escrowCriticalTailSpec : QntSpec :=
  composeSpecByC4 escrowCriticalTailRegistry TablesLedgerEscrowSuite.escrowCriticalTail
    (QntSpec.empty "escrow_critical_tail_interleaving")

def negEctReleasePublished : QntSpec :=
  QntSpec.deriveMutant escrowCriticalTailSpec "neg_ect_release_published"
    [ QntSpec.overrideAction "release_unpublished" fun a =>
        { a with guards := [((v "unpub_slots").gt (.int 0)).or ((v "reg_slots").gt (.int 0))] } ]

def negEctPopUnreconciled : QntSpec :=
  QntSpec.deriveMutant escrowCriticalTailSpec "neg_ect_pop_unreconciled"
    [QntSpec.dropActionGuard "pop_known_escrow" 1]

def negEctReclaimWithEscape : QntSpec :=
  QntSpec.deriveMutant escrowCriticalTailSpec "neg_ect_reclaim_with_escape"
    [QntSpec.dropActionGuard "reclaim_copy" 2]

def escrowCriticalTailProjection :
    BoundedQuintProjection RefcountState RefcountEffect where
  protocol := refcountReclamationProtocol
  positiveSpec := escrowCriticalTailSpec
  mutants :=
    [ negEctReleasePublished,
      negEctPopUnreconciled,
      negEctReclaimWithEscape ]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintModernTablesLedgerEscrow.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Escrow Critical-Tail & Copy Custody Interleaving (3 POO-derived mutants, zero `sed`)."


/-! ## Oracle Preservation & Frame Soundness Theorems -/

theorem modern_tables_ledger_escrow_frame_sound :
    ((∀ act ∈ concurrentTablesQueuesSpec.actions, ∀ s ∈ concurrentTablesQueuesSpec.frameVars act, s ∉ act.updatedVars) ∧
     (∀ act ∈ concurrentTablesQueuesSpec.actions, ∀ s ∈ concurrentTablesQueuesSpec.vars,
       s.name ∈ act.updatedVars ∨ s.name ∈ concurrentTablesQueuesSpec.frameVars act)) ∧
    ((∀ act ∈ delayedLedgerSpec.actions, ∀ s ∈ delayedLedgerSpec.frameVars act, s ∉ act.updatedVars) ∧
     (∀ act ∈ delayedLedgerSpec.actions, ∀ s ∈ delayedLedgerSpec.vars,
       s.name ∈ act.updatedVars ∨ s.name ∈ delayedLedgerSpec.frameVars act)) ∧
    ((∀ act ∈ escrowCriticalTailSpec.actions, ∀ s ∈ escrowCriticalTailSpec.frameVars act, s ∉ act.updatedVars) ∧
     (∀ act ∈ escrowCriticalTailSpec.actions, ∀ s ∈ escrowCriticalTailSpec.vars,
       s.name ∈ act.updatedVars ∨ s.name ∈ escrowCriticalTailSpec.frameVars act)) :=
  ⟨⟨fun act _ s hv => frameVars_disjoint_updates concurrentTablesQueuesSpec act s hv,
    fun act _ s hv => frameVars_cover_all_vars concurrentTablesQueuesSpec act s hv⟩,
   ⟨fun act _ s hv => frameVars_disjoint_updates delayedLedgerSpec act s hv,
    fun act _ s hv => frameVars_cover_all_vars delayedLedgerSpec act s hv⟩,
   ⟨fun act _ s hv => frameVars_disjoint_updates escrowCriticalTailSpec act s hv,
    fun act _ s hv => frameVars_cover_all_vars escrowCriticalTailSpec act s hv⟩⟩

theorem modern_tables_ledger_escrow_mutants_preserve_oracles :
    (negCtqLfqSpinUnlinked.vars = concurrentTablesQueuesSpec.vars ∧
      negCtqLfqSpinUnlinked.invariants = concurrentTablesQueuesSpec.invariants) ∧
    (negCtqDqSlotCollision.vars = concurrentTablesQueuesSpec.vars ∧
      negCtqDqSlotCollision.invariants = concurrentTablesQueuesSpec.invariants) ∧
    (negCtqWtOverflowNoGrow.vars = concurrentTablesQueuesSpec.vars ∧
      negCtqWtOverflowNoGrow.invariants = concurrentTablesQueuesSpec.invariants) ∧
    (negDlAcceptBeforeWeak.vars = delayedLedgerSpec.vars ∧
      negDlAcceptBeforeWeak.invariants = delayedLedgerSpec.invariants) ∧
    (negDlObserveUnsealed.vars = delayedLedgerSpec.vars ∧
      negDlObserveUnsealed.invariants = delayedLedgerSpec.invariants) ∧
    (negDlCloseBeforeSettled.vars = delayedLedgerSpec.vars ∧
      negDlCloseBeforeSettled.invariants = delayedLedgerSpec.invariants) ∧
    (negEctReleasePublished.vars = escrowCriticalTailSpec.vars ∧
      negEctReleasePublished.invariants = escrowCriticalTailSpec.invariants) ∧
    (negEctPopUnreconciled.vars = escrowCriticalTailSpec.vars ∧
      negEctPopUnreconciled.invariants = escrowCriticalTailSpec.invariants) ∧
    (negEctReclaimWithEscape.vars = escrowCriticalTailSpec.vars ∧
      negEctReclaimWithEscape.invariants = escrowCriticalTailSpec.invariants) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm; simp only [List.mem_singleton] at hm; subst hm; exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm; simp only [List.mem_singleton] at hm; subst hm; exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl <;> exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm; simp only [List.mem_singleton] at hm; subst hm; exact QntSpec.dropActionGuard_oraclePreserving _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm; simp only [List.mem_singleton] at hm; subst hm; exact QntSpec.overrideAction_oraclePreserving _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm; simp only [List.mem_singleton] at hm; subst hm; exact QntSpec.dropActionGuard_oraclePreserving _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm; simp only [List.mem_singleton] at hm; subst hm; exact QntSpec.overrideAction_oraclePreserving _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm; simp only [List.mem_singleton] at hm; subst hm; exact QntSpec.dropActionGuard_oraclePreserving _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm; simp only [List.mem_singleton] at hm; subst hm; exact QntSpec.dropActionGuard_oraclePreserving _ _

end Gambit.Common.PooQuintModernTablesLedgerEscrow
