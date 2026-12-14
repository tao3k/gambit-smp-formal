import PooQuintTraits

/-!
  POO-Managed Modern Design Domain Quint Specifications (`GambitModernQuint`):
  Converter-Owner Bridge Escape Settlement and Global Unload Module-Handle Drain.

  Replaces relative `import architecture_traits.*` with reusable `PooQuintTraits`
  combinators (`safepointLockInvExpr`, `ownershipTransferInvExpr`,
  `refcountReclamationInvExpr`), producing 100% self-contained specs with automatic
  frame synthesis, Lean kernel `rfl` executability, and zero `sed` mutants.
-/

namespace Gambit.Common.PooQuintModernBridgeUnload

open LeanPoo.Prototype
open LeanPoo.Object
open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open LeanPoo.Quint
open Gambit.Common.OwnershipAndPublication
open Gambit.Common.SafepointAndContextBoundary
open Gambit.Common.PooQuintTraits

@[inline] private def v (name : String) : QntExpr := .var name

inductive BridgeUnloadSuite
  | converterOwnerBridge
  | globalUnloadModuleHandle
  deriving DecidableEq

instance : C4Dispatch BridgeUnloadSuite where
  precedence
    | .converterOwnerBridge => ["converter_owner_bridge"]
    | .globalUnloadModuleHandle => ["global_unload_module_handle"]

/-! ## 1. `converter_owner_bridge_interleaving` (1 POO Layer + 3 Mutants) -/

def converterOwnerBridgeLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_bridge_safepoint_lock",
            expr := safepointLockInvExpr
              ((v "active").add (v "borrowers"))
              (v "final_signed")
              (((v "signed_with_borrower").or (v "closed_before_sign")).or
                (v "reused_after_close")) },
          { name := "inv_bridge_ownership_transfer",
            expr := ownershipTransferInvExpr
              ((v "owner_closed").not)
              (v "valid")
              (QntExpr.ite (v "owner_closed") (.int 1) (.int 0))
              (v "reused_after_close") },
          { name := "inv_owner_close_invalidates",
            expr := ((v "owner_closed").not).or ((v "valid").not) } ],
      QntSpec.addActions
        [ { name := "enter_active",
            guards := [v "valid", (v "final_signed").not, (v "active").lt (.int 2)],
            updates :=
              [ ("active", (v "active").add (.int 1)),
                ("reused_after_close", (v "reused_after_close").or (v "owner_closed")) ] },
          { name := "exit_active",
            guards := [(v "active").gt (.int 0)],
            updates := [("active", (v "active").sub (.int 1))] },
          { name := "add_borrower",
            guards := [v "valid", (v "final_signed").not, (v "borrowers").lt (.int 2)],
            updates :=
              [ ("borrowers", (v "borrowers").add (.int 1)),
                ("reused_after_close", (v "reused_after_close").or (v "owner_closed")) ] },
          { name := "release_borrower",
            guards := [(v "borrowers").gt (.int 0)],
            updates := [("borrowers", (v "borrowers").sub (.int 1))] },
          { name := "sign_final_use",
            guards :=
              [ v "valid", (v "final_signed").not, (v "active").eq (.int 0),
                (v "borrowers").eq (.int 0) ],
            updates :=
              [ ("final_signed", .bool true),
                ("signed_with_borrower",
                  (v "signed_with_borrower").or ((v "borrowers").gt (.int 0))) ] },
          { name := "owner_close_local",
            guards := [(v "owner_closed").not, v "final_signed"],
            updates :=
              [ ("owner_closed", .bool true),
                ("valid", .bool false),
                ("closed_before_sign",
                  (v "closed_before_sign").or ((v "final_signed").not)) ] },
          { name := "late_escape_use",
            guards := [v "owner_closed", v "valid"],
            updates := [("reused_after_close", .bool true)] },
          { name := "stutter", guards := [], updates := [] } ],
      QntSpec.addVars
        [ { name := "active", ty := .int, init := .int 0 },
          { name := "borrowers", ty := .int, init := .int 0 },
          { name := "valid", ty := .bool, init := .bool true },
          { name := "final_signed", ty := .bool, init := .bool false },
          { name := "owner_closed", ty := .bool, init := .bool false },
          { name := "signed_with_borrower", ty := .bool, init := .bool false },
          { name := "closed_before_sign", ty := .bool, init := .bool false },
          { name := "reused_after_close", ty := .bool, init := .bool false } ] ]

private def converterOwnerBridgeRegistry : List (String × QntSpec.Mixin) :=
  [("converter_owner_bridge", converterOwnerBridgeLayer)]

def converterOwnerBridgeSpec : QntSpec :=
  composeSpecByC4 converterOwnerBridgeRegistry BridgeUnloadSuite.converterOwnerBridge
    (QntSpec.empty "converter_owner_bridge_interleaving")

def negCbSignWithLiveBorrower : QntSpec :=
  QntSpec.deriveMutant converterOwnerBridgeSpec "neg_cb_sign_with_live_borrower"
    [QntSpec.dropActionGuard "sign_final_use" 3]

def negCbCloseBeforeFinalUse : QntSpec :=
  QntSpec.deriveMutant converterOwnerBridgeSpec "neg_cb_close_before_final_use"
    [QntSpec.dropActionGuard "owner_close_local" 1]

def negCbReuseAfterOwnerClose : QntSpec :=
  QntSpec.deriveMutant converterOwnerBridgeSpec "neg_cb_reuse_after_owner_close"
    [QntSpec.replaceActionUpdate "owner_close_local" "valid" (v "valid")]

def converterOwnerBridgeProjection :
    BoundedQuintProjection OwnershipTransferState OwnershipTransferEffect where
  protocol := ownershipTransferProtocol
  positiveSpec := converterOwnerBridgeSpec
  mutants :=
    [ negCbSignWithLiveBorrower,
      negCbCloseBeforeFinalUse,
      negCbReuseAfterOwnerClose ]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintModernBridgeUnload.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Converter-Owner Bridge & Escape Settlement Interleaving (3 POO mutants, zero `sed`)."

/-! ## 2. `global_unload_module_handle_interleaving` (1 POO Layer + 3 Mutants) -/

def globalUnloadModuleHandleLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_active_handles_nonneg",
            expr := (v "active_handles").ge (.int 0) },
          { name := "inv_unload_refcount_reclamation",
            expr := refcountReclamationInvExpr
              ((v "unload_requested").not)
              (v "active_handles")
              (v "unloaded")
              (QntExpr.ite (v "unloaded") (.int 1) (.int 0))
              (v "uaf_handle_bug") },
          { name := "inv_unloaded_no_holders_and_exact_count",
            expr := ((v "unloaded").implies
              (((v "h1_pc").ne (.int 2)).and ((v "h2_pc").ne (.int 2)))).and
              ((((v "h1_pc").eq (.int 2)).and ((v "h2_pc").eq (.int 2))).implies
                ((v "active_handles").eq (.int 2))) } ],
      QntSpec.addActions
        [ { name := "h1_begin",
            guards := [(v "h1_pc").eq (.int 0), (v "unloaded").not, (v "unload_requested").not],
            updates := [("h1_snap", v "active_handles"), ("h1_pc", .int 1)] },
          { name := "h1_acquire",
            guards := [(v "h1_pc").eq (.int 1), (v "unload_requested").not],
            updates :=
              [ ("active_handles", (v "active_handles").add (.int 1)),
                ("h1_pc", .int 2),
                ("uaf_handle_bug", (v "uaf_handle_bug").or (v "unloaded")) ] },
          { name := "h1_release",
            guards := [(v "h1_pc").eq (.int 2)],
            updates :=
              [ ("uaf_handle_bug", (v "uaf_handle_bug").or (v "unloaded")),
                ("active_handles", (v "active_handles").sub (.int 1)),
                ("h1_pc", .int 3) ] },
          { name := "h2_begin",
            guards := [(v "h2_pc").eq (.int 0), (v "unloaded").not, (v "unload_requested").not],
            updates := [("h2_snap", v "active_handles"), ("h2_pc", .int 1)] },
          { name := "h2_acquire",
            guards := [(v "h2_pc").eq (.int 1), (v "unload_requested").not],
            updates :=
              [ ("active_handles", (v "active_handles").add (.int 1)),
                ("h2_pc", .int 2),
                ("uaf_handle_bug", (v "uaf_handle_bug").or (v "unloaded")) ] },
          { name := "h2_release",
            guards := [(v "h2_pc").eq (.int 2)],
            updates :=
              [ ("uaf_handle_bug", (v "uaf_handle_bug").or (v "unloaded")),
                ("active_handles", (v "active_handles").sub (.int 1)),
                ("h2_pc", .int 3) ] },
          { name := "request_unload",
            guards := [(v "unload_requested").not],
            updates := [("unload_requested", .bool true)] },
          { name := "finish_unload",
            guards :=
              [ v "unload_requested", (v "unloaded").not, (v "active_handles").eq (.int 0) ],
            updates :=
              [ ("unloaded", .bool true),
                ("uaf_handle_bug",
                  ((v "uaf_handle_bug").or ((v "h1_pc").eq (.int 2))).or
                    ((v "h2_pc").eq (.int 2))) ] },
          { name := "stutter", guards := [], updates := [] } ],
      QntSpec.addVars
        [ { name := "active_handles", ty := .int, init := .int 0 },
          { name := "unload_requested", ty := .bool, init := .bool false },
          { name := "unloaded", ty := .bool, init := .bool false },
          { name := "h1_pc", ty := .int, init := .int 0 },
          { name := "h1_snap", ty := .int, init := .int 0 },
          { name := "h2_pc", ty := .int, init := .int 0 },
          { name := "h2_snap", ty := .int, init := .int 0 },
          { name := "uaf_handle_bug", ty := .bool, init := .bool false } ] ]

private def globalUnloadModuleHandleRegistry : List (String × QntSpec.Mixin) :=
  [("global_unload_module_handle", globalUnloadModuleHandleLayer)]

def globalUnloadModuleHandleSpec : QntSpec :=
  composeSpecByC4 globalUnloadModuleHandleRegistry BridgeUnloadSuite.globalUnloadModuleHandle
    (QntSpec.empty "global_unload_module_handle_interleaving")

def negGuHandleAfterUnloadReq : QntSpec :=
  QntSpec.deriveMutant globalUnloadModuleHandleSpec "neg_gu_handle_after_unload_req"
    [ QntSpec.dropActionGuard "h1_begin" 2,
      QntSpec.dropActionGuard "h1_acquire" 1 ]

def negGuUnloadWithActiveHandles : QntSpec :=
  QntSpec.deriveMutant globalUnloadModuleHandleSpec "neg_gu_unload_with_active_handles"
    [QntSpec.dropActionGuard "finish_unload" 2]

def negGuNonAtomicHandleRc : QntSpec :=
  QntSpec.deriveMutant globalUnloadModuleHandleSpec "neg_gu_nonatomic_handle_rc"
    [ QntSpec.replaceActionUpdate "h1_acquire" "active_handles" ((v "h1_snap").add (.int 1)),
      QntSpec.replaceActionUpdate "h2_acquire" "active_handles" ((v "h2_snap").add (.int 1)) ]

def globalUnloadModuleHandleProjection :
    BoundedQuintProjection RefcountState RefcountEffect where
  protocol := refcountReclamationProtocol
  positiveSpec := globalUnloadModuleHandleSpec
  mutants :=
    [ negGuHandleAfterUnloadReq,
      negGuUnloadWithActiveHandles,
      negGuNonAtomicHandleRc ]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintModernBridgeUnload.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Module-handle refcount vs global unload drain interleaving (3 POO mutants, zero `sed`)."

/-! ## 3. Kernel-Checked Frame Coverage & Mutant Oracle-Preservation Proofs -/

theorem bridge_unload_frames_sound :
    (∀ act ∈ converterOwnerBridgeSpec.actions, ∀ s,
      s ∈ converterOwnerBridgeSpec.frameVars act → s ∉ act.updatedVars) ∧
    (∀ act ∈ globalUnloadModuleHandleSpec.actions, ∀ s,
      s ∈ globalUnloadModuleHandleSpec.frameVars act → s ∉ act.updatedVars) :=
  ⟨fun act _ s hv => frameVars_disjoint_updates converterOwnerBridgeSpec act s hv,
   fun act _ s hv => frameVars_disjoint_updates globalUnloadModuleHandleSpec act s hv⟩

theorem bridge_unload_mutants_preserve_oracles :
    negCbSignWithLiveBorrower.invariants = converterOwnerBridgeSpec.invariants ∧
    negCbCloseBeforeFinalUse.invariants = converterOwnerBridgeSpec.invariants ∧
    negCbReuseAfterOwnerClose.invariants = converterOwnerBridgeSpec.invariants ∧
    negGuHandleAfterUnloadReq.invariants = globalUnloadModuleHandleSpec.invariants ∧
    negGuUnloadWithActiveHandles.invariants = globalUnloadModuleHandleSpec.invariants ∧
    negGuNonAtomicHandleRc.invariants = globalUnloadModuleHandleSpec.invariants := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (QntSpec.deriveMutant_preserves_oracle converterOwnerBridgeSpec _ _
      (by simp [QntSpec.dropActionGuard_oraclePreserving])).2
  · exact (QntSpec.deriveMutant_preserves_oracle converterOwnerBridgeSpec _ _
      (by simp [QntSpec.dropActionGuard_oraclePreserving])).2
  · exact (QntSpec.deriveMutant_preserves_oracle converterOwnerBridgeSpec _ _
      (by simp [QntSpec.replaceActionUpdate_oraclePreserving])).2
  · exact (QntSpec.deriveMutant_preserves_oracle globalUnloadModuleHandleSpec _ _
      (by simp [QntSpec.dropActionGuard_oraclePreserving])).2
  · exact (QntSpec.deriveMutant_preserves_oracle globalUnloadModuleHandleSpec _ _
      (by simp [QntSpec.dropActionGuard_oraclePreserving])).2
  · exact (QntSpec.deriveMutant_preserves_oracle globalUnloadModuleHandleSpec _ _
      (by simp [QntSpec.replaceActionUpdate_oraclePreserving])).2

end Gambit.Common.PooQuintModernBridgeUnload
