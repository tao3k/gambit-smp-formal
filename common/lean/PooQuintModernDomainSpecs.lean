import PooQuintTraits

/-!
  POO-Managed Modern Design Domain Quint Specifications (`GambitCommon`).

  Migrates four pure-scalar `modern-design/*/quint/` interleaving specifications onto
  `LeanPoo.Quint` (`QntSpec.Mixin`, `composeSpecByC4`, `QntSpec.deriveMutant`, and
  `BoundedQuintProjection`) with zero hand-copied frame conditions and zero `sed` mutants:
  1. `asymmetric_handshake_interleaving`: asymmetric GC FFI safe-state handshake and
     3-state parallel evacuation forwarding CAS (3 POO mutants).
  2. `binding_activation_interleaving`: fast-read binding activation, generation
     invalidation, and freeze-before-close reader drain (3 POO mutants).
  3. `callback_producer_carry_interleaving`: callback producer sealing, carry-result
     publication, release settlement, and domain retirement (3 POO mutants).
  4. `control_word_lifecycle_interleaving`: epoch-matched control-word CAS commit,
     post-commit worker activation, and drained reclamation (3 POO mutants).
-/

namespace Gambit.Common.PooQuintModernDomainSpecs

open LeanPoo.Prototype
open LeanPoo.Object
open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open LeanPoo.Quint
open Gambit.Common.OwnershipAndPublication
open Gambit.Common.SafepointAndContextBoundary
open Gambit.Common.PooQuintTraits

@[inline] private def v (name : String) : QntExpr := .var name

/-! ## 1. `asymmetric_handshake_interleaving` (2 POO Layers + 3 Mutants) -/

def asymmetricHandshakeLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_no_scan_race",
            expr := (v "scan_race").not } ],
      QntSpec.addActions
        [ { name := "m1_enter_ffi",
            guards := [(v "m1_mode").eq (.int 0)],
            updates := [("m1_mode", .int 1)] },
          { name := "m1_exit_ffi",
            guards := [(v "m1_mode").eq (.int 1)],
            updates :=
              [ ("m1_mode", .int 0),
                ("scan_race", (v "scan_race").or ((v "m1_mode").eq (.int 3))) ] },
          { name := "m1_self_handshake",
            guards := [(v "m1_mode").eq (.int 0)],
            updates := [("m1_mode", .int 4)] },
          { name := "coord_claim_m1",
            guards := [(v "m1_mode").eq (.int 1)],
            updates :=
              [ ("m1_mode", .int 3),
                ("scan_race", (v "scan_race").or ((v "m1_mode").eq (.int 0))) ] },
          { name := "coord_finish_m1",
            guards := [(v "m1_mode").eq (.int 3)],
            updates := [("m1_mode", .int 4)] },
          { name := "m2_enter_ffi",
            guards := [(v "m2_mode").eq (.int 0)],
            updates := [("m2_mode", .int 1)] },
          { name := "m2_self_handshake",
            guards := [(v "m2_mode").eq (.int 0)],
            updates := [("m2_mode", .int 4)] },
          { name := "coord_claim_m2",
            guards := [(v "m2_mode").eq (.int 1)],
            updates := [("m2_mode", .int 3)] },
          { name := "coord_finish_m2",
            guards := [(v "m2_mode").eq (.int 3)],
            updates := [("m2_mode", .int 4)] } ],
      QntSpec.addVars
        [ { name := "m1_mode", ty := .int, init := .int 0 },
          { name := "m2_mode", ty := .int, init := .int 0 },
          { name := "scan_race", ty := .bool, init := .bool false } ] ]

def forwardingCasLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_fwd_linearizable",
            expr := ((v "double_forward").not).and
              (((v "fwd_state").eq (.int 2)).implies
                ((((v "fwd_winner").eq (.int 1)).and ((v "fwd_addr").eq (.int 10))).or
                  (((v "fwd_winner").eq (.int 2)).and ((v "fwd_addr").eq (.int 20))))) } ],
      QntSpec.addActions
        [ { name := "gc1_cas_busy",
            guards := [(v "fwd_state").eq (.int 0)],
            updates := [("fwd_state", .int 1), ("fwd_winner", .int 1)] },
          { name := "gc2_cas_busy",
            guards := [(v "fwd_state").eq (.int 0)],
            updates :=
              [ ("fwd_state", .int 1),
                ("fwd_winner", .int 2),
                ("double_forward", (v "double_forward").or ((v "fwd_state").eq (.int 1))) ] },
          { name := "gc_release_publish",
            guards := [(v "fwd_state").eq (.int 1)],
            updates :=
              [ ("fwd_state", .int 2),
                ("fwd_addr", QntExpr.ite ((v "fwd_winner").eq (.int 1)) (.int 10) (.int 20)) ] },
          { name := "stutter_done",
            guards :=
              [ (v "m1_mode").eq (.int 4),
                (v "m2_mode").eq (.int 4),
                (v "fwd_state").eq (.int 2) ],
            updates := [] } ],
      QntSpec.addVars
        [ { name := "fwd_state", ty := .int, init := .int 0 },
          { name := "fwd_winner", ty := .int, init := .int 0 },
          { name := "fwd_addr", ty := .int, init := .int 0 },
          { name := "double_forward", ty := .bool, init := .bool false } ] ]

/-! ## 2. `binding_activation_interleaving` (1 POO Layer + 3 Mutants) -/

def bindingActivationLayer : QntSpec.Mixin :=
  let observed := QntExpr.ite (v "fast_ready") (v "fast_val") (v "canonical_val")
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_no_stale_fast_read",
            expr := ((v "stale_read").not).and
              ((v "fast_ready").implies
                (((v "phase").eq (.int 0)).and ((v "fast_val").eq (v "canonical_val")))) },
          { name := "inv_no_uaf_close",
            expr := ((v "uaf_on_close").not).and
              (((v "phase").eq (.int 2)).implies ((v "active_readers").eq (.int 0))) } ],
      QntSpec.addActions
        [ { name := "reader_enter",
            guards := [(v "phase").eq (.int 0), (v "active_readers").lt (.int 2)],
            updates :=
              [ ("active_readers", (v "active_readers").add (.int 1)),
                ("stale_read", QntExpr.ite (observed.ne (v "canonical_val")) (.bool true) (v "stale_read")) ] },
          { name := "reader_exit",
            guards := [(v "active_readers").gt (.int 0)],
            updates := [("active_readers", (v "active_readers").sub (.int 1))] },
          { name := "writer_invalidate_and_update",
            guards := [(v "phase").eq (.int 0), (v "canonical_val").lt (.int 3)],
            updates :=
              [ ("fast_ready", .bool false),
                ("canonical_val", (v "canonical_val").add (.int 1)) ] },
          { name := "writer_republish_fast",
            guards := [(v "phase").eq (.int 0), (v "fast_ready").not],
            updates := [("fast_val", v "canonical_val"), ("fast_ready", .bool true)] },
          { name := "closer_freeze",
            guards := [(v "phase").eq (.int 0)],
            updates := [("phase", .int 1), ("fast_ready", .bool false)] },
          { name := "closer_finish_close",
            guards := [(v "phase").eq (.int 1), (v "active_readers").eq (.int 0)],
            updates :=
              [ ("phase", .int 2),
                ("fast_ready", .bool false),
                ("uaf_on_close", (v "uaf_on_close").or ((v "active_readers").gt (.int 0))) ] },
          { name := "stutter_closed",
            guards := [(v "phase").eq (.int 2)],
            updates := [] } ],
      QntSpec.addVars
        [ { name := "phase", ty := .int, init := .int 0 },
          { name := "fast_ready", ty := .bool, init := .bool true },
          { name := "canonical_val", ty := .int, init := .int 1 },
          { name := "fast_val", ty := .int, init := .int 1 },
          { name := "active_readers", ty := .int, init := .int 0 },
          { name := "stale_read", ty := .bool, init := .bool false },
          { name := "uaf_on_close", ty := .bool, init := .bool false } ] ]

/-! ## 3. `callback_producer_carry_interleaving` (1 POO Layer + 3 Mutants) -/

def callbackProducerCarryLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_seal_requires_quiescent_children",
            expr := (v "sealed").implies
              (((v "pending_children").add (QntExpr.ite (v "roots_open") (.int 1) (.int 0))).eq (.int 0)) },
          { name := "inv_publish_requires_seal",
            expr := (v "result_published").implies (v "sealed") },
          { name := "inv_retire_requires_release_settlement",
            expr := (v "domain_retired").implies
              ((v "release_settled").and ((v "result_published").and (v "sealed"))) } ],
      QntSpec.addActions
        [ { name := "dispatch_child",
            guards := [v "roots_open", (v "pending_children").lt (.int 2)],
            updates := [("pending_children", (v "pending_children").add (.int 1))] },
          { name := "child_landed",
            guards := [(v "pending_children").gt (.int 0)],
            updates := [("pending_children", (v "pending_children").sub (.int 1))] },
          { name := "close_roots",
            guards := [v "roots_open"],
            updates := [("roots_open", .bool false)] },
          { name := "seal_producer",
            guards := [(v "roots_open").not, (v "sealed").not, (v "pending_children").eq (.int 0)],
            updates := [("sealed", .bool true)] },
          { name := "publish_result",
            guards := [(v "result_published").not, v "sealed"],
            updates := [("result_published", .bool true)] },
          { name := "settle_result_release",
            guards := [v "result_published", (v "release_settled").not],
            updates := [("release_settled", .bool true)] },
          { name := "retire_domain",
            guards := [(v "domain_retired").not, v "release_settled"],
            updates := [("domain_retired", .bool true)] },
          { name := "stutter",
            guards := [v "domain_retired"],
            updates := [] } ],
      QntSpec.addVars
        [ { name := "roots_open", ty := .bool, init := .bool true },
          { name := "pending_children", ty := .int, init := .int 0 },
          { name := "sealed", ty := .bool, init := .bool false },
          { name := "result_published", ty := .bool, init := .bool false },
          { name := "release_settled", ty := .bool, init := .bool false },
          { name := "domain_retired", ty := .bool, init := .bool false } ] ]

/-! ## 4. `control_word_lifecycle_interleaving` (1 POO Layer + 3 Mutants) -/

def controlWordLifecycleLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_no_stale_commit",
            expr := (v "stale_commit_won").not },
          { name := "inv_no_precommit_activation",
            expr := (v "activated_before_commit").not },
          { name := "inv_no_active_reclaim",
            expr := ((v "reclaimed_while_active").not).and
              ((v "reclaimed").implies ((v "active_workers").eq (.int 0))) } ],
      QntSpec.addActions
        [ { name := "w1_snapshot",
            guards := [(v "w1_pc").eq (.str "idle")],
            updates := [("w1_snap_epoch", v "epoch"), ("w1_pc", .str "snapped")] },
          { name := "bump_epoch_concurrently",
            guards := [(v "epoch").lt (.int 2), (v "committed").not],
            updates := [("epoch", (v "epoch").add (.int 1))] },
          { name := "w1_cas_commit",
            guards :=
              [ (v "w1_pc").eq (.str "snapped"),
                (v "reclaimed").not,
                (v "w1_snap_epoch").eq (v "epoch") ],
            updates :=
              [ ("stale_commit_won", (v "stale_commit_won").or ((v "w1_snap_epoch").ne (v "epoch"))),
                ("epoch", (v "epoch").add (.int 1)),
                ("committed", .bool true),
                ("w1_pc", .str "done") ] },
          { name := "w2_activate",
            guards := [(v "w2_pc").eq (.str "idle"), (v "reclaimed").not, v "committed"],
            updates :=
              [ ("activated_before_commit", (v "activated_before_commit").or ((v "committed").not)),
                ("active_workers", (v "active_workers").add (.int 1)),
                ("w2_pc", .str "active") ] },
          { name := "w2_deactivate",
            guards := [(v "w2_pc").eq (.str "active"), (v "active_workers").gt (.int 0)],
            updates :=
              [ ("active_workers", (v "active_workers").sub (.int 1)),
                ("w2_pc", .str "done") ] },
          { name := "collector_reclaim",
            guards := [v "committed", (v "reclaimed").not, (v "active_workers").eq (.int 0)],
            updates :=
              [ ("reclaimed_while_active", (v "reclaimed_while_active").or ((v "active_workers").gt (.int 0))),
                ("reclaimed", .bool true) ] },
          { name := "stutter",
            guards := [],
            updates := [] } ],
      QntSpec.addVars
        [ { name := "epoch", ty := .int, init := .int 0 },
          { name := "committed", ty := .bool, init := .bool false },
          { name := "active_workers", ty := .int, init := .int 0 },
          { name := "reclaimed", ty := .bool, init := .bool false },
          { name := "stale_commit_won", ty := .bool, init := .bool false },
          { name := "activated_before_commit", ty := .bool, init := .bool false },
          { name := "reclaimed_while_active", ty := .bool, init := .bool false },
          { name := "w1_snap_epoch", ty := .int, init := .int 0 },
          { name := "w1_pc", ty := .str, init := .str "idle" },
          { name := "w2_pc", ty := .str, init := .str "idle" } ] ]

/-! ## 5. C4-MOP Suite Composition, Mutants & Dual Projections -/

inductive ModernDomainSuite where
  | asymmetricHandshake
  | bindingActivation
  | callbackProducerCarry
  | controlWordLifecycle
  deriving DecidableEq, Repr

instance : C4Dispatch ModernDomainSuite where
  precedence
    | .asymmetricHandshake => ["ForwardingCasLayer", "AsymmetricHandshakeLayer"]
    | .bindingActivation => ["BindingActivationLayer"]
    | .callbackProducerCarry => ["CallbackProducerCarryLayer"]
    | .controlWordLifecycle => ["ControlWordLifecycleLayer"]

def modernDomainLayers : List (String × QntSpec.Mixin) :=
  [ ("AsymmetricHandshakeLayer", asymmetricHandshakeLayer),
    ("ForwardingCasLayer", forwardingCasLayer),
    ("BindingActivationLayer", bindingActivationLayer),
    ("CallbackProducerCarryLayer", callbackProducerCarryLayer),
    ("ControlWordLifecycleLayer", controlWordLifecycleLayer) ]

def asymmetricHandshakeSpec : QntSpec :=
  composeSpecByC4 modernDomainLayers ModernDomainSuite.asymmetricHandshake
    (QntSpec.empty "asymmetric_handshake_interleaving")

def bindingActivationSpec : QntSpec :=
  composeSpecByC4 modernDomainLayers ModernDomainSuite.bindingActivation
    (QntSpec.empty "binding_activation_interleaving")

def callbackProducerCarrySpec : QntSpec :=
  composeSpecByC4 modernDomainLayers ModernDomainSuite.callbackProducerCarry
    (QntSpec.empty "callback_producer_carry_interleaving")

def controlWordLifecycleSpec : QntSpec :=
  composeSpecByC4 modernDomainLayers ModernDomainSuite.controlWordLifecycle
    (QntSpec.empty "control_word_lifecycle_interleaving")

def negHandshakeCoordScansRunning : QntSpec :=
  QntSpec.deriveMutant asymmetricHandshakeSpec "neg_handshake_coord_scans_running"
    [ QntSpec.dropActionGuard "coord_claim_m1" 0,
      QntSpec.extendActionGuards "coord_claim_m1"
        [((v "m1_mode").eq (.int 0)).or ((v "m1_mode").eq (.int 1))] ]

def negHandshakeFfiExitRace : QntSpec :=
  QntSpec.deriveMutant asymmetricHandshakeSpec "neg_handshake_ffi_exit_race"
    [ QntSpec.dropActionGuard "m1_exit_ffi" 0,
      QntSpec.extendActionGuards "m1_exit_ffi"
        [((v "m1_mode").eq (.int 1)).or ((v "m1_mode").eq (.int 3))] ]

def negHandshakeFwdOverwrite : QntSpec :=
  QntSpec.deriveMutant asymmetricHandshakeSpec "neg_handshake_fwd_overwrite"
    [ QntSpec.dropActionGuard "gc2_cas_busy" 0,
      QntSpec.extendActionGuards "gc2_cas_busy"
        [((v "fwd_state").eq (.int 0)).or (((v "fwd_state").eq (.int 1)).and ((v "fwd_winner").eq (.int 1)))] ]

def negBindingStaleFast : QntSpec :=
  QntSpec.deriveMutant bindingActivationSpec "neg_binding_stale_fast"
    [ QntSpec.replaceActionUpdate "writer_invalidate_and_update" "fast_ready" (.bool true) ]

def negBindingCloseUaf : QntSpec :=
  QntSpec.deriveMutant bindingActivationSpec "neg_binding_close_uaf"
    [ QntSpec.dropActionGuard "closer_finish_close" 1 ]

def negBindingFreezeFast : QntSpec :=
  QntSpec.deriveMutant bindingActivationSpec "neg_binding_freeze_fast"
    [ QntSpec.replaceActionUpdate "closer_freeze" "fast_ready" (v "fast_ready") ]

def negCallbackSealWithLiveChild : QntSpec :=
  QntSpec.deriveMutant callbackProducerCarrySpec "neg_callback_seal_with_live_child"
    [ QntSpec.dropActionGuard "seal_producer" 2 ]

def negCallbackPublishBeforeSeal : QntSpec :=
  QntSpec.deriveMutant callbackProducerCarrySpec "neg_callback_publish_before_seal"
    [ QntSpec.dropActionGuard "publish_result" 1,
      QntSpec.extendActionGuards "publish_result" [(v "roots_open").not] ]

def negCallbackRetireBeforeSettled : QntSpec :=
  QntSpec.deriveMutant callbackProducerCarrySpec "neg_callback_retire_before_settled"
    [ QntSpec.dropActionGuard "retire_domain" 1,
      QntSpec.extendActionGuards "retire_domain" [v "result_published"] ]

def negCwStaleCasBypass : QntSpec :=
  QntSpec.deriveMutant controlWordLifecycleSpec "neg_cw_stale_cas_bypass"
    [ QntSpec.dropActionGuard "w1_cas_commit" 2 ]

def negCwActivateBeforeCommit : QntSpec :=
  QntSpec.deriveMutant controlWordLifecycleSpec "neg_cw_activate_before_commit"
    [ QntSpec.dropActionGuard "w2_activate" 2 ]

def negCwReclaimBeforeDrain : QntSpec :=
  QntSpec.deriveMutant controlWordLifecycleSpec "neg_cw_reclaim_before_drain"
    [ QntSpec.dropActionGuard "collector_reclaim" 2 ]

def asymmetricHandshakeProjection :
    BoundedQuintProjection SafepointLockState SafepointLockEffect where
  protocol := safepointLockProtocol
  positiveSpec := asymmetricHandshakeSpec
  mutants := [negHandshakeCoordScansRunning, negHandshakeFfiExitRace, negHandshakeFwdOverwrite]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintModernDomainSpecs.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Composes AsymmetricHandshake + ForwardingCas via LeanPoo C4-MOP."

def bindingActivationProjection :
    BoundedQuintProjection PublicationState PublicationEffect where
  protocol := monotonicPublicationProtocol
  positiveSpec := bindingActivationSpec
  mutants := [negBindingStaleFast, negBindingCloseUaf, negBindingFreezeFast]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintModernDomainSpecs.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Models fast-read binding activation and freeze-before-close drain via LeanPoo C4-MOP."

def callbackProducerCarryProjection :
    BoundedQuintProjection SafepointLockState SafepointLockEffect where
  protocol := safepointLockProtocol
  positiveSpec := callbackProducerCarrySpec
  mutants := [negCallbackSealWithLiveChild, negCallbackPublishBeforeSeal, negCallbackRetireBeforeSettled]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintModernDomainSpecs.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Models callback producer sealing and carry-result retirement via LeanPoo C4-MOP."

def controlWordLifecycleProjection :
    BoundedQuintProjection RefcountState RefcountEffect where
  protocol := refcountReclamationProtocol
  positiveSpec := controlWordLifecycleSpec
  mutants := [negCwStaleCasBypass, negCwActivateBeforeCommit, negCwReclaimBeforeDrain]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintModernDomainSpecs.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Models control-word CAS commit, activation, and drained reclamation via LeanPoo C4-MOP."

/-! ## 6. Kernel-Checked Frame & Oracle-Preservation Proofs -/

theorem modern_domain_batch_frame_disjoint_and_total :
    ((∀ act ∈ asymmetricHandshakeSpec.actions, ∀ s ∈ asymmetricHandshakeSpec.frameVars act, s ∉ act.updatedVars) ∧
     (∀ act ∈ asymmetricHandshakeSpec.actions, ∀ s ∈ asymmetricHandshakeSpec.vars,
       s.name ∈ act.updatedVars ∨ s.name ∈ asymmetricHandshakeSpec.frameVars act)) ∧
    ((∀ act ∈ bindingActivationSpec.actions, ∀ s ∈ bindingActivationSpec.frameVars act, s ∉ act.updatedVars) ∧
     (∀ act ∈ bindingActivationSpec.actions, ∀ s ∈ bindingActivationSpec.vars,
       s.name ∈ act.updatedVars ∨ s.name ∈ bindingActivationSpec.frameVars act)) ∧
    ((∀ act ∈ callbackProducerCarrySpec.actions, ∀ s ∈ callbackProducerCarrySpec.frameVars act, s ∉ act.updatedVars) ∧
     (∀ act ∈ callbackProducerCarrySpec.actions, ∀ s ∈ callbackProducerCarrySpec.vars,
       s.name ∈ act.updatedVars ∨ s.name ∈ callbackProducerCarrySpec.frameVars act)) ∧
    ((∀ act ∈ controlWordLifecycleSpec.actions, ∀ s ∈ controlWordLifecycleSpec.frameVars act, s ∉ act.updatedVars) ∧
     (∀ act ∈ controlWordLifecycleSpec.actions, ∀ s ∈ controlWordLifecycleSpec.vars,
       s.name ∈ act.updatedVars ∨ s.name ∈ controlWordLifecycleSpec.frameVars act)) :=
  ⟨⟨fun act _ s hv => frameVars_disjoint_updates asymmetricHandshakeSpec act s hv,
    fun act _ s hv => frameVars_cover_all_vars asymmetricHandshakeSpec act s hv⟩,
   ⟨fun act _ s hv => frameVars_disjoint_updates bindingActivationSpec act s hv,
    fun act _ s hv => frameVars_cover_all_vars bindingActivationSpec act s hv⟩,
   ⟨fun act _ s hv => frameVars_disjoint_updates callbackProducerCarrySpec act s hv,
    fun act _ s hv => frameVars_cover_all_vars callbackProducerCarrySpec act s hv⟩,
   ⟨fun act _ s hv => frameVars_disjoint_updates controlWordLifecycleSpec act s hv,
    fun act _ s hv => frameVars_cover_all_vars controlWordLifecycleSpec act s hv⟩⟩

theorem modern_domain_batch_mutants_preserve_oracle :
    (negHandshakeCoordScansRunning.vars = asymmetricHandshakeSpec.vars ∧
      negHandshakeCoordScansRunning.invariants = asymmetricHandshakeSpec.invariants) ∧
    (negHandshakeFfiExitRace.vars = asymmetricHandshakeSpec.vars ∧
      negHandshakeFfiExitRace.invariants = asymmetricHandshakeSpec.invariants) ∧
    (negHandshakeFwdOverwrite.vars = asymmetricHandshakeSpec.vars ∧
      negHandshakeFwdOverwrite.invariants = asymmetricHandshakeSpec.invariants) ∧
    (negBindingStaleFast.vars = bindingActivationSpec.vars ∧
      negBindingStaleFast.invariants = bindingActivationSpec.invariants) ∧
    (negBindingCloseUaf.vars = bindingActivationSpec.vars ∧
      negBindingCloseUaf.invariants = bindingActivationSpec.invariants) ∧
    (negBindingFreezeFast.vars = bindingActivationSpec.vars ∧
      negBindingFreezeFast.invariants = bindingActivationSpec.invariants) ∧
    (negCallbackSealWithLiveChild.vars = callbackProducerCarrySpec.vars ∧
      negCallbackSealWithLiveChild.invariants = callbackProducerCarrySpec.invariants) ∧
    (negCallbackPublishBeforeSeal.vars = callbackProducerCarrySpec.vars ∧
      negCallbackPublishBeforeSeal.invariants = callbackProducerCarrySpec.invariants) ∧
    (negCallbackRetireBeforeSettled.vars = callbackProducerCarrySpec.vars ∧
      negCallbackRetireBeforeSettled.invariants = callbackProducerCarrySpec.invariants) ∧
    (negCwStaleCasBypass.vars = controlWordLifecycleSpec.vars ∧
      negCwStaleCasBypass.invariants = controlWordLifecycleSpec.invariants) ∧
    (negCwActivateBeforeCommit.vars = controlWordLifecycleSpec.vars ∧
      negCwActivateBeforeCommit.invariants = controlWordLifecycleSpec.invariants) ∧
    (negCwReclaimBeforeDrain.vars = controlWordLifecycleSpec.vars ∧
      negCwReclaimBeforeDrain.invariants = controlWordLifecycleSpec.invariants) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact QntSpec.dropActionGuard_oraclePreserving _ _
    · exact QntSpec.overrideAction_oraclePreserving _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact QntSpec.dropActionGuard_oraclePreserving _ _
    · exact QntSpec.overrideAction_oraclePreserving _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact QntSpec.dropActionGuard_oraclePreserving _ _
    · exact QntSpec.overrideAction_oraclePreserving _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_singleton] at hm; subst hm
    exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_singleton] at hm; subst hm
    exact QntSpec.dropActionGuard_oraclePreserving _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_singleton] at hm; subst hm
    exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_singleton] at hm; subst hm
    exact QntSpec.dropActionGuard_oraclePreserving _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact QntSpec.dropActionGuard_oraclePreserving _ _
    · exact QntSpec.overrideAction_oraclePreserving _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact QntSpec.dropActionGuard_oraclePreserving _ _
    · exact QntSpec.overrideAction_oraclePreserving _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_singleton] at hm; subst hm
    exact QntSpec.dropActionGuard_oraclePreserving _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_singleton] at hm; subst hm
    exact QntSpec.dropActionGuard_oraclePreserving _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_singleton] at hm; subst hm
    exact QntSpec.dropActionGuard_oraclePreserving _ _

#guard asymmetricHandshakeSpec.vars.length == 7
#guard asymmetricHandshakeSpec.invariants.length == 2
#guard bindingActivationSpec.vars.length == 7
#guard bindingActivationSpec.invariants.length == 2
#guard callbackProducerCarrySpec.vars.length == 6
#guard callbackProducerCarrySpec.invariants.length == 3
#guard controlWordLifecycleSpec.vars.length == 10
#guard controlWordLifecycleSpec.invariants.length == 3

end Gambit.Common.PooQuintModernDomainSpecs
