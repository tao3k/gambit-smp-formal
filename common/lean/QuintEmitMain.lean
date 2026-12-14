import PooQuintTraits
import PooQuintTrackSpecs
import PooQuintCommonProtocols
import PooQuintCommonInterruptAndAbandon
import PooQuintDomainSpecs
import PooQuintOfficialTimeTtySched
import PooQuintOfficialIoAndCte
import PooQuintModernDomainSpecs

/-!
  Deterministic LeanPoo POO Quint Emitter & Zero-Drift Verifier (`gambit-quint-emit`).

  Usage:
    lake exe gambit-quint-emit --write <formal-root>
    lake exe gambit-quint-emit --check <formal-root>

  Ensures checked-in `.qnt` files emitted from `PooQuintTraits`,
  `PooQuintCommonProtocols`, `PooQuintTrackSpecs`, and `PooQuintDomainSpecs`
  remain byte-for-byte synchronized with their Lean 4 single-source-of-truth
  prototypes and kernel-checked `BoundedQuintProjection`s.
-/

open Gambit.Common.PooQuintTraits
open Gambit.Common.PooQuintTrackSpecs
open Gambit.Common.PooQuintCommonProtocols
open Gambit.Common.PooQuintCommonInterruptAndAbandon
open Gambit.Common.PooQuintDomainSpecs
open Gambit.Common.PooQuintOfficialTimeTtySched
open Gambit.Common.PooQuintOfficialIoAndCte
open Gambit.Common.PooQuintModernDomainSpecs

private def generatedTargets : List (String × String) :=
  [ ("common/quint/ownership_publication_contracts.qnt",
      lifecycleProjection.emitQuintFile),
    ("common/quint/safepoint_context_boundary_contracts.qnt",
      boundaryProjection.emitQuintFile),
    ("common/quint/smp_foundation_contract.qnt",
      smpFoundationProjection.emitQuintFile),
    ("common/quint/scheduler_publication_contracts.qnt",
      schedulerPublicationProjection.emitQuintFile),
    ("common/quint/promise_multi_child_contracts.qnt",
      promiseMultiChildProjection.emitQuintFile),
    ("common/quint/thread_abandonment_lock_order.qnt",
      threadAbandonmentProjection.emitQuintFile),
    ("common/quint/interrupt_delivery_contracts.qnt",
      interruptDeliveryProjection.emitQuintFile),
    ("official-gambit/quint/official_runtime_trait_contracts.qnt",
      officialTrackProjection.emitQuintFile),
    ("official-gambit/quint/os_db_leaf_mutex_and_device_cleanup.qnt",
      osDbDeviceCleanupProjection.emitQuintFile),
    ("official-gambit/quint/foreign_tls_fork_safety_interleaving.qnt",
      foreignTlsForkSafetyProjection.emitQuintFile),
    ("official-gambit/quint/os_time_and_cwd_interleaving.qnt",
      osTimeAndCwdProjection.emitQuintFile),
    ("official-gambit/quint/tty_mode_stack_and_signals_interleaving.qnt",
      ttyModeStackAndSignalsProjection.emitQuintFile),
    ("official-gambit/quint/scheduler_stack_poll_interleaving.qnt",
      schedulerStackPollProjection.emitQuintFile),
    ("official-gambit/quint/device_condvar_btq_deq_interleaving.qnt",
      deviceCondvarBtqDeqProjection.emitQuintFile),
    ("official-gambit/quint/tls_want_op_and_err_buf_interleaving.qnt",
      tlsWantOpAndErrBufProjection.emitQuintFile),
    ("official-gambit/quint/cte_cas_trace_and_module_config_interleaving.qnt",
      cteCasTraceModuleConfigProjection.emitQuintFile),
    ("modern-design/quint/modern_runtime_trait_contracts.qnt",
      modernTrackProjection.emitQuintFile),
    ("modern-design/cache-ready-publication/quint/cache_ready_publication_interleaving.qnt",
      cacheReadyPublicationProjection.emitQuintFile),
    ("modern-design/atomic-owner-outcomes/quint/atomic_owner_claim_interleaving.qnt",
      atomicOwnerClaimProjection.emitQuintFile),
    ("modern-design/asymmetric-gc-handshake/quint/asymmetric_handshake_interleaving.qnt",
      asymmetricHandshakeProjection.emitQuintFile),
    ("modern-design/binding-read-activation/quint/binding_activation_interleaving.qnt",
      bindingActivationProjection.emitQuintFile),
    ("modern-design/callback-producer-and-carry/quint/callback_producer_carry_interleaving.qnt",
      callbackProducerCarryProjection.emitQuintFile),
    ("modern-design/control-word-lifecycle/quint/control_word_lifecycle_interleaving.qnt",
      controlWordLifecycleProjection.emitQuintFile) ]

private def joinPath (root rel : String) : System.FilePath :=
  System.FilePath.mk root / rel

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--write", root] =>
      for (rel, content) in generatedTargets do
        let path := joinPath root rel
        if let some parent := path.parent then
          IO.FS.createDirAll parent
        IO.FS.writeFile path content
        IO.println s!"[EMIT] wrote {rel} ({content.length} bytes)"
      return 0
  | ["--check", root] =>
      let mut mismatches : Nat := 0
      for (rel, expected) in generatedTargets do
        let path := joinPath root rel
        if !(← path.pathExists) then
          IO.eprintln s!"[DRIFT] missing generated Quint file: {rel}"
          mismatches := mismatches + 1
        else
          let actual ← IO.FS.readFile path
          if actual != expected then
            IO.eprintln s!"[DRIFT] {rel} differs from LeanPoo POO QNT emitter output!"
            mismatches := mismatches + 1
          else
            IO.println s!"[OK] zero-drift verified: {rel} ({actual.length} bytes)"
      if mismatches == 0 then
        IO.println s!"[PASS] All {generatedTargets.length} LeanPoo-generated Quint specs match verbatim."
        return 0
      else
        IO.eprintln s!"[FAIL] {mismatches} generated Quint file(s) drifted from Lean source."
        return 1
  | _ =>
      IO.eprintln "Usage: gambit-quint-emit (--write | --check) <formal-root>"
      return 2
