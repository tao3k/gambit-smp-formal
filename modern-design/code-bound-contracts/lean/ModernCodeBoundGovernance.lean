import PooContracts
import ManifestCodeSubject
import LeanPoo.Verification.AdaptiveProfile
import LeanPoo.Verification.AdversarialSearch
import LeanPoo.Verification.ConformanceModel
import LeanPoo.Verification.JsonProto
import LeanPoo.Verification.ManifestProto
import LeanPoo.Verification.RefinementPremisesModel
import LeanPoo.Verification.RefinementPremises
import CrossLayerSeamRefutation
import RuntimeLayerSeamRefutation
import ConcSubstrateBackwardRefutation
import SyncBarrierBackwardRefutation
import ReactorBackwardRefutation
import VmRegistryBackwardRefutation
import ParkerBitmapBackwardRefutation
import CoreBtqWorkStealingArch
import NurseryBarrierBackwardRefutation
import ConcurrentMajorBackwardRefutation
import ImmixEvacBackwardRefutation
import EffectHandlerBackwardRefutation
import GeneratorUnwindBackwardRefutation
import Srfi226BackwardRefutation
import WorkStealingBackwardRefutation
import FiberChannelBackwardRefutation
import WaiterKernelBackwardRefutation

/-!
  Dedicated Modern-Design Real-Code Governance & Unified 3-Tier Verification
  Bridge (`Gambit.ModernDesign.CodeBoundGovernance`).

  Cleanly separated from `official-gambit/code-bound-contracts/`:
  binds the `modern-design/<domain>/{lean,quint,cbmc,manifest.json}` runtime
  architecture models to LeanPoo's 3-tier verification integration architecture:
  1. Tier 1 (Zero duplicate harnesses): direct test + full-file mutation
     receipts bound via `def_live_receipt` and `def_code_protocol_suite`,
     declarative `commandAdapters`, and whole-codebase `RefinementPremises`.
  2. Tier 2 (Unified `BackwardSearch` action traces -> lightweight replay):
     80 kernel-verified `BackwardSearch` probes across 14 runtime domains
     (L0-L5) + 7 cross-layer runtime seams (26 hardened exhaustive proofs +
     54 shortest mutant counterexample syntheses exported as JSON & Scheme
     S-expressions).
  3. Tier 3 (Concise Quint ITF / `adversarialGoals` strictly for core
     concurrent protocols): declarative JSON-POO `ManifestProto` + adaptive
     profiles with quarantine soundness.
-/

namespace Gambit.ModernDesign.CodeBoundGovernance

open LeanPoo.Functional.ObjectContract
open LeanPoo.Functional.EmpiricalRefutation
open LeanPoo.Object
open LeanPoo.Object.CodeBoundEntry
open LeanPoo.Object.CodeContractSyntax
open LeanPoo.Proof
open LeanPoo.Verification
open Gambit.Official.ManifestCodeSubject

/-! ## 1. Landed Modern-Design Real-Code Receipts (`def_live_receipt`) -/

def_live_receipt modernConcSubstrate "concurrency-substrate"
  sources: ["lib/conc_primitives.h" @@ "live:conc_primitives.h",
            "lib/_conc/futex.h" @@ "live:futex.h",
            "lib/_conc/os_futex.h" @@ "live:os_futex.h"]
  spec:    ("modern-design/concurrency-substrate/lean/ConcurrencySubstrateLaws.lean" @@ "live:conc-spec")
  oracle:  ("modern-design/concurrency-substrate/manifest.json" @@ "live:conc-oracle")
  digest:  "bundle:modern-conc-substrate-v1"
  probes:  [conformanceProbe "cbmc-pso:conc_substrate_pso",
            faultKillProbe "MUTANT_DROP_DEKKER_FENCE"]

def_live_receipt modernSyncBarrier "asymmetric-gc-handshake"
  sources: ["lib/_setup/interrupts-and-sync.inc" @@ "live:interrupts-and-sync.inc",
            "lib/_setup/pstate-vmstate-setup.inc" @@ "live:pstate-vmstate-setup.inc"]
  spec:    ("modern-design/asymmetric-gc-handshake/cbmc/sync_futex_tree_dekker_pso.c" @@ "live:sync-spec")
  oracle:  ("modern-design/asymmetric-gc-handshake/manifest.json" @@ "live:sync-oracle")
  digest:  "bundle:modern-sync-barrier-v1"
  probes:  [conformanceProbe "cbmc-pso:sync_futex_tree_dekker_pso",
            faultKillProbe "MUTANT_SKIP_WAITER_COUNT",
            faultKillProbe "MUTANT_PLAIN_GCHT_CLEAR"]

def_live_receipt modernIoReactor "io-reactor"
  sources: ["lib/_os_io/select-reactor.inc" @@ "live:select-reactor.inc",
            "lib/_os_io/generic-devices.inc" @@ "live:generic-devices.inc",
            "lib/_os_io/device-groups.inc" @@ "live:device-groups.inc",
            "lib/_os_io/device-open-core.inc" @@ "live:device-open-core.inc",
            "lib/_os_io/device-select-loop.inc" @@ "live:device-select-loop.inc",
            "lib/_os_io/module-setup.inc" @@ "live:io-module-setup.inc"]
  spec:    ("modern-design/io-reactor/quint/smp_io_select_close_custody.qnt" @@ "live:io-spec")
  oracle:  ("modern-design/io-reactor/manifest.json" @@ "live:io-oracle")
  digest:  "bundle:modern-io-reactor-v1"
  probes:  [conformanceProbe "cbmc-pso:device_borrow_release_pso",
            conformanceProbe "cbmc-pso:select_reactor_custody_pso",
            faultKillProbe "MUTANT_RAW_FOREIGN_PTR_DEREF",
            faultKillProbe "MUTANT_DROP_SIGCHLD_DEKKER_FENCE",
            faultKillProbe "MUTANT_DROP_GEN_CHECK",
            faultKillProbe "MUTANT_DROP_CLOSE_GEN_BUMP",
            faultKillProbe "MUTANT_DROP_FORK_PID_RESET",
            faultKillProbe "MUTANT_DROP_FD_BOUNDS_CHECK"]

def_live_receipt modernSchemeSmp "concurrent-tables-and-queues"
  sources: ["lib/_kernel/interrupts-and-dynamic-env.scm" @@ "live:interrupts-and-dynamic-env.scm",
            "lib/_kernel/gc-and-vm-c.scm" @@ "live:gc-and-vm-c.scm",
            "lib/_system/tables-core-c.scm" @@ "live:tables-core-c.scm",
            "lib/_thread/smp-thread-start-join.scm" @@ "live:smp-thread-start-join.scm",
            "lib/_thread/smp-mutex.scm" @@ "live:smp-mutex.scm"]
  spec:    ("modern-design/concurrent-tables-and-queues/cbmc/scheme_smp_unification_pso.c" @@ "live:scm-smp-spec")
  oracle:  ("modern-design/concurrent-tables-and-queues/manifest.json" @@ "live:scm-smp-oracle")
  digest:  "bundle:modern-scheme-smp-v1"
  probes:  [conformanceProbe "cbmc-pso:scheme_smp_unification_pso",
            faultKillProbe "MUTANT_UNPINNED_GCHT_REHASH",
            faultKillProbe "MUTANT_EARLY_END_CONDVAR_CLEAR",
            faultKillProbe "MUTANT_PROMISE_STALE_TOKEN_OVERWRITE",
            faultKillProbe "MUTANT_DROP_VM_RESIZE_PRE_SETUP_BARRIER"]

def_live_receipt modernVmRegistryResize "vm-registry-and-resize-transaction"
  sources: ["lib/_setup/vm-registry.inc" @@ "live:vm-registry.inc",
            "lib/_setup/global-state-and-vm.inc" @@ "live:global-state-and-vm.inc",
            "lib/_setup/interrupts-and-sync.inc" @@ "live:interrupts-and-sync.inc",
            "lib/_setup/pstate-vmstate-setup.inc" @@ "live:pstate-vmstate-setup.inc",
            "lib/_setup/program-setup.inc" @@ "live:program-setup.inc",
            "lib/_mem/object-scanning.inc" @@ "live:object-scanning.inc"]
  spec:    ("modern-design/vm-registry-and-resize-transaction/quint/vm_resize_transaction.qnt" @@ "live:vm-reg-spec")
  oracle:  ("modern-design/vm-registry-and-resize-transaction/manifest.json" @@ "live:vm-reg-oracle")
  digest:  "bundle:modern-vm-registry-v1"
  probes:  [conformanceProbe "cbmc-pso:vm_registry_resize_pso",
            faultKillProbe "MUTANT_DROP_REGISTRY_FLUSH_DEKKER",
            faultKillProbe "MUTANT_DROP_MEMBER_GATE_CLOSE",
            faultKillProbe "MUTANT_DROP_GROW_ROLLBACK",
            faultKillProbe "MUTANT_DROP_LAUNCH_GATE_PARK"]

def_live_receipt modernEpochParkerAffinity "heterogeneous-parker-and-affinity"
  sources: ["lib/os_thread.c" @@ "live:os_thread.c",
            "lib/_os_thread/cpu-topology.inc" @@ "live:cpu-topology.inc",
            "lib/_os_thread/affinity-pstate.inc" @@ "live:affinity-pstate.inc",
            "lib/_os_thread/thread-lifecycle.inc" @@ "live:thread-lifecycle.inc",
            "lib/_os_thread/module-lifecycle.inc" @@ "live:module-lifecycle.inc",
            "lib/_thread/smp-btq-and-toq.scm" @@ "live:smp-btq-and-toq.scm",
            "lib/_setup/interrupts-and-sync.inc" @@ "live:interrupts-and-sync-parker.inc"]
  spec:    ("modern-design/heterogeneous-parker-and-affinity/quint/epoch_parker_affinity_arch.qnt" @@ "live:parker-spec")
  oracle:  ("modern-design/heterogeneous-parker-and-affinity/manifest.json" @@ "live:parker-oracle")
  digest:  "bundle:modern-parker-affinity-v1"
  probes:  [conformanceProbe "cbmc-pso:epoch_parker_worksteal_pso",
            faultKillProbe "MUTANT_DROP_ENQUEUE_TO_EPOCH_RELEASE",
            faultKillProbe "MUTANT_DROP_PARKER_DEKKER_FENCE",
            faultKillProbe "MUTANT_SKIP_EPOCH_RECHECK",
            faultKillProbe "MUTANT_SHRINK_FORGOT_IDLE_DEC"]

def_live_receipt modernWorkStealing "work-stealing"
  sources: ["lib/_thread/smp-time-and-queues.scm" @@ "live:smp-time-and-queues.scm",
            "lib/_thread/smp-btq-and-toq.scm" @@ "live:smp-btq-and-toq-ws.scm",
            "lib/_thread/smp-thread-execution.scm" @@ "live:smp-thread-execution.scm",
            "include/_gambit/activity_log.h.in" @@ "live:activity_log.h.in",
            "include/_gambit/vm_state.h.in" @@ "live:vm_state.h.in",
            "include/_gambit/processor_state.h.in" @@ "live:processor_state.h.in"]
  spec:    ("modern-design/work-stealing/quint/core_btq_worksteal_arch.qnt" @@ "live:ws-spec")
  oracle:  ("modern-design/work-stealing/manifest.json" @@ "live:ws-oracle")
  digest:  "bundle:modern-worksteal-v1"
  probes:  [conformanceProbe "cbmc-pso:epoch_parker_worksteal_pso",
            faultKillProbe "MUTANT_CLEAR_MASK_WHILE_NONEMPTY",
            faultKillProbe "MUTANT_STEAL_PINNED"]

def_live_receipt modernRefinementPremises "refinement-premises"
  sources: ["lib/_io#.scm" @@ "live:_io#.scm",
            "lib/_os_io/generic-devices.inc" @@ "live:generic-devices-prem.inc",
            "lib/_setup/vm-registry.inc" @@ "live:vm-registry-prem.inc",
            "include/_gambit/vm_state.h.in" @@ "live:vm_state-prem.h.in"]
  spec:    ("modern-design/code-bound-contracts/suite/premises.json" @@ "live:premises-json")
  oracle:  ("modern-design/code-bound-contracts/lean/ModernAttackReplayMain.lean" @@ "live:premises-oracle")
  digest:  "bundle:modern-premises-v1"
  probes:  [conformanceProbe "premise:whole-codebase",
            faultKillProbe "MUTANT_PREMISE_RAW_CLOSE",
            faultKillProbe "MUTANT_PREMISE_POST_UNLOCK_TIMEOUT",
            faultKillProbe "MUTANT_PREMISE_DROP_KQUEUE_LOCK",
            faultKillProbe "MUTANT_PREMISE_UNCLASSIFIED_GLOBAL",
            faultKillProbe "MUTANT_PREMISE_SEALED_OVERLAY_BYPASS"]

@[instance_reducible] private def modernGovernanceProtocol : Protocol Nat Bool where
  inv n := n ≤ 64
  authorized _ _ := True
  transition _ _ n' := n' ≤ 64
  step_sound _ _ _ _ _ hTr := hTr

def_code_protocol_suite (Nat, Bool)
  default_protocol: modernGovernanceProtocol {
  bind: modernConcProtocol        entry: modernConcSubstrateEntry
    require_probes: [faultKillProbe "MUTANT_DROP_DEKKER_FENCE"]
  bind: modernSyncBarrierProtocol entry: modernSyncBarrierEntry
    require_probes: [faultKillProbe "MUTANT_SKIP_WAITER_COUNT"]
  bind: modernIoReactorProtocol   entry: modernIoReactorEntry
    require_probes: [faultKillProbe "MUTANT_RAW_FOREIGN_PTR_DEREF",
                     faultKillProbe "MUTANT_DROP_SIGCHLD_DEKKER_FENCE",
                     faultKillProbe "MUTANT_DROP_GEN_CHECK",
                     faultKillProbe "MUTANT_DROP_CLOSE_GEN_BUMP",
                     faultKillProbe "MUTANT_DROP_FORK_PID_RESET",
                     faultKillProbe "MUTANT_DROP_FD_BOUNDS_CHECK"]
  bind: modernSchemeSmpProtocol   entry: modernSchemeSmpEntry
    require_probes: [faultKillProbe "MUTANT_UNPINNED_GCHT_REHASH",
                     faultKillProbe "MUTANT_EARLY_END_CONDVAR_CLEAR",
                     faultKillProbe "MUTANT_PROMISE_STALE_TOKEN_OVERWRITE",
                     faultKillProbe "MUTANT_DROP_VM_RESIZE_PRE_SETUP_BARRIER"]
  bind: modernVmRegistryProtocol  entry: modernVmRegistryResizeEntry
    require_probes: [faultKillProbe "MUTANT_DROP_REGISTRY_FLUSH_DEKKER",
                     faultKillProbe "MUTANT_DROP_MEMBER_GATE_CLOSE",
                     faultKillProbe "MUTANT_DROP_GROW_ROLLBACK",
                     faultKillProbe "MUTANT_DROP_LAUNCH_GATE_PARK"]
  bind: modernEpochParkerProtocol entry: modernEpochParkerAffinityEntry
    require_probes: [faultKillProbe "MUTANT_DROP_ENQUEUE_TO_EPOCH_RELEASE",
                     faultKillProbe "MUTANT_DROP_PARKER_DEKKER_FENCE",
                     faultKillProbe "MUTANT_SKIP_EPOCH_RECHECK",
                     faultKillProbe "MUTANT_SHRINK_FORGOT_IDLE_DEC"]
  bind: modernWorkStealProtocol   entry: modernWorkStealingEntry
    require_probes: [faultKillProbe "MUTANT_CLEAR_MASK_WHILE_NONEMPTY",
                     faultKillProbe "MUTANT_STEAL_PINNED"]
  bind: modernPremisesProtocol    entry: modernRefinementPremisesEntry
    require_probes: [faultKillProbe "MUTANT_PREMISE_RAW_CLOSE",
                     faultKillProbe "MUTANT_PREMISE_POST_UNLOCK_TIMEOUT",
                     faultKillProbe "MUTANT_PREMISE_DROP_KQUEUE_LOCK",
                     faultKillProbe "MUTANT_PREMISE_UNCLASSIFIED_GLOBAL",
                     faultKillProbe "MUTANT_PREMISE_SEALED_OVERLAY_BYPASS"]
}

def_code_contract_suite modernDesignSuite
  entries: [modernConcSubstrateEntry, modernSyncBarrierEntry, modernIoReactorEntry,
            modernSchemeSmpEntry, modernVmRegistryResizeEntry,
            modernEpochParkerAffinityEntry, modernWorkStealingEntry,
            modernRefinementPremisesEntry]

/-! ## 2. Declarative `commandAdapters` Resolution -/

def cTestCommandAdapters : List (String × OverlayAdapter) :=
  [("gcc-16", { runInOverlay := true, envSet := [("GAMBIT_OVERLAY_ROOT", "{overlay}")] }),
   ("gsi",    { runInOverlay := true, envSet := [("GAMBIT_OVERLAY_ROOT", "{overlay}")] })]

/-! ## 3. Agent-Adaptive Verification Profiles & Triage Soundness -/

/-- Fast edit-compile-verify inner-loop profile for AI agents iterating on
Gambit SMP patches: preserves strict blocking safety gates with faster `.qnt`
simulation budgets. -/
def gambitInnerLoopProfile : RefutationProfile :=
  { name := "gambit-inner-loop"
    mutantsPerFile := 1
    blockingMutantsPerFile := 1
    traceScalePct := 100
    goalSampleScalePct := 50
    goalStepScalePct := 100
    quintSimSamples := 600
    quintMutantSamples := 150
    includeExploratory := false
    noisePolicy := .strict }

/-- Deep adversarial bug-hunting profile for Gambit SMP concurrency stress:
scales `.qnt` simulations and `BackwardSearch` budgets upward, enables
exploratory checks, and quarantines exploratory findings into structured
`VerificationReport` telemetry without weakening blocking gates. -/
def gambitDeepHuntProfile : RefutationProfile :=
  { name := "gambit-deep-hunt"
    mutantsPerFile := 4
    blockingMutantsPerFile := 2
    traceScalePct := 150
    goalSampleScalePct := 250
    goalStepScalePct := 150
    quintSimSamples := 4000
    quintMutantSamples := 1000
    includeExploratory := true
    noisePolicy := .quarantineExploratory }

def modernAdaptiveProfiles : List RefutationProfile :=
  [gambitInnerLoopProfile, gambitDeepHuntProfile]

theorem modernAdaptiveProfiles_all_valid :
    modernAdaptiveProfiles.all RefutationProfile.valid = true := by
  decide

theorem modern_blocking_obligation_never_silenced
    (p : RefutationProfile) (f : FindingTriage)
    (hTier : f.tier = .blocking) (hFail : f.passed = false) :
    f.blocksGate p.noisePolicy = true :=
  blocking_failure_always_blocks_gate p.noisePolicy f hTier hFail

theorem modern_deep_hunt_isolates_exploratory
    (f : FindingTriage) (hTier : f.tier = .exploratory) (hFail : f.passed = false) :
    f.blocksGate gambitDeepHuntProfile.noisePolicy = false :=
  quarantine_isolates_exploratory_failure f hTier hFail

theorem modern_inner_loop_cache_isolated_from_balanced :
    gambitInnerLoopProfile.cacheIdentity ≠ RefutationProfile.balanced.cacheIdentity :=
  profileCacheIdentity_distinguishes_mutants
    gambitInnerLoopProfile RefutationProfile.balanced (by decide)

theorem modern_deep_hunt_cache_isolated_from_balanced :
    gambitDeepHuntProfile.cacheIdentity ≠ RefutationProfile.balanced.cacheIdentity :=
  profileCacheIdentity_distinguishes_noisePolicy
    gambitDeepHuntProfile RefutationProfile.balanced (by decide)

#guard commandBasename "/opt/homebrew/bin/gcc-16" == "gcc-16"
#guard ({ modernIoReactorEntry with digest := "bundle:modern-io-drifted" }).admitted == false
#guard ({ modernVmRegistryResizeEntry with digest := "bundle:modern-vm-drifted" }).admitted == false
#guard (resolveRefutationProfile modernAdaptiveProfiles "gambit-inner-loop").toOption == some gambitInnerLoopProfile
#guard (resolveRefutationProfile modernAdaptiveProfiles "gambit-deep-hunt").toOption == some gambitDeepHuntProfile
#guard (resolveRefutationProfile modernAdaptiveProfiles "balanced").toOption == some RefutationProfile.balanced
#guard (resolveRefutationProfile modernAdaptiveProfiles "aggressive").toOption == some RefutationProfile.aggressive
#guard (resolveRefutationProfile modernAdaptiveProfiles "unknown-profile").isOk == false

/-! ## 4. Unified 80-Probe `BackwardSearch` Certification (14 Domains + 7 Seams) -/

theorem modern_target_filter_rejects_unknown
    (entries : List RefuteSuiteEntry) (badTarget : String)
    (hAbsent : (entries.map RefuteSuiteEntry.name).contains badTarget = false) :
    (selectTargetsByNames RefuteSuiteEntry.name [badTarget] entries).isOk = false :=
  selectTargetsByNames_rejects_unknown RefuteSuiteEntry.name [badTarget] entries badTarget
    (by simp) hAbsent

theorem modern_adversarial_goal_rejects_empty_step (g : AdversarialGoalSpec)
    (hEmpty : g.step = some "") : g.valid = false :=
  adversarialGoal_valid_rejects_empty_step g hEmpty

/-- Core SMP runtime `BackwardSearch` certification (30 probes across
    concurrency-substrate, asymmetric-gc-handshake, io-reactor,
    vm-registry-and-resize-transaction, and heterogeneous-parker-and-affinity,
    plus 2 architecture cost/counter refutations), 0 `sorryAx` / 0 `native_decide`. -/
theorem modern_smp_backward_refutations_verified :
    (match Gambit.ModernDesign.ConcSubstrateBackwardRefutation.c4HardenedResult with | .exhausted _ => true | _ => false) = true ∧
    (match Gambit.ModernDesign.ConcSubstrateBackwardRefutation.c4DropDekkerResult with | .refuted tr => tr.steps.any (fun st => st.1 == .badDropDekkerSeqCst) | _ => false) = true ∧
    (match Gambit.ModernDesign.ConcSubstrateBackwardRefutation.c4DropContendedWakeResult with | .refuted tr => tr.steps.any (fun st => st.1 == .badDropContendedWake) | _ => false) = true ∧
    (match Gambit.ModernDesign.SyncBarrierBackwardRefutation.c5HardenedResult with | .exhausted _ => true | _ => false) = true ∧
    (match Gambit.ModernDesign.SyncBarrierBackwardRefutation.c5SkipWaiterBitResult with | .refuted tr => tr.steps.any (fun st => st.1 == .badSkipWaiterBit) | _ => false) = true ∧
    (match Gambit.ModernDesign.SyncBarrierBackwardRefutation.c5PlainGchtClearResult with | .refuted tr => tr.steps.any (fun st => st.1 == .badPlainGchtClear) | _ => false) = true ∧
    (GambitModern.IoReactor.BackwardRefutation.reactorBackwardProbes "bundle:modern-io-reactor-v1").all
      (ProbeObservation.satisfied "bundle:modern-io-reactor-v1") = true ∧
    (GambitModern.VmRegistryResize.BackwardRefutation.vmRegistryBackwardProbes "bundle:modern-vm-registry-v1").all
      (ProbeObservation.satisfied "bundle:modern-vm-registry-v1") = true ∧
    (match Gambit.ModernDesign.ParkerBitmapBackwardRefutation.b3HardenedResult with | .exhausted _ => true | _ => false) = true ∧
    (match Gambit.ModernDesign.ParkerBitmapBackwardRefutation.b3SkipEpochMutantResult with | .refuted tr => tr.steps.any (fun st => st.1 == .badSkipEpochCheck) | _ => false) = true ∧
    (match Gambit.ModernDesign.ParkerBitmapBackwardRefutation.b3ShrinkDriftMutantResult with | .refuted tr => tr.steps.any (fun st => st.1 == .badShrinkForgotIdleDec) | _ => false) = true ∧
    (match Gambit.ModernDesign.ParkerBitmapBackwardRefutation.b3MaskMutantResult with | .refuted tr => tr.steps.any (fun st => st.1 == .badClearMaskWhileNonEmpty) | _ => false) = true ∧
    (match Gambit.ModernDesign.ParkerBitmapBackwardRefutation.b3PinnedStealMutantResult with | .refuted tr => tr.steps.any (fun st => st.1 == .badStealPinned) | _ => false) = true ∧
    (match Gambit.ModernDesign.ParkerBitmapBackwardRefutation.unifiedB3HardenedResult with | .exhausted _ => true | _ => false) = true ∧
    (match Gambit.ModernDesign.ParkerBitmapBackwardRefutation.unifiedB3DropSyncNotifyMutantResult with
     | .refuted tr => tr.steps.any (fun st => st.1 == .badSyncForgetNotify)
     | _ => false) = true ∧
    (match Gambit.ModernDesign.ParkerBitmapBackwardRefutation.unifiedB3SkipEpochMutantResult with
     | .refuted tr => tr.steps.any (fun st => st.1 == .badCommitSkipEpoch)
     | _ => false) = true ∧
    (¬ ∀ ops, Gambit.ModernDesign.CoreBtqWorkStealingArch.exactMultiWordAnyNonEmpty ops =
              Gambit.ModernDesign.CoreBtqWorkStealingArch.legacyHiCounterAnyNonEmpty ops) ∧
    (¬ ∀ np, np ≥ 2 → Gambit.ModernDesign.CoreBtqWorkStealingArch.legacyEpochSumCost np ≤
                      Gambit.ModernDesign.CoreBtqWorkStealingArch.unifiedParkerWordCost np) :=
  ⟨Gambit.ModernDesign.ConcSubstrateBackwardRefutation.c4_hardened_no_bad_state,
   Gambit.ModernDesign.ConcSubstrateBackwardRefutation.c4_drop_dekker_refuted,
   Gambit.ModernDesign.ConcSubstrateBackwardRefutation.c4_drop_contended_wake_refuted,
   Gambit.ModernDesign.SyncBarrierBackwardRefutation.c5_hardened_no_bad_state,
   Gambit.ModernDesign.SyncBarrierBackwardRefutation.c5_skip_waiter_bit_refuted,
   Gambit.ModernDesign.SyncBarrierBackwardRefutation.c5_plain_gcht_clear_refuted,
   GambitModern.IoReactor.BackwardRefutation.reactorBackwardProbes_all_satisfied,
   GambitModern.VmRegistryResize.BackwardRefutation.vmRegistryBackwardProbes_all_satisfied,
   Gambit.ModernDesign.ParkerBitmapBackwardRefutation.b3_hardened_no_bad_state,
   Gambit.ModernDesign.ParkerBitmapBackwardRefutation.b3_skip_epoch_mutant_refuted,
   Gambit.ModernDesign.ParkerBitmapBackwardRefutation.b3_shrink_drift_mutant_refuted,
   Gambit.ModernDesign.ParkerBitmapBackwardRefutation.b3_mask_mutant_refuted,
   Gambit.ModernDesign.ParkerBitmapBackwardRefutation.b3_pinned_steal_mutant_refuted,
   Gambit.ModernDesign.ParkerBitmapBackwardRefutation.unified_b3_hardened_no_bad_state,
   Gambit.ModernDesign.ParkerBitmapBackwardRefutation.unified_b3_drop_sync_notify_refuted,
   Gambit.ModernDesign.ParkerBitmapBackwardRefutation.unified_b3_skip_epoch_refuted,
   Gambit.ModernDesign.CoreBtqWorkStealingArch.legacy_hi_counter_refuted,
   Gambit.ModernDesign.CoreBtqWorkStealingArch.legacy_epoch_sum_cost_refuted⟩

/-- GC, continuation, effect-handler, and fiber runtime `BackwardSearch`
    certification (36 probes across 9 domains: 9 hardened `.exhausted` + 27
    mutant `.refuted`), composed directly from per-domain kernel proofs. -/
theorem modern_gc_control_fiber_backward_refutations_verified :
    -- L3 Memory & GC (12 probes)
    (match Gambit.ModernDesign.NurseryBarrierBackwardRefutation.nurseryHardenedResult with | .exhausted _ => true | _ => false) = true ∧
    (match Gambit.ModernDesign.NurseryBarrierBackwardRefutation.nurserySkipBarrierResult with | .refuted tr => tr.steps.any (fun st => st.1 == .badStoreSkipBarrier) | _ => false) = true ∧
    (match Gambit.ModernDesign.NurseryBarrierBackwardRefutation.nurseryIgnoreFfiPinResult with | .refuted tr => tr.steps.any (fun st => st.1 == .badMinorGcIgnoreFfiPin) | _ => false) = true ∧
    (match Gambit.ModernDesign.NurseryBarrierBackwardRefutation.nurseryUnpromotedShareResult with | .refuted tr => tr.steps.any (fun st => st.1 == .badShareWithoutPromote) | _ => false) = true ∧
    (match Gambit.ModernDesign.ConcurrentMajorBackwardRefutation.majorHardenedResult with | .exhausted _ => true | _ => false) = true ∧
    (match Gambit.ModernDesign.ConcurrentMajorBackwardRefutation.majorSkipSatbResult with | .refuted tr => tr.steps.any (fun st => st.1 == .badOverwriteSkipSatb) | _ => false) = true ∧
    (match Gambit.ModernDesign.ConcurrentMajorBackwardRefutation.majorSweepBeforeRemarkResult with | .refuted tr => tr.steps.any (fun st => st.1 == .badSweepBeforeRemark) | _ => false) = true ∧
    (match Gambit.ModernDesign.ConcurrentMajorBackwardRefutation.majorRemarkSkipDrainResult with | .refuted tr => tr.steps.any (fun st => st.1 == .badRemarkSkipSatbDrain) | _ => false) = true ∧
    (match Gambit.ModernDesign.ImmixEvacBackwardRefutation.immixHardenedResult with | .exhausted _ => true | _ => false) = true ∧
    (match Gambit.ModernDesign.ImmixEvacBackwardRefutation.immixEvacPinnedResult with | .refuted tr => tr.steps.any (fun st => st.1 == .badEvacPinnedObj) | _ => false) = true ∧
    (match Gambit.ModernDesign.ImmixEvacBackwardRefutation.immixDoubleFwdResult with | .refuted tr => tr.steps.any (fun st => st.1 == .badDoubleForward) | _ => false) = true ∧
    (match Gambit.ModernDesign.ImmixEvacBackwardRefutation.immixMunmapLiveResult with | .refuted tr => tr.steps.any (fun st => st.1 == .badMunmapLiveSlab) | _ => false) = true ∧
    -- L4 Continuations, Effects & Generators (12 probes)
    (match Gambit.ModernDesign.EffectHandlerBackwardRefutation.effHardenedResult with | .exhausted _ => true | _ => false) = true ∧
    (match Gambit.ModernDesign.EffectHandlerBackwardRefutation.effZombieCapResult with | .refuted tr => tr.steps.any (fun st => st.1 == .badInvokeZombieCap) | _ => false) = true ∧
    (match Gambit.ModernDesign.EffectHandlerBackwardRefutation.effHandlerLeakResult with | .refuted tr => tr.steps.any (fun st => st.1 == .badExitWithoutPopHandler) | _ => false) = true ∧
    (match Gambit.ModernDesign.EffectHandlerBackwardRefutation.effBarrierBypassResult with | .refuted tr => tr.steps.any (fun st => st.1 == .badResumeAcrossBarrier) | _ => false) = true ∧
    (match Gambit.ModernDesign.GeneratorUnwindBackwardRefutation.genHardenedResult with | .exhausted _ => true | _ => false) = true ∧
    (match Gambit.ModernDesign.GeneratorUnwindBackwardRefutation.genReentrantResult with | .refuted tr => tr.steps.any (fun st => st.1 == .badReentrantResumeRunning) | _ => false) = true ∧
    (match Gambit.ModernDesign.GeneratorUnwindBackwardRefutation.genLifoReverseResult with | .refuted tr => tr.steps.any (fun st => st.1 == .badReverseLifoUnwind) | _ => false) = true ∧
    (match Gambit.ModernDesign.GeneratorUnwindBackwardRefutation.genGuardLeakResult with | .refuted tr => tr.steps.any (fun st => st.1 == .badFinishSkipGuardCleanup) | _ => false) = true ∧
    (match Gambit.ModernDesign.Srfi226BackwardRefutation.srfi226HardenedResult with | .exhausted _ => true | _ => false) = true ∧
    (match Gambit.ModernDesign.Srfi226BackwardRefutation.srfi226DoubleResumeResult with | .refuted tr => tr.steps.any (fun st => st.1 == .badResumeNonAtomic) | _ => false) = true ∧
    (match Gambit.ModernDesign.Srfi226BackwardRefutation.srfi226BarrierResult with | .refuted tr => tr.steps.any (fun st => st.1 == .badCasBeforeBarrierCheck) | _ => false) = true ∧
    (match Gambit.ModernDesign.Srfi226BackwardRefutation.srfi226SatbReclaimResult with | .refuted tr => tr.steps.any (fun st => st.1 == .badReclaimDuringSatb) | _ => false) = true ∧
    -- L5 Work-Stealing, Fiber Channels & Waiter Kernel (12 probes)
    (match Gambit.ModernDesign.WorkStealingBackwardRefutation.wsHardenedResult with | .exhausted _ => true | _ => false) = true ∧
    (match Gambit.ModernDesign.WorkStealingBackwardRefutation.wsOwnerPopNoCasResult with | .refuted tr => tr.steps.any (fun st => st.1 == .badOwnerPopNoCas) | _ => false) = true ∧
    (match Gambit.ModernDesign.WorkStealingBackwardRefutation.wsOverwriteSlotResult with | .refuted tr => tr.steps.any (fun st => st.1 == .badOverwriteLiveSlot) | _ => false) = true ∧
    (match Gambit.ModernDesign.WorkStealingBackwardRefutation.wsLeakPermitResult with | .refuted tr => tr.steps.any (fun st => st.1 == .badLeakSearchPermit) | _ => false) = true ∧
    (match Gambit.ModernDesign.FiberChannelBackwardRefutation.chanHardenedResult with | .exhausted _ => true | _ => false) = true ∧
    (match Gambit.ModernDesign.FiberChannelBackwardRefutation.chanFifoBypassResult with | .refuted tr => tr.steps.any (fun st => st.1 == .badSlowRecvBypassRing) | _ => false) = true ∧
    (match Gambit.ModernDesign.FiberChannelBackwardRefutation.chanCancelAbaResult with | .refuted tr => tr.steps.any (fun st => st.1 == .badCancelCasAbaRecycle) | _ => false) = true ∧
    (match Gambit.ModernDesign.FiberChannelBackwardRefutation.chanSelectDualClaimResult with | .refuted tr => tr.steps.any (fun st => st.1 == .badSelectDualClaim) | _ => false) = true ∧
    (match Gambit.ModernDesign.WaiterKernelBackwardRefutation.waiterHardenedResult with | .exhausted _ => true | _ => false) = true ∧
    (match Gambit.ModernDesign.WaiterKernelBackwardRefutation.waiterTimeoutClobberResult with | .refuted tr => tr.steps.any (fun st => st.1 == .badTimeoutClobbersWoken) | _ => false) = true ∧
    (match Gambit.ModernDesign.WaiterKernelBackwardRefutation.waiterDoubleWakeResult with | .refuted tr => tr.steps.any (fun st => st.1 == .badDoubleClaimWake) | _ => false) = true ∧
    (match Gambit.ModernDesign.WaiterKernelBackwardRefutation.waiterWakeBeforePublishResult with | .refuted tr => tr.steps.any (fun st => st.1 == .badWakeBeforePublish) | _ => false) = true :=
  ⟨Gambit.ModernDesign.NurseryBarrierBackwardRefutation.nursery_hardened_no_bad_state,
   Gambit.ModernDesign.NurseryBarrierBackwardRefutation.nursery_skip_barrier_refuted,
   Gambit.ModernDesign.NurseryBarrierBackwardRefutation.nursery_ignore_ffi_pin_refuted,
   Gambit.ModernDesign.NurseryBarrierBackwardRefutation.nursery_unpromoted_share_refuted,
   Gambit.ModernDesign.ConcurrentMajorBackwardRefutation.major_hardened_no_bad_state,
   Gambit.ModernDesign.ConcurrentMajorBackwardRefutation.major_skip_satb_refuted,
   Gambit.ModernDesign.ConcurrentMajorBackwardRefutation.major_sweep_before_remark_refuted,
   Gambit.ModernDesign.ConcurrentMajorBackwardRefutation.major_remark_skip_drain_refuted,
   Gambit.ModernDesign.ImmixEvacBackwardRefutation.immix_hardened_no_bad_state,
   Gambit.ModernDesign.ImmixEvacBackwardRefutation.immix_evac_pinned_refuted,
   Gambit.ModernDesign.ImmixEvacBackwardRefutation.immix_double_forward_refuted,
   Gambit.ModernDesign.ImmixEvacBackwardRefutation.immix_munmap_live_slab_refuted,
   Gambit.ModernDesign.EffectHandlerBackwardRefutation.eff_hardened_no_bad_state,
   Gambit.ModernDesign.EffectHandlerBackwardRefutation.eff_zombie_cap_refuted,
   Gambit.ModernDesign.EffectHandlerBackwardRefutation.eff_handler_leak_refuted,
   Gambit.ModernDesign.EffectHandlerBackwardRefutation.eff_barrier_bypass_refuted,
   Gambit.ModernDesign.GeneratorUnwindBackwardRefutation.gen_hardened_no_bad_state,
   Gambit.ModernDesign.GeneratorUnwindBackwardRefutation.gen_reentrant_resume_refuted,
   Gambit.ModernDesign.GeneratorUnwindBackwardRefutation.gen_lifo_reverse_refuted,
   Gambit.ModernDesign.GeneratorUnwindBackwardRefutation.gen_guard_leak_refuted,
   Gambit.ModernDesign.Srfi226BackwardRefutation.srfi226_hardened_no_bad_state,
   Gambit.ModernDesign.Srfi226BackwardRefutation.srfi226_double_resume_refuted,
   Gambit.ModernDesign.Srfi226BackwardRefutation.srfi226_cas_before_barrier_refuted,
   Gambit.ModernDesign.Srfi226BackwardRefutation.srfi226_reclaim_during_satb_refuted,
   Gambit.ModernDesign.WorkStealingBackwardRefutation.ws_hardened_no_bad_state,
   Gambit.ModernDesign.WorkStealingBackwardRefutation.ws_owner_pop_no_cas_refuted,
   Gambit.ModernDesign.WorkStealingBackwardRefutation.ws_overwrite_slot_refuted,
   Gambit.ModernDesign.WorkStealingBackwardRefutation.ws_leak_permit_refuted,
   Gambit.ModernDesign.FiberChannelBackwardRefutation.chan_hardened_no_bad_state,
   Gambit.ModernDesign.FiberChannelBackwardRefutation.chan_fifo_bypass_refuted,
   Gambit.ModernDesign.FiberChannelBackwardRefutation.chan_cancel_aba_refuted,
   Gambit.ModernDesign.FiberChannelBackwardRefutation.chan_select_dual_claim_refuted,
   Gambit.ModernDesign.WaiterKernelBackwardRefutation.waiter_hardened_no_bad_state,
   Gambit.ModernDesign.WaiterKernelBackwardRefutation.waiter_timeout_clobber_refuted,
   Gambit.ModernDesign.WaiterKernelBackwardRefutation.waiter_double_wake_refuted,
   Gambit.ModernDesign.WaiterKernelBackwardRefutation.waiter_wake_before_publish_refuted⟩

/-- Unified 7-seam cross-layer certification (14 probes: Seams 1-7 hardened
    `.exhausted` + mutant `.refuted`), zero synthetic `*_bug` flags. -/
theorem modern_all_seven_seams_certified :
    Gambit.Common.CrossLayerSeamRefutation.safeGcIoSearch.isRefuted = false ∧
    Gambit.Common.CrossLayerSeamRefutation.safeSatbWeakSearch.isRefuted = false ∧
    Gambit.Common.CrossLayerSeamRefutation.safeEffectBarrierSearch.isRefuted = false ∧
    Gambit.Common.CrossLayerSeamRefutation.safeWsParkerSearch.isRefuted = false ∧
    Gambit.Common.CrossLayerSeamRefutation.safeResizeHandshakeSearch.isRefuted = false ∧
    Gambit.Common.RuntimeLayerSeamRefutation.safeSatbShadowStackSearch.isRefuted = false ∧
    Gambit.Common.RuntimeLayerSeamRefutation.safeSrfi226WaiterSearch.isRefuted = false :=
  let ⟨h1, h2, h3, h4, h5⟩ := Gambit.Common.CrossLayerSeamRefutation.all_five_cross_layer_seams_certified
  let ⟨h6, h7⟩ := Gambit.Common.RuntimeLayerSeamRefutation.runtime_layer_seams_certified
  ⟨h1, h2, h3, h4, h5, h6, h7⟩

#guard (parseRefuteSuiteManifestProtoE (
  "{\"targetTemplates\":{\"base\":{\"kind\":\"native-test\",\"implCmd\":\"/bin/sh\"}}," ++
  "\"targets\":[{\"name\":\"t1\",\"extends\":\"base\",\"spec\":\"s.qnt\",\"sources\":[\"a.c\"],\"implArgs\":[\"-c\",\"true\"],\"adversarialGoals\":[{\"name\":\"g1\",\"predicate\":\"inv\",\"mode\":\"refute\",\"step\":\"step\"}]}]}")).isOk == true
#guard (parseRefuteSuiteManifestProtoE (
  "{\"targetTemplates\":{\"a\":{\"extends\":\"b\"},\"b\":{\"extends\":\"a\"}}," ++
  "\"targets\":[{\"name\":\"t1\",\"extends\":\"a\",\"spec\":\"s.qnt\",\"sources\":[\"a.c\"],\"implCmd\":\"/bin/sh\",\"implArgs\":[]}]}")).isOk == false

/-! ## 5. Whole-Codebase Refinement Premise Gate & C4 `$sealed` Soundness -/

theorem modern_refinement_premise_gate_sound (r : PremiseSuiteReport)
    (rr : PremiseRuleResult) (hMem : rr ∈ r.results)
    (hBlocking : rr.rule.tier = .blocking)
    (hFail : rr.passed = false) :
    r.blockingPassed = false ∧ (VerificationFeature.toVerdict r).soundPassed = false :=
  ⟨premiseSuite_blocking_rejects_any_violation r rr hMem hBlocking hFail,
   premiseSuite_verdict_rejects_blocking_failure r rr hMem hBlocking hFail⟩

end Gambit.ModernDesign.CodeBoundGovernance
