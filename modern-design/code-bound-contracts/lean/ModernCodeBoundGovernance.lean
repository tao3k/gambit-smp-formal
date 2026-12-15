import PooContracts
import ManifestCodeSubject
import LeanPoo.Verification.AdaptiveProfile
import LeanPoo.Verification.AdversarialSearch
import LeanPoo.Verification.ConformanceModel
import LeanPoo.Verification.JsonProto
import LeanPoo.Verification.ManifestProto
import LeanPoo.Verification.RefinementPremisesModel
import LeanPoo.Verification.RefinementPremises
import ConcSubstrateBackwardRefutation
import SyncBarrierBackwardRefutation
import ReactorBackwardRefutation
import VmRegistryBackwardRefutation
import ParkerBitmapBackwardRefutation
import CoreBtqWorkStealingArch

/-!
  Dedicated Modern-Design Real-Code Governance & Declarative Command-Adapter Bridge
  (`Gambit.ModernDesign.CodeBoundGovernance`).

  Cleanly separated from `official-gambit/code-bound-contracts/`:
  every landed Route-2 (`modern-design`) domain pairs its first-class
  `modern-design/<domain>/{lean,quint,cbmc,manifest.json}` architecture models
  with live LeanPoo `5137b62` real-code contracts, C4 CLOS-MOP non-bypass chains,
  declarative `commandAdapters` resolution (`overlayAdapters ▷ commandAdapters ▷ target.overlay`),
  and language-agnostic `BackwardSearch` live JSON attack replay.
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
  digest:  "bundle:modern-c4-v1"
  probes:  [conformanceProbe "cbmc-pso:conc_substrate_pso",
            faultKillProbe "MUTANT_DROP_DEKKER_FENCE"]

def_live_receipt modernSyncBarrier "asymmetric-gc-handshake"
  sources: ["lib/_setup/interrupts-and-sync.inc" @@ "live:interrupts-and-sync.inc",
            "lib/_setup/pstate-vmstate-setup.inc" @@ "live:pstate-vmstate-setup.inc"]
  spec:    ("modern-design/asymmetric-gc-handshake/cbmc/sync_futex_tree_dekker_pso.c" @@ "live:sync-spec")
  oracle:  ("modern-design/asymmetric-gc-handshake/manifest.json" @@ "live:sync-oracle")
  digest:  "bundle:modern-c5-sync-v1"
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
  digest:  "bundle:modern-c8-io-reactor-v1"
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
  digest:  "bundle:modern-c7-scheme-smp-v1"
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
  digest:  "bundle:modern-c9-vm-registry-v1"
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
            "lib/_setup/interrupts-and-sync.inc" @@ "live:interrupts-and-sync-b3.inc"]
  spec:    ("modern-design/heterogeneous-parker-and-affinity/quint/epoch_parker_affinity_arch.qnt" @@ "live:b3-parker-spec")
  oracle:  ("modern-design/heterogeneous-parker-and-affinity/manifest.json" @@ "live:b3-parker-oracle")
  digest:  "bundle:modern-c10-parker-affinity-v1"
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
  spec:    ("modern-design/work-stealing/quint/core_btq_worksteal_arch.qnt" @@ "live:b3-ws-spec")
  oracle:  ("modern-design/work-stealing/manifest.json" @@ "live:b3-ws-oracle")
  digest:  "bundle:modern-c10-worksteal-v1"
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
  digest:  "bundle:modern-c10-premises-v1"
  probes:  [conformanceProbe "premise:p1-p5-whole-codebase",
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

/-! ## 2. Declarative `commandAdapters` Resolution (`LeanPoo 5137b62`) -/

def cTestCommandAdapters : List (String × OverlayAdapter) :=
  [("gcc-16", { runInOverlay := true, envSet := [("GAMBIT_OVERLAY_ROOT", "{overlay}")] }),
   ("gsi",    { runInOverlay := true, envSet := [("GAMBIT_OVERLAY_ROOT", "{overlay}")] })]

/-! ## 3. Agent-Adaptive Verification Profiles & Triage Soundness (`LeanPoo 24a4f8d`) -/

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

/-- Gambit modern-design custom adaptive profiles (resolved ahead of LeanPoo
built-ins `conservative`, `balanced`, `aggressive`). -/
def modernAdaptiveProfiles : List RefutationProfile :=
  [gambitInnerLoopProfile, gambitDeepHuntProfile]

/-- Every Gambit modern-design custom profile is structurally well-formed. -/
theorem modernAdaptiveProfiles_all_valid :
    modernAdaptiveProfiles.all RefutationProfile.valid = true := by
  decide

/-- Kernel soundness: under ANY adaptive profile (`gambit-inner-loop`,
`conservative`, `balanced`, `aggressive`, `gambit-deep-hunt`, or custom), a
failed `.blocking` SMP check ALWAYS fails the verification gate. -/
theorem modern_blocking_obligation_never_silenced
    (p : RefutationProfile) (f : FindingTriage)
    (hTier : f.tier = .blocking) (hFail : f.passed = false) :
    f.blocksGate p.noisePolicy = true :=
  blocking_failure_always_blocks_gate p.noisePolicy f hTier hFail

/-- Under `gambitDeepHuntProfile`, exploratory SMP findings are quarantined into
structured JSON telemetry instead of breaking deterministic CI blocking gates. -/
theorem modern_deep_hunt_isolates_exploratory
    (f : FindingTriage) (hTier : f.tier = .exploratory) (hFail : f.passed = false) :
    f.blocksGate gambitDeepHuntProfile.noisePolicy = false :=
  quarantine_isolates_exploratory_failure f hTier hFail

/-- Cache-isolation theorem: a fast `gambit-inner-loop` receipt can NEVER
satisfy the stronger `balanced` CI profile. -/
theorem modern_inner_loop_cache_isolated_from_balanced :
    gambitInnerLoopProfile.cacheIdentity ≠ RefutationProfile.balanced.cacheIdentity :=
  profileCacheIdentity_distinguishes_mutants
    gambitInnerLoopProfile RefutationProfile.balanced (by decide)

/-- Cache-isolation theorem: a `gambit-deep-hunt` receipt is strictly isolated
from the default `balanced` profile. -/
theorem modern_deep_hunt_cache_isolated_from_balanced :
    gambitDeepHuntProfile.cacheIdentity ≠ RefutationProfile.balanced.cacheIdentity :=
  profileCacheIdentity_distinguishes_noisePolicy
    gambitDeepHuntProfile RefutationProfile.balanced (by decide)

#guard commandBasename "/opt/homebrew/bin/gcc-16" == "gcc-16"
#guard ({ modernIoReactorEntry with digest := "bundle:modern-c8-drifted" }).admitted == false
#guard ({ modernVmRegistryResizeEntry with digest := "bundle:modern-c9-drifted" }).admitted == false
#guard (resolveRefutationProfile modernAdaptiveProfiles "gambit-inner-loop").toOption == some gambitInnerLoopProfile
#guard (resolveRefutationProfile modernAdaptiveProfiles "gambit-deep-hunt").toOption == some gambitDeepHuntProfile
#guard (resolveRefutationProfile modernAdaptiveProfiles "balanced").toOption == some RefutationProfile.balanced
#guard (resolveRefutationProfile modernAdaptiveProfiles "aggressive").toOption == some RefutationProfile.aggressive
#guard (resolveRefutationProfile modernAdaptiveProfiles "unknown-profile").isOk == false

/-! ## 4. POO Prototype Manifest (`ManifestProto`), `--target` Fail-Closed, & Unified B1+B2+B3 BackwardSearch (`LeanPoo d505a01`) -/

/-- Unknown `--target` names always fail closed under `LeanPoo.Verification.selectTargetsByNames`. -/
theorem modern_target_filter_rejects_unknown
    (entries : List RefuteSuiteEntry) (badTarget : String)
    (hAbsent : (entries.map RefuteSuiteEntry.name).contains badTarget = false) :
    (selectTargetsByNames RefuteSuiteEntry.name [badTarget] entries).isOk = false :=
  selectTargetsByNames_rejects_unknown RefuteSuiteEntry.name [badTarget] entries badTarget
    (by simp) hAbsent

/-- Empty custom `step` action names in `adversarialGoals` fail closed. -/
theorem modern_adversarial_goal_rejects_empty_step (g : AdversarialGoalSpec)
    (hEmpty : g.step = some "") : g.valid = false :=
  adversarialGoal_valid_rejects_empty_step g hEmpty

/-- Unified C4 (Futex/Work-Parker) + C5 (Sync Barrier/GCHT) + B1 (I/O Reactor) +
B2 (VM Registry/Resize) + B3 (Epoch Parker + Work-Stealing) kernel-proved
`BackwardSearch` refutation theorem: all 22 probes (7 hardened exhaustive proofs +
15 mutant counterexample syntheses) across every landed Route-2 concurrency layer,
with 0 `sorryAx` and 0 `native_decide`. -/
theorem modern_all_c4_to_b3_backward_refutations_verified :
    (match Gambit.ModernDesign.ConcSubstrateBackwardRefutation.c4HardenedResult with | .exhausted _ => true | _ => false) = true ∧
    (match Gambit.ModernDesign.ConcSubstrateBackwardRefutation.c4DropDekkerResult with | .refuted _ => true | _ => false) = true ∧
    (match Gambit.ModernDesign.ConcSubstrateBackwardRefutation.c4DropContendedWakeResult with | .refuted _ => true | _ => false) = true ∧
    (match Gambit.ModernDesign.SyncBarrierBackwardRefutation.c5HardenedResult with | .exhausted _ => true | _ => false) = true ∧
    (match Gambit.ModernDesign.SyncBarrierBackwardRefutation.c5SkipWaiterBitResult with | .refuted _ => true | _ => false) = true ∧
    (match Gambit.ModernDesign.SyncBarrierBackwardRefutation.c5PlainGchtClearResult with | .refuted _ => true | _ => false) = true ∧
    (GambitModern.IoReactor.BackwardRefutation.reactorBackwardProbes "bundle:modern-c8-io-reactor-v1").all
      (ProbeObservation.satisfied "bundle:modern-c8-io-reactor-v1") = true ∧
    (GambitModern.VmRegistryResize.BackwardRefutation.vmRegistryBackwardProbes "bundle:modern-c9-vm-registry-v1").all
      (ProbeObservation.satisfied "bundle:modern-c9-vm-registry-v1") = true ∧
    (match Gambit.ModernDesign.ParkerBitmapBackwardRefutation.b3HardenedResult with | .exhausted _ => true | _ => false) = true ∧
    (match Gambit.ModernDesign.ParkerBitmapBackwardRefutation.b3SkipEpochMutantResult with | .refuted _ => true | _ => false) = true ∧
    (match Gambit.ModernDesign.ParkerBitmapBackwardRefutation.b3ShrinkDriftMutantResult with | .refuted _ => true | _ => false) = true ∧
    (match Gambit.ModernDesign.ParkerBitmapBackwardRefutation.b3MaskMutantResult with | .refuted _ => true | _ => false) = true ∧
    (match Gambit.ModernDesign.ParkerBitmapBackwardRefutation.b3PinnedStealMutantResult with | .refuted _ => true | _ => false) = true ∧
    (match Gambit.ModernDesign.ParkerBitmapBackwardRefutation.unifiedB3HardenedResult with | .exhausted _ => true | _ => false) = true ∧
    (match Gambit.ModernDesign.ParkerBitmapBackwardRefutation.unifiedB3DropSyncNotifyMutantResult with | .refuted _ => true | _ => false) = true ∧
    (match Gambit.ModernDesign.ParkerBitmapBackwardRefutation.unifiedB3SkipEpochMutantResult with | .refuted _ => true | _ => false) = true ∧
    (¬ ∀ ops, Gambit.ModernDesign.CoreBtqWorkStealingArch.exactMultiWordAnyNonEmpty ops =
              Gambit.ModernDesign.CoreBtqWorkStealingArch.legacyHiCounterAnyNonEmpty ops) ∧
    (¬ ∀ np, np ≥ 2 → Gambit.ModernDesign.CoreBtqWorkStealingArch.legacyEpochSumCost np ≤
                      Gambit.ModernDesign.CoreBtqWorkStealingArch.unifiedParkerWordCost np) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_,
          GambitModern.IoReactor.BackwardRefutation.reactorBackwardProbes_all_satisfied,
          GambitModern.VmRegistryResize.BackwardRefutation.vmRegistryBackwardProbes_all_satisfied,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          Gambit.ModernDesign.CoreBtqWorkStealingArch.legacy_hi_counter_refuted,
          Gambit.ModernDesign.CoreBtqWorkStealingArch.legacy_epoch_sum_cost_refuted⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

#guard (parseRefuteSuiteManifestProtoE (
  "{\"targetTemplates\":{\"base\":{\"kind\":\"native-test\",\"implCmd\":\"/bin/sh\"}}," ++
  "\"targets\":[{\"name\":\"t1\",\"extends\":\"base\",\"spec\":\"s.qnt\",\"sources\":[\"a.c\"],\"implArgs\":[\"-c\",\"true\"],\"adversarialGoals\":[{\"name\":\"g1\",\"predicate\":\"inv\",\"mode\":\"refute\",\"step\":\"step\"}]}]}")).isOk == true
#guard (parseRefuteSuiteManifestProtoE (
  "{\"targetTemplates\":{\"a\":{\"extends\":\"b\"},\"b\":{\"extends\":\"a\"}}," ++
  "\"targets\":[{\"name\":\"t1\",\"extends\":\"a\",\"spec\":\"s.qnt\",\"sources\":[\"a.c\"],\"implCmd\":\"/bin/sh\",\"implArgs\":[]}]}")).isOk == false

/-! ## 5. Whole-Codebase Refinement Premise Gate & C4 `$sealed` Soundness (`LeanPoo 95ada55`) -/

/-- Any blocking refinement premise violation (or vacuous 0-file rule) across
Gambit's codebase fails BOTH `PremiseSuiteReport.blockingPassed` AND the
unified `VerificationFeature` verdict (`soundPassed = false`). -/
theorem modern_refinement_premise_gate_sound (r : PremiseSuiteReport)
    (rr : PremiseRuleResult) (hMem : rr ∈ r.results)
    (hBlocking : rr.rule.tier = .blocking)
    (hFail : rr.passed = false) :
    r.blockingPassed = false ∧ (VerificationFeature.toVerdict r).soundPassed = false :=
  ⟨premiseSuite_blocking_rejects_any_violation r rr hMem hBlocking hFail,
   premiseSuite_verdict_rejects_blocking_failure r rr hMem hBlocking hFail⟩

end Gambit.ModernDesign.CodeBoundGovernance
