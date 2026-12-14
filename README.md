# Formal Verification Suite for Gambit SMP

Unified formal verification suite for Gambit SMP concurrency contracts,
organized by architectural boundary and a strict **Zero-Mirror 4-Engine
Separation** so each verification tool discharges only what it uniquely excels
at:

- `common/`: GC-agnostic SMP protocols and the shared **LeanPoo** record-style
  prototype & MOP object system:
  - `PooContracts.lean`: thin facade re-exporting upstream `LeanPoo`'s verified
    `LeanPoo.Proof.Protocol` (`derive_dictionary`, `trace_sound`, `guardMixin`,
    `strengthenInvMixin`, `product`), `LeanPoo.Proof.Refinement`
    (`ProtocolRefinement`, `ProtocolRefinement.toProtocol`, `trace_sound`,
    `compose`), `LeanPoo.Proof.Registry` (`registry_patch_preserves_certificate`,
    `registry_batch_preserves_certificate`), `LeanPoo.Object.MOP`, and
    `LeanPoo.Proof.DispatchProtocol`.
  - `RuntimeCapabilityDispatch.lean`: 2-axis `C4Dispatch` MOP capability
    architecture (`RuntimeContext × RuntimeOp`) built on `LeanPoo.Object.MOP` +
    `LeanPoo.Proof.DispatchProtocol`, with monotonic `contribute` /
    `registerWhen` track specializations (`officialGambitCapabilityPolicy` and
    `modernDesignCapabilityPolicy`), live warming `cachedPolicyProtocol`, CLOS
    standard method combination (`:around`/`:before`/`:primary`/`:after` via
    `MOP.standard2` + `standardDispatchProtocol`), and 5 kernel-verified
    Red-Team vs Blue-Team proofs (0 `sorryAx`, 0 `native_decide`).
  - `PooObjectSystem.lean`: Scheme-POO prototype inheritance
    (`BaseRuntime` → `CTargetRuntime` / `UniversalJsRuntime` /
    `PosixSmpRuntime` / `ModernDesignRuntime` → C4 diamond `FullModernRuntime`)
    built on `LeanPoo.Object.Definition` + `LeanPoo.Functional.MetadataClosure`,
    declarative 2-axis `C4Dispatch` MOP (`MOP.qualified2` / `MOP.defqual` /
    `MOP.on2`), and `DispatchTable` (`runtimeDispatchTable_sound`,
    `runtimeDispatchTable_call_correct`).
  - `OwnershipAndPublication.lean`, `SafepointAndContextBoundary.lean`, &
    `RuntimeArchitectureTraits.lean`: top-level GC-agnostic **LeanPoo** runtime
    architecture traits (Exclusive Ownership Transfer, Monotonic 3-State
    Publication with Rollback, Reference-Counted Reclamation, Leaf-Lock vs GC
    Safepoint Disjointness, Typed Execution-Context Capability Boundaries
    `Mutator`/`AsyncSignal`/`PostForkChild`, and Parameterized Owner-Partitioned
    State Isolation) instantiated by **12/12 concrete `ProtocolRefinement`
    homomorphisms** (all 6 traits × both `official-gambit/` and
    `modern-design/`), projected to Quint via reusable `PooQuintTraits.lean`
    combinators across all **76/76 (100%)** POO-managed specs.
  - `PooQuintTraits.lean`, `PooQuintTrackSpecs.lean`, `PooQuintCommonSmpAndSched.lean`,
    `PooQuintCommonPromiseMultiChild.lean`, `PooQuintCommonAbandonLockOrder.lean`,
    `PooQuintCommonInterruptDelivery.lean`, `PooQuintOfficialDomainSpecs.lean`,
    `PooQuintOfficialTimeTtySched.lean`, `PooQuintOfficialIoAndCte.lean`,
    `PooQuintOfficialSyncAndPort.lean`, `PooQuintOfficialForkLifecycle.lean`,
    `PooQuintOfficialWillCleanup.lean`, `PooQuintOfficialCacheAndReap.lean`,
    `PooQuintOfficialMemAndSymkey.lean`, `PooQuintOfficialProcessorDeq.lean`,
    `PooQuintOfficialLifecycleShared.lean`,
    `PooQuintModernCacheOwnerSpecs.lean`, `PooQuintModernDomainSpecs.lean`, `PooQuintModernObserverCapacity.lean`,
    `PooQuintModernCatcherCursor.lean`, `PooQuintModernCustodyEmission.lean`,
    `PooQuintModernHostSplitAnchor.lean`, `PooQuintModernTablesLedgerEscrow.lean`,
    `PooQuintModernDrainFfiWill.lean`, `PooQuintModernParkerPacing.lean`,
    `PooQuintModernIoReactor.lean`, `PooQuintModernBridgeUnload.lean`,
    `PooQuintModernTlsSfunAlloc.lean`, `PooQuintModernFrameResize.lean`,
    `PooQuintModernContMultishot.lean`, `PooQuintModernSealGraceNursery.lean`,
    `PooQuintModernGeneratorsFutures.lean`, `PooQuintModernFiberNursery.lean`,
    `PooQuintModernLxrImmix.lean`, `PooQuintModernSrfi230.lean`,
    `PooQuintModernDynamicDomains.lean`, `PooQuintModernEffectHandlers.lean`,
    `PooQuintModernConcurrentMajor.lean`, `PooQuintLoadedExtensions.lean`,
    `PooQuintLoadedExtensionsRuntime.lean`, `PooQuintLoadedExtensionsCore.lean`,
    `PooQuintEvalBridge.lean`,
    `PooQuintTraitSimBridge.lean`, `PooQuintKernelWitnesses.lean`,
    `PooQuintModernWitnesses.lean`, & `QuintEmitMain.lean` (`lake exe gambit-quint-emit` /
    `scripts/quint-runner.sh`): **LeanPoo POO-Managed QNT + Direct `.qnt` Loader**
    layer split across decoupled acyclic Lake libraries (`GambitCommon`,
    `GambitCommonQuint`, `GambitOfficialQuint`, `GambitModernQuint`,
    `GambitQuintAudit`) and built on upstream `LeanPoo.Quint` (`Spec`, `Emit`,
    `Loader`, `ProcessGuard`, `Cache`, `Runner`):
    - Encodes all 6 orthogonal architecture traits plus bounded `common/`,
      `official-gambit/`, and `modern-design/` protocols as composable POO
      `QntSpec.Mixin` layers with automatic frame-condition synthesis
      (`frameVars_disjoint_updates`, `frameVars_cover_all_vars`, packed 4-per-line
      frame emission) and kernel-checked `QntSpec.dictionaryBridge` commutation.
    - Lazily composes and emits **88** zero-drift `.qnt` artifacts (**7/7** of
      `common/quint/`, **20/20** of `official-gambit/quint/`, **49** projected
      `modern-design/` state machines, plus **12** zero-rewrite
      `QntSpec.inheritFromFile` POO extensions inheriting existing on-disk
      `.qnt` files directly via `import ... from "./..."`), verified
      byte-for-byte by `just verify-quint-emit`.
    - Directly loads, analyzes, caches, and verifies **68** existing on-disk
      `.qnt` specifications (**17/17 = 100%** of deep slot-oracle specs + **51**
      core fiber/IO/effect/SRFI-226/future/SMP specs) + **12** zero-rewrite POO
      extensions via `LeanPoo.Quint.Loader` (`--load --fast`, `--scan`,
      `--file`) WITHOUT rewriting them into Lean ASTs—covering **52/52 (100%)**
      `modern-design/` domains and **68/68 (100%)** direct-loaded `.qnt` files
      (**144** 0-JVM Rust checks: positive tests, 2000×25 simulation, **10**
      randomized `neg_*` red-team mutants, **27** POO-injected fault-kill tests,
      and **144** direct mutant-killing `run` tests).
    - Derives **275** red-team negative mutant modules surgically via
      `QntSpec.deriveMutant` (25 `common` + 69 `official-gambit` + 181
      `modern-design`; zero `sed` scripts, zero synthetic `enforce_*` toggles),
      each carrying a kernel-checked `OraclePreserving` proof guaranteeing
      identical state schema and `invAll` oracle.
    - Executes TLC, Apalache BMC (76/76 projected state machines pass both TLC
      and Apalache BMC), 0-JVM Rust `--fast` (`quint test` + `quint run` sim),
      and all POO/loaded mutants via `LeanPoo.Quint.Runner`,
      `LeanPoo.Quint.ProcessGuard` (POSIX process-group timeout + RSS
      supervision), & `LeanPoo.Quint.Cache` (source+import+toolchain
      content-addressed `ConstructionCache` receipts, 0 servers on cache hit,
      host-bounded 4-slot Apalache server pool with exclusive slot leases,
      crash-safe stale JVM reclamation, zero `_apalache-out/` workspace
      pollution, standalone CI runner binary handoff via
      `scripts/quint-runner.sh`, and atomic
      single-spec `just verify-spec <name>`).
    - `PooQuintEvalBridge.lean`, `PooQuintTraitSimBridge.lean`,
      `PooQuintKernelWitnesses.lean`, & `PooQuintModernWitnesses.lean` provide a
      pure Lean 4 Quint Core AST evaluator (`evalExpr`, `evalAction`,
      `evalInvariants`, `runTraceInv`) with universal semantic frame-preservation
      (`evalAction_preserves_frameVars`), **17 action-by-action transition
      simulation proofs covering all 6/6 GC-agnostic architectural trait layers**
      directly linking `QntSpec` AST actions to unbounded `GambitCommon`
      `Protocol` transitions, and **45** pure-`rfl` Lean-kernel red-team
      counterexample refutation witnesses across all three tiers.
  - Core GC-agnostic protocols: atomic primitives, checked `vector-inc!`,
    thread lock hierarchy & three-stage exit visibility, scheduler &
    promise-chain publication, interrupt delivery & procedural interrupts,
    and `IntrusiveRingAlgebra.lean` (circular doubly-linked `define-deq`
    self-reset ring bijection & idempotence).
- `official-gambit/`: Official Gambit STW-GC-specific contracts (`smp-fixes`:
  GCHT inline RW-lock & cursor pins, cross-processor will drain + `dynamic-wind`
  escape guard, atomic `##will-execute!` CAS claim, `##final-will-registry` CAS
  compaction, single-execution `##exit-cleanup`, deferred user-interrupt CAS
  handoff, `##reciprocal-cache-box` non-blocking CAS exclusive ownership &
  monotonic precision, `##structure-display-exception-handler-table` &
  `foreign-write-handler-table` CAS locks, per-family OS database leaf mutexes,
  atomic Win32 heartbeat mask nesting counter + `heartbeat_mut` interval
  serialization, `cwd_mut` process-CWD serialization across POSIX/Win32
  `path-normalize` & `set-current-directory`, `mode_save_stack_mut` TTY stack
  serialization + NULL-safe restore + async-signal-safe monotonic
  `SIGWINCH`/`SIGCONT` epochs, `##thread-resume-execution!` break-frame
  stack-limit polling across consecutive thread switches, `##device-condvar-broadcast-no-reschedule!`
  `condvar -> processor` `btq-deq` atomic detach & broadcast, `___cleanup`
  `vm_list_mut` unlock-before-destroy, C-heap snapshot unlock-before-Scheme-alloc
  across all 6 `os_db_locks.*` lookup primitives (`___os_host_info`,
  `___os_service_info`, `___os_protocol_info`, `___os_user_info`,
  `___os_user_name`, `___os_group_info`), `___device_cleanup` unconditional
  WR-close & release + `___device_group_cleanup` full drain under errors,
  `___vm_resize_pstate` exact-prefix failure rollback & `target_processor_count_`
  restoration, `barrier_sync_op` (`SYNC_SEND_MSG` / `SYNC_GET_MSG`) release-acquire
  message passing & signal-under-`sync_mut` + `cleanup_sync_op_pstate` /
  `cleanup_interrupts_pstate` / `___setup_pstate` mutex/condvar teardown lifecycle,
  `define-deq` self-resetting `remove!` (`vm.processor-deq` idle-core ring integrity) +
  `##wake-up-one-processor` atomic head pop + `##thread-start-on!` target processor
  run-queue lock, `##input-port-byte-position` / `##output-port-byte-position`
  port-mutex & flush-recheck serialization + `##close-device` condvar broadcast
  wakeup + OpenSSL `want_op` atomic CAS reset + reentrant stack-buffer OS/TLS
  error formatting & syslog console fallback, lock-free `##vector-cas!`
  `##cte-mutate-top-cte!` & immutable `##top-cte-add-macro-no-dups!` +
  `##trace-break-mutex` entry-hook/list serialization + `##module-config-mutex`
  whitelist/search-order serialization & `setup_params` acquire/release pointer
  publication, lock-free fork-child heartbeat reset (`___reset_all_interrupt_handling_after_fork`),
  bounded-space `delay-force` absorption with retained intermediate promises &
  independent child isolation, SIGCHLD sweep over both `orphan_pids` and
  registered process devices (zero zombies + cached `process-status`), separated
  async-signal-safe `___raise_interrupt_from_signal*` vs fenced ordinary
  `___raise_interrupt_pstate`, atomic `##will-action-load-acquire` /
  `##will-testator-load-acquire` / `##will-testator-exchange!`, 3-state
  `##cleaning-up-box` + single-winner `##exiting-box` exit serialization, shared
  `##with-cas-lock` & `##with-reciprocal-cache`, atomic single-winner
  `___release_foreign` & acquire `##foreign-released?`, lock-free 3-state CAS
  `openssl_initialized` with rollback, synchronized `___os_device_process_fork`
  PID publication & post-publish `WNOHANG` reap + NULL guards on
  `___os_device_process_signal`/`___os_device_process_pid`, NULL-safe `dlerror()`,
  per-device Win32 TTY `alt_seq`,
  `##tcp-service-update!` exception-safe mutex unlock, permanent bump
  allocator & symkey snapshot, still-object refcounts, heap resize floor,
  `os_condvar_select` refcounts, `select_abort` fdset sizing, Win32 `io_event`
  lifecycle & Dekker wakeup, `___device_group` mutex lock & per-PID POSIX child
  reaping, signal-safe interrupt barriers, multi-VM GC synchronized global-root
  partitioning, `___rc_header` atomic refcounts, `___shell_mod.environ_lock`
  GC-safe snapshot, `___dyn_mod.dl_list` lock-free CAS, `##make-jobs` CAS
  queues, and `PooRuntimeReuse.lean` + `PooRuntimeRefinements.lean` modular
  certificate reuse & 6/6 architecture-trait refinements).
- `modern-design/`: Next-generation parallel/generational GC and modern runtime
  contracts organized into **52 self-contained modular domain folders**
  (`generational-nursery/`, `concurrent-major/`, `lxr-immix/`, `dynamic-domains/`,
  `io-reactor/`, `srfi-230/`, `srfi-226-fibers/`, `fiber-channels/`,
  `work-stealing/`, `gc-pacing-and-refc/`, `effect-handlers/`,
  `adaptive-heap-scaling/`, `fiber-nurseries/`, `parallel-futures/`,
  `generators-and-unwind/`, `concurrent-tables-and-queues/`,
  `heterogeneous-parker-and-affinity/`, `ffi-roots-and-oldgen-reclaim/`,
  `multishot-replay-and-capabilities/`, `asymmetric-gc-handshake/`,
  `binding-read-activation/`, `cache-ready-publication/`,
  `atomic-owner-outcomes/`, `capacity-charge-and-cohorts/`,
  `control-word-lifecycle/`, `dispatch-joint-and-custody/`,
  `exit-domain-drain-and-emission/`, `catcher-settlement-and-escrow/`,
  `allocation-ticket-and-capture/`, `callback-producer-and-carry/`,
  `will-cut-and-drain/`, `vm-registry-and-resize-transaction/`,
  `delayed-ledger-and-accounting/`, `weak-admission-and-coverage/`,
  `converter-owner-bridge-and-escape/`, `escrow-critical-tail-and-copy-custody/`,
  `chain-seal-and-derivation/`, `continuation-restore-and-guards/`,
  `frame-activation-and-commit/`, `rc-storage-and-grace/`,
  `lazy-split-and-node-pool/`, `nr-inflight-and-anchor-retirement/`,
  `runtime-tls-and-image-enrollment/`, `sfun-admission-and-section-leases/`,
  `dedicated-copy-and-default-leases/`, `emission-view-and-node-storage/`,
  `global-unload-and-module-handles/`, `frame-cursor-and-roots/`,
  `binding-observer-and-reentry/`, `bootstrap-and-startup-capacity/`,
  `collector-ticket-and-cleanup-ingress/`, `host-admission-and-platform-leases/`),
  each with its own standalone `justfile` and domain-local `manifest.json` where
  source-mapped.

## Top-Level Architecture Trait `ProtocolRefinement` Matrix (12/12)

| # | `GambitCommon` Trait Protocol | Official Gambit Concrete Refinement (`PooRuntimeRefinements.lean`) | Modern Design Concrete Refinement (`ModernSurfaceReuse.lean`) |
|---|---|---|---|
| 1 | `ownershipTransferProtocol` | `foreignReleaseRefinement` (`ForeignReleaseState`) | `oneshotCellRefinement` (`CellState`) |
| 2 | `monotonicPublicationProtocol` | `opensslInitRefinement` (`OpensslInitState`) | `cacheEntryPublicationRefinement` (`CacheEntryState`) |
| 3 | `refcountReclamationProtocol` | `rcBlockRefinement` (`RcBlockState`) | `splitStreamRefinement` (`SplitState`) |
| 4 | `safepointLockProtocol` | `leafMutexSafepointRefinement` (`LeafMutexGcState`, `∀ p`) | `carryReleaseSafepointRefinement` (`CarryReleaseState`) |
| 5 | `executionContextProtocol` | `processReapContextRefinement` (`ProcessReapState`) | `concurrentMajorHandshakeEpochRefinement` (`HandshakeState Proc`, `∀ Proc`) |
| 6 | `ownerPartitionedProtocol` | `osDbOwnerPartitionRefinement` (`OsDbMutexState`, `OsDbFamily`) | `concurrentMajorScanPartitionRefinement` (`HandshakeState Proc`, `∀ Proc`) |

## Zero-Mirror 4-Engine Architecture

| Engine | Exclusive Responsibility | Artifacts | Guarantee |
|---|---|---|---|
| **Lean 4 + LeanPoo (Lake)** | **Unbounded parametric laws** (`∀ N, ∀ W, ∀ ps > 0, ∀ Owner Val`), **12/12** `ProtocolRefinement` simulation homomorphisms, **LeanPoo** `C4Dispatch` MOP, `DispatchTable`, CLOS `standardDispatchProtocol`, `Proof.Reuse`, **POO-managed `LeanPoo.Quint` `BoundedQuintProjection`s + `QntSpec.inheritFromFile`**, & **6/6 core trait Lean Quint AST semantic simulation bridge** | `lakefile.toml` (`LeanPoo`), `common/lean/*.lean` (56, incl. `gambit-quint-emit`, `PooQuintLoadedExtensions`, `PooQuintLoadedExtensionsRuntime`, `PooQuintEvalBridge`, `PooQuintTraitSimBridge`, & 45 pure-`rfl` kernel witnesses) + `official-gambit/lean/*.lean` (13 modular files) + `modern-design/*/lean/*.lean` (52 + `ModernSurfaceReuse.lean` + `VerifyModernDesign.lean`) | **664** `#print axioms` kernel audit lines (**628** unique theorems), zero `sorry`, zero `native_decide`, standard core axioms only, byte-for-byte QNT zero-drift (`just verify-quint-emit`) |
| **Quint (TLC + Apalache + Loader)** | **Multi-actor concurrent interleavings** (Dekker store-buffer races, CAS contention, lock-order cycles, drain/GC/signal races; **84** zero-drift POO-QNT artifacts + **68** direct disk-loaded `.qnt` specs reused without Lean AST rewrite via `LeanPoo.Quint.Loader` across **52/52 = 100%** `modern-design` domains, zero `sed`) + red-team mutants | `common/quint/*.qnt` (7 POO-emitted) + `official-gambit/quint/*.qnt` (20 POO-emitted) + `modern-design/*/quint/*.qnt` + `modern-design/quint/` (57 POO-emitted incl. 8 `inheritFromFile` extensions + 68 direct disk-loaded `.qnt` specs = **152** total `.qnt` files) | **76/76** exhaustive TLC + **76/76** symbolic Apalache BMC (`--max-steps=4..12`) + **140/140** direct-loaded & extension 0-JVM Rust `test`/`sim`/`neg_*` checks (`0` violations) |
| **CBMC (+ Weak-Memory PSO)** | **Bit-exact C semantics, UB & verbatim source extraction** (`nondet_*`, `--mm pso`, real C functions extracted from `lib/*.c`) | `common/cbmc/*.c` (2) + `official-gambit/cbmc/*.c` (6 modular harnesses) + `modern-design/*/cbmc/*.c` (12) + `scripts/verify_cbmc_source_bound.py` (`scripts/source_bound_checks/*.py`) | Signed-overflow, pointer, array-bounds, pointer-overflow, PSO weak-memory, and **20/20** zero-drift verbatim C checks |
| **Entry-Point & Static Gates** | **Whole-repo mechanical enforcement** & bidirectional code-to-model completeness | `scripts/audit_entry_points.py`, `scripts/audit_smp_static_invariants.py`, `scripts/static_gates/*.py`, `official-gambit/manifests/*.json`, `modern-design/*/manifest.json` | **36** modular coverage domains (31 `official-gambit` + 5 `modern-design`, dynamically composed per directory) + **11/11** mechanical static gates (Gates 1–9 subsystem invariants + **Gate 10 zero-whitelist structural `lib/*.c` closure** + **Gate 11 zero-whitelist structural `lib/_*.scm` CAS-box & RMW closure**) + 22/22 self-tests |
| **Red-Team Mutants** | **Specification non-vacuity** | **397** standalone negative mutants (**275** zero-`sed` POO-derived `OraclePreserving` Quint mutants + **10** Loader-detected `neg_*` Quint modules + **112** CBMC/PSO) + **15** POO-injected fault-kill tests + **144** direct mutant-killing `run` tests + **25** live source-bound CBMC mutants + **45** pure-`rfl` Lean kernel counterexample witnesses | **422/422** standalone/live mutants (`[NEG-CAUGHT]`) + **15/15** POO fault-kill tests + **144/144** direct mutant-killing runs + **45/45** Lean kernel refutations |

## Running Verification

```bash
just --list                                             # List all top-level recipes and domain modules
just verify-official                                    # Audit official Gambit SMP fixes (common + official-gambit)
just verify-common                                      # GC-agnostic shared SMP concurrency protocols & LeanPoo object system
just verify-modern-design                               # Common + all 52 modular modern-design domains
just verify-quint-emit                                  # Verify zero-drift between LeanPoo POO QNT prototypes and emitted .qnt files
just verify-quint-loaded                                # Verify all direct disk-loaded .qnt specs via LeanPoo.Quint.Loader (0 JVM)
just verify-quint-load path/to/specs                    # Load and verify any .qnt file or directory directly on disk (zero Lean rewrite)
just verify-quint-fast                                  # Fast 0-JVM Rust test/sim/mutant check across all projected + loaded .qnt specs
just modern-design heterogeneous-parker-and-affinity verify # Run a single modern-design domain module standalone
just verify-coverage                                    # Bidirectional entry-point manifest & static self-tests
just verify-source-bound /path/to/gambit                # Verbatim C CBMC + static gates + live entry-point scan
just verify                                             # Run all verification gates
```
