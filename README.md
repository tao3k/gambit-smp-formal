# Formal Verification Suite for Gambit SMP

Unified formal verification suite for Gambit SMP concurrency contracts,
organized by architectural boundary so GC-agnostic runtime protocols are proved
once and shared across branches while GC/runtime-specific proofs stay isolated:

- `common/`: GC-agnostic SMP protocols and shared **LeanPoo** verification
  combinators (`PooContracts.lean` built on `LeanPoo.Proof.Reuse`,
  `LeanPoo.Functional.TransformationResources`, `LeanPoo.Functional.ContractJoin`,
  `LeanPoo.Prototype.LinearState`, and `LeanPoo.Object.Multimethod` + `C4` MOP
  single-/multiple-dispatch), shared by both `official-gambit` (`smp-fixes`) and
  `modern-design` (atomic primitives, checked `vector-inc!`, thread lock
  hierarchy & three-stage exit visibility, scheduler & promise-chain
  publication, interrupt delivery & procedural interrupts).
- `official-gambit/`: Official Gambit STW-GC-specific contracts (`smp-fixes`:
  GCHT inline RW-lock & cursor pins, cross-processor will drain + `dynamic-wind`
  escape guard, atomic `##will-execute!` CAS claim, `##final-will-registry` CAS
  compaction, single-execution `##exit-cleanup`, deferred user-interrupt CAS
  handoff, `##reciprocal-cache-box` non-blocking CAS exclusive ownership &
  monotonic precision, `##structure-display-exception-handler-table` &
  `foreign-write-handler-table` CAS locks, per-family OS database leaf mutexes
  for `gethostbyname`/`getservbyname`/`getprotobyname`/`getpwuid`/`getgrgid`,
  permanent bump allocator & symkey snapshot, still-object refcounts, heap
  resize floor, `os_condvar_select` refcounts, `select_abort` fdset sizing,
  Win32 `io_event` lifecycle & Dekker close/select wakeup, `___device_group`
  mutex lock & per-PID POSIX child reaping, signal-safe interrupt barriers,
  multi-VM GC synchronized global-root partitioning, `___rc_header` factored
  atomic refcounts, `___shell_mod.environ_lock` GC-safe snapshot,
  `___dyn_mod.dl_list` lock-free CAS, `##make-jobs` CAS queues, and
  `PooRuntimeReuse.lean` modular certificate reuse + `(Target × SyncMechanism)`
  MOP multiple-dispatch proofs).
- `modern-design/`: Next-generation parallel/generational GC and modern runtime
  contracts organized into 16 self-contained modular domain folders
  (`generational-nursery/`, `concurrent-major/`, `lxr-immix/`, `dynamic-domains/`,
  `io-reactor/`, `srfi-230/`, `srfi-226-fibers/`, `fiber-channels/`,
  `work-stealing/`, `gc-pacing-and-refc/`, `effect-handlers/`,
  `adaptive-heap-scaling/`, `fiber-nurseries/`, `parallel-futures/`,
  `generators-and-unwind/`, `concurrent-tables-and-queues/`), each with its own
  standalone `justfile` plus Lean 4 + LeanPoo, Quint, and CBMC proofs.

This repository combines **three complementary verification engines** — unbounded
inductive theorem proving (**Lean 4 + Lake + LeanPoo**), bounded exhaustive &
symbolic state-space model checking (**Quint** with **TLC** + **Apalache**),
and bit-precise C-level symbolic & weak-memory (`--mm pso`) verification
(**CBMC**, including source-bound verbatim C extraction) — paired with **195
standalone red-team negative mutants**, **10 verbatim source-bound C checks
(+ 10 live source mutants)**, **3 mechanical SMP static invariant gates (+ 4
negative self-tests)**, and a **bidirectional code-to-model entry-point
completeness auditor (25 domains)**.

## Verification Architecture

| Engine | Scope | Artifacts | Guarantee |
|---|---|---|---|
| **Lean 4 + LeanPoo (Lake)** | **Unbounded** (`∀ N : Nat`, `∀ P : Nat`, `∀ tr : AuthorizedTrace`) + **Proof Reuse & MOP Dispatch** | `lakefile.toml` (`LeanPoo`), `common/lean/*.lean` (4) + `official-gambit/lean/*.lean` (3) + `modern-design/*/lean/*.lean` (16) | 245 machine-checked universal theorems, zero `sorry`, zero `native_decide`, standard core axioms only |
| **Quint (TLC)** | **Exhaustive finite state graph** (unbounded trace depth) | `common/quint/*.qnt` (5) + `official-gambit/quint/*.qnt` (6) + `modern-design/*/quint/*.qnt` (12) | Complete reachable-state exhaustion across 23 domain specs (0 left on queue) |
| **Quint (Apalache)** | **Symbolic SMT BMC** (`--max-steps=6..12`) | 20 domain specs | Symbolic invariant verification across concurrent schedules |
| **CBMC** | **Bit-exact C / UB / weak-memory PSO** (`nondet_*` symbolic inputs + verbatim source extraction) | `common/cbmc/*.c` (2) + `official-gambit/cbmc/*.c` (2) + `modern-design/*/cbmc/*.c` (12) + `scripts/verify_cbmc_source_bound.py` | Signed-overflow, pointer, array-bounds, pointer-overflow, PSO weak-memory, and zero-drift verbatim C checks (10/10) |
| **Entry-Point & Static Gates** | **Code-to-Model completeness + structural invariants** | `scripts/audit_entry_points.py`, `scripts/audit_smp_static_invariants.py`, `*/coverage_manifest.json` | 25 domains (20 `official-gambit` + 5 `modern-design`) + 3 mechanical static gates (universal target, async-signal safety, C-lock GC-safepoint freedom) + 8/8 self-tests |
| **Red-Team Mutants** | **Specification non-vacuity** | 195 standalone negative mutants (116 Quint + 79 CBMC/PSO) + 10 live source-bound CBMC mutants | Every re-injected concurrency or memory bug produces a genuine failure (`[NEG-CAUGHT]`) |

## Running Verification

```bash
just --list                              # List all top-level recipes and domain modules
just verify-official                     # Audit official Gambit SMP fixes (common + official-gambit)
just verify-common                       # GC-agnostic shared SMP concurrency protocols & LeanPoo combinators
just verify-modern-design                # Common + all 16 modular modern-design domains
just modern-design parallel-futures verify # Run a single modern-design domain module standalone
just verify-coverage                     # Bidirectional entry-point manifest & static self-tests
just verify-source-bound /path/to/gambit # Verbatim C CBMC + static gates + live entry-point scan
just verify                              # Run all verification gates
```
