# Formal Verification Suite for Gambit SMP

Unified formal verification suite for Gambit SMP concurrency contracts,
organized by architectural boundary so GC-agnostic runtime protocols are proved
once and shared across branches while GC/runtime-specific proofs stay isolated:

- `common/`: GC-agnostic SMP protocols shared by both `official-gambit`
  (`smp-fixes`) and `modern-design` (atomic primitives, checked `vector-inc!`,
  thread lock hierarchy & three-stage exit visibility, scheduler & promise-chain
  publication, interrupt delivery & procedural interrupts).
- `official-gambit/`: Official Gambit STW-GC-specific contracts (`smp-fixes`:
  GCHT inline RW-lock & cursor pins, cross-processor will drain + `dynamic-wind`
  escape guard, atomic `##will-execute!` CAS claim, `##final-will-registry` CAS
  compaction, single-execution `##exit-cleanup`, deferred user-interrupt CAS
  handoff, permanent bump allocator & symkey snapshot, still-object
  refcounts, heap resize floor, `os_condvar_select` refcounts, `select_abort`
  fdset sizing, Win32 `io_event` lifecycle & Dekker close/select wakeup,
  `___device_group` mutex lock & per-PID POSIX child reaping, signal-safe
  interrupt barriers, multi-VM GC synchronized global-root partitioning,
  `___rc_header` factored atomic refcounts, `___shell_mod.environ_lock` GC-safe
  snapshot, `___dyn_mod.dl_list` lock-free CAS, and `##make-jobs` CAS queues).
- `modern-design/`: Next-generation parallel/generational GC and modern runtime
  contracts organized into 13 self-contained modular domain folders
  (`generational-nursery/`, `concurrent-major/`, `lxr-immix/`, `dynamic-domains/`,
  `io-reactor/`, `srfi-230/`, `srfi-226-fibers/`, `fiber-channels/`,
  `work-stealing/`, `gc-pacing-and-refc/`, `effect-handlers/`,
  `adaptive-heap-scaling/`, `fiber-nurseries/`), each with its own standalone
  `justfile` plus Lean 4, Quint, and CBMC proofs.

This repository combines **three complementary verification engines** — unbounded
inductive theorem proving (**Lean 4**), bounded exhaustive & symbolic state-space
model checking (**Quint** with **TLC** + **Apalache**), and bit-precise C-level
symbolic & weak-memory (`--mm pso`) verification (**CBMC**, including source-bound
verbatim C extraction) — paired with **179 standalone red-team negative mutants**,
**10 verbatim source-bound C checks (+ 10 live source mutants)**, **3 mechanical
SMP static invariant gates (+ 4 negative self-tests)**, and a **bidirectional
code-to-model entry-point completeness auditor (24 domains)**.

## Verification Architecture

| Engine | Scope | Artifacts | Guarantee |
|---|---|---|---|
| **Lean 4** | **Unbounded** (`∀ N : Nat`, `∀ P : Nat`, `∀ q : List Intr`) | `common/lean/*.lean` (3) + `official-gambit/lean/*.lean` (2) + `modern-design/*/lean/*.lean` (13) | 205 machine-checked universal theorems, zero `sorry`, zero `native_decide`, standard core axioms only |
| **Quint (TLC)** | **Exhaustive finite state graph** (unbounded trace depth) | `common/quint/*.qnt` (5) + `official-gambit/quint/*.qnt` (5) + `modern-design/*/quint/*.qnt` (9) | Complete reachable-state exhaustion across 19 domain specs (0 left on queue) |
| **Quint (Apalache)** | **Symbolic SMT BMC** (`--max-steps=6..12`) | 16 domain specs | Symbolic invariant verification across concurrent schedules |
| **CBMC** | **Bit-exact C / UB / weak-memory PSO** (`nondet_*` symbolic inputs + verbatim source extraction) | `common/cbmc/*.c` (2) + `official-gambit/cbmc/*.c` (2) + `modern-design/*/cbmc/*.c` (12) + `scripts/verify_cbmc_source_bound.py` | Signed-overflow, pointer, array-bounds, pointer-overflow, PSO weak-memory, and zero-drift verbatim C checks (10/10) |
| **Entry-Point & Static Gates** | **Code-to-Model completeness + structural invariants** | `scripts/audit_entry_points.py`, `scripts/audit_smp_static_invariants.py`, `*/coverage_manifest.json` | 24 domains (19 `official-gambit` + 5 `modern-design`) + 3 mechanical static gates (universal target, async-signal safety, C-lock GC-safepoint freedom) + 8/8 self-tests |
| **Red-Team Mutants** | **Specification non-vacuity** | 179 standalone negative mutants (104 Quint + 75 CBMC/PSO) + 10 live source-bound CBMC mutants | Every re-injected concurrency or memory bug produces a genuine failure (`[NEG-CAUGHT]`) |

## Running Verification

```bash
just --list                             # List all top-level recipes and domain modules
just verify-official                    # Audit official Gambit SMP fixes (common + official-gambit)
just verify-common                      # GC-agnostic shared SMP concurrency protocols only
just verify-modern-design               # Common + all 13 modular modern-design domains
just modern-design lxr-immix verify     # Run a single modern-design domain module standalone
just verify-coverage                    # Bidirectional entry-point manifest & static self-tests
just verify-source-bound /path/to/gambit # Verbatim C CBMC + static gates + live entry-point scan
just verify                             # Run all verification gates
```
