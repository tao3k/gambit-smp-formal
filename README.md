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
  escape guard, permanent bump allocator & symkey snapshot, still-object
  refcounts, heap resize floor, `os_condvar_select` refcounts, `select_abort`
  fdset sizing, Win32 `io_event` lifecycle & Dekker close/select wakeup,
  `___device_group` async-signal-safe lock, `___rc_header` atomic refcounts,
  `___shell_mod.environ_lock`, `___dyn_mod.dl_list` lock-free CAS, and
  `##make-jobs` CAS queues).
- `modern-design/`: Next-generation parallel/generational GC and modern runtime
  contracts organized into 7 self-contained modular domain folders
  (`generational-nursery/`, `concurrent-major/`, `lxr-immix/`, `dynamic-domains/`,
  `io-reactor/`, `srfi-230/`, `srfi-226-fibers/`), each with its own standalone
  `justfile` plus Lean 4, Quint, and CBMC proofs.

This repository combines **three complementary verification engines** — unbounded
inductive theorem proving (**Lean 4**), bounded exhaustive & symbolic state-space
model checking (**Quint** with **TLC** + **Apalache**), and bit-precise C-level
symbolic & weak-memory (`--mm pso`) verification (**CBMC**, including source-bound
verbatim C extraction) — paired with **123 standalone red-team negative mutants**,
**7 verbatim source-bound C checks (+ 7 live source mutants)**, and a
**bidirectional code-to-model entry-point completeness auditor (19 domains)**.

## Verification Architecture

| Engine | Scope | Artifacts | Guarantee |
|---|---|---|---|
| **Lean 4** | **Unbounded** (`∀ N : Nat`, `∀ P : Nat`, `∀ q : List Intr`) | `common/lean/*.lean` (3) + `official-gambit/lean/*.lean` (2) + `modern-design/*/lean/*.lean` (7) | 113 machine-checked universal theorems, zero `sorry`, standard core axioms only |
| **Quint (TLC)** | **Exhaustive finite state graph** (unbounded trace depth) | `common/quint/*.qnt` (4) + `official-gambit/quint/*.qnt` (3) + `modern-design/*/quint/*.qnt` (6) | Complete reachable-state exhaustion across 13 domain specs (0 left on queue) |
| **Quint (Apalache)** | **Symbolic SMT BMC** (`--max-steps=6..12`) | 10 domain specs | Symbolic invariant verification across concurrent schedules |
| **CBMC** | **Bit-exact C / UB / weak-memory PSO** (`nondet_*` symbolic inputs + verbatim source extraction) | `common/cbmc/*.c` (2) + `official-gambit/cbmc/*.c` (2) + `modern-design/*/cbmc/*.c` (7) + `scripts/verify_cbmc_source_bound.py` | Signed-overflow, pointer, array-bounds, pointer-overflow, PSO weak-memory, and zero-drift verbatim C checks (7/7) |
| **Entry-Point Coverage** | **Code-to-Model completeness** | `scripts/audit_entry_points.py` + `*/coverage_manifest.json` | 19 domains (14 `official-gambit` + 5 `modern-design`) explicitly mapped + 4/4 bypass self-test mutants caught |
| **Red-Team Mutants** | **Specification non-vacuity** | 123 standalone negative mutants (84 Quint + 39 CBMC/PSO) + 7 live source-bound CBMC mutants | Every re-injected concurrency or memory bug produces a genuine failure (`[NEG-CAUGHT]`) |

## Running Verification

```bash
just --list                             # List all top-level recipes and domain modules
just verify-official                    # Audit official Gambit SMP fixes (common + official-gambit)
just verify-common                      # GC-agnostic shared SMP concurrency protocols only
just verify-modern-design               # Common + all 7 modular modern-design domains
just modern-design lxr-immix verify     # Run a single modern-design domain module standalone
just verify-coverage                    # Bidirectional entry-point manifest & bypass self-test
just verify-source-bound /path/to/gambit # Verbatim C CBMC + live source entry-point scan
just verify                             # Run all verification gates
```
