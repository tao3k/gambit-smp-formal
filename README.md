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
  fdset sizing, Win32 `PASS_CHECK`).
- `modern-design/`: Next-generation parallel/generational GC and modern runtime
  contracts organized into self-contained domain modules (`generational-nursery/`,
  `concurrent-major/`, `srfi-230/`, `srfi-226-fibers/`), each grouping its own
  Lean 4, Quint, and CBMC proofs under the four completeness gates in
  `modern-design/README.md`.

This repository combines **three complementary verification engines** — unbounded
inductive theorem proving (**Lean 4**), bounded exhaustive & symbolic state-space
model checking (**Quint** with **TLC** + **Apalache**), and bit-precise C-level
symbolic & weak-memory (`--mm pso`) verification (**CBMC**, including source-bound
verbatim C extraction) — paired with **69 red-team negative mutants**, **5 verbatim
source-bound C checks (+ 5 live source mutants)**, and a **bidirectional
code-to-model entry-point completeness auditor**.

## Verification Architecture

| Engine | Scope | Artifacts | Guarantee |
|---|---|---|---|
| **Lean 4** | **Unbounded** (`∀ N : Nat`, `∀ P : Nat`, `∀ q : List Intr`) | `common/lean/*.lean` (3) + `official-gambit/lean/*.lean` (2) + `modern-design/*/lean/*.lean` (4) | 58 machine-checked universal theorems, zero `sorry`, standard core axioms only |
| **Quint (TLC)** | **Exhaustive finite state graph** (unbounded trace depth) | `common/quint/*.qnt` (4) + `official-gambit/quint/*.qnt` (3) + `modern-design/*/quint/*.qnt` (1) | Complete reachable-state exhaustion (0 left on queue) |
| **Quint (Apalache)** | **Symbolic SMT BMC** (`--max-steps=10..12`) | 8 domain specs (44 invariants) | Symbolic invariant verification across concurrent schedules |
| **CBMC** | **Bit-exact C / UB / weak-memory PSO** (`nondet_*` symbolic inputs + verbatim source extraction) | `common/cbmc/*.c` (2) + `official-gambit/cbmc/*.c` (2) + `modern-design/*/cbmc/*.c` (4) + `scripts/verify_cbmc_source_bound.py` | Signed-overflow, pointer, array-bounds, pointer-overflow, PSO weak-memory, and zero-drift verbatim C checks |
| **Entry-Point Coverage** | **Code-to-Model completeness** | `scripts/audit_entry_points.py` + `*/coverage_manifest.json` | Every C, H, Scheme, and `gsc/_prims.scm` site touching modeled shared state is explicitly mapped + 4/4 bypass self-test mutants caught |
| **Red-Team Mutants** | **Specification non-vacuity** | 69 standalone negative mutants (37 Quint + 32 CBMC/PSO) + 5 live source-bound CBMC mutants | Every re-injected concurrency or memory bug produces a genuine failure (`[NEG-CAUGHT]`) |

## Running Verification

```bash
just --list                             # List all top-level recipes and domain modules
just verify-official                    # Audit official Gambit SMP fixes (common + official-gambit)
just verify-common                      # GC-agnostic shared SMP concurrency protocols only
just verify-modern-design               # Common + all 4 modular modern-design domains
just modern-design srfi-230 verify      # Run a single modern-design domain module standalone
just verify-coverage                    # Bidirectional entry-point manifest & bypass self-test
just verify-source-bound /path/to/gambit # Verbatim C CBMC + live source entry-point scan
just verify                             # Run all verification gates
```
