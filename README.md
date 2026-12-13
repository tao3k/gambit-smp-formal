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
- `modern-design/`: Next-generation parallel/generational GC, write barriers,
  per-core memory, and modern runtime contracts (governed by the four
  completeness gates in `modern-design/README.md`).

This repository combines **three complementary verification engines** — unbounded
inductive theorem proving (**Lean 4**), bounded exhaustive & symbolic state-space
model checking (**Quint** with **TLC** + **Apalache**), and bit-precise C-level
symbolic verification (**CBMC**) — paired with **45 red-team negative mutants**.

## Verification Architecture

| Engine | Scope | Artifacts | Guarantee |
|---|---|---|---|
| **Lean 4** | **Unbounded** (`∀ N : Nat`, `∀ P : Nat`, `∀ q : List Intr`) | `common/lean/*.lean` (3) + `official-gambit/lean/*.lean` (2) | 26 machine-checked universal theorems, zero `sorry`, standard core axioms only |
| **Quint (TLC)** | **Exhaustive finite state graph** (unbounded trace depth) | `common/quint/*.qnt` (4) + `official-gambit/quint/*.qnt` (3) | Complete reachable-state exhaustion (0 left on queue) |
| **Quint (Apalache)** | **Symbolic SMT BMC** (`--max-steps=10..12`) | 7 domain specs (39 invariants) | Symbolic invariant verification across concurrent schedules |
| **CBMC** | **Bit-exact C / UB / memory safety** (`nondet_*` symbolic inputs) | `common/cbmc/*.c` (2) + `official-gambit/cbmc/*.c` (2) | Signed-overflow, pointer, array-bounds, pointer-overflow, and unwinding checks |
| **Red-Team Mutants** | **Specification non-vacuity** | 45 negative mutants (32 Quint + 13 CBMC) | Every historical SMP bug re-injected produces a genuine failure (`[NEG-CAUGHT]`) |

## Running Verification

```bash
make verify-official       # Audit official Gambit SMP fixes (common + official-gambit)
make verify-common         # GC-agnostic shared SMP concurrency protocols only
make verify-modern-design  # Common + modern-design contracts
make verify                # Run all targets
make verify-lean           # Unbounded Lean 4 proofs + axiom purity check
make verify-quint-tlc      # Exhaustive TLC state-space verification
make verify-quint-apalache # Symbolic Apalache BMC
make verify-cbmc           # Symbolic CBMC C-level checks
make verify-mutants        # 45/45 red-team negative mutant gate
```
