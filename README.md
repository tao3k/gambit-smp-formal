# Formal Verification Suite for Official Gambit SMP Fixes

Standalone formal verification suite covering the minimal, upstream-idiomatic
SMP correctness fix series on official Gambit (`smp-fixes` based on `gerbil-patches`).

This repository combines **three complementary verification engines** — unbounded
inductive theorem proving (**Lean 4**), bounded exhaustive & symbolic state-space
model checking (**Quint** with **TLC** + **Apalache**), and bit-precise C-level
symbolic verification (**CBMC**) — paired with **29 red-team negative mutants**.

## Verification Architecture

| Engine | Scope | Artifacts | Guarantee |
|---|---|---|---|
| **Lean 4** | **Unbounded** (`∀ N : Nat`, `∀ P : Nat`, `∀ q : List Intr`) | `lean/*.lean` (4 proof modules + `VerifyAll.lean`) | 16 machine-checked universal theorems, zero `sorry`, standard core axioms only |
| **Quint (TLC)** | **Exhaustive finite state graph** (unbounded trace depth) | `quint/*.qnt` (6 specs, 30 invariants) | Complete reachable-state exhaustion (694,000+ generated / 82,000+ distinct states, 0 left on queue) |
| **Quint (Apalache)** | **Symbolic SMT BMC** (`--max-steps=10..14`) | `quint/*.qnt` (6 specs, 30 invariants) | Symbolic invariant verification across concurrent schedules |
| **CBMC** | **Bit-exact C / UB / memory safety** (`nondet_*` symbolic inputs) | `cbmc/*.c` (3 harnesses, 263 properties) | Signed-overflow, pointer, array-bounds, pointer-overflow, and unwinding checks |
| **Red-Team Mutants** | **Specification non-vacuity** | 29 negative mutants (21 Quint + 8 CBMC) | Every historical SMP bug re-injected produces a genuine failure (`[NEG-CAUGHT]`) |

## Layout

- `lean/SmpFoundation.lean`: Unbounded ticketlock mutual exclusion & FIFO ordering (`∀ tid ticket : Nat`), arbitrary-width `BitVec w` wrap-safe FAA, `Fin n` multi-VM cell isolation, and list-folded disjoint-bit CAS monotonicity.
- `lean/ThreadLockOrderAndScheduler.lean`: General strict lock-rank acyclicity / deadlock freedom (`∀ N` locks), single-publication uniqueness for lazy mailbox & promise force across arbitrary racing threads, and pinned C-return migration affinity preservation.
- `lean/SharedStructuresAndLifecycle.lean`: Unbounded GC hash-table RW-lock exclusion (`∀ cursors : Nat`), multi-processor will-drain completeness (`∀ P : Nat`, `Fin P`), CAS registered-modules monotonicity, heap-resize floor clamping (`∀ procs base : Nat`), and `os_condvar_select` multi-borrower refcount UAF freedom.
- `lean/InterruptDelivery.lean`: Arbitrary-length `List Intr` detached-node queue disjointness (zero duplicate delivery & zero cross-thread misdelivery), `___INTR_OTHER` non-local exit re-arm liveness, Dekker store-load barrier visibility over arbitrary remote raisers, and idle-processor async / anonymous sync interrupt safety.
- `lean/VerifyAll.lean`: Master import & `#print axioms` purity audit.
- `quint/*.qnt`: 6 scaled Quint models verified by both TLC (exhaustive) and Apalache (symbolic BMC).
- `cbmc/*.c`: 3 symbolic C verification harnesses (`smp_foundation_cbmc.c`, `smp_lifecycle_cbmc.c`, `smp_interrupt_cbmc.c`).
- `Makefile`: Single-command verification gate (`make verify`).

## Running Verification

```bash
make verify               # Run all 4 gates: Lean 4 + Quint (TLC + Apalache) + CBMC + 29 mutants
make verify-lean          # Unbounded Lean 4 proofs + axiom purity check
make verify-quint-tlc     # Exhaustive TLC state-space verification
make verify-quint-apalache # Symbolic Apalache BMC
make verify-cbmc          # Symbolic CBMC C-level checks
make verify-mutants       # 29/29 red-team negative mutant gate
```
