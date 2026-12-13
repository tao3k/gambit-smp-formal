# Official Gambit SMP Fixes — Formal Verification Suite

Standalone formal verification companion for the minimal SMP correctness fix series
on upstream Gambit (`gerbil-patches` → `smp-fixes`), intentionally separated from
experimental Modern C runtime refactors so upstream reviewers can audit every
concurrency, memory-model, and lifecycle invariant independently.

## Layout

- `quint/` — Bounded Quint/Apalache protocol specifications covering configuration
  contracts, lock hierarchies, atomic RMW publication, migration, and lifecycle.
- `cbmc/` — C-level CBMC bounded model-checking harnesses verifying pointer safety,
  wraparound arithmetic, and atomic RMW semantics directly against C semantics.
- `Makefile` — Single-entry mechanical verification gate (`make verify`) running both
  positive invariant proofs (`[POS-PROVEN]`) and red-team mutant rejection (`[NEG-CAUGHT]`).

## Verified Protocol Matrix

| Domain | Specification | Positive Gate | Red-Team Mutants Caught |
| --- | --- | --- | --- |
| Configuration & Foundation | `quint/smp_foundation_contract.qnt`, `cbmc/smp_foundation_cbmc.c` | 5 Quint safety invariants + CBMC pointer/bounds/overflow checks | Baseline uncoupled `--enable-smp`; non-atomic `debug_settings` lost update; signed FAA overflow UB; unguarded NULL `pstate` detach |

## Usage

```sh
make verify
```
