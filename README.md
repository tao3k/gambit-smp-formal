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
| Thread Abandonment & Lock Order | `quint/thread_abandonment_lock_order.qnt` | 4 Quint safety invariants (`btq -> canonical threads`, zero self-deadlock, live/abandoned owner) | Holding `thread` lock into `btq-abandon!` (`thread -> btq` inversion) |
| Scheduler Publication Contracts | `quint/scheduler_publication_contracts.qnt` | 5 Quint safety invariants (locked tgroup snapshot, pinned migration, preserved `R1`, single mailbox, single promise value) | Unlocked tgroup self-loop; unpinned cross-core migration steal; unlocked lazy mailbox overwrite; non-atomic promise overwrite |
| Shared Runtime Structures | `quint/shared_runtime_structures.qnt` | 5 Quint safety invariants (gcht inline RW-lock & Scheme-index ownership, cross-proc non-reentrant will drain, serial-number lock, CAS registered-modules, shared pipe mutex) | Gcht rehash ignoring live cursor; local-only stranded will; nested will reentrancy; non-CAS lost module; split-mutex pipe FIFO race |
| Lifecycle, Memory & OS I/O | `quint/lifecycle_memory_io_contracts.qnt`, `cbmc/smp_lifecycle_cbmc.c` | 5 Quint safety invariants + 78 CBMC checks (still-object zero-scrub, multi-proc resize lower bound, atomic device refcount across select, unlocked priority-setter release, weak-memory ticketlock load-acquire) | Missing priority-setter unlock deadlock; `resize()` lower bound gated on `max_heap > 0`; unpinned device freed during select; unscrubbed still-object garbage pointers; ticketlock missing load-acquire |
| Interrupt Delivery & Fencing | `quint/interrupt_delivery_contracts.qnt` | 6 Quint safety invariants (detached-node ownership across processor/thread interrupt queues, `___INTR_OTHER` re-arm on non-local handler exit, Dekker Store-Load fence between `___STACK_TRIP_OFF` and `intr_flag[]`, idle-processor async termination safety, anonymous sync completion) | Stale next-link aliasing on pop causing duplicate/cross-thread delivery; stranded `___INTR_OTHER` queue; lost `stack_trip` without Dekker fence; idle-processor async raise on terminated target; sync `result-mutex` owner leak on abandon |

## Usage

```sh
make verify
```
