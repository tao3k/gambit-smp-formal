# Gambit SMP Formal Verification Suite

Machine-checked formal verification suite for Gambit SMP concurrency, memory
management, continuations, and I/O contracts.

Built on a **Zero-Mirror 4-Engine Separation** (Lean 4 + LeanPoo, Quint,
CBMC PSO, and Code-Bound Premises) so each engine proves only what it uniquely
discharges without duplicating models across layers.

## Repository Layout

| Path | Scope |
|---|---|
| [`docs/`](docs/00-index/00.01-architecture-index.org) | Johnny.Decimal technical reference, literature synthesis, and domain catalog |
| [`common/`](common/) | GC-agnostic SMP protocols, LeanPoo object/MOP/trait layer, and POO-QNT emitter |
| [`official-gambit/`](official-gambit/) | Upstream STW-GC SMP contracts (`smp-fixes` track) |
| [`generational-gc/`](generational-gc/), [`zero-gc/`](zero-gc/), [`smp-runtime/`](smp-runtime/), [`srfi-226/`](srfi-226/), [`production/`](production/), [`gerbil/`](gerbil/) | Next-generation modular runtime and Gerbil v0.19.1 CAS domains (each with `README.org`, `justfile`, `manifest.json`) |
| [`scripts/`](scripts/) | Quint cached runner, verbatim CBMC extractor, static gates, and doc audits |

## Documentation References (Johnny.Decimal)

| JD | Document | Topic |
|---|---|---|
| `00.01` | [`docs/00-index/00.01-architecture-index.org`](docs/00-index/00.01-architecture-index.org) | Master Johnny.Decimal index and track architecture |
| `00.02` | [`docs/00-index/00.02-unified-runtime-architecture.org`](docs/00-index/00.02-unified-runtime-architecture.org) | Unified runtime architecture: topology, ABI bit layouts, cut matrix, lock/PSO lattice |
| `10.01` | [`docs/10-verification-methodology/10.01-zero-mirror-four-engines.org`](docs/10-verification-methodology/10.01-zero-mirror-four-engines.org) | Zero-Mirror 4-engine division (Lean 4, Quint Loader, CBMC PSO, Premises) |
| `10.02` | [`docs/10-verification-methodology/10.02-cross-layer-contract-closure.org`](docs/10-verification-methodology/10.02-cross-layer-contract-closure.org) | Whole-codebase premises (`p0`–`p11`), 6-layer `p12` DAG, and anti-gap gates |
| `20.01` | [`docs/20-memory-and-gc/20.01-why-not-stw-copying.org`](docs/20-memory-and-gc/20.01-why-not-stw-copying.org) | Why STW semispace copying hits an SMP wall; rejection of read barriers & G1 dual barriers |
| `20.02` | [`docs/20-memory-and-gc/20.02-generational-nursery-and-barriers.org`](docs/20-memory-and-gc/20.02-generational-nursery-and-barriers.org) | Per-core local nurseries, pre-store card+SATB barrier, `NativeScopeGate` & FFI parking |
| `20.03` | [`docs/20-memory-and-gc/20.03-concurrent-satb-immix-and-sizing.org`](docs/20-memory-and-gc/20.03-concurrent-satb-immix-and-sizing.org) | Non-moving Immix mature space, concurrent SATB remark/sweep, `RelocationSlots`, MemBalancer |
| `30.01` | [`docs/30-control-and-continuations/30.01-framespec-and-continuation-segments.org`](docs/30-control-and-continuations/30.01-framespec-and-continuation-segments.org) | Unified `FrameSpec`/`PointId`, `ContinuationSegments`, 4 KiB chunk restore, ZGC watermark |
| `30.02` | [`docs/30-control-and-continuations/30.02-srfi226-effects-and-generators.org`](docs/30-control-and-continuations/30.02-srfi226-effects-and-generators.org) | Atomic one-shot CAS, shadow mark stack, SRFI-226 LCA/rebase, Koka/Lexa effects, generators |
| `40.01` | [`docs/40-concurrency-scheduler-and-io/40.01-smp-substrate-registry-and-reactor.org`](docs/40-concurrency-scheduler-and-io/40.01-smp-substrate-registry-and-reactor.org) | Direction A substrate: opaque atomics, ranked tiers, dynamic VM tables, `kqueue`/`epoll` custody |
| `40.02` | [`docs/40-concurrency-scheduler-and-io/40.02-workstealing-parker-and-fibers.org`](docs/40-concurrency-scheduler-and-io/40.02-workstealing-parker-and-fibers.org) | Chase-Lev work-stealing, P+E epoch parker, 5-state waiter kernel, fibers, channels, SRFI-230 |
| `50.01` | [`docs/50-official-gambit-track/50.01-common-traits-and-official-track.org`](docs/50-official-gambit-track/50.01-common-traits-and-official-track.org) | 6 GC-agnostic `RuntimeArchitectureTraits` (12/12 refinements) & `official-gambit/` track |
| `60.01` | [`docs/60-research-and-catalog/60.01-literature-synthesis-and-non-imports.org`](docs/60-research-and-catalog/60.01-literature-synthesis-and-non-imports.org) | Primary paper ledger (adopted vs non-imports) & OCaml/Chez/OTP-28/Gambit runtime audit |
| `60.02` | [`docs/60-research-and-catalog/60.02-pr-track-domain-catalog.org`](docs/60-research-and-catalog/60.02-pr-track-domain-catalog.org) | Complete index of all `pr-tracks/` domains and local `README.org` references |
| `60.03` | [`docs/60-research-and-catalog/60.03-beyond-tokio-design-and-evidence.org`](docs/60-research-and-catalog/60.03-beyond-tokio-design-and-evidence.org) | Beyond Rust Tokio: architecture, 1:1 formal proof mapping & empirical 12-core evidence |

## Quick Commands

```bash
just --list                                             # List top-level recipes and domain modules
just verify-common                                      # Shared GC-agnostic Lean/Quint/CBMC contracts
just verify-official                                    # Official Gambit SMP track (common + official-gambit)
just verify-pr-tracks                                   # All 5 split PR tracks track (common + all domain modules)
just <pr-track> <domain> verify                      # Run a single pr-tracks domain standalone
just verify-quint-emit                                  # Check POO-QNT zero-drift emission
just verify-quint-loaded                                # Run direct disk-loaded .qnt specs via LeanPoo.Quint.Loader
just verify-source-bound /path/to/gambit                # Verbatim C CBMC + static gates + live entry-point scan
just verify-docs                                        # Audit Johnny.Decimal docs, links, and Mermaid diagrams
just verify                                             # Run full verification gate
```
