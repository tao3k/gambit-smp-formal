# Modern Design Verification Scope

This directory contains self-contained formal verification domains for the
next-generation Gambit SMP runtime.

- **Master index**: [`../docs/00-index/00.01-architecture-index.org`](../docs/00-index/00.01-architecture-index.org)
- **Verification methodology & anti-gap gates**: [`../docs/10-verification-methodology/10.02-cross-layer-contract-closure.org`](../docs/10-verification-methodology/10.02-cross-layer-contract-closure.org)
- **Complete domain catalog**: [`../docs/60-research-and-catalog/60.02-modern-design-domain-catalog.org`](../docs/60-research-and-catalog/60.02-modern-design-domain-catalog.org)

Each domain folder under `modern-design/<domain>/` owns its local `README.org`
(domain scope, invariants, engine division, bindings, and standalone run
commands), `justfile`, and `manifest.json`. Shared GC-agnostic protocols live
in [`../common/`](../common/).
