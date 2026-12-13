# Modern Design Verification Scope

This directory holds architecture-specific formal specifications for the
next-generation Gambit SMP runtime and memory design (parallel/generational GC,
write barriers, per-core allocators, fibers, and modern C runtime contracts).

All GC-agnostic Gambit SMP concurrency protocols (atomic primitives, checked
`vector-inc!`, thread lock hierarchy and three-stage exit visibility, scheduler
and promise-chain publication, and interrupt delivery) live in
[`../common/`](../common/) and are shared by both `make verify-official` and
`make verify-modern-design`.

## Verification Completeness Gates (Mandatory for New Modules)

Every specification added under `modern-design/` (and updates to `common/`)
must satisfy four anti-gap gates before production landing:

1. **Code-to-Model Entry-Point Completeness**: Enumerate every reader, writer,
   fallback macro branch, and compiler expansion (`gsc/_prims.scm`, Scheme
   runtime bypasses, C helpers) touching each modeled shared variable; every
   entry point must appear as an explicit action or verified precondition.
2. **Five-Dimension Adversarial Coverage**:
   - *Topology*: multi-hop chains/graphs (at least 2-3 linked objects), not
     single-cell abstractions.
   - *Control flow*: normal return, exceptions, non-local `call/cc` escape and
     re-entry, and error-return callback paths.
   - *External observers*: concurrent joiners, enumerators, and readers
     checking post-publication visibility immediately on fast paths.
   - *Liveness*: bounded progress / anti-livelock checks for every CAS or
     capacity-retry loop under continuous concurrent writes.
   - *Platform & startup boundaries*: high descriptor counts (`> 1024`),
     startup/shutdown teardown ordering, and non-GCC/Clang compiler fallbacks.
3. **Code-Level CBMC Binding**: Verify pure C synchronization and memory
   helpers directly against the production C logic or shared headers to prevent
   silent model-to-code drift.
4. **Anti-Mock Runtime Boundary Tests**: Pair formal proofs with native OS
   boundary tests (real sockets/descriptors, high inherited fds, `gsc -c`
   generated C inspection) rather than in-memory substitutes.
