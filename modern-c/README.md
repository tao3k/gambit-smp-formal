# Modern-C Gambit Verification Scope (Reserved)

This directory holds architecture-specific formal specifications for the
`modern-c` branch (parallel/generational GC, write barriers, per-core
allocators, and next-generation runtime contracts).

All GC-agnostic Gambit SMP concurrency protocols (atomic primitives, checked
`vector-inc!`, thread lock hierarchy and three-stage exit visibility, scheduler
and promise-chain publication, and interrupt delivery) live in [`../common/`](../common/)
and are shared by both `make verify-official` and `make verify-modern-c`.
