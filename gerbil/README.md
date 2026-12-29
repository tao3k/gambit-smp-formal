# Gerbil Scheme Formal Verification Track (`gerbil/`)

Machine-checked formal verification domain for Gerbil v0.19.1 build, compilation,
and multi-agent Content-Addressed Store (`:std/make/cas`) protocols.

## Domains

| Domain | Scope | Engines |
|---|---|---|
| [`multi-agent-cas/`](multi-agent-cas/README.org) | 3-agent shared-worktree concurrent edit/build/test, pre-snapshot torn-commit prevention, source-bound partial-vs-full orphan pruning, conflict isolation, generational (`Nursery`/`Tenured`) worktree-rooted GC, polyglot (`GCC 16` `.gch` / `LLVM Clang` `.pch` / `c2mir`) GVM multi-host shard CAS, and `.ssi`/`.ssxi` semantic Early Cutoff | Lean 4, Quint, CBMC PSO |
