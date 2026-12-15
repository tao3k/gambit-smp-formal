set shell := ["bash", "-euo", "pipefail", "-c"]

export QUINT := env("QUINT", "quint")
export CBMC := env("CBMC", "cbmc")
export LEAN := env("LEAN", "lean")
export LAKE := env("LAKE", "lake")
export PYTHON := env("PYTHON", "python3")
export TMPDIR := env("TMPDIR", "/tmp")
export CBMC_FLAGS := "--signed-overflow-check --pointer-check --bounds-check --pointer-overflow-check --unwinding-assertions --unwind 20"

mod common
mod official-gambit
mod modern-design

# Show available recipes across all verification modules
default:
    @just --list --unsorted

# Run all verification gates (official-gambit + modern-design + LeanPoo QNT emit + formal quality + entry-point coverage + doc hygiene)
verify: verify-official verify-modern-design verify-quint-emit verify-formal-quality verify-coverage verify-docs
    @echo "[ALL-PASS] Unified Gambit SMP formal verification gate succeeded."

# Verify zero-drift between LeanPoo POO QNT prototypes and checked-in generated .qnt files
verify-quint-emit:
    @echo "=== [GATE] LeanPoo POO Quint Zero-Drift Check ==="
    "{{LAKE}}" build gambit-quint-emit
    "{{LAKE}}" exe gambit-quint-emit --check .

# Atomic single-spec verification (TLC + Apalache BMC + all POO mutants via LeanPoo.Quint.Runner)
verify-spec spec:
    scripts/quint-runner.sh --verify --all --only "{{spec}}" --root . --max-rss-mb 4096 --timeout-ms 120000

# Fast 0-JVM Rust verification across all direct disk-loaded .qnt files via LeanPoo.Quint.Loader
verify-quint-loaded:
    scripts/quint-runner.sh --load --fast --root . --workers 4

# Directly load and verify any .qnt file or directory on disk via LeanPoo.Quint.Loader (0 JVM, zero Lean rewrite)
verify-quint-load path:
    scripts/quint-runner.sh --load --fast --scan "{{path}}" --root . --workers 4

# Fast 0-JVM Rust verification across all projected POO-QNT and direct disk-loaded .qnt specs
verify-quint-fast:
    scripts/quint-runner.sh --verify --fast --root . --workers 4 --quiet
    scripts/quint-runner.sh --load --fast --root . --workers 4

# Run GC-agnostic common SMP formal verification gate
verify-common:
    @just common verify

# Run official Gambit SMP formal verification gate (common + official-gambit)
verify-official:
    @just official-gambit verify

# Run Modern Design formal verification gate (common + 53 modular domains)
verify-modern-design:
    @just modern-design verify

# Audit documentation structure, links, Mermaid architecture diagrams, and hygiene rules
verify-docs:
    @echo "=== [GATE] Documentation Structure, Links & Mermaid Hygiene Audit ==="
    {{PYTHON}} scripts/audit_docs.py

# Audit formal oracle sharpness, zero invariant blind spots, and cross-layer seam hygiene
verify-formal-quality:
    @echo "=== [GATE] Formal Oracle Sharpness & Cross-Layer Seam Audit ==="
    {{PYTHON}} scripts/audit_formal_quality.py

# Run bidirectional entry-point coverage gate & mechanical static invariant self-tests
verify-coverage official_src="" modern_src="":
    @echo "=== [GATE] Code-to-Model Entry-Point Completeness & Bypass Self-Test ==="
    {{PYTHON}} scripts/audit_entry_points.py --self-test --manifest official-gambit/manifests {{ if official_src != "" { "--gambit-src " + official_src } else { "" } }}
    "{{LAKE}}" exe gambit-manifest-verify --formal-root . --manifests-dir modern-design --min-domains 54 --schema-only
    {{PYTHON}} scripts/audit_smp_static_invariants.py --self-test {{ if official_src != "" { "--gambit-src " + official_src } else { "" } }}

# Run source-bound verbatim C CBMC verification, static invariant gates & live entry-point scan
verify-source-bound official_src:
    @echo "=== [GATE] Source-Bound Verbatim C CBMC Verification, Static Invariants & Entry-Point Scan ==="
    {{PYTHON}} scripts/audit_entry_points.py --manifest official-gambit/manifests --gambit-src "{{official_src}}"
    {{PYTHON}} scripts/audit_smp_static_invariants.py --self-test --gambit-src "{{official_src}}"
    {{PYTHON}} scripts/verify_cbmc_source_bound.py --gambit-src "{{official_src}}" --cbmc "{{CBMC}}"

# Engine-level convenience targets
verify-lean-common:
    @just common verify-lean

verify-lean-official:
    @just official-gambit verify-lean

verify-lean-modern-design:
    @just modern-design verify-lean

verify-lean: verify-lean-official verify-lean-modern-design

verify-quint-tlc:
    @just official-gambit verify-quint-tlc
    @just modern-design verify-quint-tlc-only

verify-quint-apalache:
    @just official-gambit verify-quint-apalache
    @just modern-design verify-quint-apalache-only

verify-quint: verify-quint-tlc verify-quint-apalache verify-quint-loaded

verify-cbmc:
    @just official-gambit verify-cbmc
    @just modern-design verify-cbmc-only

verify-cbmc-mutants:
    @just official-gambit verify-cbmc-mutants
    @just modern-design verify-cbmc-mutants-only

verify-mutants:
    @just official-gambit verify-mutants
    @just modern-design verify-mutants-only
