set shell := ["bash", "-euo", "pipefail", "-c"]

export QUINT := env("QUINT", "quint")
export CBMC := env("CBMC", "cbmc")
export LEAN := env("LEAN", "lean")
export LAKE := env("LAKE", "lake")
export PYTHON := env("PYTHON", "python3")
export TMPDIR := env("TMPDIR", "/tmp")
export QUINT_WORKERS := env("QUINT_WORKERS", "8")
export CBMC_WORKERS := env("CBMC_WORKERS", "8")
export CBMC_FLAGS := "--signed-overflow-check --pointer-check --bounds-check --pointer-overflow-check --unwinding-assertions --unwind 20"

mod common
mod official-gambit
mod generational-gc
mod zero-gc
mod smp-runtime
mod srfi-226
mod production
mod gerbil

default:
    @just --list --unsorted

# Run all verification gates across official-gambit + all 5 split PR tracks
verify: verify-official verify-pr-tracks verify-quint-emit verify-formal-quality verify-coverage verify-docs
    @echo "[ALL-PASS] Unified Gambit SMP formal verification gate succeeded."

verify-quint-emit:
    @echo "=== [GATE] LeanPoo POO Quint Zero-Drift Check ==="
    "{{LAKE}}" build gambit-quint-emit
    .lake/build/bin/gambit-quint-emit --check .

verify-spec spec:
    scripts/quint-runner.sh --verify --all --only "{{spec}}" --root . --max-rss-mb 4096 --timeout-ms 120000

verify-quint-policy profile="balanced" overlay="":
    scripts/quint-runner.sh --policy policies/quint-suite.json --profile "{{profile}}" {{ if overlay != "" { "--overlay " + overlay } else { "" } }} --root . --workers "{{QUINT_WORKERS}}" --quiet

dump-quint-policy overlay="":
    scripts/quint-runner.sh --policy policies/quint-suite.json {{ if overlay != "" { "--overlay " + overlay } else { "" } }} --dump-policy --root .

verify-quint-loaded:
    scripts/quint-runner.sh --policy policies/quint-suite.json --profile conservative --root . --workers "{{QUINT_WORKERS}}" --quiet

verify-quint-load path profile="balanced":
    scripts/quint-runner.sh --policy policies/quint-suite.json --profile "{{profile}}" --scan "{{path}}" --root . --workers "{{QUINT_WORKERS}}"

verify-quint-fast:
    scripts/quint-runner.sh --policy policies/quint-suite.json --profile conservative --root . --workers "{{QUINT_WORKERS}}" --quiet

verify-common:
    @just common verify

verify-official:
    @just official-gambit verify

verify-generational-gc:
    @just generational-gc verify

verify-zero-gc:
    @just zero-gc verify

verify-smp-runtime:
    @just smp-runtime verify

verify-srfi-226:
    @just srfi-226 verify

verify-production:
    @just production verify

verify-gerbil:
    @just gerbil verify

verify-pr-tracks: verify-generational-gc verify-zero-gc verify-smp-runtime verify-srfi-226 verify-production verify-gerbil

verify-docs:
    @echo "=== [GATE] Documentation Structure, Links & Mermaid Hygiene Audit ==="
    {{PYTHON}} scripts/audit_docs.py

verify-formal-quality:
    @echo "=== [GATE] Formal Oracle Sharpness & Cross-Layer Seam Audit ==="
    {{PYTHON}} scripts/audit_formal_quality.py

verify-coverage official_src="":
    @echo "=== [GATE] Code-to-Model Entry-Point Completeness & Manifest Schema Gate ==="
    {{PYTHON}} scripts/audit_entry_points.py --self-test --manifest official-gambit/manifests {{ if official_src != "" { "--gambit-src " + official_src } else { "" } }}
    "{{LAKE}}" build gambit-manifest-verify
    .lake/build/bin/gambit-manifest-verify --formal-root . --manifests-dir generational-gc --min-domains 16 --schema-only
    .lake/build/bin/gambit-manifest-verify --formal-root . --manifests-dir zero-gc --min-domains 1 --schema-only
    .lake/build/bin/gambit-manifest-verify --formal-root . --manifests-dir smp-runtime --min-domains 20 --schema-only
    .lake/build/bin/gambit-manifest-verify --formal-root . --manifests-dir srfi-226 --min-domains 16 --schema-only
    .lake/build/bin/gambit-manifest-verify --formal-root . --manifests-dir gerbil --min-domains 1 --schema-only
    {{PYTHON}} scripts/audit_smp_static_invariants.py --self-test {{ if official_src != "" { "--gambit-src " + official_src } else { "" } }}

verify-source-bound official_src:
    {{PYTHON}} scripts/audit_entry_points.py --manifest official-gambit/manifests --gambit-src "{{official_src}}"
    {{PYTHON}} scripts/audit_smp_static_invariants.py --self-test --gambit-src "{{official_src}}"
    {{PYTHON}} scripts/verify_cbmc_source_bound.py --gambit-src "{{official_src}}" --cbmc "{{CBMC}}"

verify-lean-common:
    @just common verify-lean

verify-lean-official:
    @just official-gambit verify-lean

verify-lean-pr-tracks:
    "{{LAKE}}" build GambitCommon GambitGenerationalGc GambitZeroGc GambitSmpRuntime GambitSrfi226 GambitProduction GerbilCasFormal GambitGerbil GambitPrCodeBound gambit-pr-replay

verify-lean: verify-lean-official verify-lean-pr-tracks

verify-cbmc:
    {{PYTHON}} scripts/verify_cbmc_domain.py --include-common --include-official --all-pr-tracks --mode pos --workers "{{CBMC_WORKERS}}"

verify-cbmc-mutants:
    {{PYTHON}} scripts/verify_cbmc_domain.py --include-common --include-official --all-pr-tracks --mode mutants --workers "{{CBMC_WORKERS}}"

verify-cbmc-all:
    {{PYTHON}} scripts/verify_cbmc_domain.py --include-common --include-official --all-pr-tracks --mode all --workers "{{CBMC_WORKERS}}"
