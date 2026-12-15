#!/usr/bin/env bash
set -euo pipefail

# Unified entry point for the LeanPoo.Quint.Runner binary (`gambit-quint-emit`).
# - In CI Quint-only jobs (or when QUINT_RUNNER is exported), executes the prebuilt
#   standalone native binary directly without requiring `elan`/`lake`.
# - In local development with `lake` on PATH, ensures `gambit-quint-emit` is built
#   and executes it via Lake so any Lean spec edits are picked up automatically.

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
BIN_DEFAULT="$ROOT_DIR/.lake/build/bin/gambit-quint-emit"
LAKE_BIN="${LAKE:-lake}"

# Pre-warm Quint's Rust evaluator binary serially before parallel `--policy` / `--fast`
# workers launch, preventing concurrent download EEXIST races on fresh CI runners.
if [[ " $* " == *" --fast "* || " $* " == *" --policy "* ]] && command -v quint >/dev/null 2>&1; then
  if ! compgen -G "${HOME}/.quint/rust-evaluator-*/quint_evaluator" >/dev/null 2>&1; then
    quint run --max-samples=1 --max-steps=1 "${ROOT_DIR}/common/quint/smp_foundation_contract.qnt" >/dev/null 2>&1 || true
  fi
fi

if [ -n "${QUINT_RUNNER:-}" ] && [ -x "${QUINT_RUNNER}" ]; then
  exec "${QUINT_RUNNER}" "$@"
elif [ -x "${BIN_DEFAULT}" ] && [ -z "$(find "${ROOT_DIR}/common/lean" "${ROOT_DIR}/lakefile.toml" -maxdepth 2 -name '*.lean' -o -name 'lakefile.toml' | while read -r f; do [ "$f" -nt "${BIN_DEFAULT}" ] && echo "$f"; done)" ]; then
  exec "${BIN_DEFAULT}" "$@"
elif command -v "${LAKE_BIN}" >/dev/null 2>&1; then
  "${LAKE_BIN}" --dir "${ROOT_DIR}" build gambit-quint-emit >/dev/null
  exec "${BIN_DEFAULT}" "$@"
elif [ -x "${BIN_DEFAULT}" ]; then
  exec "${BIN_DEFAULT}" "$@"
else
  echo "FAIL: neither QUINT_RUNNER, lake, nor prebuilt ${BIN_DEFAULT} is available." >&2
  exit 127
fi
