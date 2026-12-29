#!/usr/bin/env python3
"""Zero-Hardcoding GC Policy Audit Gate.

Mechanically enforces that Gambit's generational / Immix / SATB GC policy
contains ZERO hardcoded section-count magic constants and derives all sizing,
pacing, warm-pool, and regime thresholds strictly from OS hardware queries
(`l2_sections_`, `soft_cap_sections_`), runtime configuration (`live_percent`,
`min_heap`, `max_heap`), or dimensionless ratios.

Checks:
  M1. Forbids legacy static cap macros (`___GC_WARM_HOT_KEEP`,
      `___GC_WARM_MSECTION_CAP`, `___GC_HIGH_SURVIVAL_STRIDE_CAP_SECS`) across
      `lib/_mem/` and `include/_gambit/`.
  M2. Forbids scattered hardcoded section-count thresholds on
      `nb_msections_mature_` or `retained_secs` (`>= 2`, `< 4`, `>= 8`, etc.)
      across `lib/_mem/`.
  M3. Forbids bare hardcoded `MSECTION_SIZE` section multipliers in
      `local-nursery.inc.c`, `concurrent-immix-piggyback.inc.c`, and
      `concurrent-satb-handshake.inc.c` (must route through
      `gc_policy_major_min_pacing_words` / `gc_policy_is_idle_heap_bloated`).
  M4. Requires hardware anchor derivations (`gc_compute_l2_sections`,
      `gc_compute_soft_cap_sections`) in `adaptive-scaling.inc.c` and VM wiring
      (`l2_sections_`, `soft_cap_sections_`) in `mem-setup-cleanup.inc.c`.
  M5. Forbids bare hardcoded section-count clamps (`< 4`, `< 8`, `< 16`,
      `< 32`, `> 32`, `> 64`, `> 128`, `> 256`) on policy variables inside
      `gc-policy-controller.inc.c` and `immix-pacing.inc.c`.
"""

from __future__ import annotations

import argparse
import glob
import os
import re
import sys

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
if SCRIPT_DIR not in sys.path:
    sys.path.insert(0, SCRIPT_DIR)
import source_target_resolver  # noqa: E402

LEGACY_CAP_MACROS = (
    "___GC_WARM_HOT_KEEP",
    "___GC_WARM_MSECTION_CAP",
    "___GC_HIGH_SURVIVAL_STRIDE_CAP_SECS",
)

SCATTERED_SEC_THRESHOLD_RE = re.compile(
    r"\b(?:nb_msections_mature_|retained_secs|mature_sections|mature_sec)\s*(?:>=|<=|>|<)\s*(?:[2-9]|[1-9]\d+)\b"
)

BARE_MSECTION_MULT_RE = re.compile(
    r"___CAST\s*\(\s*___SIZE_TS\s*,\s*(?:[2-9]|[1-9]\d+)\s*\)\s*\*\s*___MSECTION_SIZE"
)

POLICY_HARD_CLAMP_RE = re.compile(
    r"\b(?:cap|stride|trigger|runway|hot_cap|max_hot)\s*(?:>=|<=|>|<)\s*(?:[4-9]|[1-9]\d+)\b"
)


def strip_c_comments(text: str) -> str:
    text = re.sub(r"/\*.*?\*/", lambda m: "\n" * m.group(0).count("\n"), text, flags=re.S)
    text = re.sub(r"//[^\n]*", "", text)
    return text


def find_line_matches(text: str, pattern: re.Pattern[str]) -> list[tuple[int, str]]:
    hits: list[tuple[int, str]] = []
    for idx, line in enumerate(text.splitlines(), 1):
        if pattern.search(line):
            hits.append((idx, line.strip()))
    return hits


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument(
        "--gambit-root",
        default=None,
        help="Optional explicit path to the gambit source tree (defaults to manifest sourceTargets).",
    )
    ap.add_argument("--source-binding-file", default=None, help="User temporary/ignored JSON binding file.")
    ap.add_argument("--allow-branch-mismatch", action="store_true")
    args = ap.parse_args()
    if args.gambit_root:
        groot = os.path.abspath(args.gambit_root)
    else:
        groot = str(
            source_target_resolver.resolve_source_target(
                binding_file=args.source_binding_file,
                allow_branch_mismatch=args.allow_branch_mismatch,
            ).root_path
        )
    mem_dir = os.path.join(groot, "lib", "_mem")
    inc_dir = os.path.join(groot, "include", "_gambit")

    if not os.path.isdir(mem_dir):
        print(f"FAIL: lib/_mem not found at {mem_dir}", file=sys.stderr)
        return 2

    errors: list[str] = []
    mem_files = sorted(glob.glob(os.path.join(mem_dir, "*.inc.c")))
    inc_files = sorted(glob.glob(os.path.join(inc_dir, "*.h.in")))

    # M1: Forbid removed legacy static policy cap macros everywhere (code & comments).
    for path in mem_files + inc_files:
        rel = os.path.relpath(path, groot)
        raw = open(path, encoding="utf-8").read()
        for macro in LEGACY_CAP_MACROS:
            if macro in raw:
                errors.append(f"[M1] Forbidden legacy static policy macro `{macro}` in {rel}")

    # M2: Forbid scattered hardcoded section thresholds in code across lib/_mem/.
    for path in mem_files:
        rel = os.path.relpath(path, groot)
        code = strip_c_comments(open(path, encoding="utf-8").read())
        for lineno, line in find_line_matches(code, SCATTERED_SEC_THRESHOLD_RE):
            errors.append(
                f"[M2] Hardcoded section-count threshold in {rel}:{lineno}: {line}"
            )

    # M3: Forbid bare MSECTION_SIZE multipliers across all policy/pacing/sweep files.
    for path in mem_files:
        rel = os.path.relpath(path, groot)
        code = strip_c_comments(open(path, encoding="utf-8").read())
        for lineno, line in find_line_matches(code, BARE_MSECTION_MULT_RE):
            errors.append(
                f"[M3] Bare hardcoded MSECTION_SIZE multiplier in {rel}:{lineno}: {line}"
            )

    # M4: Require hardware anchor derivation & VM wiring.
    adapt_path = os.path.join(mem_dir, "adaptive-scaling.inc.c")
    setup_path = os.path.join(mem_dir, "mem-setup-cleanup.inc.c")
    adapt_code = strip_c_comments(open(adapt_path, encoding="utf-8").read())
    setup_code = strip_c_comments(open(setup_path, encoding="utf-8").read())
    for sym in ("gc_compute_l2_sections", "gc_compute_soft_cap_sections"):
        if sym not in adapt_code:
            errors.append(f"[M4] Missing hardware anchor `{sym}` in lib/_mem/adaptive-scaling.inc.c")
        if sym not in setup_code:
            errors.append(f"[M4] Missing VM wiring of `{sym}` in lib/_mem/mem-setup-cleanup.inc.c")
    for field in ("l2_sections_", "soft_cap_sections_"):
        if field not in setup_code:
            errors.append(f"[M4] Missing VM field initialization `{field}` in lib/_mem/mem-setup-cleanup.inc.c")

    # M5: Forbid hardcoded section-count clamps in policy controller & pacing.
    for fname in ("gc-policy-controller.inc.c", "immix-pacing.inc.c"):
        path = os.path.join(mem_dir, fname)
        code = strip_c_comments(open(path, encoding="utf-8").read())
        for lineno, line in find_line_matches(code, POLICY_HARD_CLAMP_RE):
            errors.append(
                f"[M5] Hardcoded section clamp in lib/_mem/{fname}:{lineno}: {line}"
            )

    if errors:
        print(f"FAIL audit_no_magic_policy ({len(errors)} violation(s)):", file=sys.stderr)
        for e in errors:
            print(f"  - {e}", file=sys.stderr)
        return 1

    print(
        f"PASS audit_no_magic_policy: {len(mem_files)} lib/_mem/*.inc + "
        f"{len(inc_files)} include/_gambit/*.h.in verified (0 hardcoded GC policy thresholds)"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
