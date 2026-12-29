#!/usr/bin/env python3
"""Mechanical Formal Quality & Oracle-Sharpness Audit Gate.

Enforces structural formal-verification hygiene across `gambit-smp-formal`:
  Q1. Zero unpicked master-invariant blind spots (`allInvs` without Loader-recognized
      `invAll` / `invSafe` alias).
  Q2. Zero core architectural pillars left without active red-team fault refutation
      (`neg_*` mutant module, inline `stepNeg*`/`negativeStep`, or loaded `*_ext.qnt`).
  Q3. Cross-layer seam refutation module (`CrossLayerSeamRefutation.lean`) exists
      and stays free of synthetic `*_bug : Bool` tautology flags.
  Q4. Declarative JSON-POO Quint suite policy (`policies/quint-suite.json`) exists
      and zero legacy `--load` or `*_poo_ext.qnt` artifacts remain.
  Q5. Zero AI-session / roadmap progress-tracking labels (`Phase C<N>`,
      `Stage M<N>`, `Program P<N>`, `Wave <N>`, `Slice <N>`, `Commit <N>`,
      etc.) in comments, docstrings, or documentation prose.
"""

from __future__ import annotations

import glob
import os
import re
import sys

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
if SCRIPT_DIR not in sys.path:
    sys.path.insert(0, SCRIPT_DIR)
import audit_progress_noise  # noqa: E402

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

CORE_PILLARS = [
    "generational-nursery",
    "concurrent-major",
    "lxr-immix",
    "gc-pacing-and-refc",
    "asymmetric-gc-handshake",
    "ffi-roots-and-oldgen-reclaim",
    "weak-admission-and-coverage",
    "will-cut-and-drain",
    "adaptive-heap-scaling",
    "srfi-226-fibers",
    "effect-handlers",
    "generators-and-unwind",
    "continuation-restore-and-guards",
    "multishot-replay-and-capabilities",
    "frame-activation-and-commit",
    "frame-cursor-and-roots",
    "work-stealing",
    "heterogeneous-parker-and-affinity",
    "io-reactor",
    "fiber-channels",
    "fiber-nurseries",
    "parallel-futures",
    "vm-registry-and-resize-transaction",
    "dynamic-domains",
    "concurrent-tables-and-queues",
    "concurrency-substrate",
    "srfi-230",
    "multi-agent-cas",
]

LOADER_INV_RE = re.compile(
    r"\b(?:val|def)\s+(?:inv\w*|Inv\w*|\w+Inv|\w+Invariant|\w+Invariants|safety|Safety|allSafe)\b"
)
MUTANT_RE = re.compile(
    r"\bmodule\s+(?:neg_|mutant_|bad_|bug_)\w*|"
    r"\baction\s+(?:stepNeg\w*|stepMut\w*|negativeStep|buggy\w*)\b"
)


def main() -> int:
    errors: list[str] = []

    PR_TRACKS = ("generational-gc", "zero-gc", "smp-runtime", "srfi-226", "production", "gerbil")
    all_qnt = sorted(p for t in PR_TRACKS for p in glob.glob(os.path.join(ROOT, t, "*", "quint", "*.qnt")))
    all_invs_blindspots: list[str] = []
    ext_count = 0
    mutant_files = 0

    for p in all_qnt:
        rel = os.path.relpath(p, ROOT)
        txt = open(p, encoding="utf-8").read()
        if rel.endswith("_poo_ext.qnt"):
            errors.append(f"[Q4] Legacy redundant '*_poo_ext.qnt' filename forbidden: {rel}")
        if rel.endswith("_ext.qnt"):
            ext_count += 1
        if MUTANT_RE.search(txt):
            mutant_files += 1
        # Q1: `allInvs` without an explicit `invAll` / `invSafe` master conjunction
        if re.search(r"\bval\s+allInvs\b", txt) and not re.search(
            r"\bval\s+(?:invAll|invAllSafety|invSafe)\b", txt
        ):
            all_invs_blindspots.append(rel)

    for b in all_invs_blindspots:
        errors.append(f"[Q1] Unpicked `allInvs` master invariant blind spot in {b}")

    # Q2: Every core architectural pillar must have active red-team refutation
    pillar_summary = []
    for dom in CORE_PILLARS:
        qnts = sorted(p for t in PR_TRACKS for p in glob.glob(os.path.join(ROOT, t, dom, "quint", "*.qnt")))
        muts = [q for q in qnts if MUTANT_RE.search(open(q, encoding="utf-8").read())]
        exts = [q for q in qnts if q.endswith("_ext.qnt")]
        if not muts and not exts:
            errors.append(f"[Q2] Core pillar '{dom}' has ZERO red-team mutants or loaded extensions")
        pillar_summary.append((dom, len(qnts), len(muts), len(exts)))

    # Q3: Cross-layer seam refutation modules must exist and avoid synthetic *_bug flags
    seam_files = [
        os.path.join(ROOT, "common", "lean", "CrossLayerSeamRefutation.lean"),
        os.path.join(ROOT, "common", "lean", "RuntimeLayerSeamRefutation.lean"),
    ]
    seam_theorems = 0
    for seam_path in seam_files:
        if not os.path.exists(seam_path):
            errors.append(f"[Q3] Missing {os.path.relpath(seam_path, ROOT)}")
        else:
            seam_txt = open(seam_path, encoding="utf-8").read()
            seam_code = re.sub(r"/-.*?-/", "", seam_txt, flags=re.S)
            seam_code = re.sub(r"--[^\n]*", "", seam_code)
            if re.search(r"\w+Bug\s*:\s*Bool|_bug\s*:\s*Bool", seam_code):
                errors.append(f"[Q3] Synthetic *_bug : Bool flag detected in {os.path.basename(seam_path)}")
            seam_theorems += len(re.findall(r"^\s*theorem\s+seam\d+_", seam_txt, re.M))
    if seam_theorems < 14:
        errors.append(f"[Q3] Expected >=14 seam certification/refutation theorems, found {seam_theorems}")

    # Q4: Declarative JSON-POO Quint suite policy must exist & zero legacy --load CLI calls
    policy_path = os.path.join(ROOT, "policies", "quint-suite.json")
    if not os.path.exists(policy_path):
        errors.append("[Q4] Missing declarative JSON-POO policy policies/quint-suite.json")
    for jf in [
        os.path.join(ROOT, "justfile"),
        *(os.path.join(ROOT, t, "justfile") for t in PR_TRACKS),
        *sorted(p for t in PR_TRACKS for p in glob.glob(os.path.join(ROOT, t, "*", "justfile"))),
    ]:
        if os.path.exists(jf):
            jtxt = open(jf, encoding="utf-8").read()
            if re.search(r"quint-runner\.sh\s+--load\b", jtxt):
                errors.append(f"[Q4] Legacy '--load' CLI invocation forbidden in {os.path.relpath(jf, ROOT)}; use '--policy policies/quint-suite.json'")

    # Q5: Zero AI session / roadmap progress-tracking noise in comments and prose
    noise_hits = audit_progress_noise.scan_repo()
    if noise_hits:
        by_file = len({rel for rel, _, _, _, _ in noise_hits})
        for rel, lineno, rule, tok, excerpt in noise_hits[:25]:
            errors.append(
                f"[Q5] AI progress-tracking label '{tok}' ({rule}) in {rel}:{lineno}: {excerpt}"
            )
        if len(noise_hits) > 25:
            errors.append(
                f"[Q5] ... plus {len(noise_hits) - 25} more AI progress-tracking labels across {by_file} files (run scripts/audit_progress_noise.py)"
            )

    # Q6: Zero hardcoded developer local worktree paths or deep cross-repo `#include "../../../..."`
    cross_repo_inc_re = re.compile(r'^\s*#\s*include\s*"(?:\.\./){3,}', re.MULTILINE)
    worktree_leak_re = re.compile(r"\.data/worktrees/")
    for scan_dir in (*PR_TRACKS, "common", "scripts"):
        base_dir = os.path.join(ROOT, scan_dir)
        if not os.path.isdir(base_dir):
            continue
        for dirpath, dirnames, filenames in os.walk(base_dir):
            dirnames[:] = [d for d in dirnames if d not in (".lake", ".cache", "__pycache__")]
            for fn in sorted(filenames):
                if not fn.endswith((".c", ".h", ".json", ".lean", ".py", "Makefile")):
                    continue
                fp = os.path.join(dirpath, fn)
                rel = os.path.relpath(fp, ROOT)
                if rel == "scripts/audit_formal_quality.py":
                    continue
                txt = open(fp, encoding="utf-8", errors="ignore").read()
                if worktree_leak_re.search(txt):
                    errors.append(
                        f"[Q6] Hardcoded local worktree path '.data/worktrees/' forbidden in {rel}; use sourceTargets + -I<SOURCE_ROOT>"
                    )
                if fn.endswith((".c", ".h")) and cross_repo_inc_re.search(txt):
                    errors.append(
                        f"[Q6] Hardcoded deep cross-repo relative #include forbidden in {rel}; use logical path + -I<SOURCE_ROOT>"
                    )

    if errors:
        for e in errors:
            print(f"ERROR: {e}", file=sys.stderr)
        print(f"FORMAL_QUALITY_AUDIT_FAIL errors={len(errors)}", file=sys.stderr)
        return 1

    print(
        f"FORMAL_QUALITY_AUDIT_OK modern_qnt={len(all_qnt)} loaded_extensions={ext_count} "
        f"mutant_calibrated_qnt={mutant_files} core_pillars={len(CORE_PILLARS)}/{len(CORE_PILLARS)} "
        f"blindspots=0 seam_theorems={seam_theorems} errors=0"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
