#!/usr/bin/env python3
"""Fail-closed scanner for AI session / roadmap progress-tracking noise.

Forbids historical implementation-progress labels (such as `Phase 31`,
`Phase C182`, `Stage M78`, `Program P28`, `Wave 90`, `Slice 2`, `Commit 8`,
`T0 Frontier`, `Migrated Tier 1`, `Root Cause 68`, `Model #84`, `Pre-C38`,
or standalone `P98`/`M129`/`C182` roadmap codes) in comments, docstrings,
and documentation prose so the formal models remain purely architectural.

Legitimate protocol terminology is preserved:
  - Small protocol step/phase numbers (e.g., two-phase winding `Phase 1`/`Phase 2`,
    three-stage exit ordering `Stage 1..3`, pipeline `stage 0..7`).
  - ISO C standards (`C89`, `C90`, `C99`, `C11`, `C17`, `C18`, `C23`).
  - Tail-latency percentiles (`P50`, `P95`, `P99`, `P100`), processor IDs
    (`P0`..`P3`), and lowercase premise IDs (`p0`..`p12`).
"""

from __future__ import annotations

import os
import pathlib
import re
import sys
from typing import Iterator

ROOT = pathlib.Path(__file__).resolve().parent.parent

SCANNED_EXTS = {
    ".lean",
    ".qnt",
    ".c",
    ".h",
    ".org",
    ".md",
    ".json",
    ".py",
    ".sh",
}
SKIP_DIRS = {".git", ".lake", ".cache", "__pycache__"}
SELF_REL = "scripts/audit_progress_noise.py"

ISO_C_STANDARDS = {"C89", "C90", "C99", "C11", "C17", "C18", "C23"}
LATENCY_PERCENTILES = {"P50", "P95", "P99"}

# Compiled patterns targeting AI session / roadmap progress noise in comments & prose.
NOISE_PATTERNS: list[tuple[str, re.Pattern[str]]] = [
    ("phase_code", re.compile(r"\bPhase\s+C\d+[A-Za-z0-9._-]*\b", re.I)),
    ("phase_high_num", re.compile(r"\bPhase\s+(?:[89]|[1-9]\d+)\b", re.I)),
    ("stage_code", re.compile(r"\bStage\s+M\d+[A-Za-z0-9._-]*\b", re.I)),
    ("stage_high_num", re.compile(r"\bStage\s+(?:[6-9]|[1-9]\d+)\b", re.I)),
    ("program_p", re.compile(r"\bProgram\s+P\d+(?:[-–]P?\d+)?[A-Za-z0-9._-]*\b", re.I)),
    ("wave_label", re.compile(r"\bWave\s+(?:[A-Z]\b|\d+[A-Za-z0-9._-]*)", re.I)),
    ("slice_label", re.compile(r"\bSlice\s+\d+[A-Za-z0-9._-]*\b", re.I)),
    ("commit_label", re.compile(r"\bCommit\s+\d+\b")),
    ("milestone_label", re.compile(r"\bMilestone\s+[A-Z]?\d+\b", re.I)),
    ("batch_label", re.compile(r"\bBatch\s+\d+\b", re.I)),
    ("root_cause_num", re.compile(r"\bRoot\s+Cause\s+#?\d+\b", re.I)),
    ("model_num", re.compile(r"\bModel\s+#\d+\b", re.I)),
    ("t0_frontier", re.compile(r"\bT0\s+Frontier\b", re.I)),
    ("migrated_tier", re.compile(r"\bMigrated\s+Tier\s+\d+\b", re.I)),
    ("pre_post_c", re.compile(r"\b(?:Pre|Post)-C\d+\b", re.I)),
    ("counterexample_c", re.compile(r"\bCounterexample\s+C\d+\b", re.I)),
    ("standalone_c_code", re.compile(r"(?<![A-Za-z0-9_])C\d{2,3}(?![A-Za-z0-9_])")),
    ("standalone_m_code", re.compile(r"(?<![A-Za-z0-9_])M\d{2,3}(?![A-Za-z0-9_])")),
    ("standalone_p_code", re.compile(r"(?<![A-Za-z0-9_])P(?:[1-9]\d|\d{3})(?![A-Za-z0-9_])")),
    ("personal_audit_name", re.compile(r"\bVyzo\b", re.I)),
]

# Filenames must never encode roadmap/slice/wave/batch/program progress tags.
FILENAME_NOISE_PATTERNS: list[tuple[str, re.Pattern[str]]] = [
    ("filename_roadmap_b_code", re.compile(r"(?:^|[_-])b(?:[1-9]\d*)(?:[_.-]|$)|^B[1-9]\d*[A-Z]")),
    ("filename_roadmap_p_code", re.compile(r"(?:^|[_-])p(?:[1-9]\d+)(?:[_.-]|$)|^(?:Fiber|Srfi226)P\d+")),
    ("filename_roadmap_c_code", re.compile(r"(?:^|[_-])c(?:4|5|51|52)(?:[_.-]|$)|C\d{2,}C\d{2,}")),
    ("filename_slice_code", re.compile(r"(?:^|[_-])slice\d+(?:[_.-]|$)|^Slice\d+", re.I)),
    ("filename_wave_code", re.compile(r"(?:^|[_-])wave(?:_[a-z]|\d+)(?:[_.-]|$)", re.I)),
]

# Org-mode / Markdown code spans that reference an actual filename (e.g., =FiberP108...lean=)
FILENAME_SPAN_RE = re.compile(
    r"[=`][^=`\s]*(?:\.lean|\.qnt|\.c|\.h|\.org|\.md|\.json|\.py|\.sh)[=`]"
)


def iter_comment_or_prose_segments(
    path: pathlib.Path, text: str
) -> Iterator[tuple[int, str]]:
    """Yield (lineno, segment) for comment regions in code or prose lines in docs."""
    ext = path.suffix
    if ext in {".org", ".md"}:
        for lineno, line in enumerate(text.splitlines(), 1):
            # Ignore inline code spans that are purely file paths/names
            cleaned = FILENAME_SPAN_RE.sub("", line)
            yield lineno, cleaned
        return
    if ext == ".json":
        for lineno, line in enumerate(text.splitlines(), 1):
            # Skip path entries pointing at filenames or cache dirs
            if any(
                s in line
                for s in (".lean", ".qnt", ".c\"", ".cache/", "generational-gc/", "zero-gc/", "smp-runtime/", "srfi-226/", "production/", "official-code-bound/")
            ):
                continue
            yield lineno, line
        return

    lines = text.splitlines()
    in_block = False
    for lineno, line in enumerate(lines, 1):
        if ext == ".lean":
            if in_block:
                if "-/" in line:
                    idx = line.index("-/")
                    in_block = False
                    yield lineno, line[: idx + 2]
                else:
                    yield lineno, line
                continue
            if "/-" in line:
                idx = line.index("/-")
                rest = line[idx + 2 :]
                if "-/" not in rest:
                    in_block = True
                    yield lineno, line[idx:]
                else:
                    end_idx = idx + 2 + rest.index("-/") + 2
                    yield lineno, line[idx:end_idx]
                continue
            if "--" in line:
                yield lineno, line[line.index("--") :]
        elif ext in {".qnt", ".c", ".h"}:
            if in_block:
                if "*/" in line:
                    idx = line.index("*/")
                    in_block = False
                    yield lineno, line[: idx + 2]
                else:
                    yield lineno, line
                continue
            if "/*" in line:
                idx = line.index("/*")
                rest = line[idx + 2 :]
                if "*/" not in rest:
                    in_block = True
                    yield lineno, line[idx:]
                else:
                    end_idx = idx + 2 + rest.index("*/") + 2
                    yield lineno, line[idx:end_idx]
                continue
            if "//" in line:
                yield lineno, line[line.index("//") :]
        elif ext in {".py", ".sh"} or path.name == "justfile":
            if "#" in line:
                yield lineno, line[line.index("#") :]


def scan_repo(root: pathlib.Path = ROOT) -> list[tuple[str, int, str, str, str]]:
    """Return list of (relpath, lineno, rule, matched_token, line_excerpt)."""
    findings: list[tuple[str, int, str, str, str]] = []
    for path in sorted(root.rglob("*")):
        if any(part in SKIP_DIRS for part in path.parts) or not path.is_file():
            continue
        if path.suffix not in SCANNED_EXTS and path.name != "justfile":
            continue
        rel = path.relative_to(root).as_posix()
        if rel == SELF_REL:
            continue
        fname = path.name
        for rule, rx in FILENAME_NOISE_PATTERNS:
            m = rx.search(fname)
            if m:
                findings.append((rel, 0, rule, m.group(0), f"filename:{fname}"))
        try:
            text = path.read_text(encoding="utf-8")
        except UnicodeDecodeError:
            continue
        for lineno, seg in iter_comment_or_prose_segments(path, text):
            for rule, rx in NOISE_PATTERNS:
                for m in rx.finditer(seg):
                    tok = m.group(0)
                    if rule == "standalone_c_code" and tok in ISO_C_STANDARDS:
                        continue
                    if rule == "standalone_p_code" and tok in LATENCY_PERCENTILES:
                        continue
                    findings.append((rel, lineno, rule, tok, seg.strip()[:120]))
    return findings


def main() -> int:
    findings = scan_repo(ROOT)
    if findings:
        by_file: dict[str, int] = {}
        for rel, _, _, _, _ in findings:
            by_file[rel] = by_file.get(rel, 0) + 1
        limit = 80
        for rel, lineno, rule, tok, excerpt in findings[:limit]:
            print(f"{rel}:{lineno}: [{rule}:{tok}] {excerpt}", file=sys.stderr)
        if len(findings) > limit:
            print(
                f"... and {len(findings) - limit} more hits across {len(by_file)} files",
                file=sys.stderr,
            )
        print(
            f"PROGRESS_NOISE_AUDIT_FAIL hits={len(findings)} files={len(by_file)}",
            file=sys.stderr,
        )
        return 1
    print("PROGRESS_NOISE_AUDIT_OK hits=0 files=0")
    return 0


if __name__ == "__main__":
    sys.exit(main())
