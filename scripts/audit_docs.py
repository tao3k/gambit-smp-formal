#!/usr/bin/env python3
"""Mechanical Johnny.Decimal documentation, link, Mermaid, anti-boilerplate, and symbol-grounding audit."""

from __future__ import annotations

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PR_TRACK_DIRS = [ROOT / t for t in ("generational-gc", "zero-gc", "smp-runtime", "srfi-226", "production", "gerbil")]
DOCS_ROOT = ROOT / "docs"

JD_DIR_RE = re.compile(r"^\d{2}-[a-z0-9-]+$")
JD_FILE_RE = re.compile(r"^(\d{2})\.\d{2}-[a-z0-9-]+\.org$")

REQUIRED_GLOBAL_DOCS = [
    "00-index/00.01-architecture-index.org",
    "00-index/00.02-unified-runtime-architecture.org",
    "10-verification-methodology/10.01-zero-mirror-four-engines.org",
    "10-verification-methodology/10.02-cross-layer-contract-closure.org",
    "20-memory-and-gc/20.01-why-not-stw-copying.org",
    "20-memory-and-gc/20.02-generational-nursery-and-barriers.org",
    "20-memory-and-gc/20.03-concurrent-satb-immix-and-sizing.org",
    "30-control-and-continuations/30.01-framespec-and-continuation-segments.org",
    "30-control-and-continuations/30.02-srfi226-effects-and-generators.org",
    "40-concurrency-scheduler-and-io/40.01-smp-substrate-registry-and-reactor.org",
    "40-concurrency-scheduler-and-io/40.02-workstealing-parker-and-fibers.org",
    "50-official-gambit-track/50.01-common-traits-and-official-track.org",
    "60-research-and-catalog/60.01-literature-synthesis-and-non-imports.org",
    "60-research-and-catalog/60.02-pr-track-domain-catalog.org",
    "60-research-and-catalog/60.03-beyond-tokio-design-and-evidence.org",
    "60-research-and-catalog/60.04-zero-gc-realtime-robotics-and-embedded.org",
]

FORBIDDEN_LOG_PATTERNS = [
    re.compile(r"\bStage\s+M\d+\b"),
    re.compile(r"\bPhase\s+C\d+\b"),
    re.compile(r"\bWave\s+\d+\b"),
    re.compile(r"\bprompt\s+session\b", re.I),
]

FORBIDDEN_BOILERPLATE_PATTERNS = [
    re.compile(r"Multi-actor / unbounded-state invariants verified in"),
    re.compile(r"Error, rollback, and unwind custody bound to"),
    re.compile(r"Concurrent reader/observer visibility verified across SMP cores"),
    re.compile(r"Bounded progress and anti-livelock checks enforced via Quint/Lean"),
    re.compile(r"Domain safety, progress, and weak-memory invariants are discharged"),
    re.compile(r"Unbounded parametric laws, protocol refinements, and backward refutation theorems"),
]

SUPPORTED_MERMAID_HEADERS = (
    "flowchart ",
    "graph ",
    "sequenceDiagram",
    "stateDiagram-v2",
    "stateDiagram",
    "classDiagram",
    "erDiagram",
    "xychart-beta",
)

EXTERNAL_RUNTIME_FILES = {
    "mem.c", "os_io.c", "os_tty.c", "setup.c", "domain.c", "fiber.c",
    "schsig.c", "erl_gc.c", "erl_process.c", "erl_alloc.c", "alloc.c",
    "segment.c", "gc.c", "shared_heap.c", "config.h", "os_futex.h",
    "prologue.h", "futex.h",
}


def check_links(doc_path: Path, text: str, errors: list[str]) -> None:
    for m in re.finditer(r"\[\[file:([^\]#]+)(?:#[^\]]*)?\]", text):
        rel = m.group(1).strip()
        target = (doc_path.parent / rel).resolve()
        if not target.exists():
            errors.append(f"{doc_path.relative_to(ROOT)}: broken org link -> {rel}")

    if doc_path.suffix == ".md":
        for m in re.finditer(r"\[[^\]]+\]\(([^)#]+)(?:#[^)]*)?\)", text):
            rel = m.group(1).strip()
            if rel.startswith(("http://", "https://", "mailto:")):
                continue
            target = (doc_path.parent / rel).resolve()
            if not target.exists():
                errors.append(f"{doc_path.relative_to(ROOT)}: broken markdown link -> {rel}")


def check_mermaid_blocks(doc_path: Path, text: str, errors: list[str]) -> int:
    blocks = re.findall(
        r"#\+begin_src\s+mermaid\s*\n(.*?)\n#\+end_src", text, flags=re.S
    )
    for idx, block in enumerate(blocks, 1):
        first_line = next(
            (ln.strip() for ln in block.splitlines() if ln.strip() and not ln.strip().startswith("%%")),
            "",
        )
        if not first_line.startswith(SUPPORTED_MERMAID_HEADERS):
            errors.append(
                f"{doc_path.relative_to(ROOT)}: mermaid block #{idx} has unsupported header: {first_line!r}"
            )
        if re.search(r"<br\s*/?>|<div|<span", block, flags=re.I):
            errors.append(
                f"{doc_path.relative_to(ROOT)}: mermaid block #{idx} contains raw HTML tags"
            )
    return len(blocks)


def check_global_formal_filenames(doc_path: Path, text: str, all_repo_files: set[str], errors: list[str]) -> None:
    for m in re.finditer(r"=([A-Za-z0-9_/-]+\.(?:lean|qnt|c))=", text):
        ref = m.group(1)
        if ref.startswith(("lib/", "include/", "vendor/", "gsc/")):
            continue
        fname = Path(ref).name
        if fname in EXTERNAL_RUNTIME_FILES:
            continue
        if fname not in all_repo_files:
            errors.append(f"{doc_path.relative_to(ROOT)}: cites nonexistent formal file {ref!r}")


def check_domain_grounding(domain_dir: Path, text: str, errors: list[str]) -> None:
    rel_doc = (domain_dir / "README.org").relative_to(ROOT)
    if "* Mathematical Model" not in text:
        errors.append(f"{rel_doc}: missing '* Mathematical Model' section")

    lean_dir = domain_dir / "lean"
    if lean_dir.is_dir():
        lean_files = sorted(lean_dir.glob("*.lean"))
        if lean_files:
            lean_syms: set[str] = set()
            for lf in lean_files:
                ltxt = lf.read_text(encoding="utf-8", errors="replace")
                lean_syms.update(
                    re.findall(r"^\s*(?:private\s+)?(?:theorem|lemma|structure|inductive)\s+([A-Za-z0-9_']+)", ltxt, re.M)
                )
            if lean_syms and not any(f"={s}=" in text for s in lean_syms):
                errors.append(f"{rel_doc}: does not cite any real Lean theorem/type from {domain_dir.name}/lean/")

    quint_dir = domain_dir / "quint"
    if quint_dir.is_dir():
        qfiles = sorted(quint_dir.glob("*.qnt"))
        if qfiles:
            q_syms: set[str] = set()
            for qf in qfiles:
                qtxt = qf.read_text(encoding="utf-8", errors="replace")
                q_syms.update(
                    re.findall(r"^\s*(?:action|val|pure\s+val|temporal|run)\s+([A-Za-z0-9_]+)", qtxt, re.M)
                )
            if q_syms and not any(f"={s}=" in text or f"=run:{s}=" in text or f"=temporal:{s}=" in text for s in q_syms):
                errors.append(f"{rel_doc}: does not cite any real Quint action/invariant from {domain_dir.name}/quint/")

    cbmc_dir = domain_dir / "cbmc"
    if cbmc_dir.is_dir():
        cfiles = sorted(cbmc_dir.glob("*.c"))
        if cfiles:
            for cf in cfiles:
                if cf.name not in text:
                    errors.append(f"{rel_doc}: omits CBMC harness {cf.name}")


def main() -> int:
    errors: list[str] = []
    all_repo_files = {p.name for p in ROOT.rglob("*") if p.is_file() and ".lake" not in p.parts}

    # 1. Top-level README.md conciseness & references check
    readme = ROOT / "README.md"
    if not readme.exists():
        errors.append("README.md is missing")
    else:
        readme_text = readme.read_text(encoding="utf-8")
        line_count = len(readme_text.splitlines())
        if line_count > 100:
            errors.append(f"README.md is too long ({line_count} lines > 100): keep it as concise References")
        check_links(readme, readme_text, errors)

    for td in PR_TRACK_DIRS:
        trk_readme = td / "README.md"
        if not trk_readme.exists():
            errors.append(f"{td.name}/README.md is missing")
        else:
            check_links(trk_readme, trk_readme.read_text(encoding="utf-8"), errors)

    # 2. Strict Johnny.Decimal layout under docs/
    if not DOCS_ROOT.is_dir():
        errors.append("docs/ directory is missing")
    else:
        for entry in sorted(DOCS_ROOT.iterdir()):
            if entry.is_file():
                errors.append(f"docs/{entry.name}: flat files are forbidden under docs/; place inside a Johnny.Decimal area folder (XX-name/)")
            elif entry.is_dir():
                if not JD_DIR_RE.match(entry.name):
                    errors.append(f"docs/{entry.name}: directory does not match Johnny.Decimal pattern XX-name")
                    continue
                area_prefix = entry.name[:2]
                for f in sorted(entry.iterdir()):
                    m = JD_FILE_RE.match(f.name)
                    if not m or m.group(1) != area_prefix:
                        errors.append(f"docs/{entry.name}/{f.name}: filename must match {area_prefix}.YY-topic.org")

    mermaid_total = 0
    for rel in REQUIRED_GLOBAL_DOCS:
        p = DOCS_ROOT / rel
        if not p.exists():
            errors.append(f"docs/{rel} is missing")
            continue
        text = p.read_text(encoding="utf-8")
        check_links(p, text, errors)
        check_global_formal_filenames(p, text, all_repo_files, errors)
        mcount = check_mermaid_blocks(p, text, errors)
        mermaid_total += mcount
        if mcount == 0:
            errors.append(f"docs/{rel} must include at least one Mermaid diagram")
        for pat in FORBIDDEN_LOG_PATTERNS:
            if pat.search(text):
                errors.append(f"docs/{rel} contains forbidden execution-log pattern: {pat.pattern}")

    # 3. Every <pr-track>/<domain>/ must have a grounded local README.org indexed in 60.02
    domain_dirs = sorted(
        (td.name, d)
        for td in PR_TRACK_DIRS if td.is_dir()
        for d in td.iterdir()
        if d.is_dir() and not d.name.startswith((".", "_")) and d.name not in {"quint"}
    )
    catalog_path = DOCS_ROOT / "60-research-and-catalog/60.02-pr-track-domain-catalog.org"
    catalog_text = catalog_path.read_text(encoding="utf-8") if catalog_path.exists() else ""

    for trk_name, d in domain_dirs:
        local_doc = d / "README.org"
        if not local_doc.exists():
            errors.append(f"{trk_name}/{d.name}/README.org is missing")
            continue
        text = local_doc.read_text(encoding="utf-8")
        check_links(local_doc, text, errors)
        mermaid_total += check_mermaid_blocks(local_doc, text, errors)
        for pat in FORBIDDEN_LOG_PATTERNS:
            if pat.search(text):
                errors.append(f"{trk_name}/{d.name}/README.org contains forbidden log pattern: {pat.pattern}")
        for pat in FORBIDDEN_BOILERPLATE_PATTERNS:
            if pat.search(text):
                errors.append(f"{trk_name}/{d.name}/README.org contains forbidden template boilerplate: {pat.pattern}")
        if d.name != "code-bound-contracts":
            check_domain_grounding(d, text, errors)
            if f"{trk_name}/{d.name}/README.org" not in catalog_text:
                errors.append(f"docs/60-research-and-catalog/60.02-pr-track-domain-catalog.org does not link {trk_name}/{d.name}/README.org")

    if errors:
        for e in errors:
            print(f"[DOC-AUDIT-FAIL] {e}", file=sys.stderr)
        print(f"[DOC-AUDIT-SUMMARY] ok=false errors={len(errors)}", file=sys.stderr)
        return 1

    print(
        f"[DOC-AUDIT-PASS] ok=true jd_docs={len(REQUIRED_GLOBAL_DOCS)} "
        f"domain_docs={len(domain_dirs)} mermaid_diagrams={mermaid_total} "
        f"boilerplate_violations=0 grounding_errors=0 errors=0"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
