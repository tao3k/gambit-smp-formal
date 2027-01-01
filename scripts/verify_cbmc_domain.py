#!/usr/bin/env python3
"""Fail-closed parallel CBMC PSO positive & negative-mutant verifier with SHA256 caching.

Usage:
  python3 scripts/verify_cbmc_domain.py <domain_dir> [<domain_dir> ...] [--mode pos|mutants|all] [--workers 4]
  python3 scripts/verify_cbmc_domain.py --all-pr-tracks [--include-common] [--include-official] [--mode all] [--workers 8]

Exit contract:
  - Positive runs (`pos`) MUST exit with return code 0 (VERIFICATION SUCCESSFUL).
  - Negative mutant runs (`mutants`) MUST exit with return code 10 (VERIFICATION FAILED).
    Parse/preprocessor errors (rc == 6) or timeouts FAIL CLOSED so broken harnesses
    can never masquerade as caught mutants.
  - Content-addressed receipts (`.cache/cbmc-verify`) are written ONLY for passing
    checks and are keyed by `(cbmc --version, verifier_sha256, file_relpath,
    file_sha256, job_kind, exact_flags)`.
"""

from __future__ import annotations

import argparse
import hashlib
import os
import re
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Dict, List, Optional, Tuple

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))
import source_target_resolver  # noqa: E402

REPO_ROOT = SCRIPT_DIR.parent

OFFICIAL_SMP_FLAGS = [
    "--signed-overflow-check",
    "--pointer-check",
    "--bounds-check",
    "--pointer-overflow-check",
    "--unwinding-assertions",
    "--unwind",
    "20",
]

# Exact CBMC flags for harnesses requiring non-default unwind, object-bits, or baseline defines
FILE_FLAGS: Dict[str, List[str]] = {
    # Common & Official Gambit SMP harnesses
    "smp_foundation_cbmc.c": OFFICIAL_SMP_FLAGS,
    "smp_interrupt_cbmc.c": OFFICIAL_SMP_FLAGS,
    "smp_lifecycle_io_cbmc.c": OFFICIAL_SMP_FLAGS,
    "smp_runtime_locks_cbmc.c": OFFICIAL_SMP_FLAGS,
    "smp_scheduler_port_cbmc.c": OFFICIAL_SMP_FLAGS,
    "smp_global_mem_cbmc.c": OFFICIAL_SMP_FLAGS,
    "smp_fork_reap_exit_cbmc.c": OFFICIAL_SMP_FLAGS,
    "smp_foreign_tls_fork_cbmc.c": OFFICIAL_SMP_FLAGS,
    # Split PR Track harnesses
    "adaptive_heap_scaling_cbmc.c": ["--mm", "pso", "--unwind", "18"],
    "bulk_rebalance_pso.c": ["--mm", "pso", "--unwind", "65"],
    "cbmc_real_idle_enlist_and_satb_pso.c": ["--mm", "pso", "--unwind", "17"],
    "concurrent_lfq_wsdeque_table_pso.c": ["--mm", "pso", "--unwind", "65"],
    "concurrent_major_satb_cbmc.c": [
        "--mm", "pso", "-DUSE_SATB_GUARD=1", "--bounds-check", "--signed-overflow-check",
    ],
    "dual_bloom_satb_young_scan_card_pso.c": ["--mm", "pso", "--unwind", "10"],
    "effect_handlers_cbmc.c": ["--unwind", "7"],
    "effect_tail_handler_dynamic_pop_pso.c": ["--mm", "pso", "--unwind", "16"],
    "evented_io_reactor_cbmc.c": [
        "--mm", "pso", "-DUSE_FD_GEN_CHECK=1", "-DUSE_FULL_SYNC_ABORT=1",
        "--bounds-check", "--signed-overflow-check", "--unsigned-overflow-check", "--unwind", "20",
    ],
    "fiber_channels_dekker_cbmc.c": [
        "--bounds-check", "--pointer-check", "--signed-overflow-check", "--unwind", "16",
    ],
    "fiber_fanout_batch_wake_and_adaptive_steal_pso.c": [
        "--mm", "pso", "--unwind", "16",
    ],
    "fiber_unified_reactor_timer_spsc_pso.c": ["--mm", "pso", "--unwind", "20"],
    "fiber_stack_wrap_reclaim_pso.c": [
        "--mm", "pso", "--object-bits", "12", "--unwind", "36", "--unwinding-assertions",
    ],
    "fiber_bulk_coop_high_fanout_pso.c": ["--mm", "pso", "--unwind", "16"],
    "fiber_high_fanout_inbox_wake_pso.c": ["--mm", "pso", "--unwind", "16"],
    "fiber_packed_iostate_deepidle_pso.c": ["--mm", "pso", "--unwind", "10"],
    "fiber_perfd_lock_single_connect_pso.c": ["--mm", "pso", "--unwind", "10"],
    "fiber_zero_leak_uniform_bulk_pso.c": ["--mm", "pso", "--unwind", "20"],
    "generational_nursery_cbmc.c": [
        "--signed-overflow-check", "--pointer-check", "--bounds-check",
        "--pointer-overflow-check", "--unwinding-assertions", "--unwind", "20",
    ],
    "gc_policy_continuity_and_card_respec_pso.c": [
        "--mm", "pso", "--unwind", "10", "--unwinding-assertions",
    ],
    "gc_still_sizing_and_escalation_pso.c": [
        "--mm", "pso", "--unwind", "4", "--unwinding-assertions",
    ],
    "immix_evac_and_slab_cbmc.c": [
        "--mm", "pso", "-DUSE_SLAB_LOCK=1", "--bounds-check", "--signed-overflow-check",
    ],
    "single_source_mature_bloom_satb_pso.c": ["--mm", "pso", "--unwind", "10"],
    "srfi226_shadow_mark_stack_pso.c": ["--mm", "pso", "--object-bits", "12", "--unwind", "20"],
    "srfi230_and_chase_lev_cbmc.c": [
        "--mm", "pso", "-DUSE_CHASE_LEV_SEQ_CST=1", "-DUSE_ATOMIC_EXCHANGE_SATB=1",
        "-DUSE_CARD_BARRIER=1", "--bounds-check", "--signed-overflow-check",
    ],
    "cas_atomic_publish_and_lease_gc_pso.c": [
        "--mm", "pso", "--bounds-check", "--pointer-check", "--signed-overflow-check", "--unwind", "12",
    ],
    "multi_agent_projection_epoch_pso.c": [
        "--mm", "pso", "--bounds-check", "--pointer-check", "--signed-overflow-check", "--unwind", "12",
    ],
    "gvm_sharded_pch_depfile_race_pso.c": [
        "--mm", "pso", "--bounds-check", "--pointer-check", "--signed-overflow-check", "--unwind", "12",
    ],
    "packed_rwlock_pso.c": [
        "--mm", "pso", "--bounds-check", "--signed-overflow-check", "--unwind", "8",
    ],
    "striped_rwlock_migration_pso.c": [
        "--mm", "pso", "--bounds-check", "--signed-overflow-check", "--unwind", "4",
    ],
    "sharded_object_cache_pso.c": [
        "--mm", "pso", "--bounds-check", "--signed-overflow-check", "--unwind", "8",
    ],
    "vyukov_channel_pso.c": [
        "--mm", "pso", "--bounds-check", "--signed-overflow-check", "--unwind", "4",
    ],
    "completion_pso.c": [
        "--mm", "pso", "--bounds-check", "--signed-overflow-check", "--unwind", "4",
    ],
}

# Negative mutants controlled by toggling baseline USE_*=0 defines (override FILE_FLAGS)
EXTRA_MUTANTS: Dict[str, List[Tuple[str, List[str]]]] = {
    "adaptive_heap_scaling_cbmc.c": [
        ("USE_MUTEX_GUARD=0", ["--mm", "pso", "--unwind", "18", "-DUSE_MUTEX_GUARD=0"]),
    ],
    "concurrent_major_satb_cbmc.c": [
        ("USE_SATB_GUARD=0", ["--mm", "pso", "-DUSE_SATB_GUARD=0"]),
    ],
    "evented_io_reactor_cbmc.c": [
        ("USE_FD_GEN_CHECK=0", ["--mm", "pso", "-DUSE_FD_GEN_CHECK=0", "-DUSE_FULL_SYNC_ABORT=1", "--unwind", "20"]),
        ("USE_FULL_SYNC_ABORT=0", ["--mm", "pso", "-DUSE_FD_GEN_CHECK=1", "-DUSE_FULL_SYNC_ABORT=0", "--unwind", "20"]),
    ],
    "immix_evac_and_slab_cbmc.c": [
        ("USE_SLAB_LOCK=0", ["--mm", "pso", "-DUSE_SLAB_LOCK=0"]),
    ],
    "srfi230_and_chase_lev_cbmc.c": [
        ("USE_CHASE_LEV_SEQ_CST=0", ["--mm", "pso", "-DUSE_CHASE_LEV_SEQ_CST=0", "-DUSE_ATOMIC_EXCHANGE_SATB=1", "-DUSE_CARD_BARRIER=1"]),
        ("USE_ATOMIC_EXCHANGE_SATB=0", ["--mm", "pso", "-DUSE_CHASE_LEV_SEQ_CST=1", "-DUSE_ATOMIC_EXCHANGE_SATB=0", "-DUSE_CARD_BARRIER=1"]),
        ("USE_CARD_BARRIER=0", ["--mm", "pso", "-DUSE_CHASE_LEV_SEQ_CST=1", "-DUSE_ATOMIC_EXCHANGE_SATB=1", "-DUSE_CARD_BARRIER=0"]),
    ],
}

DEFAULT_FLAGS = ["--mm", "pso", "--unwind", "8"]

# Named boolean mutant macros (each invoked as -D<MACRO>=1)
NAMED_MUTANT_RE = re.compile(
    r"^\s*#\s*(?:el)?if(?:def|ndef)?\b[^\n]*\b("
    r"MUTANT_[A-Z0-9_]+|MUT_[A-Z0-9_]+|INJECT_BUG_[A-Z0-9_]+|RED_M\d+"
    r")\b",
    re.MULTILINE,
)

# Numeric switches: RED_MUTANT == N / != N or MUTANT == N / != N
NUMERIC_RED_RE = re.compile(r"\bRED_MUTANT\s*[!=]=\s*(\d+)\b")
NUMERIC_MUT_RE = re.compile(r"\bMUTANT\s*[!=]=\s*(\d+)\b")

# Multi-suite entry-point selector blocks (`#ifdef TEST_*` each defining `main`)
TEST_SUITE_RE = re.compile(r"^\s*#\s*ifdef\s+(TEST_[A-Z0-9_]+)\b", re.MULTILINE)
# Numeric positive proof selectors (`#if PROOF == N` / `#elif PROOF == N`)
NUMERIC_PROOF_RE = re.compile(r"\bPROOF\s*==\s*(\d+)\b")


def probe_cbmc_version(cbmc_bin: str) -> str:
    try:
        proc = subprocess.run([cbmc_bin, "--version"], capture_output=True, text=True, timeout=15)
        ver = (proc.stdout + proc.stderr).strip().splitlines()
        return ver[0] if ver else "unknown"
    except Exception:
        return "unknown"


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def job_cache_key(
    cbmc_ver: str,
    script_sha: str,
    cfile: Path,
    file_sha: str,
    kind: str,
    flags: List[str],
    source_dep_digest: str = "",
) -> str:
    try:
        rel = cfile.resolve().relative_to(REPO_ROOT).as_posix()
    except ValueError:
        rel = cfile.name
    payload = "\0".join([cbmc_ver, script_sha, rel, file_sha, source_dep_digest, kind, " ".join(flags)])
    return hashlib.sha256(payload.encode("utf-8")).hexdigest()[:32]


def discover_mutants_in_text(
    txt: str, cfile_name: str, base_flags: List[str], include_extra: bool = True
) -> List[Tuple[str, List[str]]]:
    muts: List[Tuple[str, List[str]]] = []
    seen = set()

    if include_extra:
        for label, full_flags in EXTRA_MUTANTS.get(cfile_name, []):
            seen.add(label)
            muts.append((label, full_flags))

    for m in sorted(set(NAMED_MUTANT_RE.findall(txt))):
        if m not in seen:
            seen.add(m)
            muts.append((m, base_flags + [f"-D{m}=1"]))

    for n in sorted(set(NUMERIC_RED_RE.findall(txt)), key=int):
        label = f"RED_MUTANT={n}"
        if label not in seen:
            seen.add(label)
            muts.append((label, base_flags + [f"-DRED_MUTANT={n}"]))

    for n in sorted(set(NUMERIC_MUT_RE.findall(txt)), key=int):
        label = f"MUTANT={n}"
        if label not in seen:
            seen.add(label)
            muts.append((label, base_flags + [f"-DMUTANT={n}"]))

    return muts


def discover_jobs(cfile: Path, base_flags: List[str], mode: str) -> List[Tuple[Path, str, List[str]]]:
    txt = cfile.read_text(encoding="utf-8", errors="ignore")
    suite_matches = list(TEST_SUITE_RE.finditer(txt))
    jobs: List[Tuple[Path, str, List[str]]] = []

    if suite_matches:
        for idx, m in enumerate(suite_matches):
            suite_name = m.group(1)
            start = m.start()
            end = suite_matches[idx + 1].start() if idx + 1 < len(suite_matches) else len(txt)
            section = txt[start:end]
            sflags = base_flags + [f"-D{suite_name}=1"]
            if mode in ("pos", "all"):
                jobs.append((cfile, f"POS:{suite_name}", sflags))
            if mode in ("mutants", "all"):
                for label, mflags in discover_mutants_in_text(section, cfile.name, sflags, include_extra=False):
                    jobs.append((cfile, f"NEG:{suite_name}:{label}", mflags))
        return jobs

    if mode in ("pos", "all"):
        proofs = sorted(set(NUMERIC_PROOF_RE.findall(txt)), key=int)
        if proofs:
            for n in proofs:
                jobs.append((cfile, f"POS:PROOF={n}", base_flags + [f"-DPROOF={n}"]))
        else:
            jobs.append((cfile, "POS", base_flags))
    if mode in ("mutants", "all"):
        for label, mflags in discover_mutants_in_text(txt, cfile.name, base_flags, include_extra=True):
            jobs.append((cfile, f"NEG:{label}", mflags))
    return jobs


def run_job(
    cbmc_bin: str,
    cfile: Path,
    kind: str,
    flags: List[str],
    timeout_s: int,
    receipt_path: Optional[Path],
) -> Tuple[str, str, bool, int, str, bool]:
    if receipt_path is not None and receipt_path.is_file():
        return (cfile.name, kind, True, 0, "CACHED", True)

    cmd = [cbmc_bin] + flags + [str(cfile)]
    try:
        proc = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout_s)
    except subprocess.TimeoutExpired:
        return (cfile.name, kind, False, -1, f"TIMEOUT after {timeout_s}s", False)

    if kind.startswith("POS"):
        ok = proc.returncode == 0
    else:
        # Strict CBMC property failure code is 10; reject 0 (escaped) and 6 (parse error)
        ok = proc.returncode == 10

    if ok and receipt_path is not None:
        try:
            receipt_path.parent.mkdir(parents=True, exist_ok=True)
            tmp = receipt_path.with_suffix(f".tmp.{os.getpid()}")
            tmp.write_text(f"{cfile.name}\t{kind}\tPASS\n", encoding="utf-8")
            tmp.replace(receipt_path)
        except OSError:
            pass

    tail = (proc.stdout + proc.stderr).strip().splitlines()[-4:]
    return (cfile.name, kind, ok, proc.returncode, " | ".join(tail), False)


PR_TRACK_DIRS = (
    "generational-gc",
    "zero-gc",
    "smp-runtime",
    "srfi-226",
    "production",
    "gerbil",
)


def resolve_domain_dirs(args: argparse.Namespace) -> List[Path]:
    dirs: List[Path] = []
    if args.include_common:
        dirs.append(REPO_ROOT / "common")
    if args.include_official:
        dirs.append(REPO_ROOT / "official-gambit")
    tracks_to_scan = list(args.track)
    if args.all_pr_tracks:
        for trk in PR_TRACK_DIRS:
            if trk not in tracks_to_scan:
                tracks_to_scan.append(trk)
    for trk in tracks_to_scan:
        td = REPO_ROOT / trk
        if td.is_dir():
            for sub in sorted(td.iterdir()):
                if sub.is_dir() and (sub / "cbmc").is_dir():
                    dirs.append(sub)
    for d in args.domain_dirs:
        dirs.append(d)
    # Deduplicate preserving order
    seen = set()
    uniq: List[Path] = []
    for d in dirs:
        rp = d.resolve()
        if rp not in seen:
            seen.add(rp)
            uniq.append(d)
    return uniq


def main() -> int:
    t0 = time.monotonic()
    parser = argparse.ArgumentParser(description="Verify CBMC PSO positive and negative mutants.")
    parser.add_argument("domain_dirs", nargs="*", type=Path, help="Domain directories containing cbmc/")
    parser.add_argument("--all-pr-tracks", action="store_true", help="Scan all split PR track */cbmc directories")
    parser.add_argument("--track", action="append", default=[], help="Scan all */cbmc directories inside a specific PR track")
    parser.add_argument("--include-common", action="store_true", help="Include common/cbmc")
    parser.add_argument("--include-official", action="store_true", help="Include official-gambit/cbmc")
    parser.add_argument("--mode", choices=["pos", "mutants", "all"], default="all")
    parser.add_argument("--workers", type=int, default=int(os.environ.get("CBMC_WORKERS", "4")))
    parser.add_argument("--timeout", type=int, default=120)
    parser.add_argument("--only", action="append", default=[], help="Optional exact .c filename filter")
    parser.add_argument(
        "--cache-dir",
        type=Path,
        default=Path(os.environ.get("CBMC_CACHE_DIR", str(REPO_ROOT / ".cache" / "cbmc-verify"))),
        help="Content-addressed pass receipt cache directory",
    )
    parser.add_argument("--no-cache", action="store_true", help="Disable content-addressed receipt cache")
    parser.add_argument("--shard", type=str, default="", help="Optional deterministic shard IDX/TOTAL (e.g. 0/2)")
    parser.add_argument("--manifest", type=Path, default=source_target_resolver.DEFAULT_MANIFEST, help="Manifest declaring sourceTargets")
    parser.add_argument("--source-root", action="append", default=[], help="Override source target root ([name=]<dir>)")
    parser.add_argument("--source-binding-file", type=str, default=None, help="User temporary/ignored JSON source binding file")
    parser.add_argument("--allow-branch-mismatch", action="store_true", help="Allow Git branch mismatch on resolved source target")
    parser.add_argument("--skip-missing-source", action="store_true", help="Skip source-bound cbmc_real_*.c files when external Gambit source root is unavailable")
    args = parser.parse_args()

    domain_dirs = resolve_domain_dirs(args)
    if not domain_dirs:
        parser.error("Provide at least one domain_dir or --all-pr-tracks/--include-common/--include-official")

    cbmc_bin = os.environ.get("CBMC", "cbmc")
    only_set = set(args.only)

    cfiles: List[Path] = []
    for d in domain_dirs:
        cbmc_dir = d / "cbmc"
        if not cbmc_dir.is_dir():
            continue
        for f in sorted(cbmc_dir.glob("*.c")):
            if not only_set or f.name in only_set:
                cfiles.append(f)

    label = domain_dirs[0].name if len(domain_dirs) == 1 else f"multi({len(domain_dirs)} dirs)"
    if not cfiles:
        print(f"[CBMC-DOMAIN-PASS] domain={label} mode={args.mode} jobs=0")
        return 0

    needs_source_root = any(
        source_target_resolver.LOCAL_INCLUDE_RE.search(f.read_text(encoding="utf-8", errors="ignore"))
        for f in cfiles
    )
    resolved_src = None
    extra_inc_flags: List[str] = []
    if needs_source_root:
        try:
            resolved_src = source_target_resolver.resolve_source_target(
                manifest_path=args.manifest,
                cli_source_roots=args.source_root,
                binding_file=args.source_binding_file,
                allow_branch_mismatch=args.allow_branch_mismatch,
            )
            extra_inc_flags = [f"-I{resolved_src.root_path}"]
        except Exception as exc:
            if args.skip_missing_source:
                cfiles = [
                    f for f in cfiles
                    if not source_target_resolver.LOCAL_INCLUDE_RE.search(
                        f.read_text(encoding="utf-8", errors="ignore")
                    )
                ]
                if not cfiles:
                    print(f"[CBMC-DOMAIN-PASS] domain={label} mode={args.mode} jobs=0 (skipped missing source)")
                    return 0
            else:
                print(f"[CBMC-SOURCE-TARGET-ERROR] {exc}", file=sys.stderr)
                return 2

    all_jobs: List[Tuple[Path, str, List[str]]] = []
    for cfile in cfiles:
        flags = list(FILE_FLAGS.get(cfile.name, DEFAULT_FLAGS)) + extra_inc_flags
        all_jobs.extend(discover_jobs(cfile, flags, args.mode))

    if args.shard:
        parts = args.shard.split("/")
        if len(parts) != 2:
            parser.error("--shard must be IDX/TOTAL (e.g. 0/2)")
        shard_idx, shard_total = int(parts[0]), int(parts[1])
        if not (0 <= shard_idx < shard_total):
            parser.error("--shard IDX must satisfy 0 <= IDX < TOTAL")
        all_jobs = [j for i, j in enumerate(all_jobs) if i % shard_total == shard_idx]

    if not all_jobs:
        print(f"[CBMC-DOMAIN-PASS] domain={label} mode={args.mode} jobs=0")
        return 0

    use_cache = not args.no_cache
    cbmc_ver = probe_cbmc_version(cbmc_bin) if use_cache else ""
    script_sha = sha256_file(Path(__file__).resolve()) if use_cache else ""
    file_sha_memo: Dict[Path, str] = {}

    scheduled: List[Tuple[Path, str, List[str], Optional[Path]]] = []
    src_dep_memo: Dict[Path, str] = {}
    for cfile, kind, flags in all_jobs:
        receipt: Optional[Path] = None
        if use_cache:
            fsha = file_sha_memo.get(cfile)
            if fsha is None:
                fsha = sha256_file(cfile)
                file_sha_memo[cfile] = fsha
            sdep = src_dep_memo.get(cfile)
            if sdep is None:
                sdep = (
                    f"{resolved_src.actual_branch}:{source_target_resolver.included_production_files_digest(cfile, resolved_src.root_path)}"
                    if resolved_src is not None
                    else ""
                )
                src_dep_memo[cfile] = sdep
            key = job_cache_key(cbmc_ver, script_sha, cfile, fsha, kind, flags, sdep)
            receipt = args.cache_dir / f"{key}.ok"
        scheduled.append((cfile, kind, flags, receipt))

    with ThreadPoolExecutor(max_workers=max(1, args.workers)) as pool:
        futs = [
            pool.submit(run_job, cbmc_bin, cfile, kind, flags, args.timeout, receipt)
            for cfile, kind, flags, receipt in scheduled
        ]
        results = [f.result() for f in futs]

    elapsed = time.monotonic() - t0
    failures = [r for r in results if not r[2]]
    pos_count = sum(1 for r in results if r[1].startswith("POS"))
    neg_count = sum(1 for r in results if not r[1].startswith("POS"))
    cached_count = sum(1 for r in results if r[5])
    exec_count = len(results) - cached_count

    for name, kind, ok, rc, tail, _ in failures:
        print(f"FAIL [{kind}] {name} (rc={rc}): {tail}", file=sys.stderr)

    if failures:
        print(
            f"[CBMC-DOMAIN-FAIL] domain={label} mode={args.mode} "
            f"pos={pos_count} neg={neg_count} cached={cached_count} executed={exec_count} "
            f"failures={len(failures)} elapsed={elapsed:.1f}s",
            file=sys.stderr,
        )
        return 1

    print(
        f"[CBMC-DOMAIN-PASS] domain={label} mode={args.mode} "
        f"pos={pos_count} neg_killed={neg_count} cached={cached_count} executed={exec_count} "
        f"failures=0 elapsed={elapsed:.1f}s"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
