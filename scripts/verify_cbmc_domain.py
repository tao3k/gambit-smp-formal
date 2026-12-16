#!/usr/bin/env python3
"""Fail-closed parallel CBMC PSO positive & negative-mutant verifier for a domain.

Usage:
  python3 scripts/verify_cbmc_domain.py <domain_dir> [--mode pos|mutants|all] [--workers 4]

Exit contract:
  - Positive runs (`pos`) MUST exit with return code 0 (VERIFICATION SUCCESSFUL).
  - Negative mutant runs (`mutants`) MUST exit with return code 10 (VERIFICATION FAILED).
    Parse/preprocessor errors (rc == 6) or timeouts FAIL CLOSED so broken harnesses
    can never masquerade as caught mutants.
"""

from __future__ import annotations

import argparse
import os
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Dict, List, Tuple

# Exact CBMC flags for harnesses requiring non-default unwind, object-bits, or baseline defines
FILE_FLAGS: Dict[str, List[str]] = {
    "adaptive_heap_scaling_cbmc.c": ["--mm", "pso", "--unwind", "18"],
    "bulk_rebalance_pso.c": ["--mm", "pso", "--unwind", "65"],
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
    "immix_evac_and_slab_cbmc.c": [
        "--mm", "pso", "-DUSE_SLAB_LOCK=1", "--bounds-check", "--signed-overflow-check",
    ],
    "single_source_mature_bloom_satb_pso.c": ["--mm", "pso", "--unwind", "10"],
    "srfi226_shadow_mark_stack_pso.c": ["--mm", "pso", "--object-bits", "12", "--unwind", "20"],
    "srfi230_and_chase_lev_cbmc.c": [
        "--mm", "pso", "-DUSE_CHASE_LEV_SEQ_CST=1", "-DUSE_ATOMIC_EXCHANGE_SATB=1",
        "-DUSE_CARD_BARRIER=1", "--bounds-check", "--signed-overflow-check",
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
    r"MUTANT_[A-Z0-9_]+|INJECT_BUG_[A-Z0-9_]+|RED_M\d+"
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


def run_job(cbmc_bin: str, cfile: Path, kind: str, flags: List[str], timeout_s: int):
    cmd = [cbmc_bin] + flags + [str(cfile)]
    try:
        proc = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout_s)
    except subprocess.TimeoutExpired:
        return (cfile.name, kind, False, -1, f"TIMEOUT after {timeout_s}s")

    if kind.startswith("POS"):
        ok = proc.returncode == 0
    else:
        # Strict CBMC property failure code is 10; reject 0 (escaped) and 6 (parse error)
        ok = proc.returncode == 10
    tail = (proc.stdout + proc.stderr).strip().splitlines()[-4:]
    return (cfile.name, kind, ok, proc.returncode, " | ".join(tail))


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify CBMC PSO positive and negative mutants for a domain.")
    parser.add_argument("domain_dir", type=Path, help="Path to domain directory containing cbmc/")
    parser.add_argument("--mode", choices=["pos", "mutants", "all"], default="all")
    parser.add_argument("--workers", type=int, default=4)
    parser.add_argument("--timeout", type=int, default=120)
    parser.add_argument("--only", action="append", default=[], help="Optional exact .c filename filter")
    args = parser.parse_args()

    cbmc_bin = os.environ.get("CBMC", "cbmc")
    cbmc_dir = args.domain_dir / "cbmc"
    if not cbmc_dir.is_dir():
        print(f"SKIP: no cbmc/ directory under {args.domain_dir}")
        return 0

    cfiles = sorted(cbmc_dir.glob("*.c"))
    if args.only:
        only_set = set(args.only)
        cfiles = [f for f in cfiles if f.name in only_set]

    jobs = []
    for cfile in cfiles:
        flags = FILE_FLAGS.get(cfile.name, DEFAULT_FLAGS)
        jobs.extend(discover_jobs(cfile, flags, args.mode))

    if not jobs:
        print(f"[CBMC-DOMAIN-PASS] domain={args.domain_dir.name} mode={args.mode} jobs=0")
        return 0

    with ThreadPoolExecutor(max_workers=max(1, args.workers)) as pool:
        futs = [
            pool.submit(run_job, cbmc_bin, cfile, kind, flags, args.timeout)
            for cfile, kind, flags in jobs
        ]
        results = [f.result() for f in futs]

    failures = [r for r in results if not r[2]]
    pos_count = sum(1 for r in results if r[1].startswith("POS"))
    neg_count = sum(1 for r in results if not r[1].startswith("POS"))

    for name, kind, ok, rc, tail in failures:
        print(f"FAIL [{kind}] {name} (rc={rc}): {tail}", file=sys.stderr)

    if failures:
        print(
            f"[CBMC-DOMAIN-FAIL] domain={args.domain_dir.name} mode={args.mode} "
            f"pos={pos_count} neg={neg_count} failures={len(failures)}",
            file=sys.stderr,
        )
        return 1

    print(
        f"[CBMC-DOMAIN-PASS] domain={args.domain_dir.name} mode={args.mode} "
        f"pos={pos_count} neg_killed={neg_count} failures=0"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
