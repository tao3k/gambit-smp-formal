#!/usr/bin/env python3
"""
Route 2 (`modern-c`) Whole-Codebase C/Scheme Concurrency AST X-Ray (Zero-Whitelist).

Enforces structural concurrency laws directly over `modern-c`'s modular runtime
(`lib/_os_io/*.inc`, `lib/_os_tty/*.inc`, `lib/_mem/*.inc`, `lib/_conc/*.h`):
  - M-LAW1 [typed-device-borrow]: Zero raw `___FOREIGN_PTR_FIELD` dereferences
    in `lib/_os_io/*.inc` & `lib/_os_tty/*.inc` outside the centralized typed
    borrow helper (`device_borrow_from_foreign` / `___device_borrow_from_foreign`).
  - M-LAW2 [atomic-stage-and-sigchld]: Zero plain non-atomic accesses to
    `read_stage`, `write_stage`, `sigchld_pending` across `lib/_os_io/*.inc`
    and `lib/_os_tty/*.inc`.
  - M-LAW3 [atomic-condvar-owner]: Zero plain non-atomic `___BTQ_OWNER_FIELD`
    reads/writes in `lib/_os_io/device-select-and-setup.inc` (races with
    lock-free `##io-condvar?` readers).
  - M-LAW4 [atomic-gcht-flags]: Zero plain non-atomic `___GCHASHTABLE_FLAGS`
    reads in mutator rehash functions (`lib/_mem/hash-table-api.inc`
    `___gc_hash_table_rehash`).
"""

from __future__ import annotations

import argparse
import pathlib
import re
import sys
import tempfile

from whole_codebase_ast_gates import strip_c_comments_preserve_lines

_ATOMIC_LINE_RE = re.compile(
    r"___WORD_LOAD_ACQUIRE|___WORD_STORE_RELEASE|___WORD_STORE_RELAXED|"
    r"___WORD_LOAD_RELAXED|___PTR_LOAD_ACQUIRE|___PTR_STORE_RELEASE|"
    r"___SIGNAL_SAFE_|___COMPARE_AND_SWAP_WORD|___WORD_CAS_ACQUIRE|"
    r"___FETCH_AND_ADD_WORD|DEVICE_STAGE_LOAD|DEVICE_STAGE_STORE|"
    r"__atomic_|__sync_|#define|typedef|struct |volatile |___VOLATILE"
)


def _iter_inc_c_files(root: pathlib.Path, subdirs: tuple[str, ...]) -> list[pathlib.Path]:
    files: list[pathlib.Path] = []
    for sd in subdirs:
        d = root / sd
        if d.is_dir():
            files.extend(sorted(p for p in d.iterdir() if p.suffix in (".inc", ".c", ".h")))
    return files


def _strip_single_threaded_else(lines: list[str]) -> list[tuple[int, str]]:
    """Yield (1-based lineno, line) skipping `#ifndef ___SINGLE_THREADED_VMS ... #else ... #endif` fallback."""
    out: list[tuple[int, str]] = []
    st_depth = 0
    in_st = False
    for idx, ln in enumerate(lines, start=1):
        s = ln.strip()
        if re.match(r"#\s*ifndef\s+___SINGLE_THREADED_VMS\b", s):
            st_depth += 1
        elif st_depth > 0 and re.match(r"#\s*else\b", s):
            in_st = True
        elif st_depth > 0 and re.match(r"#\s*endif\b", s):
            in_st = False
            st_depth -= 1
        if not in_st:
            out.append((idx, ln))
    return out


def check_m_law1_typed_device_borrow(root: pathlib.Path) -> list[str]:
    """M-LAW1: Zero raw ___FOREIGN_PTR_FIELD dereferences in lib/_os_io & lib/_os_tty."""
    errors: list[str] = []
    allowed_def = re.compile(r"\b(?:___)?device_borrow_from_foreign\b")
    for path in _iter_inc_c_files(root, ("lib/_os_io", "lib/_os_tty")):
        cleaned = strip_c_comments_preserve_lines(path.read_text(encoding="utf-8", errors="ignore"))
        lines = cleaned.splitlines()
        in_borrow_helper = False
        brace_depth = 0
        for idx, ln in enumerate(lines, start=1):
            if allowed_def.search(ln) and "___P(" in (ln + (lines[idx] if idx < len(lines) else "")):
                in_borrow_helper = True
                brace_depth = 0
            if in_borrow_helper:
                brace_depth += ln.count("{") - ln.count("}")
                if "}" in ln and brace_depth <= 0:
                    in_borrow_helper = False
                continue
            if "___FOREIGN_PTR_FIELD" in ln:
                rel = path.relative_to(root)
                errors.append(
                    f"M-LAW1[raw-foreign-ptr] {rel}:{idx}: raw ___FOREIGN_PTR_FIELD without typed device borrow guard: {ln.strip()}"
                )
    return errors


def check_m_law2_atomic_stage_and_sigchld(root: pathlib.Path) -> list[str]:
    """M-LAW2: Zero plain non-atomic read_stage/write_stage/sigchld_pending accesses."""
    errors: list[str] = []
    pats = [
        (sym, re.compile(rf"(?:->|\.|(?<![A-Za-z0-9_]))\b{re.escape(sym)}\b"))
        for sym in ("read_stage", "write_stage", "sigchld_pending")
    ]
    for path in _iter_inc_c_files(root, ("lib/_os_io", "lib/_os_tty")):
        cleaned = strip_c_comments_preserve_lines(path.read_text(encoding="utf-8", errors="ignore"))
        lines = cleaned.splitlines()
        for idx, ln in _strip_single_threaded_else(lines):
            prev = lines[idx - 2] if idx >= 2 else ""
            if _ATOMIC_LINE_RE.search(ln) or _ATOMIC_LINE_RE.search(prev):
                continue
            for sym, pat in pats:
                if pat.search(ln):
                    rel = path.relative_to(root)
                    errors.append(
                        f"M-LAW2[unpaired-io-atomic] {rel}:{idx}: plain non-atomic `{sym}` access: {ln.strip()}"
                    )
    return errors


def check_m_law3_atomic_condvar_owner(root: pathlib.Path) -> list[str]:
    """M-LAW3: Zero plain ___BTQ_OWNER_FIELD accesses in lib/_os_io/device-select-and-setup.inc."""
    errors: list[str] = []
    target = root / "lib/_os_io/device-select-and-setup.inc"
    if not target.is_file():
        return errors
    cleaned = strip_c_comments_preserve_lines(target.read_text(encoding="utf-8", errors="ignore"))
    lines = cleaned.splitlines()
    for idx, ln in _strip_single_threaded_else(lines):
        prev = lines[idx - 2] if idx >= 2 else ""
        if "___BTQ_OWNER_FIELD" in ln and not (_ATOMIC_LINE_RE.search(ln) or _ATOMIC_LINE_RE.search(prev)):
            errors.append(
                f"M-LAW3[unpaired-btq-owner] lib/_os_io/device-select-and-setup.inc:{idx}: "
                f"plain non-atomic ___BTQ_OWNER_FIELD access races with ##io-condvar?: {ln.strip()}"
            )
    return errors


def check_m_law4_atomic_gcht_flags(root: pathlib.Path) -> list[str]:
    """M-LAW4: Zero plain ___GCHASHTABLE_FLAGS reads in ___gc_hash_table_rehash."""
    errors: list[str] = []
    for rel_path in ("lib/_mem/hash-table-api.inc", "lib/_mem/hash-tables.inc"):
        target = root / rel_path
        if not target.is_file():
            continue
        cleaned = strip_c_comments_preserve_lines(target.read_text(encoding="utf-8", errors="ignore"))
        m = re.search(r"\b___gc_hash_table_rehash\b", cleaned)
        if not m:
            continue
        b_open = cleaned.find("{", m.end())
        if b_open < 0:
            continue
        depth = 0
        end_pos = b_open
        for pos in range(b_open, len(cleaned)):
            if cleaned[pos] == "{":
                depth += 1
            elif cleaned[pos] == "}":
                depth -= 1
                if depth == 0:
                    end_pos = pos
                    break
        fn_start = cleaned.count("\n", 0, b_open) + 1
        fn_lines = cleaned[b_open:end_pos + 1].splitlines()
        for rel_idx, ln in _strip_single_threaded_else(fn_lines):
            prev = fn_lines[rel_idx - 2] if rel_idx >= 2 else ""
            if "___GCHASHTABLE_FLAGS" in ln and not (_ATOMIC_LINE_RE.search(ln) or _ATOMIC_LINE_RE.search(prev)):
                errors.append(
                    f"M-LAW4[unpaired-gcht-flags] {rel_path}:{fn_start + rel_idx - 1}: "
                    f"plain non-atomic ___GCHASHTABLE_FLAGS access in ___gc_hash_table_rehash: {ln.strip()}"
                )
    return errors


def check_modern_c_ast_invariants(root: pathlib.Path) -> list[str]:
    errors: list[str] = []
    errors.extend(check_m_law1_typed_device_borrow(root))
    errors.extend(check_m_law2_atomic_stage_and_sigchld(root))
    errors.extend(check_m_law3_atomic_condvar_owner(root))
    errors.extend(check_m_law4_atomic_gcht_flags(root))
    return errors


def run_self_tests() -> None:
    with tempfile.TemporaryDirectory(prefix="modern-c-ast-selftest-") as td:
        base = pathlib.Path(td)
        (base / "lib/_os_io").mkdir(parents=True)
        (base / "lib/_os_tty").mkdir(parents=True)
        (base / "lib/_mem").mkdir(parents=True)
        (base / "lib/_os_io/device-open-core.inc").write_text(
            "void f(___SCMOBJ dev) { ___device *d = ___CAST(___device*, ___FOREIGN_PTR_FIELD(dev)); }\n",
            encoding="utf-8",
        )
        (base / "lib/_os_io/device-select-and-setup.inc").write_text(
            "void g(___SCMOBJ condvar) { sigchld_pending = 0; ___BTQ_OWNER_FIELD(condvar) |= ___FIX(1); }\n",
            encoding="utf-8",
        )
        (base / "lib/_mem/hash-table-api.inc").write_text(
            "___SCMOBJ ___gc_hash_table_rehash(___SCMOBJ s, ___SCMOBJ d) {\n"
            "  if (body_src[___GCHASHTABLE_FLAGS]) return d;\n  return s;\n}\n",
            encoding="utf-8",
        )
        errs = check_modern_c_ast_invariants(base)
        assert any("M-LAW1" in e for e in errs), f"M-LAW1 self-test failed: {errs}"
        assert any("M-LAW2" in e for e in errs), f"M-LAW2 self-test failed: {errs}"
        assert any("M-LAW3" in e for e in errs), f"M-LAW3 self-test failed: {errs}"
        assert any("M-LAW4" in e for e in errs), f"M-LAW4 self-test failed: {errs}"
        print("PASS [MODERN-AST-SELFTEST]: All 4/4 Route-2 negative mutants caught (M-LAW1..M-LAW4).")


def main() -> int:
    ap = argparse.ArgumentParser(description="Route 2 modern-c whole-codebase AST X-Ray")
    ap.add_argument("--gambit-src", type=pathlib.Path)
    ap.add_argument("--self-test", action="store_true")
    args = ap.parse_args()
    if args.self_test:
        run_self_tests()
    if args.gambit_src:
        errs = check_modern_c_ast_invariants(args.gambit_src.resolve())
        by_law: dict[str, int] = {}
        for e in errs:
            tag = e.split("[")[0]
            by_law[tag] = by_law.get(tag, 0) + 1
        print(f"[MODERN-C-AST-XRAY] Scanned {args.gambit_src.resolve()}: {len(errs)} findings {by_law}")
        for e in errs[:25]:
            print("  -", e)
        if len(errs) > 25:
            print(f"  ... ({len(errs) - 25} more)")
        return 1 if errs else 0
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
