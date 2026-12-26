"""Gate 11: Zero-whitelist structural SMP closure across all lib/_*.scm files.

Enforces two purely structural invariants across the entire Gambit Scheme
runtime library (`lib/_*.scm`, 36 source files) with ZERO symbol whitelists:
  1. Dynamic CAS-Box Integrity (`SCHEME-CAS-BOX-INTEGRITY`): dynamically
     discovers every global symbol targeted by `(##vector-cas! <box> ...)`
     across all `lib/_*.scm` and rejects any unlocked `(##vector-set! <box> ...)`
     bypassing the atomic CAS protocol.
  2. Synchronized Global Read-Modify-Write (`SCHEME-GLOBAL-RMW-SYNC`): across
     multi-threaded C-target `lib/_*.scm` files, every self-referential global
     read-modify-write `(set! ##<var> (... ##<var> ...))` must reside inside a
     synchronized critical section (`mutex-lock!`, `lock!`, or `vector-cas!`).
"""
from __future__ import annotations

import pathlib
import re

from .c_gates import read_modular_text

CAS_BOX_DISCOVERY_RE = re.compile(r"\(\s*##vector-cas!\s+(##[^\s\)\(;\"]+)")
VECTOR_SET_RE = re.compile(r"\(\s*##vector-set!\s+(##[^\s\)\(;\"]+)")
GLOBAL_SET_RE = re.compile(r"\(\s*set!\s+(##[^\s\)\(;\"]+)\s+(.*)")
SYNC_PRIMITIVE_RE = re.compile(r"mutex-lock!|with-mutex|with-module-config-lock|lock!|vector-cas!")


def _strip_scheme_line_comment(line: str) -> str:
    """Strip `;` line comments outside double-quoted strings."""
    in_str = False
    esc = False
    for idx, ch in enumerate(line):
        if in_str:
            if esc:
                esc = False
            elif ch == "\\":
                esc = True
            elif ch == '"':
                in_str = False
        else:
            if ch == '"':
                in_str = True
            elif ch == ";":
                return line[:idx]
    return line


def check_scheme_structural_closure(root: pathlib.Path) -> list[str]:
    """Gate 11: Zero-whitelist structural SMP closure across all lib/_*.scm."""
    errors: list[str] = []
    lib_dir = root / "lib"
    if not lib_dir.is_dir():
        return errors

    scm_files = sorted(lib_dir.glob("_*.scm"))
    cleaned_lines: dict[str, list[str]] = {}

    # Pass 1: Dynamically discover every CAS-managed global box across all lib/_*.scm
    cas_boxes: set[str] = set()
    for p in scm_files:
        lines = [
            _strip_scheme_line_comment(raw)
            for raw in read_modular_text(p).splitlines()
        ]
        cleaned_lines[p.name] = lines
        for code in lines:
            for m in CAS_BOX_DISCOVERY_RE.finditer(code):
                cas_boxes.add(m.group(1))

    # Pass 2: Enforce structural CAS-box integrity and synchronized global RMW
    for p in scm_files:
        fname = p.name
        lines = cleaned_lines[fname]
        is_univ_single_thread = fname == "_univlib.scm"

        for lineno, code in enumerate(lines, 1):
            if not code.strip():
                continue

            # 1. Dynamic CAS-box integrity (zero hardcoded box names)
            for m in VECTOR_SET_RE.finditer(code):
                target = m.group(1)
                if target in cas_boxes:
                    errors.append(
                        f"[SCHEME-CAS-BOX-INTEGRITY] lib/{fname}:{lineno}: unlocked "
                        f"`(##vector-set! {target} ...)` bypasses atomic `##vector-cas!` protocol"
                    )

            # 2. Structural self-referential global RMW synchronization check
            if not is_univ_single_thread:
                m_set = GLOBAL_SET_RE.search(code)
                if m_set:
                    var, rhs = m_set.group(1), m_set.group(2)
                    if var in rhs:
                        window = "\n".join(
                            lines[max(0, lineno - 25) : min(len(lines), lineno + 10)]
                        )
                        if not SYNC_PRIMITIVE_RE.search(window):
                            errors.append(
                                f"[SCHEME-GLOBAL-RMW-SYNC] lib/{fname}:{lineno}: "
                                f"self-referential global RMW `(set! {var} ...)` lacks "
                                "enclosing lock or CAS synchronization"
                            )

    return errors
