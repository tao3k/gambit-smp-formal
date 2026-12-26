"""AST Laws 8 & 9: Inline ##c-code heap-slot write barriers & bootstrap .scm/.c parity.

Closes two structural blindspots across `lib/**/*.scm` and `lib/_*.c`:
  - Law 8 (`AST-LAW8[c-code-slot-barrier]`): Every `(##c-code ...)` / `(c-lambda ...)`
    block under `lib/**/*.scm` (including `lib/gambit/*/*.scm` and `lib/_*#.scm`) that:
      (a) mutates a pointer-bearing heap slot via `___COMPARE_AND_SWAP_WORD` MUST route
          through `___gc_slot_cas_barrier`, call `___GC_WRITE_BARRIER`, or prove
          fixnum-only domain via `___FIXNUMP`;
      (b) bulk-copies pointer-bearing heap slots (`___VECTORELEM` or
          `___FIELD(BOXVALUES|VECTOR|STRUCTURE, ...)`) into `dst` via `memmove` MUST
          invoke `___GC_WRITE_BARRIER_RANGE`.
  - Law 9 (`AST-LAW9[bootstrap-barrier-parity]`): For every paired top-level
    `lib/_<mod>.scm` and `lib/_<mod>.c`, the set of explicit inline C barrier hooks
    (`___GC_WRITE_BARRIER_RANGE`, `___gc_slot_cas_barrier`,
    `___GC_SATB_STACK_BREAK_BARRIER`, `___zero_gc_region_trap`) in `<mod>`'s expanded
    Scheme sources (including `(##include "~~lib/...")` and `_<mod>#.scm`) MUST equal
    the set present in `lib/_<mod>.c`.
"""
from __future__ import annotations

import pathlib
import re
from typing import Any

from .c_gates import strip_c_comments
from .whole_codebase_ast_gates import SAtom, SList, SSym, parse_scheme_file

_PTR_HEAP_SLOT_RE = re.compile(
    r"___SYMKEY_NAME_FIELD\s*\(|"
    r"___VECTORELEM\s*\(|"
    r"___WILL_(?:TESTATOR|ACTION)_FIELD\s*\(|"
    r"___(?:CAR|CDR)_FIELD\s*\(|"
    r"___FIELD\s*\(\s*(?:VECTOR|STRUCTURE|BOXVALUES|PAIR|PROMISE|CONTINUATION|SYMBOL|KEYWORD)\b"
)

_DST_PTR_HEAP_SLOT_RE = re.compile(
    r"\bdst\s*=\s*[^;]*(?:___VECTORELEM\s*\(|___FIELD\s*\(\s*(?:BOXVALUES|VECTOR|STRUCTURE)\b)"
)

_CAS_BARRIER_OK_RE = re.compile(
    r"\b(?:___gc_slot_cas_barrier|___GC_WRITE_BARRIER|___FIXNUMP)\b"
)

_PARITY_TOKENS = (
    "___GC_MOVE_SLOTS",
    "___GC_WRITE_BARRIER_RANGE",
    "___gc_slot_cas_barrier",
    "___GC_SATB_STACK_BREAK_BARRIER",
    "___zero_gc_region_trap",
)

_PARITY_TOKEN_RE = re.compile(r"\b(?:" + "|".join(_PARITY_TOKENS) + r")\b")
_INC_ANY_RE = re.compile(r'^[ \t]*\(##include\s+"([^"]+)"\)\s*$')


def _collect_string_atoms(node: Any, out: list[SAtom]) -> None:
    if isinstance(node, SAtom) and node.kind in ("string", "herestring"):
        out.append(node)
    elif isinstance(node, SList):
        for child in node.items:
            _collect_string_atoms(child, out)


def _walk_c_code_forms(node: Any, rel_path: str, errors: list[str]) -> None:
    if not isinstance(node, SList) or not node.items:
        return
    head = node.items[0]
    if isinstance(head, SSym) and head.name in ("##c-code", "c-code", "c-lambda"):
        atoms: list[SAtom] = []
        for arg in node.items[1:]:
            _collect_string_atoms(arg, atoms)
        cleaned_chunks = [(a.line, strip_c_comments(a.value)) for a in atoms]
        combined = "\n".join(chunk for _, chunk in cleaned_chunks)

        # (a) Heap-slot CAS write-barrier check
        for ln, chunk in cleaned_chunks:
            if "___COMPARE_AND_SWAP_WORD" in chunk and _PTR_HEAP_SLOT_RE.search(chunk):
                if not _CAS_BARRIER_OK_RE.search(chunk):
                    errors.append(
                        f"AST-LAW8[unbarriered-slot-cas] {rel_path}:{ln}: "
                        f"raw ___COMPARE_AND_SWAP_WORD on pointer-bearing heap slot lacks "
                        f"___gc_slot_cas_barrier / ___GC_WRITE_BARRIER"
                    )

        # (b) Pointer-slot raw memmove/memcpy prohibition: bulk pointer-slot copies
        #     MUST use C11 atomic release-aware ___GC_MOVE_SLOTS, never raw memmove/memcpy
        #     (which races with concurrent SATB major_scan_slot ___WORD_LOAD_ACQUIRE).
        if "memmove" in combined or "memcpy" in combined or _DST_PTR_HEAP_SLOT_RE.search(combined):
            for ln, chunk in cleaned_chunks:
                if _DST_PTR_HEAP_SLOT_RE.search(chunk):
                    has_raw_copy = ("memmove" in chunk) or ("memcpy" in chunk)
                    has_move_slots = "___GC_MOVE_SLOTS" in chunk
                    if has_raw_copy or (("memmove" in combined or "memcpy" in combined) and not has_move_slots):
                        errors.append(
                            f"AST-LAW8[nonatomic-slot-memmove] {rel_path}:{ln}: "
                            f"pointer-slot dst in raw memmove/memcpy ##c-code races with concurrent "
                            f"SATB major_scan_slot; use ___GC_MOVE_SLOTS"
                        )
        return

    for child in node.items:
        _walk_c_code_forms(child, rel_path, errors)


def check_c_code_heap_slot_barriers(root: pathlib.Path) -> list[str]:
    """Law 8: Verify all inline ##c-code heap-slot CAS and memmove mutations carry GC barriers."""
    errors: list[str] = []
    lib_dir = root / "lib"
    if not lib_dir.is_dir():
        return errors

    for scm_path in sorted(lib_dir.rglob("*.scm")):
        if "test" in scm_path.parts:
            continue
        rel = scm_path.relative_to(root).as_posix()
        text = scm_path.read_text(encoding="utf-8", errors="replace")
        if "___COMPARE_AND_SWAP_WORD" not in text and "memmove" not in text and "memcpy" not in text:
            continue
        for top in parse_scheme_file(text):
            _walk_c_code_forms(top, rel, errors)
    return errors


def _expand_module_scm_tree(
    scm_path: pathlib.Path, lib_dir: pathlib.Path, seen: set[pathlib.Path]
) -> str:
    rp = scm_path.resolve()
    if rp in seen or not scm_path.is_file():
        return ""
    seen.add(rp)
    raw = scm_path.read_text(encoding="utf-8", errors="replace")
    parts: list[str] = [raw]
    for line in raw.splitlines():
        m = _INC_ANY_RE.match(line)
        if not m:
            continue
        target = m.group(1)
        if target.startswith("~~lib/"):
            inc = lib_dir / target[len("~~lib/") :]
        else:
            inc = scm_path.parent / target
        if inc.is_file():
            parts.append(_expand_module_scm_tree(inc, lib_dir, seen))
    return "\n".join(parts)


def _extract_scm_c_literal_tokens(scm_text: str) -> set[str]:
    atoms: list[SAtom] = []
    for top in parse_scheme_file(scm_text):
        _collect_string_atoms(top, atoms)
    found: set[str] = set()
    for a in atoms:
        found.update(_PARITY_TOKEN_RE.findall(strip_c_comments(a.value)))
    return found


def check_bootstrap_scm_c_barrier_parity(root: pathlib.Path) -> list[str]:
    """Law 9: Verify zero GC/Zero-GC barrier drift between lib/_*.scm trees and lib/_*.c."""
    errors: list[str] = []
    lib_dir = root / "lib"
    if not lib_dir.is_dir():
        return errors

    for scm_path in sorted(lib_dir.glob("_*.scm")):
        if scm_path.name.endswith("#.scm"):
            continue
        stem = scm_path.stem  # e.g. "_std"
        c_path = lib_dir / f"{stem}.c"
        if not c_path.is_file():
            continue
        seen: set[pathlib.Path] = set()
        expanded = _expand_module_scm_tree(scm_path, lib_dir, seen)
        hdr_scm = lib_dir / f"{stem}#.scm"
        if hdr_scm.is_file():
            expanded += "\n" + _expand_module_scm_tree(hdr_scm, lib_dir, seen)

        scm_tokens = _extract_scm_c_literal_tokens(expanded)
        c_text = strip_c_comments(c_path.read_text(encoding="utf-8", errors="replace"))
        c_tokens = set(_PARITY_TOKEN_RE.findall(c_text))

        missing_in_c = sorted(scm_tokens - c_tokens)
        missing_in_scm = sorted(c_tokens - scm_tokens)
        if missing_in_c:
            errors.append(
                f"AST-LAW9[bootstrap-barrier-parity] lib/{c_path.name}: "
                f"missing barriers present in lib/{scm_path.name} tree: {missing_in_c}"
            )
        if missing_in_scm:
            errors.append(
                f"AST-LAW9[bootstrap-barrier-parity] lib/{scm_path.name}: "
                f"missing barriers hand-edited into lib/{c_path.name}: {missing_in_scm}"
            )
    return errors
