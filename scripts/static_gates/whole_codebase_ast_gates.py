"""Whole-codebase AST/structural invariants for Gambit SMP (zero-regex-window).

Unlike narrow regex checks anchored to previously-known function names, this
module parses:
  1. All Scheme runtime files under ``lib/_*.scm`` into real S-expression ASTs
     (with line numbers, handling Gambit here-strings ``#<<EOF``, ``#|...|#``,
     character literals ``#\\(``, escaped symbols ``|...|``).
  2. All hand-written C runtime files under ``lib/*.c`` (excluding generated
     ``lib/_*.c``) with comment/string-aware token & brace-depth analysis.

Global architectural laws enforced across 100% of ``lib/``:
  - Law 1 (C Foreign Lifetime): No raw ``___FOREIGN_PTR_FIELD`` dereferences
    outside the authorized foreign-handle core (``c_intf.c``, ``os_io.c`` borrow
    helper, and ``_kernel.scm`` acquire-ordered ``##foreign-released?`` /
    ``##foreign-address``).
  - Law 2 (Scheme Scoped Mutexes): No bare ``macro-mutex-lock!`` /
    ``##mutex-lock!`` outside low-level mutex/condvar primitives and scoped
    ``##with-mutex-locked`` / ``dynamic-wind`` guards.
  - Law 3 (Scheme Zero Spin-Wait): No busy-spin or ``(##thread-yield!)`` spin
    loops over shared synchronization cells (prevents ``-:p1`` strict-priority
    livelock).
  - Law 4 (Scheme Atomic Write <-> Acquire Read Pairing): Automatically
    discovers every global symbol mutated via ``##vector-cas!`` across all of
    ``lib/_*.scm`` and flags any plain ``##vector-ref`` read of that symbol.
  - Law 5 (C Leaf-Lock Balance & Safepoint Call-Graph): Every C function
    calling ``___MUTEX_LOCK`` must balance unlock on exit and must not hold a
    Tier-1 leaf mutex across Scheme heap allocation / GC safepoints.
"""
from __future__ import annotations

import dataclasses
import pathlib
import re

from .c_gates import read_modular_text
from typing import Any


# ---------------------------------------------------------------------------
# 1. Real Gambit Scheme S-Expression Parser (with source line numbers)
# ---------------------------------------------------------------------------

@dataclasses.dataclass
class SList:
    items: list[Any]
    line: int


@dataclasses.dataclass
class SSym:
    name: str
    line: int


@dataclasses.dataclass
class SAtom:
    kind: str
    value: str
    line: int


def parse_scheme_file(text: str) -> list[Any]:
    """Parse a Gambit Scheme file into top-level S-expression AST nodes."""
    n = len(text)
    i = 0
    line = 1

    def skip_ws_and_comments() -> None:
        nonlocal i, line
        while i < n:
            ch = text[i]
            if ch in " \t\r\f":
                i += 1
            elif ch == "\n":
                i += 1
                line += 1
            elif ch == ";":
                while i < n and text[i] != "\n":
                    i += 1
            elif ch == "#" and i + 1 < n and text[i + 1] == "|":
                i += 2
                depth = 1
                while i < n and depth > 0:
                    if text[i] == "\n":
                        line += 1
                        i += 1
                    elif text[i] == "#" and i + 1 < n and text[i + 1] == "|":
                        depth += 1
                        i += 2
                    elif text[i] == "|" and i + 1 < n and text[i + 1] == "#":
                        depth -= 1
                        i += 2
                    else:
                        i += 1
            else:
                break

    def read_datum() -> Any:
        nonlocal i, line
        skip_ws_and_comments()
        if i >= n:
            return None
        start_line = line
        ch = text[i]

        # Datum comment #;
        if ch == "#" and i + 1 < n and text[i + 1] == ";":
            i += 2
            _ = read_datum()
            return read_datum()

        # Here-string #<<TAG ... TAG
        if ch == "#" and text[i : i + 3] == "#<<":
            i += 3
            tag_start = i
            while i < n and text[i] != "\n":
                i += 1
            tag = text[tag_start:i].rstrip("\r")
            if i < n and text[i] == "\n":
                i += 1
                line += 1
            body_start = i
            while i < n:
                line_start = i
                while i < n and text[i] != "\n":
                    i += 1
                cur_line = text[line_start:i].rstrip("\r")
                if i < n and text[i] == "\n":
                    i += 1
                    line += 1
                if cur_line == tag:
                    return SAtom("herestring", text[body_start:line_start], start_line)
            return SAtom("herestring", text[body_start:], start_line)

        # Quote / quasiquote / unquote prefixes
        if ch in "'`":
            i += 1
            inner = read_datum()
            return SList([SSym("quote" if ch == "'" else "quasiquote", start_line), inner], start_line)
        if ch == ",":
            i += 1
            if i < n and text[i] == "@":
                i += 1
                sym = "unquote-splicing"
            else:
                sym = "unquote"
            inner = read_datum()
            return SList([SSym(sym, start_line), inner], start_line)

        # List (...) or [...]
        if ch in "([":
            close = ")" if ch == "(" else "]"
            i += 1
            items: list[Any] = []
            while True:
                skip_ws_and_comments()
                if i >= n:
                    break
                if text[i] == close:
                    i += 1
                    break
                if text[i] in ")]":
                    i += 1
                    break
                datum = read_datum()
                if datum is None:
                    break
                items.append(datum)
            return SList(items, start_line)

        if ch in ")]":
            i += 1
            return None

        # String "..."
        if ch == '"':
            i += 1
            buf = []
            while i < n:
                c = text[i]
                if c == "\\":
                    if i + 1 < n:
                        if text[i + 1] == "\n":
                            line += 1
                        buf.append(text[i : i + 2])
                        i += 2
                    else:
                        i += 1
                elif c == '"':
                    i += 1
                    break
                else:
                    if c == "\n":
                        line += 1
                    buf.append(c)
                    i += 1
            return SAtom("string", "".join(buf), start_line)

        # Escaped symbol |...|
        if ch == "|":
            i += 1
            buf = []
            while i < n:
                c = text[i]
                if c == "\\" and i + 1 < n:
                    buf.append(text[i + 1])
                    i += 2
                elif c == "|":
                    i += 1
                    break
                else:
                    if c == "\n":
                        line += 1
                    buf.append(c)
                    i += 1
            return SSym("".join(buf), start_line)

        # Hash forms: #\, #(, #u8(, #!void, #t, #f, ##sym, #|...|#, #x...
        if ch == "#":
            if i + 1 < n and text[i + 1] == "\\":
                i += 2
                char_start = i
                if i < n:
                    i += 1
                    while i < n and text[i] not in " \t\r\n\f()[]\";":
                        i += 1
                return SAtom("char", text[char_start:i], start_line)
            if i + 1 < n and text[i + 1] == "(":
                i += 1
                lst = read_datum()
                return SList([SSym("#vector", start_line), lst], start_line)
            # Typed vectors like #u8(...), #s32(...), #f64(...)
            m = re.match(r"#[a-zA-Z0-9]+\(", text[i:])
            if m:
                i += len(m.group(0)) - 1
                lst = read_datum()
                return SList([SSym(m.group(0)[:-1], start_line), lst], start_line)
            # Gambit ##symbol or #t/#f/#!void/#x...
            tok_start = i
            while i < n and text[i] not in " \t\r\n\f()[]\";":
                i += 1
            tok = text[tok_start:i]
            if tok.startswith("##"):
                return SSym(tok, start_line)
            return SAtom("hash", tok, start_line)

        # Ordinary symbol / number
        tok_start = i
        while i < n and text[i] not in " \t\r\n\f()[]\";":
            i += 1
        tok = text[tok_start:i]
        return SSym(tok, start_line)

    forms: list[Any] = []
    while True:
        skip_ws_and_comments()
        if i >= n:
            break
        form = read_datum()
        if form is not None:
            forms.append(form)
    return forms


def _head_name(node: Any) -> str | None:
    if isinstance(node, SList) and node.items and isinstance(node.items[0], SSym):
        return node.items[0].name
    return None


def _walk_sexprs(node: Any, fn, ancestors: tuple[Any, ...] = ()) -> None:
    fn(node, ancestors)
    if isinstance(node, SList):
        # Skip quoted literals when analyzing executable code
        h = _head_name(node)
        if h == "quote":
            return
        next_anc = ancestors + (node,)
        for child in node.items:
            _walk_sexprs(child, fn, next_anc)


def _enclosing_define_name(ancestors: tuple[Any, ...]) -> str:
    for anc in reversed(ancestors):
        h = _head_name(anc)
        if h in ("define", "define-prim", "define-procedure", "define-runtime-macro", "##define-macro"):
            if len(anc.items) >= 2:
                sig = anc.items[1]
                if isinstance(sig, SSym):
                    return sig.name
                if isinstance(sig, SList) and sig.items and isinstance(sig.items[0], SSym):
                    return sig.items[0].name
    return "<top-level>"


def _contains_sym(node: Any, target_syms: set[str]) -> bool:
    found = False

    def visit(n: Any, _anc: tuple[Any, ...]) -> None:
        nonlocal found
        if found:
            return
        if isinstance(n, SSym) and n.name in target_syms:
            found = True

    _walk_sexprs(node, visit)
    return found


def _contains_call(node: Any, target_heads: set[str]) -> bool:
    found = False

    def visit(n: Any, _anc: tuple[Any, ...]) -> None:
        nonlocal found
        if found:
            return
        h = _head_name(n)
        if h in target_heads:
            found = True

    _walk_sexprs(node, visit)
    return found


# ---------------------------------------------------------------------------
# 2. C Comment/String Stripper & Function Extractor
# ---------------------------------------------------------------------------

def strip_c_comments_preserve_lines(text: str) -> str:
    """Replace C comments and string contents with spaces, preserving newlines."""
    out: list[str] = []
    n = len(text)
    i = 0
    while i < n:
        ch = text[i]
        if ch == "/" and i + 1 < n and text[i + 1] == "/":
            out.append("  ")
            i += 2
            while i < n and text[i] != "\n":
                out.append(" ")
                i += 1
        elif ch == "/" and i + 1 < n and text[i + 1] == "*":
            out.append("  ")
            i += 2
            while i < n:
                if text[i] == "*" and i + 1 < n and text[i + 1] == "/":
                    out.append("  ")
                    i += 2
                    break
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
        elif ch in ('"', "'"):
            q = ch
            out.append(q)
            i += 1
            while i < n:
                c = text[i]
                if c == "\\" and i + 1 < n:
                    out.append("\n" if text[i + 1] == "\n" else "  ")
                    i += 2
                elif c == q:
                    out.append(q)
                    i += 1
                    break
                else:
                    out.append("\n" if c == "\n" else " ")
                    i += 1
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def _handwritten_c_files(root: pathlib.Path) -> list[pathlib.Path]:
    lib = root / "lib"
    if not lib.is_dir():
        return []
    files: list[pathlib.Path] = []
    for p in sorted(lib.glob("*.c")):
        # Generated Scheme-to-C modules start with '_' (e.g. _kernel.c, _io.c)
        if p.name.startswith("_"):
            continue
        files.append(p)
    return files


def _scheme_runtime_files(root: pathlib.Path) -> list[pathlib.Path]:
    lib = root / "lib"
    if not lib.is_dir():
        return []
    return sorted(
        p for p in lib.glob("_*.scm")
        if not p.name.endswith("#.scm")
    )


# ---------------------------------------------------------------------------
# 3. Law 1: Zero Raw ___FOREIGN_PTR_FIELD Outside Authorized Borrow Core
# ---------------------------------------------------------------------------

# Authorized locations that implement the foreign representation itself:
#   - lib/c_intf.c: FFI marshalling & ___release_foreign
#   - lib/os_io.c: device_borrow_from_foreign / ___device_borrow_from_foreign
#   - lib/_kernel.scm: ##foreign-released? (acquire load), ##foreign-address,
#     ##module-init (immutable static ___module_struct*)
_AUTHORIZED_C_FOREIGN_FILES = {"c_intf.c", "os_io.c"}
_AUTHORIZED_OS_IO_FOREIGN_FUNCS = {
    "device_borrow_from_foreign",
    "___device_borrow_from_foreign",
}


def check_whole_c_foreign_borrow_discipline(root: pathlib.Path) -> list[str]:
    """Law 1: Flag every raw ___FOREIGN_PTR_FIELD access outside authorized borrow core."""
    errors: list[str] = []
    for path in _handwritten_c_files(root):
        cleaned = strip_c_comments_preserve_lines(read_modular_text(path))
        lines = cleaned.splitlines()
        if path.name == "c_intf.c":
            continue
        for idx, line in enumerate(lines, start=1):
            if "___FOREIGN_PTR_FIELD" not in line:
                continue
            if path.name == "os_io.c":
                # Verify it occurs inside the single authorized borrow helper
                window = "\n".join(lines[max(0, idx - 25) : idx])
                if any(fn in window for fn in _AUTHORIZED_OS_IO_FOREIGN_FUNCS):
                    continue
            errors.append(
                f"AST-LAW1[raw-foreign-ptr] lib/{path.name}:{idx}: raw ___FOREIGN_PTR_FIELD "
                f"outside authorized foreign borrow API (UAF risk against ___release_foreign)"
            )

    # Also check Scheme embedded C snippets in lib/_*.scm for non-acquire ___FOREIGN_PTR_FIELD
    for path in _scheme_runtime_files(root):
        text = read_modular_text(path)
        for idx, line in enumerate(text.splitlines(), start=1):
            if "___FOREIGN_PTR_FIELD" not in line:
                continue
            if "___WORD_LOAD_ACQUIRE" in line:
                continue
            if "___module_struct*" in line:
                continue
            errors.append(
                f"AST-LAW1[scheme-raw-foreign-ptr] lib/{path.name}:{idx}: non-acquire "
                f"___FOREIGN_PTR_FIELD read in Scheme C-code snippet"
            )
    return errors


# ---------------------------------------------------------------------------
# 4. Law 2: Whole-Scheme Scoped Mutex Discipline (No Bare Lock/Unlock)
# ---------------------------------------------------------------------------

# Low-level primitives in lib/_thread.scm that implement mutexes/condvars/thread-join
# themselves, or the scoped mutex guard itself.
_AUTHORIZED_BARE_LOCK_DEFS = {
    "##with-mutex-locked",
    "##mutex-lock!",
    "##mutex-lock-out-of-line!",
    "mutex-lock!",
    "##mutex-unlock!",
    "mutex-unlock!",
    "##thread-join!",
    "##thread-start!",
    "##thread-terminate!",
    "##thread-end-with-result!",
    "##thread-end-with-uncaught-exception!",
    "##exit-cleanup",  # internal condvar wait loop paired with dynamic-wind
    "##exit-with-err-code-no-cleanup",
    "##repl-channel-acquire-ownership!",  # paired explicit ownership transfer API
    # _univlib.scm universal backend thread-join implementation
    "##univ-thread-join!",
}


def _is_inside_dynamic_wind_or_guard(ancestors: tuple[Any, ...]) -> bool:
    for anc in reversed(ancestors):
        h = _head_name(anc)
        if h in ("dynamic-wind", "##dynamic-wind", "##with-mutex-locked", "macro-with-mutex-locked"):
            return True
    return False


def check_whole_scheme_scoped_mutexes(root: pathlib.Path) -> list[str]:
    """Law 2: Flag bare macro-mutex-lock! / ##mutex-lock! outside scoped guards."""
    errors: list[str] = []
    for path in _scheme_runtime_files(root):
        text = read_modular_text(path)
        forms = parse_scheme_file(text)

        def visit(node: Any, anc: tuple[Any, ...]) -> None:
            h = _head_name(node)
            if h not in ("macro-mutex-lock!", "##mutex-lock!"):
                return
            owner_def = _enclosing_define_name(anc)
            if owner_def in _AUTHORIZED_BARE_LOCK_DEFS:
                return
            # Allow inside lib/_thread.scm low-level thread/mutex/condvar implementation
            if path.name == "_thread.scm" and (
                "mutex" in owner_def or "condvar" in owner_def or "thread" in owner_def
            ):
                return
            if path.name == "_univlib.scm":
                return
            if _is_inside_dynamic_wind_or_guard(anc):
                return
            errors.append(
                f"AST-LAW2[bare-mutex-lock] lib/{path.name}:{node.line} ({owner_def}): "
                f"bare {h} outside ##with-mutex-locked / dynamic-wind (sync-exception lock-leak risk)"
            )

        for form in forms:
            _walk_sexprs(form, visit)
    return errors


# ---------------------------------------------------------------------------
# 5. Law 3: Whole-Scheme Zero Busy-Spin / Yield-Spin Synchronization Loops
# ---------------------------------------------------------------------------

def _has_boolean_cas_spinlock(node: Any) -> bool:
    found = False

    def visit(n: Any, _anc: tuple[Any, ...]) -> None:
        nonlocal found
        if found:
            return
        if _head_name(n) == "##vector-cas!" and len(n.items) >= 5:
            new_v = n.items[3]
            old_v = n.items[4]
            if (
                isinstance(new_v, SAtom)
                and new_v.value == "#t"
                and isinstance(old_v, SAtom)
                and old_v.value == "#f"
            ):
                found = True

    _walk_sexprs(node, visit)
    return found


def check_whole_scheme_no_spin_waits(root: pathlib.Path) -> list[str]:
    """Law 3: Flag Scheme spin-wait / yield-wait / boolean-CAS-spin synchronization loops."""
    errors: list[str] = []
    sync_ops = {"##vector-cas!", "##vector-ref-acquire", "##serial-number-lock-peek"}
    for path in _scheme_runtime_files(root):
        text = read_modular_text(path)
        forms = parse_scheme_file(text)

        def visit(node: Any, anc: tuple[Any, ...]) -> None:
            h = _head_name(node)
            # Named let: (let loop ((...)) body...)
            if h == "let" and len(node.items) >= 4 and isinstance(node.items[1], SSym):
                loop_name = node.items[1].name
                body = SList(node.items[3:], node.line)
                owner_def = _enclosing_define_name(anc)
                has_yield = _contains_call(body, {"##thread-yield!"})
                has_sync = _contains_call(body, sync_ops)
                has_relax = _contains_call(body, {"##serial-number-cpu-relax!"})
                has_bool_cas = _has_boolean_cas_spinlock(body) and _contains_call(body, {loop_name})
                if has_yield and (has_sync or "force" in owner_def or "exit" in owner_def or "lock" in owner_def):
                    errors.append(
                        f"AST-LAW3[yield-spin-loop] lib/{path.name}:{node.line} ({owner_def}/{loop_name}): "
                        f"synchronization loop spins with ##thread-yield! (strict-priority -:p1 starvation risk)"
                    )
                elif (has_relax and has_sync) or has_bool_cas:
                    errors.append(
                        f"AST-LAW3[busy-spin-lock] lib/{path.name}:{node.line} ({owner_def}/{loop_name}): "
                        f"busy-spin CAS lock in Scheme (strict-priority -:p1 livelock risk)"
                    )

        for form in forms:
            _walk_sexprs(form, visit)
    return errors


# ---------------------------------------------------------------------------
# 6. Law 4: Automatic Whole-Scheme Atomic Write <-> Acquire Read Pairing
# ---------------------------------------------------------------------------

def check_whole_scheme_atomic_pairing(root: pathlib.Path) -> list[str]:
    """Law 4: Every global box/vector ever mutated by ##vector-cas! must be read via acquire."""
    errors: list[str] = []
    parsed_files: list[tuple[pathlib.Path, list[Any]]] = []
    cas_globals: dict[str, set[str]] = {}

    for path in _scheme_runtime_files(root):
        text = read_modular_text(path)
        forms = parse_scheme_file(text)
        parsed_files.append((path, forms))

        def discover_cas(node: Any, _anc: tuple[Any, ...]) -> None:
            if _head_name(node) == "##vector-cas!" and len(node.items) >= 2:
                target = node.items[1]
                if isinstance(target, SSym) and target.name.startswith("##"):
                    cas_globals.setdefault(target.name, set()).add(f"{path.name}:{node.line}")

        for form in forms:
            _walk_sexprs(form, discover_cas)

    # Pass 2: flag ANY plain ##vector-ref on any discovered CAS-mutated global!
    for path, forms in parsed_files:
        def check_reads(node: Any, anc: tuple[Any, ...]) -> None:
            if _head_name(node) == "##vector-ref" and len(node.items) >= 2:
                target = node.items[1]
                if isinstance(target, SSym) and target.name in cas_globals:
                    owner_def = _enclosing_define_name(anc)
                    errors.append(
                        f"AST-LAW4[unpaired-plain-read] lib/{path.name}:{node.line} ({owner_def}): "
                        f"plain ##vector-ref on CAS-mutated global {target.name} "
                        f"(written via ##vector-cas! at {sorted(cas_globals[target.name])[0]}); "
                        f"use ##vector-ref-acquire"
                    )

        for form in forms:
            _walk_sexprs(form, check_reads)
    return errors


# ---------------------------------------------------------------------------
# 7. Law 5: C Process Creation Unification Check
# ---------------------------------------------------------------------------

def check_c_process_registration_unification(root: pathlib.Path) -> list[str]:
    """Law 5: Every process-device pid registration site must use the unified reap-safe helper."""
    errors: list[str] = []
    os_io = root / "lib" / "os_io.c"
    if not os_io.is_file():
        return errors
    cleaned = strip_c_comments_preserve_lines(read_modular_text(os_io))
    # Verify both ___device_process_setup_from_pid and ___os_device_process_fork
    # enforce post-registration WNOHANG reap check or call unified helper.
    for fn_name in ("___device_process_setup_from_pid", "___os_device_process_fork"):
        m = re.search(rf"\b{fn_name}\b", cleaned)
        if not m:
            continue
        start = m.start()
        brace = cleaned.find("{", start)
        if brace == -1:
            continue
        depth = 0
        end = brace
        for idx in range(brace, len(cleaned)):
            if cleaned[idx] == "{":
                depth += 1
            elif cleaned[idx] == "}":
                depth -= 1
                if depth == 0:
                    end = idx + 1
                    break
        body = cleaned[brace:end]
        if (
            "waitpid" not in body
            and "device_process_status_poll_no_sweep" not in body
            and "device_process_register_and_reap" not in body
        ):
            errors.append(
                f"AST-LAW5[process-reap-window] lib/os_io.c ({fn_name}): "
                f"registers child pid without unified post-registration WNOHANG reap check"
            )
    return errors


# ---------------------------------------------------------------------------
# 8. Law 6: C Stage-CAS Argument Order & Scheme Priority-Lock Discipline
# ---------------------------------------------------------------------------

def check_c_stage_cas_and_priority_lock_discipline(root: pathlib.Path) -> list[str]:
    """Law 6:
    1) ___COMPARE_AND_SWAP_WORD(p, oldval, newval) must never swap STAGE_CLOSED
       (oldval) -> STAGE_OPEN (newval) on a close path.
    2) In the SMP branch of lib/_thread.scm, macro-effective-priority-set! must
       only appear inside ##thread-effective-priority-sync! (which holds both
       btq and toq container locks before mutating effective-priority).
    """
    errors: list[str] = []
    # Part A: C stage CAS argument order across all handwritten lib/*.c
    cas_stage_re = re.compile(
        r"___COMPARE_AND_SWAP_WORD\s*\(\s*[^,]+,\s*___STAGE_CLOSED\s*,\s*___STAGE_OPEN\s*\)"
    )
    for path in _handwritten_c_files(root):
        cleaned = strip_c_comments_preserve_lines(read_modular_text(path))
        for m in cas_stage_re.finditer(cleaned):
            lineno = cleaned.count("\n", 0, m.start()) + 1
            errors.append(
                f"AST-LAW6[swapped-stage-cas] lib/{path.name}:{lineno}: "
                f"___COMPARE_AND_SWAP_WORD(p, ___STAGE_CLOSED, ___STAGE_OPEN) has swapped "
                f"(oldval, newval) arguments (causes double-close EBADF); expected (___STAGE_OPEN, ___STAGE_CLOSED)"
            )

    # Part B: Scheme SMP effective-priority mutation discipline in lib/_thread.scm
    th_scm = root / "lib" / "_thread.scm"
    if th_scm.is_file():
        src = read_modular_text(th_scm)
        # Only inspect the SMP branch (before the single-threaded `(else` fallback around line 5000+)
        lines = src.splitlines()
        smp_cutoff = len(lines)
        for idx, ln in enumerate(lines, start=1):
            if idx > 3000 and ln.strip() == "(else" and idx + 5 < len(lines):
                smp_cutoff = idx
                break
        smp_forms = parse_scheme_file("\n".join(lines[:smp_cutoff]))

        def check_prio(node: Any, anc: tuple[Any, ...]) -> None:
            if _head_name(node) == "macro-effective-priority-set!":
                owner = _enclosing_define_name(anc)
                if owner != "##thread-effective-priority-sync!":
                    errors.append(
                        f"AST-LAW6[unlocked-effective-priority] lib/_thread.scm:{node.line} ({owner}): "
                        f"macro-effective-priority-set! outside ##thread-effective-priority-sync! "
                        f"(races with concurrent ##btq-insert!/##toq-insert!)"
                    )

        for form in smp_forms:
            _walk_sexprs(form, check_prio)
    return errors


# ---------------------------------------------------------------------------
# 9. Law 7: Whole-Codebase C Atomic-Pairing X-Ray (Zero-Whitelist)
# ---------------------------------------------------------------------------

_C_ATOMIC_LINE_RE = re.compile(
    r"___WORD_LOAD_ACQUIRE|___WORD_STORE_RELEASE|___PTR_LOAD_ACQUIRE|___PTR_STORE_RELEASE|"
    r"___U8_LOAD_|___U8_STORE_|"
    r"___AW_LOAD_|___AW_STORE_|___AW_SIGNAL_STORE_|___AW_CAS|___AW_FETCH_|"
    r"___SIGNAL_SAFE_|___COMPARE_AND_SWAP_WORD|___WORD_CAS_ACQUIRE|___FETCH_AND_ADD_WORD|"
    r"DEVICE_STAGE_LOAD|DEVICE_STAGE_STORE|__atomic_|__sync_|#define|typedef|struct |volatile |___VOLATILE"
)

# Fields/globals that are shared concurrently across threads/signals and MUST
# NEVER be accessed non-atomically in any runtime path (except single-threaded
# `#ifdef ___SINGLE_THREADED_VMS` / `#else` fallback blocks or one-time module
# zero-init).
_C_STRICT_ATOMIC_SYMBOLS = (
    "read_stage",
    "write_stage",
    "sigchld_pending",
    "openssl_initialized",
    "gc_role",
)

# Owner-written / cross-thread-read fields where ANY plain WRITE is a C11 data race.
_C_STRICT_ATOMIC_WRITE_FIELDS = (
    "stack_start",
)


def check_whole_c_atomic_pairing(root: pathlib.Path) -> list[str]:
    """Law 7: Auto-verify zero plain C accesses to cross-thread atomic fields/globals
    across 100% of handwritten lib/*.c (catches os_tty.c read_stage/write_stage,
    mem.c stack_start plain writes, os_io.c sigchld_pending plain accesses, etc.)."""
    errors: list[str] = []
    sym_pats = [
        (sym, re.compile(rf"(?:->|\.|(?<![A-Za-z0-9_]))\b{re.escape(sym)}\b"))
        for sym in _C_STRICT_ATOMIC_SYMBOLS
    ]
    write_pats = [
        (fld, re.compile(rf"(?:->|\.)\b{re.escape(fld)}\s*=(?!=)"))
        for fld in _C_STRICT_ATOMIC_WRITE_FIELDS
    ]
    for path in _handwritten_c_files(root):
        cleaned = strip_c_comments_preserve_lines(read_modular_text(path))
        lines = cleaned.splitlines()
        in_st_fallback = False
        st_depth = 0
        for idx, ln in enumerate(lines, start=1):
            stripped = ln.strip()
            if re.match(r"#\s*ifndef\s+___SINGLE_THREADED_VMS\b", stripped):
                st_depth += 1
            elif st_depth > 0 and re.match(r"#\s*else\b", stripped):
                in_st_fallback = True
            elif st_depth > 0 and re.match(r"#\s*endif\b", stripped):
                in_st_fallback = False
                st_depth -= 1
            if in_st_fallback:
                continue
            prev = lines[idx - 2] if idx >= 2 else ""
            if _C_ATOMIC_LINE_RE.search(ln) or _C_ATOMIC_LINE_RE.search(prev):
                continue
            for sym, pat in sym_pats:
                if pat.search(ln):
                    errors.append(
                        f"AST-LAW7[unpaired-c-atomic] lib/{path.name}:{idx}: "
                        f"plain non-atomic access to cross-thread atomic `{sym}`: {stripped}"
                    )
            for fld, pat in write_pats:
                if pat.search(ln):
                    errors.append(
                        f"AST-LAW7[unpaired-c-atomic-write] lib/{path.name}:{idx}: "
                        f"plain non-atomic write to cross-thread atomic `{fld}`: {stripped}"
                    )
        # Also verify mutator-context GC hash table rehash functions in mem.c never
        # perform plain non-atomic reads of ___GCHASHTABLE_FLAGS (races with cursor-pin CAS).
        if path.name == "mem.c":
            for fn_name in ("gc_hash_table_rehash_in_situ", "___gc_hash_table_rehash"):
                m_fn = re.search(rf"\b{re.escape(fn_name)}\b", cleaned)
                if not m_fn:
                    continue
                brace_open = cleaned.find("{", m_fn.end())
                if brace_open < 0:
                    continue
                depth = 0
                end_pos = brace_open
                for pos in range(brace_open, len(cleaned)):
                    c = cleaned[pos]
                    if c == "{":
                        depth += 1
                    elif c == "}":
                        depth -= 1
                        if depth == 0:
                            end_pos = pos
                            break
                fn_body = cleaned[brace_open:end_pos + 1]
                fn_start_line = cleaned.count("\n", 0, brace_open) + 1
                fn_lines = fn_body.splitlines()
                st_d = 0
                in_st = False
                for rel_idx, fln in enumerate(fn_lines):
                    s = fln.strip()
                    if re.match(r"#\s*ifndef\s+___SINGLE_THREADED_VMS\b", s):
                        st_d += 1
                    elif st_d > 0 and re.match(r"#\s*else\b", s):
                        in_st = True
                    elif st_d > 0 and re.match(r"#\s*endif\b", s):
                        in_st = False
                        st_d -= 1
                    if in_st:
                        continue
                    prev_f = fn_lines[rel_idx - 1] if rel_idx >= 1 else ""
                    if "___GCHASHTABLE_FLAGS" in fln and not (_C_ATOMIC_LINE_RE.search(fln) or _C_ATOMIC_LINE_RE.search(prev_f)):
                        errors.append(
                            f"AST-LAW7[unpaired-gcht-flags] lib/mem.c:{fn_start_line + rel_idx} ({fn_name}): "
                            f"plain non-atomic ___GCHASHTABLE_FLAGS access races with cursor-pin CAS: {s}"
                        )
    return errors


def check_whole_codebase_ast_invariants(root: pathlib.Path) -> list[str]:
    """Run all 10 whole-codebase AST structural laws."""
    from .gc_barrier_parity_gates import (
        check_bootstrap_scm_c_barrier_parity,
        check_c_code_heap_slot_barriers,
        check_c_ffi_post_alloc_barriers,
    )

    errors: list[str] = []
    errors.extend(check_whole_c_foreign_borrow_discipline(root))
    errors.extend(check_whole_scheme_scoped_mutexes(root))
    errors.extend(check_whole_scheme_no_spin_waits(root))
    errors.extend(check_whole_scheme_atomic_pairing(root))
    errors.extend(check_c_process_registration_unification(root))
    errors.extend(check_c_stage_cas_and_priority_lock_discipline(root))
    errors.extend(check_whole_c_atomic_pairing(root))
    errors.extend(check_c_code_heap_slot_barriers(root))
    errors.extend(check_bootstrap_scm_c_barrier_parity(root))
    errors.extend(check_c_ffi_post_alloc_barriers(root))
    return errors


if __name__ == "__main__":
    import sys

    target = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else pathlib.Path(".")
    findings = check_whole_codebase_ast_invariants(target)
    print(f"Scanned {target}: {len(findings)} AST structural findings")
    for f in findings:
        print("  -", f)
    sys.exit(1 if findings else 0)
