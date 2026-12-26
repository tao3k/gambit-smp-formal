"""Gate 10: Zero-whitelist structural SMP closure across all hand-written lib/*.c.

Enforces 4 purely structural runtime-architecture invariants across every
hand-written C file in `lib/*.c` (excluding generated `lib/_*.c`) with ZERO
hardcoded variable-name or filename whitelists:
  1. Owner Isolation (`WHOLE-SURFACE-STATIC-BUF`): zero function-local
     non-const uninitialized `static` / `___HIDDEN` array buffers (cross-thread
     scratch-buffer aliasing).
  2. Synchronized Non-Reentrant Libc (`WHOLE-SURFACE-LIBC`): every call to a
     non-reentrant static-buffer or environment libc routine in SMP paths must
     be structurally enclosed in a lock critical section (`___MUTEX_LOCK` /
     `os_db_lock` / `lock(`) or a reentrant fallback (`_r`/`_s` `#else` branch).
  3. Post-Fork Context Boundary (`WHOLE-SURFACE-FORK`): every `fork()` site
     uses lock-free child reset (`___reset_all_interrupt_handling_after_fork` or
     `_exit`) with zero lock-acquiring interrupt cleanup.
  4. Atomic Ownership & Refcount (`WHOLE-SURFACE-ATOMIC`): zero non-atomic
     `___FOREIGN_PTR`/`___FOREIGN_RELEASE_FN` or `h->refcount`/`self->refcount`
     mutations outside `___SINGLE_THREADED_VMS`.
"""
from __future__ import annotations

import pathlib
import re

from .c_gates import read_modular_text

NON_REENTRANT_LIBC_RE = re.compile(
    r"\b(strerror|strtok|asctime|ctime|gmtime|localtime|rand|srand|tmpnam|"
    r"gethostbyname|gethostbyaddr|getservbyname|getservbyport|getprotobyname|getprotobynumber|"
    r"getpwnam|getpwuid|getgrnam|getgrgid|getenv|setenv|unsetenv|putenv)\s*\("
)

STRUCTURAL_LOCK_OR_FALLBACK_RE = re.compile(
    r"\b(___MUTEX_LOCK|os_db_lock|strerror_r|strerror_s)\b|\block\s*\(|^\s*#\s*else\b",
    re.MULTILINE,
)

STATIC_DECL_RE = re.compile(r"^\s*(?:static|___HIDDEN)\b")
FORK_CALL_RE = re.compile(r"\bfork\s*\(")
FOREIGN_ASSIGN_RE = re.compile(r"___FOREIGN_(?:PTR|RELEASE_FN)\s*\([^)]*\)\s*=")
UNSAFE_RC_RE = re.compile(r"(?:(?:--|\+\+)\s*(?:h|self)->refcount|(?:h|self)->refcount\s*(?:\+\+|--))")
BLOCK_COMMENT_RE = re.compile(r"/\*.*?\*/", re.DOTALL)
FORK_BAD_CHILD_RE = re.compile(
    r"\b(___disable_heartbeat_interrupts|___disable_all_interrupts|___cleanup_all_interrupt_handling|___MUTEX_LOCK)\b"
)


def _handwritten_c_files(root: pathlib.Path) -> list[pathlib.Path]:
    lib_dir = root / "lib"
    if not lib_dir.is_dir():
        return []
    return sorted(p for p in lib_dir.glob("*.c") if not p.name.startswith("_"))


def _strip_block_comments_preserve_lines(text: str) -> str:
    return BLOCK_COMMENT_RE.sub(lambda m: "\n" * m.group(0).count("\n"), text)


def _strip_line_comment(line: str) -> str:
    s = line.strip()
    if s.startswith("//"):
        return ""
    if "//" in s:
        s = s.split("//", 1)[0]
    return s


def check_whole_surface_closure(root: pathlib.Path) -> list[str]:
    errors: list[str] = []

    for c_path in _handwritten_c_files(root):
        fname = c_path.name
        text = _strip_block_comments_preserve_lines(
            read_modular_text(c_path)
        )
        lines = text.splitlines()

        single_threaded_depth = 0
        branch_stack: list[str] = []
        brace_depth = 0

        for idx, raw in enumerate(lines, 1):
            stripped = raw.strip()
            if stripped.startswith("#ifdef ___SINGLE_THREADED_VMS") or stripped.startswith(
                "#if defined(___SINGLE_THREADED_VMS)"
            ):
                branch_stack.append("ST")
                single_threaded_depth += 1
                continue
            if stripped.startswith("#ifndef ___SINGLE_THREADED_VMS"):
                branch_stack.append("MT")
                continue
            if stripped.startswith("#if"):
                branch_stack.append("OTHER")
                continue
            if stripped.startswith("#elif") and branch_stack:
                top = branch_stack[-1]
                if top == "ST":
                    single_threaded_depth -= 1
                if "defined(___SINGLE_THREADED_VMS)" in stripped:
                    branch_stack[-1] = "ST"
                    single_threaded_depth += 1
                else:
                    branch_stack[-1] = "OTHER"
                continue
            if stripped.startswith("#else") and branch_stack:
                top = branch_stack[-1]
                if top == "ST":
                    branch_stack[-1] = "MT"
                    single_threaded_depth -= 1
                elif top == "MT":
                    branch_stack[-1] = "ST"
                    single_threaded_depth += 1
                continue
            if stripped.startswith("#endif") and branch_stack:
                top = branch_stack.pop()
                if top == "ST":
                    single_threaded_depth -= 1
                continue

            code = _strip_line_comment(raw)
            if not code:
                continue

            # 1. Structural function-local non-const uninitialized static buffer check
            if (
                brace_depth > 0
                and STATIC_DECL_RE.match(code)
                and "const " not in code
                and "___CONST " not in code
                and "=" not in code
                and "[" in code
            ):
                errors.append(
                    f"WHOLE-SURFACE-STATIC-BUF: {fname}:{idx} declares function-local mutable static buffer '{code.strip()}'"
                )

            # 2. Structural synchronized non-reentrant libc check (SMP paths)
            if single_threaded_depth == 0:
                for m in NON_REENTRANT_LIBC_RE.finditer(code):
                    fn = m.group(1)
                    win = "\n".join(lines[max(0, idx - 45) : idx])
                    if not STRUCTURAL_LOCK_OR_FALLBACK_RE.search(win):
                        errors.append(
                            f"WHOLE-SURFACE-LIBC: {fname}:{idx} calls non-reentrant '{fn}()' without enclosing lock or reentrant fallback"
                        )

            # 3. Structural fork() post-fork child boundary check
            if FORK_CALL_RE.search(code):
                window = "\n".join(lines[idx : min(len(lines), idx + 35)])
                has_safe_reset = (
                    "___reset_all_interrupt_handling_after_fork" in window
                    or "_exit" in window
                )
                if not has_safe_reset or FORK_BAD_CHILD_RE.search(window):
                    errors.append(
                        f"WHOLE-SURFACE-FORK: {fname}:{idx} fork() child branch lacks lock-free reset or calls lock-acquiring interrupt cleanup"
                    )

            # 4. Structural atomic foreign-field & runtime refcount check (SMP paths)
            if single_threaded_depth == 0:
                if FOREIGN_ASSIGN_RE.search(code):
                    errors.append(
                        f"WHOLE-SURFACE-ATOMIC: {fname}:{idx} mutates ___FOREIGN_PTR/RELEASE_FN non-atomically in SMP path"
                    )
                if UNSAFE_RC_RE.search(code):
                    errors.append(
                        f"WHOLE-SURFACE-ATOMIC: {fname}:{idx} mutates h->refcount/self->refcount non-atomically in SMP path"
                    )

            brace_depth = max(0, brace_depth + code.count("{") - code.count("}"))

    return errors
