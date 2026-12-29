"""C-level mechanical SMP static invariant gates (Gates 2, 3, 4)."""
from __future__ import annotations

import pathlib
import re

_C_MOD_INC_RE = re.compile(r'^[ \t]*#include\s+"(_[^"]+)"\s*$')
_SCM_MOD_INC_RE = re.compile(r'^[ \t]*\(##include\s+"(_[^"]+)"\)\s*$')


def read_modular_text(path: pathlib.Path, _seen: set[pathlib.Path] | None = None) -> str:
    """Read a Gambit C/Scheme source file, expanding local modular underscore includes."""
    seen = set() if _seen is None else _seen
    rp = path.resolve()
    if rp in seen:
        return ""
    seen.add(rp)
    raw = path.read_text(encoding="utf-8", errors="replace")
    is_scm = path.suffix == ".scm"
    rx = _SCM_MOD_INC_RE if is_scm else _C_MOD_INC_RE
    out: list[str] = []
    for line in raw.splitlines(keepends=True):
        m = rx.match(line)
        if m:
            if m.group(1).startswith("_mem_legacy/") or m.group(1) == "_gambit/memory_state_legacy.h.in":
                continue
            inc_path = path.parent / m.group(1)
            if inc_path.is_file():
                out.append(read_modular_text(inc_path, seen))
                if out[-1] and not out[-1].endswith("\n"):
                    out.append("\n")
                continue
        out.append(line)
    return "".join(out)


def strip_c_comments(text: str) -> str:
    text = re.sub(r"/\*.*?\*/", " ", text, flags=re.DOTALL)
    text = re.sub(r"//[^\n]*", " ", text)
    return text


def extract_c_function_body(source: str, func_name: str) -> str:
    pat = re.compile(
        rf"^[ \t]*(?:___HIDDEN\s+|___EXP_FUNC\([^)]+\)\s+|static\s+|extern\s+|void\s+|int\s+|___SCMOBJ\s+|___BOOL\s+|___WORD\s+)*"
        rf"(?:___EXP_FUNC\([^)]+,\s*{re.escape(func_name)}\s*\)|\b{re.escape(func_name)}\b)\s*(?:\n|\s)*___P\s*\(",
        re.MULTILINE,
    )
    brace_start = -1
    for m in pat.finditer(source):
        # Skip forward prototypes like `void fn ___P((...), ());` where `();` precedes `{`.
        p_open = source.find("(", m.end() - 1)
        p_depth = 0
        p_end = p_open
        while p_end < len(source):
            if source[p_end] == "(":
                p_depth += 1
            elif source[p_end] == ")":
                p_depth -= 1
                if p_depth == 0:
                    p_end += 1
                    break
            p_end += 1
        tail = source[p_end : p_end + 40].lstrip()
        if tail.startswith(";"):
            continue
        brace_start = source.find("{", p_end)
        if brace_start >= 0:
            break
    if brace_start < 0:
        # Fallback for plain ANSI/K&R header without ___P
        pat2 = re.compile(rf"\b{re.escape(func_name)}\b[^{{;]*\{{", re.MULTILINE)
        m2 = pat2.search(source)
        if not m2:
            raise ValueError(f"Could not locate C function {func_name}")
        brace_start = source.find("{", m2.start())
    if brace_start < 0:
        raise ValueError(f"Missing '{{' for {func_name}")
    depth = 0
    i = brace_start
    n = len(source)
    while i < n:
        ch = source[i]
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth == 0:
                return source[brace_start : i + 1]
        i += 1
    raise ValueError(f"Unbalanced braces in {func_name}")


def strip_scm_comments_and_strings(text: str) -> str:
    out: list[str] = []
    i = 0
    n = len(text)
    in_str = False
    while i < n:
        ch = text[i]
        if in_str:
            if ch == "\\" and i + 1 < n:
                out.append("  ")
                i += 2
                continue
            if ch == '"':
                in_str = False
            out.append("\n" if ch == "\n" else " ")
            i += 1
            continue
        # Scheme character literal #\( #\) #\" #\; etc.
        if ch == "#" and i + 2 < n and text[i + 1] == "\\":
            out.append("   ")
            i += 3
            continue
        # Scheme vertical-bar symbol |...|
        if ch == "|":
            end = text.find("|", i + 1)
            if end < 0:
                break
            seg = text[i : end + 1]
            out.append("".join("\n" if c == "\n" else " " for c in seg))
            i = end + 1
            continue
        # Gambit heredoc #<<tag ... tag
        if ch == "#" and text[i : i + 3] == "#<<":
            nl = text.find("\n", i)
            if nl < 0:
                break
            tag = text[i + 3 : nl].strip()
            out.append(" " * (nl - i) + "\n")
            end = text.find(f"\n{tag}", nl)
            if end < 0:
                break
            heredoc = text[nl + 1 : end + 1 + len(tag)]
            out.append("".join("\n" if c == "\n" else " " for c in heredoc))
            i = end + 1 + len(tag)
            continue
        if ch == ";":
            nl = text.find("\n", i)
            if nl < 0:
                break
            out.append(" " * (nl - i))
            i = nl
            continue
        if ch == '"':
            in_str = True
            out.append(" ")
            i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)



def check_signal_handler_async_safety(root: pathlib.Path) -> list[str]:
    """Gate 2: Signal-reachable C routines must never invoke mutex/emulated-sync or waitpid(-1)."""
    errors: list[str] = []

    os_io = root / "lib" / "os_io.c"
    if not os_io.is_file():
        return [f"Missing file: {os_io}"]
    body_sigchld = strip_c_comments(
        extract_c_function_body(read_modular_text(os_io), "sigchld_signal_handler")
    )
    forbidden_sigchld = [
        (r"\b(?:___waitpid_no_EINTR|waitpid)\s*\(\s*-1\b", "waitpid(-1) steals unregistered children across SMP cores"),
        (r"\b___COMPARE_AND_SWAP_WORD\b", "___COMPARE_AND_SWAP_WORD acquires hashed pthread mutex under ___USE_emulated_sync"),
        (r"\b___MUTEX_LOCK\b", "___MUTEX_LOCK is not async-signal-safe"),
        (r"\bdevice_group_lock\b", "device_group_lock is not async-signal-safe"),
        (r"\b___SHARED_MEMORY_BARRIER\b", "___SHARED_MEMORY_BARRIER acquires mutex under ___USE_emulated_sync"),
    ]
    for rx, reason in forbidden_sigchld:
        if re.search(rx, body_sigchld):
            errors.append(f"[SIGNAL-SAFE] sigchld_signal_handler violates async-signal safety: {reason}")

    setup_c = root / "lib" / "setup.c"
    if not setup_c.is_file():
        return errors + [f"Missing file: {setup_c}"]
    setup_txt = read_modular_text(setup_c)
    try:
        body_sig_raise = strip_c_comments(
            extract_c_function_body(setup_txt, "___raise_interrupt_from_signal_pstate")
        )
    except ValueError:
        errors.append(
            "[SIGNAL-SAFE] lib/setup.c missing dedicated async-signal-safe ___raise_interrupt_from_signal_pstate"
        )
    else:
        forbidden_raise = [
            (r"\b___SHARED_MEMORY_BARRIER\b", "must use ___SIGNAL_SAFE_MEMORY_BARRIER"),
            (r"\b___WORD_STORE_RELEASE\b", "must use ___SIGNAL_SAFE_WORD_STORE_RELEASE"),
            (r"\b___WORD_LOAD_ACQUIRE\b", "expands to emulated CAS mutex under ___USE_emulated_sync"),
            (r"\b___INTERRUPT_REQ\b", "expands to ___WORD_LOAD_ACQUIRE (emulated mutex under ___USE_emulated_sync)"),
            (r"\b___STACK_TRIP_ON\b", "expands to ___PTR_STORE_RELEASE (emulated barrier under ___USE_emulated_sync)"),
            (r"\b___COMPARE_AND_SWAP_WORD\b", "expands to hashed mutex under ___USE_emulated_sync"),
            (r"\b___MUTEX_LOCK\b", "mutex lock in signal-reachable interrupt raiser"),
        ]
        for rx, reason in forbidden_raise:
            if re.search(rx, body_sig_raise):
                errors.append(f"[SIGNAL-SAFE] ___raise_interrupt_from_signal_pstate violates async-signal safety: {reason}")
        if "___SIGNAL_SAFE_MEMORY_BARRIER" not in body_sig_raise:
            errors.append("[SIGNAL-SAFE] ___raise_interrupt_from_signal_pstate missing ___SIGNAL_SAFE_MEMORY_BARRIER")

    os_tty = root / "lib" / "os_tty.c"
    if os_tty.is_file():
        body_tty_sig = strip_c_comments(
            extract_c_function_body(read_modular_text(os_tty), "tty_signal_handler")
        )
        forbidden_tty_sig = [
            (r"\bmode_save_stack\b", "SIGWINCH must not traverse mutable mode_save_stack inside signal context"),
            (r"\b___device_tty_mode_restore\b", "SIGCONT must not call ___device_tty_mode_restore directly in signal context"),
            (r"\b___MUTEX_LOCK\b", "___MUTEX_LOCK is not async-signal-safe"),
            (r"\b___FETCH_AND_ADD_WORD\b", "___FETCH_AND_ADD_WORD acquires hashed mutex under ___USE_emulated_sync; use ___SIGNAL_SAFE_WORD_INC"),
            (r"\b___COMPARE_AND_SWAP_WORD\b", "___COMPARE_AND_SWAP_WORD acquires hashed mutex under ___USE_emulated_sync"),
            (r"\b___SHARED_MEMORY_BARRIER\b", "___SHARED_MEMORY_BARRIER acquires mutex under ___USE_emulated_sync"),
            (r"\b___WORD_STORE_RELEASE\b", "must use ___SIGNAL_SAFE_WORD_STORE_RELEASE or ___SIGNAL_SAFE_WORD_INC"),
        ]
        for rx, reason in forbidden_tty_sig:
            if re.search(rx, body_tty_sig):
                errors.append(f"[SIGNAL-SAFE] tty_signal_handler violates async-signal safety: {reason}")
        if "___SIGNAL_SAFE_WORD_INC" not in body_tty_sig:
            errors.append("[SIGNAL-SAFE] tty_signal_handler missing ___SIGNAL_SAFE_WORD_INC for SIGWINCH/SIGCONT epochs")

    return errors


def check_c_locks_no_gc_safepoint(root: pathlib.Path) -> list[str]:
    """Gate 3: No C mutex or lock wrapper across lib/*.c may be held across GC-capable Scheme allocations."""
    errors: list[str] = []
    lib_dir = root / "lib"
    if not lib_dir.is_dir():
        return errors

    generic_lock_re = re.compile(r"\b___MUTEX_LOCK\s*\(\s*([^)]+?)\s*\)")
    generic_unlock_re = re.compile(r"\b___MUTEX_UNLOCK\s*\(\s*([^)]+?)\s*\)")
    wrapper_pairs = [
        ("shell_environ_lock", re.compile(r"\bshell_environ_lock\s*\(\s*\)"), re.compile(r"\bshell_environ_unlock\s*\(\s*\)")),
        ("device_group_lock", re.compile(r"\bdevice_group_lock\s*\([^)]*\)"), re.compile(r"\bdevice_group_unlock\s*\([^)]*\)")),
        ("device_process_status_lock", re.compile(r"\bdevice_process_status_lock\s*\([^)]*\)"), re.compile(r"\bdevice_process_status_unlock\s*\([^)]*\)")),
        ("GLOBAL_MEM_LOCK", re.compile(r"\bGLOBAL_MEM_LOCK\s*\(\s*\)"), re.compile(r"\bGLOBAL_MEM_UNLOCK\s*\(\s*\)")),
        ("ALLOC_MEM_LOCK", re.compile(r"\bALLOC_MEM_LOCK\s*\(\s*\)"), re.compile(r"\bALLOC_MEM_UNLOCK\s*\(\s*\)")),
    ]
    gc_alloc_rx = re.compile(
        r"\b(?:___[A-Za-z0-9_]*_to_SCMOBJ|___alloc_scmobj|___make_pair|___make_vector|___garbage_collect(?:_pstate)?|on_all_processors)\b"
    )

    for p in sorted(lib_dir.glob("*.c")):
        src = strip_c_comments(read_modular_text(p))
        held: dict[str, int] = {}
        for lineno, line in enumerate(src.splitlines(), 1):
            stripped = line.strip()
            if stripped.startswith("#define "):
                continue
            if line.startswith("}"):
                held.clear()
            for m in generic_lock_re.finditer(line):
                key = "mut:" + re.sub(r"\s+", "", m.group(1))
                held[key] = lineno
            for m in generic_unlock_re.finditer(line):
                key = "mut:" + re.sub(r"\s+", "", m.group(1))
                held.pop(key, None)
            for wname, lrx, urx in wrapper_pairs:
                if lrx.search(line) and not urx.search(line):
                    held[f"wrap:{wname}"] = lineno
                elif urx.search(line):
                    held.pop(f"wrap:{wname}", None)
            if held:
                m = gc_alloc_rx.search(line)
                if m:
                    first_lock, lock_line = next(iter(held.items()))
                    errors.append(
                        f"[LOCK-GC-ORDER] lib/{p.name}:{lineno}: GC-capable call `{m.group(0).rstrip('(')}` "
                        f"while C lock `{first_lock}` acquired at line {lock_line} is held"
                    )
    return errors


def check_ticketlock_safepoint_and_gc_finalizer_invariants(root: pathlib.Path) -> list[str]:
    """Gate 13: Enforce spinlock-safepoint disjointness and lock-safe GC finalizer deferral.
    1. Generated lib/_thread.c must contain zero ___POLL / ___CHECK_HEAP / ___CHECK_HEAP_FLO /
       ___JUMPPRM calls while a ___PRIMITIVELOCK is held.
    2. lib/_thread/hdr-smp-thread-ops.scm mutex lock/unlock macros must declare (not safe)
       so safe-mode callers (e.g. Gerbil) cannot emit out-of-line ___POLL calls under ticketlock.
    3. lib/_thread/smp-thread-execution.scm ##gc-interrupt! must route through
       ##gc-interrupt-run-or-defer! / macro-thread-safe-for-gc-finalizers? instead of
       running user will finalizers synchronously on lock-holding stacks.
    """
    errors: list[str] = []
    lib_dir = root / "lib"
    if not lib_dir.is_dir():
        return errors

    thread_c = lib_dir / "_thread.c"
    if thread_c.is_file():
        cur_fn = "<top>"
        depth = 0
        for lineno, line in enumerate(thread_c.read_text(encoding="utf-8", errors="replace").splitlines(), 1):
            m = re.match(r"^#define ___PH_PROC ___H_([A-Za-z0-9_]+)", line)
            if m:
                cur_fn = m.group(1)
                depth = 0
            if "___PRIMITIVELOCK(" in line:
                depth += 1
            if "___PRIMITIVEUNLOCK(" in line:
                depth = max(0, depth - 1)
            if depth > 0:
                for tok in ("___POLL(", "___CHECK_HEAP(", "___CHECK_HEAP_FLO(", "___JUMPPRM"):
                    if tok in line:
                        errors.append(
                            f"[TICKETLOCK-SAFEPOINT] lib/_thread.c:{lineno} ({cur_fn}): "
                            f"`{tok}` executed while ___PRIMITIVELOCK is held"
                        )

    hdr_ops = lib_dir / "_thread" / "hdr-smp-thread-ops.scm"
    if hdr_ops.is_file():
        src = hdr_ops.read_text(encoding="utf-8", errors="replace")
        for mname in ("macro-mutex-lock!", "macro-mutex-lock-anonymously!", "macro-mutex-unlock-locked-safe!"):
            idx = src.find(f"(##define-macro ({mname}")
            if idx != -1:
                window = src[idx : idx + 320]
                if "(not safe)" not in window or "(not interrupts-enabled)" not in window:
                    errors.append(
                        f"[TICKETLOCK-MACRO-SAFE] lib/_thread/hdr-smp-thread-ops.scm: "
                        f"`{mname}` must declare both (not interrupts-enabled) and (not safe)"
                    )

    exec_scm = lib_dir / "_thread" / "smp-thread-execution.scm"
    if exec_scm.is_file():
        src = exec_scm.read_text(encoding="utf-8", errors="replace")
        idx = src.find("(define-prim (##gc-interrupt!)")
        if idx != -1:
            window = src[idx : idx + 220]
            if "##interrupt-some-thread-async! ##handle-gc-interrupt!" in window:
                errors.append(
                    "[GC-FINALIZER-REENTRANCY] lib/_thread/smp-thread-execution.scm: "
                    "##gc-interrupt! bypasses intr-defer / owned-mutex guard"
                )
            elif "##gc-interrupt-run-or-defer!" not in window:
                errors.append(
                    "[GC-FINALIZER-REENTRANCY] lib/_thread/smp-thread-execution.scm: "
                    "##gc-interrupt! must delegate to ##gc-interrupt-run-or-defer!"
                )
        for fn in ("thread-send",):
            fidx = src.find(f"(define-prim ({fn} ")
            if fidx != -1:
                fwin = src[fidx : fidx + 140]
                if "(not interrupts-enabled)" not in fwin:
                    errors.append(
                        f"[TICKETLOCK-NO-INTR] lib/_thread/smp-thread-execution.scm: "
                        f"`{fn}` acquires thread spinlock without (##declare (not interrupts-enabled))"
                    )

    return errors


def check_mutex_unlock_before_destroy(root: pathlib.Path) -> list[str]:
    """Gate 4: Every ___MUTEX_DESTROY(m) must not destroy a mutex still locked in the same function."""
    errors: list[str] = []
    lib_dir = root / "lib"
    if not lib_dir.is_dir():
        return errors
    lock_re = re.compile(r"\b___MUTEX_LOCK\s*\(\s*([^)]+?)\s*\)")
    unlock_re = re.compile(r"\b___MUTEX_UNLOCK\s*\(\s*([^)]+?)\s*\)")
    destroy_re = re.compile(r"\b___MUTEX_DESTROY\s*\(\s*([^)]+?)\s*\)")
    for p in sorted(lib_dir.glob("*.c")):
        src = strip_c_comments(read_modular_text(p))
        locked: dict[str, int] = {}
        for lineno, line in enumerate(src.splitlines(), 1):
            stripped = line.strip()
            if stripped.startswith("#define "):
                continue
            if line.startswith("}"):
                locked.clear()
            for m in lock_re.finditer(line):
                locked[re.sub(r"\s+", "", m.group(1))] = lineno
            for m in unlock_re.finditer(line):
                locked.pop(re.sub(r"\s+", "", m.group(1)), None)
            for m in destroy_re.finditer(line):
                key = re.sub(r"\s+", "", m.group(1))
                if key in locked:
                    errors.append(
                        f"[MUTEX-DESTROY-LOCKED] lib/{p.name}:{lineno}: "
                        f"___MUTEX_DESTROY({m.group(1).strip()}) while still locked from line {locked[key]}"
                    )
    return errors


